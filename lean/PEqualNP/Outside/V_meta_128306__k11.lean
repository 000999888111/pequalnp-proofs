import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128306__k11

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,ite_eq_left h,ite_eq_left (this.mpr h)]
  · simp only [cost,ite_eq_right h,ite_eq_right (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simp [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | 5 => 0xffffffff00000000
  | _ => 0x0000000000000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || (bif u then P.any (fun x => Nat.beq x m || Nat.beq x (Nat.xor d m)) else P.any (Nat.beq m))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,ite_eq_left c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  rw [←rf_land dom v]
  cases u
  · simp only [av,Bool.cond_false,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h]; exact hP x hx
  · simp only [av,Bool.cond_true,Bool.or_eq_true,List.any_eq_true] at h
    rcases h with (h | h) | ⟨x,hx,h | h⟩
    · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
    · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
    · rw [←Nat.eq_of_beq_eq_true h]; exact hP x hx
    · have e := hP x hx
      rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
      have e' := avail_inv rfl e
      rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : CutV → Bool
  | (d, L, p, P) =>
    let kp := Nat.add k p
    Nat.blt kp (Nat.add L (Nat.add rest.length 3)) &&
    let sc := Nat.add L (Nat.add (Nat.add (sumc d rest) (cn d z)) (Nat.add (keepC d ka a) (keepC d kb b)))
    Nat.blt kp sc &&
    (bif av u d P z then true else Nat.blt (Nat.add kp 1) sc && av u d P a && av u d P b) &&
    keepB u d P ka a && keepB u d P kb b && rest.all (av u d P)
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,ite_eq_left rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  rcases c with ⟨d,L,p,P⟩
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨_,⟨⟨⟨⟨hkp,hzb⟩,h2⟩,h3⟩,h1⟩⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' P ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < L + ((sumc d rest + cn d (nb o a b)) + (keepC d ka a + keepC d kb b)) := by
    cases hz : av u d P (nb o a b)
    · rw [hz,Bool.cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at hzb
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP hzb.1.2) (av_ok dom hP hzb.2)
      exact ⟨_,next,n1,n2,n3,hzb.1.1⟩
    · exact ⟨_,bank,hr,hP,av_ok dom hP hz,Nat.blt_eq.mp hkp⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  dsimp at *; omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,Bool.cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,Bool.cond_true,beq_iff_eq] using hx
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [ite_eq_left h] at e2 ⊢
        exact e2
      · rw [ite_eq_right h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,Bool.cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [Bool.cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[])
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2) c.2)
inductive RTree (α : Type)
  | empty
  | leaf (v : α)
  | node (l r : RTree α)
def RTree.get? {α : Type} : RTree α → Nat → Option α
  | .empty, _ => none
  | .leaf v, _ => some v
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get? (Nat.shiftRight i 1) else r.get? (Nat.shiftRight i 1)
def RTree.All {α : Type} (P : α → Prop) : RTree α → Prop
  | .empty => True
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
theorem RTree.get_all {α : Type} {P : α → Prop} {t : RTree α} (h : t.All P) {i : Nat} {v : α}
    (hg : t.get? i = some v) : P v := by
  induction t generalizing i with
  | empty => cases hg
  | leaf x => cases hg; exact h
  | node l r ihl ihr =>
    unfold RTree.get? at hg
    cases hb : Nat.beq (Nat.land i 1) 0
    · rw [hb, Bool.cond_false] at hg; exact ihr h.2 hg
    · rw [hb, Bool.cond_true] at hg; exact ihl h.1 hg
def RTree.allB {α : Type} (p : α → Bool) : RTree α → Bool
  | .empty => true
  | .leaf v => p v
  | .node l r => l.allB p && r.allB p
theorem RTree.allB_ok {α : Type} {p : α → Bool} {t : RTree α} (h : t.allB p = true) :
    t.All (fun v => p v = true) := by
  induction t with
  | empty => trivial
  | leaf v => exact h
  | node l r ihl ihr =>
    simp only [RTree.allB, Bool.and_eq_true] at h
    exact ⟨ihl h.1, ihr h.2⟩
def RTree.map {α β : Type} (f : α → β) : RTree α → RTree β
  | .empty => .empty
  | .leaf v => .leaf (f v)
  | .node l r => .node (l.map f) (r.map f)
theorem RTree.all_map {α β : Type} {f : α → β} {P : α → Prop} {Q : β → Prop} {t : RTree α}
    (ht : t.All P) (hf : ∀ x, P x → Q (f x)) : (t.map f).All Q := by
  induction t with
  | empty => trivial
  | leaf v => exact hf v ht
  | node l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
inductive BTree (α : Type)
  | leaf (xs : List α)
  | node (l r : BTree α)
def BTree.get {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => bif Nat.beq (Nat.land i 1) 0 then l.get (Nat.shiftRight i 1) else r.get (Nat.shiftRight i 1)
def h6Aux (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    let v := Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29) (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63
    h6Aux (Nat.land (Nat.xor (Nat.mul acc 3) v) 63) xs
def h6 (s : List Nat) : Nat := h6Aux 0 s
abbrev Tabs := Nat × Nat × RTree CutV × RTree (Nat × Nat) × RTree KwD
def Tabs.nc (t : Tabs) : Nat := t.1
def Tabs.ns (t : Tabs) : Nat := t.2.1
def Tabs.cuts (t : Tabs) : RTree CutV := t.2.2.1
def Tabs.seps (t : Tabs) : RTree (Nat × Nat) := t.2.2.2.1
def Tabs.kws (t : Tabs) : RTree KwD := t.2.2.2.2
abbrev StP := List Nat × List Nat
def hintOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.beq i 0 then
    let kid := kidN rest a b z ka kb
    (next.get (h6 kid)).any (fun p => beqL kid p.1)
  else bif Nat.blt (i - 1) t.ns then (match t.seps.get? (i - 1) with
    | some q => sepEval u rest a b z ka kb q
    | none => false)
  else bif Nat.blt (i - 1 - t.ns) t.nc then (match t.cuts.get? (i - 1 - t.ns) with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else (match t.kws.get? (i - 1 - t.ns - t.nc) with
    | some q => !u && Nat.beq (kidN rest a b z ka kb).length (k+1) && kwList (kidN rest a b z ka kb) q
    | none => false)
def kidOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (rest : List Nat) (hints : List Nat)
    (a b z : Nat) (kk : Bool × Bool) : Bool :=
  Nat.blt k (Nat.add (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) 0) ||
  hints.any (hintOK u k next t rest a b z kk.1 kk.2)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (k : Nat) (next : BTree StP) (t : Tabs) (s : List Nat)
    (p : Nat × Nat × List Nat) (hints : List Nat) : Bool :=
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      keeps.all (kidOK u k next t p.2.2 hints p.1 p.2.1 z)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : List Nat × List Nat) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  (pairs st.1).all (fun pr => pairOK u k next t st.1 pr st.2)
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  t.cuts.All (CutP u R T) ∧ t.seps.All (fun q => sepOK T q = true) ∧ t.kws.All (fun q => kwOK T q = true)
theorem TabsP.c {u R T t} (h : TabsP u R T t) : t.cuts.All (CutP u R T) := h.1
theorem TabsP.s {u R T t} (h : TabsP u R T t) : t.seps.All (fun q => sepOK T q = true) := h.2.1
theorem TabsP.k {u R T t} (h : TabsP u R T t) : t.kws.All (fun q => kwOK T q = true) := h.2.2
theorem cutsGoodT {u R T} {Z : List SliceD} {C : RTree (Nat × List (Nat × Nat × Nat))}
    (hZ : ∀ s ∈ Z, SliceN u R T s)
    (hC : C.allB (fun c => Nat.blt c.1 Z.length) = true) : (C.map (mkCut u Z)).All (CutP u R T) := by
  refine RTree.all_map (RTree.allB_ok hC) ?_
  intro q hq
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using hq
  have hm : Z.getD q.1 (0,0,[]) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[])).1 (Z.getD q.1 (0,0,[])).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCut] using b1
def LevelNT (u : Bool) (T k : Nat) (D : BTree StP) : Prop :=
  ∀ b, ∀ p ∈ D.get b, Impossible u (W T) k ((p.1).map W).toFinset
theorem stStep {u R T E t k next st} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : LevelNT u T k next)
    (h : stOK u T t k next st = true) : Impossible u (W T) (k+1) (st.1.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOK,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ st.1.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x st.1 = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  have hx : pairOK u k next t st.1 p st.2 = true := List.all_eq_true.mp hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ st.1 ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hk := List.all_eq_true.mp hf (ja,jb) (by cases ja <;> cases jb <;> simp [keeps])
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with hk | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) + 0 := hk
      omega
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hk
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ st.1 := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      cases h0 : Nat.beq i 0
      · rw [h0,Bool.cond_false] at hi
        cases h1 : Nat.blt (i - 1) t.ns
        · rw [h1,Bool.cond_false] at hi
          cases h2 : Nat.blt (i - 1 - t.ns) t.nc
          · rw [h2,Bool.cond_false] at hi
            cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some q =>
              rw [hg] at hi
              simp only [Bool.and_eq_true,Bool.not_eq_true'] at hi
              obtain ⟨⟨hu,hlen⟩,hkw⟩ := hi
              rw [←kid_fin]
              have sz := Nat.eq_of_beq_eq_true hlen
              have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
                apply List.dedup_eq_self.mp
                apply (List.dedup_sublist _).eq_of_length
                have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
                  rw [kid_fin,List.toFinset_card_of_nodup nk]
                rw [List.card_toFinset] at c1
                rw [c1,List.length_map]
                have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
                  intro z l
                  induction l with
                  | nil => rfl
                  | cons x xs ih =>
                    unfold ins
                    cases Nat.ble z x
                    · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
                    · rfl
                unfold kidN kidW
                cases ja <;> cases jb <;> simp [kept,il]
              subst hu
              exact kw_sound nd' sz sub q (RTree.get_all ht.k hg) hkw
          · rw [h2,Bool.cond_true] at hi
            cases hg : t.cuts.get? (i - 1 - t.ns) with
            | none => rw [hg] at hi; exact Bool.noConfusion hi
            | some c =>
              rw [hg] at hi
              exact cut_sound (RTree.get_all ht.c hg) (opk ho4) nk hi
        · rw [h1,Bool.cond_true] at hi
          cases hg : t.seps.get? (i - 1) with
          | none => rw [hg] at hi; exact Bool.noConfusion hi
          | some q =>
            rw [hg] at hi
            exact sep_sound (RTree.get_all ht.s hg) hi
      · rw [h0,Bool.cond_true] at hi
        obtain ⟨q, hq, e⟩ := List.any_eq_true.mp hi
        rw [←kid_fin, beqL_ok e]
        exact hn _ q hq
  have rp : (((st.1.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (st.1.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((st.1.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (st.1.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (st.1.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
def bad2 (f : Nat → Bool) : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    match bad2 f xs with
    | none => none
    | some bs =>
      bif f x then some bs
      else match bs with
        | [] => some [x]
        | [y] => some [x, y]
        | _ => none
theorem bad2_ok {f : Nat → Bool} {l bs : List Nat} (h : bad2 f l = some bs) :
    ∀ x ∈ l, x ∉ bs → f x = true := by
  induction l generalizing bs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    unfold bad2 at h
    cases hb : bad2 f xs with
    | none => rw [hb] at h; cases h
    | some bs' =>
      rw [hb] at h; dsimp at h
      cases hfa : f a
      · rw [hfa, Bool.cond_false] at h
        cases bs' with
        | nil =>
          injection h with h; subst h; intro x hx hnx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact False.elim (hnx (by simp))
          · exact ih hb x hx (by simp)
        | cons y ys =>
          cases ys with
          | nil =>
            injection h with h; subst h; intro x hx hnx
            rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hnx (by simp))
            · exact ih hb x hx (fun hxy => hnx (by simp at hxy ⊢; right; exact hxy))
          | cons _ _ => cases h
      · rw [hfa, Bool.cond_true] at h
        injection h with h; subst h; intro x hx hnx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfa
        · exact ih hb x hx hnx
def allIn2 (a b : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => (Nat.beq x a || Nat.beq x b) && allIn2 a b xs
theorem allIn2_ok {a b : Nat} {bs : List Nat} (h : allIn2 a b bs = true) :
    ∀ x ∈ bs, x = a ∨ x = b := by
  induction bs with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    simp only [allIn2, Bool.and_eq_true, Bool.or_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
    · exact ih h.2 x hx
theorem not_mem1_ok {x : Nat} {l : List Nat} (h : !(mem1 x l) = true) : x ∉ l := by
  intro hm
  have : mem1 x l = true := List.any_eq_true.mpr ⟨x, hm, Nat.beq_refl x⟩
  rw [this] at h; exact Bool.noConfusion h
theorem sumc_perm {d : Nat} {l1 l2 : List Nat} (hp : l1.Perm l2) : sumc d l1 = sumc d l2 := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [sumc, ih]
  | swap x y l => simp only [sumc, Nat.add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
def splitHints (t : Tabs) : List Nat → Bool × List (Nat × Nat) × List CutV × List KwD
  | [] => (false, [], [], [])
  | i :: hs =>
    let r := splitHints t hs
    bif Nat.beq i 0 then (true, r.2.1, r.2.2.1, r.2.2.2)
    else bif Nat.blt (i - 1) t.ns then
      match t.seps.get? (i - 1) with
      | some q => (r.1, q :: r.2.1, r.2.2.1, r.2.2.2)
      | none => r
    else bif Nat.blt (i - 1 - t.ns) t.nc then
      match t.cuts.get? (i - 1 - t.ns) with
      | some c => (r.1, r.2.1, c :: r.2.2.1, r.2.2.2)
      | none => r
    else
      match t.kws.get? (i - 1 - t.ns - t.nc) with
      | some q => (r.1, r.2.1, r.2.2.1, q :: r.2.2.2)
      | none => r
theorem splitHints_ok {t : Tabs} {hs : List Nat} :
    ((splitHints t hs).1 = true → ∃ i ∈ hs, Nat.beq i 0 = true) ∧
    (∀ q ∈ (splitHints t hs).2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = true ∧ t.seps.get? (i - 1) = some q) ∧
    (∀ c ∈ (splitHints t hs).2.2.1, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = true ∧ t.cuts.get? (i - 1 - t.ns) = some c) ∧
    (∀ q ∈ (splitHints t hs).2.2.2, ∃ i ∈ hs, Nat.beq i 0 = false ∧ Nat.blt (i - 1) t.ns = false ∧ Nat.blt (i - 1 - t.ns) t.nc = false ∧ t.kws.get? (i - 1 - t.ns - t.nc) = some q) := by
  induction hs with
  | nil => simp [splitHints]
  | cons i hs ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have lift0 : (splitHints t hs).1 = true → ∃ j ∈ i :: hs, Nat.beq j 0 = true :=
      fun h => let ⟨j, hj, e⟩ := h0 h; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift1 : ∀ q ∈ (splitHints t hs).2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = true ∧ t.seps.get? (j - 1) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h1 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift2 : ∀ c ∈ (splitHints t hs).2.2.1, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = true ∧ t.cuts.get? (j - 1 - t.ns) = some c :=
      fun c hc => let ⟨j, hj, e⟩ := h2 c hc; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    have lift3 : ∀ q ∈ (splitHints t hs).2.2.2, ∃ j ∈ i :: hs, Nat.beq j 0 = false ∧ Nat.blt (j - 1) t.ns = false ∧ Nat.blt (j - 1 - t.ns) t.nc = false ∧ t.kws.get? (j - 1 - t.ns - t.nc) = some q :=
      fun q hq => let ⟨j, hj, e⟩ := h3 q hq; ⟨j, List.mem_cons_of_mem _ hj, e⟩
    unfold splitHints
    cases hi0 : Nat.beq i 0
    · simp only [Bool.cond_false]
      cases hi1 : Nat.blt (i - 1) t.ns
      · simp only [Bool.cond_false]
        cases hi2 : Nat.blt (i - 1 - t.ns) t.nc
        · simp only [Bool.cond_false]
          cases hg : t.kws.get? (i - 1 - t.ns - t.nc) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some q0 =>
            refine ⟨lift0, lift1, lift2, fun q hq => ?_⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift3 q hq
        · simp only [Bool.cond_true]
          cases hg : t.cuts.get? (i - 1 - t.ns) with
          | none => exact ⟨lift0, lift1, lift2, lift3⟩
          | some c0 =>
            refine ⟨lift0, lift1, fun c hc => ?_, lift3⟩
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ⟨i, List.mem_cons_self .., hi0, hi1, hi2, hg⟩
            · exact lift2 c hc
      · simp only [Bool.cond_true]
        cases hg : t.seps.get? (i - 1) with
        | none => exact ⟨lift0, lift1, lift2, lift3⟩
        | some q0 =>
          refine ⟨lift0, fun q hq => ?_, lift2, lift3⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨i, List.mem_cons_self .., hi0, hi1, hg⟩
          · exact lift1 q hq
    · simp only [Bool.cond_true]
      exact ⟨fun _ => ⟨i, List.mem_cons_self .., hi0⟩, lift1, lift2, lift3⟩
abbrev SepS := (Nat × Nat) × List Nat
abbrev CutS := Nat × Nat × Nat × List Nat × List Nat × Nat
abbrev SepP := (Nat × Nat) × Bool × Bool
abbrev CutP0 := Nat × Nat × Nat × List Nat × Nat × Nat × Bool × Bool
def mkSepsS (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (same u q) s with | some bs => some (q, bs) | none => none
def mkCutsS (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      bif Nat.blt (Nat.add k pr) (Nat.add L sLen1) then
        match bad2 (av u d P) s with | some bs => some (d, L, pr, P, bs, sumc d s) | none => none
      else none
def mkSepsP (a b : Nat) (sepsS : List SepS) : List SepP :=
  sepsS.filterMap fun q => bif allIn2 a b q.2 then some (q.1, !(mem1 a q.2), !(mem1 b q.2)) else none
def mkCutsP (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      bif allIn2 a b bs then some (d, Nat.add k pr, Nat.add L tot, P, cn d a, cn d b, !(mem1 a bs), !(mem1 b bs)) else none
def mkSepsZ (u : Bool) (z : Nat) (sepsP : List SepP) : List (Bool × Bool) :=
  sepsP.filterMap fun q => bif same u q.1 z then some q.2 else none
def mkCutsZ (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      let ltz := Nat.add lt (cn d z)
      bif Nat.blt kp ltz then
        let avz := av u d P z
        bif avz || (ava && avb) then some (kp, ltz, ca, cb, ava, avb, avz) else none
      else none
def pairOKF (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsP k a b cutsS
  (opsOf u).all fun o =>
    let z := nb o a b
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let sepsZ := mkSepsZ u z sepsP
      sepsZ.any (fun q => q.1 && q.2) ||
        let remK := keeps.filter fun kk =>
          !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
            sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
        remK.isEmpty ||
          let cutsZ := mkCutsZ u z cutsP
          remK.all fun kk =>
            cutsZ.any (fun c => match c with
              | (kp, ltz, ca, cb, ava, avb, avz) =>
                (!kk.1 || ava) && (!kk.2 || avb) &&
                Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                  (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
            (un && (let kid := kidN rest a b z kk.1 kk.2; (next.get (h6 kid)).any (fun q => beqL kid q.1))) ||
            (!u && !kws.isEmpty && (let kid := kidN rest a b z kk.1 kk.2; Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def stOKF (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKF u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsS u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem pairs_perm : ∀ (l : List Nat), ∀ q ∈ pairs l, (q.1 :: q.2.1 :: q.2.2).Perm l
  | [], _, hq => by cases hq
  | x :: xs, q, hq => by
    simp only [pairs, List.mem_append, List.mem_map] at hq
    rcases hq with ⟨⟨y, r⟩, hy, rfl⟩ | ⟨⟨a, b, r⟩, hab, rfl⟩
    · have hp1 : ∀ (m : List Nat), ∀ pr ∈ picks m, (pr.1 :: pr.2).Perm m := by
        intro m; induction m with
        | nil => intro pr hpr; cases hpr
        | cons z zs ihz =>
          intro pr hpr; simp only [picks, List.mem_cons, List.mem_map] at hpr
          rcases hpr with rfl | ⟨⟨w, rw_⟩, hw, rfl⟩
          · exact List.Perm.refl _
          · exact (List.Perm.swap _ _ _).trans ((ihz _ hw).cons z)
      exact (hp1 xs _ hy).cons x
    · have h1 := (pairs_perm xs (a, b, r) hab).cons x
      exact ((List.Perm.swap x b r).cons a).trans ((List.Perm.swap x a (b :: r)).trans h1)
theorem stOKF_sound {u T t k next st} (h : stOKF u T t k next st = true) :
    stOK u T t k next st = true := by
  unfold stOKF at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨ha, hT⟩, hpairs⟩ := h
  unfold stOK; simp only [Bool.and_eq_true, ha, hT, true_and]
  obtain ⟨nd, _⟩ := asc_nodup ha
  obtain ⟨hsh0, hsh1, hsh2, hsh3⟩ := splitHints_ok (t := t) (hs := st.2)
  rw [List.all_eq_true]; intro p hp
  have hpf := List.all_eq_true.mp hpairs p hp
  have hperm : (p.1 :: p.2.1 :: p.2.2).Perm st.1 := pairs_perm st.1 p hp
  have hndp : (p.1 :: p.2.1 :: p.2.2).Nodup := hperm.nodup_iff.mpr nd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndp
  have hlen : p.2.2.length + 2 = st.1.length := by have := hperm.length_eq; simp at this; omega
  unfold pairOK; unfold pairOKF at hpf; rw [List.all_eq_true] at hpf ⊢
  intro o ho; have hfo := hpf o ho; simp only [Bool.or_eq_true] at hfo ⊢
  rcases hfo with ((hz | h0) | hf) | hrest
  · exact Or.inl (Or.inl (Or.inl hz))
  · exact Or.inl (Or.inl (Or.inr h0))
  · exact Or.inl (Or.inr hf)
  · right; rw [List.all_eq_true]; intro kk hkk; simp only [kidOK, Bool.or_eq_true]
    cases hbud : Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2)))
    · right
      let sepsZ := mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 (mkSepsS u st.1 (splitHints t st.2).2.1))
      have sep_hit : ∀ qr ∈ sepsZ, (!kk.1 || qr.1) && (!kk.2 || qr.2) = true →
          st.2.any (hintOK u k next t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk.1 kk.2) = true := by
        intro qr hqr hqok
        simp only [sepsZ, mkSepsZ, mkSepsP, mkSepsS, List.mem_filterMap] at hqr
        obtain ⟨⟨q0, sa, sb⟩, ⟨⟨q1, bs⟩, ⟨q2, hq2, hbad⟩, hall⟩, hsz⟩ := hqr
        cases hbd : bad2 (same u q2) st.1 with
        | none => rw [hbd] at hbad; cases hbad
        | some bs' =>
          rw [hbd] at hbad; cases hbad
          cases ha2 : allIn2 p.1 p.2.1 bs with
          | false => rw [ha2, Bool.cond_false] at hall; cases hall
          | true =>
            rw [ha2, Bool.cond_true] at hall; cases hall
            cases hsz' : same u q1 (nb o p.1 p.2.1) with
            | false => rw [hsz', Bool.cond_false] at hsz; cases hsz
            | true =>
              rw [hsz', Bool.cond_true] at hsz; cases hsz
              obtain ⟨i, hi, hi0, hi1, hg⟩ := hsh1 q1 hq2
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_true, hg, sepEval, hsz', true_and, Bool.and_eq_true]
              simp only [Bool.and_eq_true] at hqok
              refine ⟨⟨?_, ?_⟩, ?_⟩
              · cases hkk1 : kk.1
                · rfl
                · rw [hkk1] at hqok
                  have h1 : !(mem1 p.1 bs) = true := by simpa using hqok.1
                  simpa using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
              · cases hkk2 : kk.2
                · rfl
                · rw [hkk2] at hqok
                  have h2 : !(mem1 p.2.1 bs) = true := by simpa using hqok.2
                  simpa using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
              · rw [List.all_eq_true]; intro x hx
                apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                · exact hndp.1.2 hx
                · exact hndp.2.1 hx
      rcases hrest with hsepsAll | hrest
      · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hsepsAll
        simp only [Bool.and_eq_true] at hqok
        exact sep_hit qr hqr (by simp [hqok.1, hqok.2])
      · cases hseps1 : sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2))
        · have hmemRem : kk ∈ keeps.filter (fun kk =>
              !(Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))) ||
                sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))) := by
            rw [List.mem_filter]; refine ⟨hkk, ?_⟩; simp only [hbud, Bool.false_or, hseps1, Bool.not_false]
          rcases hrest with hempty | hallRem
          · rw [List.isEmpty_iff] at hempty; rw [hempty] at hmemRem; cases hmemRem
          · have hkk_ok := List.all_eq_true.mp hallRem kk hmemRem
            simp only [Bool.or_eq_true] at hkk_ok
            rcases hkk_ok with (hcut | hnext) | hkw
            · obtain ⟨cz, hcz, hczok⟩ := List.any_eq_true.mp hcut
              simp only [mkCutsZ, mkCutsP, mkCutsS, List.mem_filterMap] at hcz
              obtain ⟨⟨d, kp, lt, P, ca, cb, ava, avb⟩, ⟨⟨d1, L, pr, P1, bs, tot⟩, ⟨⟨d2, L2, pr2, P2⟩, hc2, hbad⟩, hall⟩, hczm⟩ := hcz
              cases hlt0 : Nat.blt (Nat.add k pr2) (Nat.add L2 (Nat.add st.1.length 1)) with
              | false => rw [hlt0, Bool.cond_false] at hbad; cases hbad
              | true =>
                rw [hlt0, Bool.cond_true] at hbad
                cases hbd : bad2 (av u d2 P2) st.1 with
                | none => rw [hbd] at hbad; cases hbad
                | some bs' =>
                  rw [hbd] at hbad; cases hbad
                  cases ha2 : allIn2 p.1 p.2.1 bs with
                  | false => rw [ha2, Bool.cond_false] at hall; cases hall
                  | true =>
                    rw [ha2, Bool.cond_true] at hall; cases hall
                    cases hlt1 : Nat.blt (Nat.add k pr2) (Nat.add (Nat.add L2 (sumc d2 st.1)) (cn d2 (nb o p.1 p.2.1))) with
                    | false => rw [hlt1, Bool.cond_false] at hczm; cases hczm
                    | true =>
                      rw [hlt1, Bool.cond_true] at hczm
                      cases hav0 : av u d2 P2 (nb o p.1 p.2.1) || (!(mem1 p.1 bs) && !(mem1 p.2.1 bs)) with
                      | false => rw [hav0, Bool.cond_false] at hczm; cases hczm
                      | true =>
                        rw [hav0, Bool.cond_true] at hczm; cases hczm
                        obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh2 (d2, L2, pr2, P2) hc2
                        rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
                        simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_true, hg, cutEval, Bool.and_eq_true]
                        have hsum : sumc d2 st.1 = cn d2 p.1 + cn d2 p.2.1 + sumc d2 p.2.2 := by
                          rw [←sumc_perm hperm]; simp only [sumc, Nat.add_eq]; omega
                        have hrest_av : p.2.2.all (av u d2 P2) = true := by
                          rw [List.all_eq_true]; intro x hx
                          apply bad2_ok hbd x (hperm.mem_iff.mp (by simp [hx]))
                          intro hxb; rcases allIn2_ok ha2 x hxb with rfl | rfl
                          · exact hndp.1.2 hx
                          · exact hndp.2.1 hx
                        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.add_eq] at hczok hlt0
                        have hka : keepB u d2 P2 kk.1 p.1 = true := by
                          cases hkk1 : kk.1
                          · rfl
                          · rw [hkk1] at hczok
                            have h1 : !(mem1 p.1 bs) = true := by simpa using hczok.1.1
                            simpa [keepB] using bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h1)
                        have hkb : keepB u d2 P2 kk.2 p.2.1 = true := by
                          cases hkk2 : kk.2
                          · rfl
                          · rw [hkk2] at hczok
                            have h2 : !(mem1 p.2.1 bs) = true := by simpa using hczok.1.2
                            simpa [keepB] using bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok h2)
                        have hsc : (bif av u d2 P2 (nb o p.1 p.2.1) then k + pr2 else k + pr2 + 1) <
                            L2 + ((sumc d2 p.2.2 + cn d2 (nb o p.1 p.2.1)) + (keepC d2 kk.1 p.1 + keepC d2 kk.2 p.2.1)) := by
                          have h1 := hczok.2
                          cases hkk1 : kk.1 <;> cases hkk2 : kk.2 <;> simp only [hkk1, hkk2, keepC, Bool.cond_true, Bool.cond_false] at h1 ⊢ <;> omega
                        refine ⟨?_, ⟨⟨⟨⟨?_, ?_⟩, hka⟩, hkb⟩, hrest_av⟩⟩
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]; omega
                        · rw [Nat.blt_eq]; simp only [Nat.add_eq]
                          cases havz : av u d2 P2 (nb o p.1 p.2.1) <;> simp only [havz, Bool.cond_true, Bool.cond_false] at hsc <;> omega
                        · cases havz : av u d2 P2 (nb o p.1 p.2.1)
                          · rw [havz, Bool.false_or, Bool.and_eq_true] at hav0
                            simp only [havz, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at hsc ⊢
                            exact ⟨⟨hsc, bad2_ok hbd p.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.1)⟩,
                              bad2_ok hbd p.2.1 (hperm.mem_iff.mp (by simp)) (not_mem1_ok hav0.2)⟩
                          · rfl
            · simp only [Bool.and_eq_true] at hnext
              obtain ⟨i, hi, hi0⟩ := hsh0 hnext.1
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_true]; exact hnext.2
            · simp only [Bool.and_eq_true] at hkw
              obtain ⟨q, hq, hqok⟩ := List.any_eq_true.mp hkw.2.2
              obtain ⟨i, hi, hi0, hi1, hi2, hg⟩ := hsh3 q hq
              rw [List.any_eq_true]; refine ⟨i, hi, ?_⟩
              simp only [hintOK, hi0, Bool.cond_false, hi1, Bool.cond_false, hi2, Bool.cond_false, hg, Bool.and_eq_true]
              exact ⟨⟨hkw.1.1, hkw.2.1⟩, hqok⟩
        · obtain ⟨qr, hqr, hqok⟩ := List.any_eq_true.mp hseps1
          exact sep_hit qr hqr hqok
    · exact Or.inl (by simpa [Nat.add_zero] using hbud)
def stK {α : Type} (n : Nat) (f : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f m) (Nat.succ n)
theorem stK_eq {α : Type} (n : Nat) (f : Nat → α) : stK n f = f n := by
  cases n <;> rfl
def avF (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (P.any (Nat.beq m))
          (stK (Nat.xor d m) fun dm => P.any (fun x => Nat.beq x m || Nat.beq x dm)) u)
        true (Nat.beq m d))
      true (Nat.beq m 0)
theorem avF_eq (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : avF u d P v = av u d P v := by
  unfold avF av
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> cases u <;> simp [h0, hd]
def cnF (d v : Nat) : Nat :=
  stK (Nat.land v d) fun m =>
    Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq m d))
      1 (Nat.beq m 0)
theorem cnF_eq (d v : Nat) : cnF d v = cn d v := by
  unfold cnF cn
  dsimp only
  simp only [stK_eq]
  cases h0 : Nat.beq (Nat.land v d) 0 <;> cases hd : Nat.beq (Nat.land v d) d <;> simp [h0, hd]
def btreeGetF {α : Type} : BTree α → Nat → List α
  | .leaf xs, _ => xs
  | .node l r, i => stK i fun i =>
    Bool.rec (motive := fun _ => List α)
      (btreeGetF r (Nat.shiftRight i 1))
      (btreeGetF l (Nat.shiftRight i 1))
      (Nat.beq (Nat.land i 1) 0)
theorem btreeGetF_eq {α : Type} (t : BTree α) (i : Nat) : btreeGetF t i = t.get i := by
  induction t generalizing i with
  | leaf xs => rfl
  | node l r ihl ihr =>
    unfold btreeGetF BTree.get
    rw [stK_eq]
    cases Nat.beq (Nat.land i 1) 0 <;> simp [ihl, ihr]
def h6AuxF (acc : Nat) : List Nat → Nat
  | [] => Nat.land acc 63
  | x :: xs =>
    stK (Nat.land (Nat.xor (Nat.mul acc 3)
      (Nat.land (Nat.xor (Nat.shiftRight x 13) (Nat.xor (Nat.shiftRight x 29)
        (Nat.xor (Nat.shiftRight x 43) (Nat.shiftRight x 59)))) 63)) 63) fun acc' =>
      h6AuxF acc' xs
theorem h6AuxF_eq (acc : Nat) (l : List Nat) : h6AuxF acc l = h6Aux acc l := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    unfold h6AuxF h6Aux
    rw [stK_eq]
    exact ih _
def sumcF (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cnF d v) (sumcF d l)
theorem sumcF_eq (d : Nat) (l : List Nat) : sumcF d l = sumc d l := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [sumcF, sumc, cnF_eq, ih]
def mkCutsSF (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) : List CutS :=
  let sLen1 := Nat.add s.length 1
  cs.filterMap fun c => match c with
    | (d, L, pr, P) =>
      Bool.rec (motive := fun _ => Option CutS) none
        (match bad2 (avF u d P) s with | some bs => some (d, L, pr, P, bs, sumcF d s) | none => none)
        (Nat.blt (Nat.add k pr) (Nat.add L sLen1))
theorem mkCutsSF_eq (u : Bool) (k : Nat) (s : List Nat) (cs : List CutV) :
    mkCutsSF u k s cs = mkCutsS u k s cs := by
  unfold mkCutsSF mkCutsS
  dsimp only
  congr 1; funext c
  rcases c with ⟨d, L, pr, P⟩
  have hav : avF u d P = av u d P := funext (avF_eq u d P)
  cases h : Nat.blt (Nat.add k pr) (Nat.add L (Nat.add s.length 1)) <;> simp [h, hav, sumcF_eq]
def mkCutsPF (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      Bool.rec (motive := fun _ => Option CutP0) none
        (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, !(mem1 a bs), !(mem1 b bs)))
        (allIn2 a b bs)
theorem mkCutsPF_eq (k a b : Nat) (cutsS : List CutS) :
    mkCutsPF k a b cutsS = mkCutsP k a b cutsS := by
  unfold mkCutsPF mkCutsP
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  cases h : allIn2 a b bs <;> simp [h, cnF_eq]
def mkCutsZF (u : Bool) (z : Nat) (cutsP : List CutP0) : List (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  cutsP.filterMap fun c => match c with
    | (d, kp, lt, P, ca, cb, ava, avb) =>
      stK (Nat.add lt (cnF d z)) fun ltz =>
        Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
          (let avz := avF u d P z
           Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
             (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
          (Nat.blt kp ltz)
theorem mkCutsZF_eq (u : Bool) (z : Nat) (cutsP : List CutP0) :
    mkCutsZF u z cutsP = mkCutsZ u z cutsP := by
  unfold mkCutsZF mkCutsZ
  congr 1; funext c
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  dsimp only
  simp only [stK_eq, cnF_eq, avF_eq]
  cases Nat.blt kp (Nat.add lt (cn d z))
  · rfl
  · cases av u d P z <;> cases ava <;> cases avb <;> rfl
def pairOKK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  let a := p.1; let b := p.2.1; let rest := p.2.2
  let sepsP := mkSepsP a b sepsS
  let cutsP := mkCutsPF k a b cutsS
  (opsOf u).all fun o =>
    stK (nb o a b) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        let sepsZ := mkSepsZ u z sepsP
        sepsZ.any (fun q => q.1 && q.2) ||
          let remK := keeps.filter fun kk =>
            !(Nat.blt k (Nat.add rest.length (Nat.add (bl kk.1) (bl kk.2))) ||
              sepsZ.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
          remK.isEmpty ||
            let cutsZ := mkCutsZF u z cutsP
            remK.all fun kk =>
              cutsZ.any (fun c => match c with
                | (kp, ltz, ca, cb, ava, avb, avz) =>
                  (!kk.1 || ava) && (!kk.2 || avb) &&
                  Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
                    (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz) ||
              (let kid := kidN rest a b z kk.1 kk.2
               (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
               (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid))))
theorem pairOKK_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKK u k next un sepsS cutsS kws s p = pairOKF u k next un sepsS cutsS kws s p := by
  unfold pairOKK pairOKF
  dsimp only
  simp only [mkCutsPF_eq]
  congr 1; funext o
  simp only [stK_eq, mkCutsZF_eq, h6AuxF_eq, btreeGetF_eq, h6, Bool.or_assoc]
def stOKK (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKK u k next sh.1 (mkSepsS u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKK_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKK u T t k next st = stOKF u T t k next st := by
  unfold stOKK stOKF
  simp only [mkCutsSF_eq]
  congr 1; congr 1; funext p
  exact pairOKK_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKK u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  exact stStep hB ht hI (stOKF_sound (stOKK_eq u T t k next p ▸ List.all_eq_true.mp h p hp))
theorem levelEmpty {u T k} : LevelNT u T k (.leaf []) := by
  intro _ _ hp; cases hp
theorem levelNode {u T k l r} (hl : LevelNT u T k l) (hr : LevelNT u T k r) :
    LevelNT u T k (.node l r) := by
  intro b p hp
  unfold BTree.get at hp
  cases hb : Nat.beq (Nat.land b 1) 0
  · rw [hb, Bool.cond_false] at hp; exact hr _ p hp
  · rw [hb, Bool.cond_true] at hp; exact hl _ p hp
theorem lowSearchT {u R T E K D} (hB : baseOK T R E = true) (hI : LevelNT u T K D)
    (b : Nat) (h : (D.get b).any (fun p => beqL (R.map xN) (p.1)) = true) : LowN u R T (K+1) := by
  apply lowOf hB
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h
  have := hI b q hq
  rw [←beqL_ok e] at this
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def wiresLe (r s : Row) (w : List Sig) : Prop :=
  ∀ i, bit r (w.getD i zero) = true → bit s (w.getD i zero) = true
theorem mono_step {r s : Row} {w : List Sig} {g : Gate}
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (w ++ [gv w g]) := by
  have hv : bit r (gv w g) = true → bit s (gv w g) = true := by
    obtain ⟨o, l⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · clear hnot
      induction l with
      | nil => simp [gv, bit_one]
      | cons a l ih =>
        change bit r (prime false _ _) = true → bit s (prime false _ _) = true
        simp only [bit_prime, Bool.false_eq_true, ite_false, Bool.and_eq_true]
        exact fun ⟨h1, h2⟩ => ⟨hle a h1, ih h2⟩
    · clear hnot
      induction l with
      | nil => simp [gv, bit_zero]
      | cons a l ih =>
        change bit r (prime true _ _) = true → bit s (prime true _ _) = true
        simp only [bit_prime, ite_true, Bool.or_eq_true]
        exact fun h => h.elim (fun h1 => Or.inl (hle a h1)) (fun h2 => Or.inr (ih h2))
    · simp [isNot] at hnot
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hv
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem mono_exec {r s : Row} (gs : List Gate) (w : List Sig)
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hnot : ∀ g ∈ gs, isNot g = false) (hle : wiresLe r s w) :
    wiresLe r s (execute gs w) := by
  induction gs generalizing w with
  | nil => exact hle
  | cons g gs ih =>
    exact ih (w ++ [gv w g])
      (fun a ha => hleg a (by simp [ha]))
      (fun a ha => hnot a (by simp [ha]))
      (mono_step (hleg g (by simp)) (hnot g (by simp)) hle)
theorem execute_append (gs1 gs2 : List Gate) (w : List Sig) :
    execute (gs1 ++ gs2) w = execute gs2 (execute gs1 w) :=
  List.foldl_append ..
theorem split_one_not (gs : List Gate) (h1 : gs.countP isNot = 1) :
    ∃ gs1 g gs2, gs = gs1 ++ g :: gs2 ∧ isNot g = true ∧
      (∀ x ∈ gs1, isNot x = false) ∧ (∀ x ∈ gs2, isNot x = false) := by
  induction gs with
  | nil => simp at h1
  | cons x xs ih =>
    rw [List.countP_cons] at h1
    cases hx : isNot x
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
      obtain ⟨gs1, g, gs2, rfl, hg, h1', h2'⟩ := ih h1
      exact ⟨x :: gs1, g, gs2, rfl, hg, fun a ha => by rcases List.mem_cons.mp ha with rfl | ha; exact hx; exact h1' a ha, h2'⟩
    · simp only [hx, ↓reduceIte] at h1
      have h0 : xs.countP isNot = 0 := by omega
      have hall : ∀ y ∈ xs, isNot y = false := by
        intro y hy
        cases hy' : isNot y
        · rfl
        · have : 0 < xs.countP isNot := List.countP_pos_iff.mpr ⟨y, hy, hy'⟩
          omega
      exact ⟨[], x, xs, rfl, hx, by simp, hall⟩
theorem wiresLe_append_not {r s : Row} {w : List Sig} {h : Sig}
    (hle : wiresLe r s w) (hn : bit r (neg h) = true → bit s (neg h) = true) :
    wiresLe r s (w ++ [neg h]) := by
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
    simpa only [List.getD_eq_getElem?_getD] using hle i
  · by_cases heq : i = w.length
    · subst heq
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simpa using hn
    · rw [List.getElem?_eq_none (by simp; omega)]
      simp [bit_zero]
theorem one_not_collapse {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (h1 : gs.countP isNot = 1)
    (h0r : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w0)
    (hr1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w0)
    (hT0 : bit ⟨0, by omega⟩ T = true) (hT1 : bit ⟨63, by omega⟩ T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    ∃ gs1, gs1.length < gs.length ∧
      (∀ g ∈ gs1, g ∈ gs) ∧
      (∀ g ∈ gs1, isNot g = false) ∧
      (∃ i, (execute gs1 w0).getD i zero = neg T) := by
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hw2 : execute (gs1 ++ g :: gs2) w0 = execute gs2 (w1 ++ [neg h]) := by
    rw [execute_append]
    change execute gs2 (w1 ++ [gv w1 g]) = _
    rw [hgv]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := hw2 ▸ hout
  have h0w1 : ∀ r : Row, wiresLe ⟨0, by omega⟩ r w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (h0r r)
  have hrw1 : ∀ r : Row, wiresLe r ⟨63, by omega⟩ w1 :=
    fun r => mono_exec gs1 w0 hleg1 h1not (hr1 r)
  have h_eq : h = neg T := by
    have h01_ne : bit ⟨0, by omega⟩ h ≠ bit ⟨63, by omega⟩ h := by
      intro heq
      have hle_all : wiresLe ⟨0, by omega⟩ ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 ⟨63, by omega⟩) (by rw [bit_neg, bit_neg, heq]; exact id)
      have hfinal := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_all outIdx
      rw [hout2, hT0, hT1] at hfinal
      exact Bool.noConfusion (hfinal rfl)
    have hle_h : bit ⟨0, by omega⟩ h = true → bit ⟨63, by omega⟩ h = true := by
      cases hi : g.inputs with
      | nil => simp [h, hi, bit_zero]
      | cons idx _ =>
        simp only [h, hi, List.map_cons, List.headD_cons]
        exact h0w1 ⟨63, by omega⟩ idx
    have hh0 : bit ⟨0, by omega⟩ h = false := by
      cases hb : bit ⟨0, by omega⟩ h
      · rfl
      · exact False.elim (h01_ne (hb.trans (hle_h hb).symm))
    have hh1 : bit ⟨63, by omega⟩ h = true := by
      cases hb : bit ⟨63, by omega⟩ h
      · exact False.elim (h01_ne (hh0.trans hb.symm))
      · rfl
    apply bit_ext
    intro r
    rw [bit_neg]
    cases hbr : bit r h
    · have hle_r : wiresLe ⟨0, by omega⟩ r (w1 ++ [neg h]) :=
        wiresLe_append_not (h0w1 r) (by rw [bit_neg, bit_neg, hh0, hbr]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT0] at hfin
      rw [hfin rfl]; rfl
    · have hle_r : wiresLe r ⟨63, by omega⟩ (w1 ++ [neg h]) :=
        wiresLe_append_not (hrw1 r) (by rw [bit_neg, bit_neg, hbr, hh1]; exact id)
      have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_r outIdx
      rw [hout2, hT1] at hfin
      cases htr : bit r T
      · rfl
      · exact Bool.noConfusion (hfin htr)
  refine ⟨gs1, by simp, fun x hx => by simp [hx], h1not, ?_⟩
  cases hi : g.inputs with
  | nil =>
    have : h = zero := by simp [h, hi]
    rw [this] at h_eq
    have := congrArg (bit ⟨63, by omega⟩) h_eq
    rw [bit_zero, bit_neg, hT1] at this
    exact Bool.noConfusion this
  | cons idx _ =>
    refine ⟨idx, ?_⟩
    simpa [h, hi, w1] using h_eq


theorem wiresLe_of_all {r s : Row} {w0 : List Sig}
    (h : w0.all (fun w => !bit r w || bit s w) = true) : wiresLe r s w0 := by
  intro i hi
  simp only [List.getD_eq_getElem?_getD] at hi ⊢
  by_cases hlt : i < w0.length
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some] at hi ⊢
    have hm := List.all_eq_true.mp h w0[i] (List.getElem_mem hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hm
    rcases hm with h0 | h1
    · rw [hi] at h0; exact Bool.noConfusion h0
    · exact h1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none, bit_zero] at hi
    exact Bool.noConfusion hi

theorem one_drop_implies_one_not {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    1 ≤ gs.countP isNot := by
  by_contra hlt
  have h0 : gs.countP isNot = 0 := by omega
  have hno : ∀ g ∈ gs, isNot g = false := fun g hg =>
    Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
  have hfin := mono_exec gs w0 hleg hno hle01 outIdx
  rw [hout, hT0, hT1] at hfin
  exact Bool.noConfusion (hfin rfl)

theorem two_drops_implies_two_nots {gs : List Gate} {w0 : List Sig} {outIdx : Nat} {T : Sig}
    {r0 r1 r2 r3 : Row}
    (hleg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp))
    (hle01 : wiresLe r0 r1 w0) (hle12 : wiresLe r1 r2 w0) (hle23 : wiresLe r2 r3 w0)
    (hT0 : bit r0 T = true) (hT1 : bit r1 T = false)
    (hT2 : bit r2 T = true) (hT3 : bit r3 T = false)
    (hout : (execute gs w0).getD outIdx zero = T) :
    2 ≤ gs.countP isNot := by
  have hge1 := one_drop_implies_one_not hleg hle01 hT0 hT1 hout
  by_contra hlt
  have h1 : gs.countP isNot = 1 := by omega
  obtain ⟨gs1, g, gs2, rfl, hgnot, h1not, h2not⟩ := split_one_not gs h1
  have hleg1 : ∀ x ∈ gs1, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  have hleg2 : ∀ x ∈ gs2, x.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) :=
    fun x hx => hleg x (by simp [hx])
  let w1 := execute gs1 w0
  have hgop : g.op = .not := by cases ho : g.op <;> simp [isNot, ho] at hgnot ⊢
  let h : Sig := (g.inputs.map (fun i => w1.getD i zero)).headD zero
  have hgv : gv w1 g = neg h := by simp [gv, hgop, h]
  have hout2 : (execute gs2 (w1 ++ [neg h])).getD outIdx zero = T := by
    rw [execute_append] at hout
    change (execute gs2 (w1 ++ [gv w1 g])).getD outIdx zero = T at hout
    rwa [hgv] at hout
  have hw01 : wiresLe r0 r1 w1 := mono_exec gs1 w0 hleg1 h1not hle01
  have hw12 : wiresLe r1 r2 w1 := mono_exec gs1 w0 hleg1 h1not hle12
  have hw23 : wiresLe r2 r3 w1 := mono_exec gs1 w0 hleg1 h1not hle23
  have hh_mono : ∀ {a b : Row}, wiresLe a b w1 → bit a h = true → bit b h = true := by
    intro a b hab
    cases hi : g.inputs with
    | nil => simp [h, hi, bit_zero]
    | cons idx _ => simp only [h, hi, List.map_cons, List.headD_cons]; exact hab idx
  cases hb1 : bit r1 h
  · have hb0 : bit r0 h = false := by
      cases h0 : bit r0 h
      · rfl
      · have := hh_mono hw01 h0; rw [hb1] at this; exact Bool.noConfusion this
    have hle_neg : wiresLe r0 r1 (w1 ++ [neg h]) :=
      wiresLe_append_not hw01 (by rw [bit_neg, bit_neg, hb0, hb1]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT0, hT1] at hfin; exact Bool.noConfusion (hfin rfl)
  · have hb2 : bit r2 h = true := hh_mono hw12 hb1
    have hb3 : bit r3 h = true := hh_mono hw23 hb2
    have hle_neg : wiresLe r2 r3 (w1 ++ [neg h]) :=
      wiresLe_append_not hw23 (by rw [bit_neg, bit_neg, hb2, hb3]; exact id)
    have hfin := mono_exec gs2 (w1 ++ [neg h]) hleg2 h2not hle_neg outIdx
    rw [hout2, hT2, hT3] at hfin; exact Bool.noConfusion (hfin rfl)

namespace LB
abbrev RE {α : Type} : RTree α := RTree.empty
abbrev RL {α : Type} := @RTree.leaf α
abbrev RN {α : Type} := @RTree.node α
abbrev BL {α : Type} := @BTree.leaf α
abbrev BN {α : Type} := @BTree.node α
abbrev LL {u R T E t k next xs} := @levelLeaf u R T E t k next xs
abbrev LN {u T k l r} := @levelNode u T k l r
abbrev K := levelOKP
-- Generic verifier adapted from b-chase's V_meta_127691__k13 (Apache-2.0).
-- All row-specific search states, hints and circuit gates are regenerated.
theorem phaseSlice {R T R' G E' d L vs w} {flip : Bool}
    (hB : baseOK G R' E' = true) (hL : LowN true R' G L)
    (h : sliceChk R (if flip then Nat.xor T full else T) R' G d vs w = true) :
    SliceN true R T (d,L,vs) := by
  have b := baseOK_ok hB
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem,
    decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  let v := restrictRows f (observe (W T))
  have e : (if flip then inv v else v) = observe (W G) := by
    funext r
    have eq := (hr r.val r.isLt).2
    change (if flip then Nat.xor T full else T).testBit (f r).val = G.testBit r.val at eq
    have hf : full.testBit (f r).val = true := by rw [← bit_W (f r) full, W_full, bit_one]
    have obs : v r = T.testBit (f r).val := bit_W _ _
    change (if flip then inv v else v) r = bit r (W G)
    rw [bit_W, ← eq]
    cases flip
    · exact obs
    · change Bool.not (v r) = (Nat.xor T full).testBit (f r).val
      rw [obs, tb_xor, hf]
      cases T.testBit (f r).val <;> rfl
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · exact Or.inr (Or.inl ⟨false,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true,funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have eq : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [eq]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · intro hc
    apply observe_proper b.prop
    rw [← e]
    cases flip
    · exact hc
    · exact inv_constant hc
  · intro p bank run hit
    apply hL p bank run
    rw [← e]
    cases flip
    · exact hit
    · exact avail_inv rfl hit

theorem lowProjected {R T E d L vs k}
    (hB : baseOK T R E = true) (sl : SliceN true R T (d,L,vs))
    (h : k < L + sumc d (R.map xN)) : LowN true R T (k+1) := by
  have root := baseOK_ok hB
  obtain ⟨⟨f,roots,dom,rest,nc,lo⟩,_⟩ := sl
  apply lowOf hB
  intro j hj live
  have run := list_run live (rootsW R) root.nodup rfl
  have supply' : supply true (roots.map observe)
      (((rootsW R).map observe).map (restrictRows f)) := by
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    exact rest w hw
  have cost' : sumc d (R.map xN) ≤ mass (((rootsW R).map observe).map (restrictRows f)) := by
    simpa only [rootsW, RF, List.map_map, Function.comp_def] using sumc_ok dom (R.map xN)
  have bound := projected_bound f run nc Reach.start supply' lo
  change L + mass (((rootsW R).map observe).map (restrictRows f)) ≤ 0+j at bound
  omega

def w0 : Nat := 0x000f000f00000000
def w1 : Nat := 0x00330000ffff0000
def w2 : Nat := 0x0055005500000000
def w3 : Nat := 0x00aa00aa00aa00aa
def w4 : Nat := 0x00ee00ee00ee00ee
def w5 : Nat := 0x00f000f000f000f0
def w6 : Nat := 0x00fa00fa00f000f0
def w7 : Nat := 0x00fa00fa00fa00fa
def w8 : Nat := 0x00fc00fc00000000
def w9 : Nat := 0x00fc00fc00fc00fc
def w10 : Nat := 0x00ff000000ff0000
def w11 : Nat := 0x00ff0000ffff0000
def w12 : Nat := 0x00ff00fc00ff0000
def w13 : Nat := 0x00ff00ff00000000
def w14 : Nat := 0x03030000ffff0000
def w15 : Nat := 0x0303030300000000
def w16 : Nat := 0x0505050500000000
def w17 : Nat := 0x0a0a0a0a0a0a0a0a
def w18 : Nat := 0x0f000f000f000f00
def w19 : Nat := 0x0f0a0f0a0f0a0f0a
def w20 : Nat := 0x0f0c0f0c0f0c0f0c
def w21 : Nat := 0x0f0f00000f0f0000
def w22 : Nat := 0x0f0f0000ffff0000
def w23 : Nat := 0x0f0f0f0f00000000
def w24 : Nat := 0x0fff0f0f00000000
def w25 : Nat := 0x0fff0fff00000000
def w26 : Nat := 0x2222222222222222
def w27 : Nat := 0x2233222222332222
def w28 : Nat := 0x3322332233223322
def w29 : Nat := 0x3333333300000000
def w30 : Nat := 0x5050505050505050
def w31 : Nat := 0x50ff505050ff5050
def w32 : Nat := 0x5500550055005500
def w33 : Nat := 0x5550555055505550
def w34 : Nat := 0x5554555450505050
def w35 : Nat := 0x5555000055550000
def w36 : Nat := 0x5555555500000000
def w37 : Nat := 0x55ff000055ff0000
def w38 : Nat := 0x5f5f00005f5f0000
def w39 : Nat := 0x5f5f5f5f00000000
def w40 : Nat := 0xa0a0a0a0a0a0a0a0
def w41 : Nat := 0xa0ffa0a0a0ffa0a0
def w42 : Nat := 0xaa00aa00aa00aa00
def w43 : Nat := 0xaa00aaaaaa00aaaa
def w44 : Nat := 0xaaaa0000aaaa0000
def w45 : Nat := 0xaaaaaaaa00000000
def w46 : Nat := 0xaaaaaaaaaaaaaaaa
def w47 : Nat := 0xaafaaafaaafaaafa
def w48 : Nat := 0xaaff0000aaff0000
def w49 : Nat := 0xaaffaaaa00000000
def w50 : Nat := 0xaaffaaaaaaffaaaa
def w51 : Nat := 0xaaffaaff00000000
def w52 : Nat := 0xafaaafaaafaaafaa
def w53 : Nat := 0xafafaaaaafafaaaa
def w54 : Nat := 0xafafafaf00000000
def w55 : Nat := 0xafafafafaaaaaaaa
def w56 : Nat := 0xcccccccccccccccc
def w57 : Nat := 0xe0e0e0e0e0e0e0e0
def w58 : Nat := 0xeeeeeeeeeeeeeeee
def w59 : Nat := 0xf000f000f000f000
def w60 : Nat := 0xf000f0f0f000f0f0
def w61 : Nat := 0xf0a0f0a0f0a0f0a0
def w62 : Nat := 0xf0f00000f0f00000
def w63 : Nat := 0xf0f0f0f000000000
def w64 : Nat := 0xf0f0f0f0f0f0f0f0
def w65 : Nat := 0xf0f3f0f300000000
def w66 : Nat := 0xf0faf0faf0faf0fa
def w67 : Nat := 0xf0ff0000f0ff0000
def w68 : Nat := 0xf0fff0f0f0fff0f0
def w69 : Nat := 0xf0fff0fff0f0f0f0
def w70 : Nat := 0xf5f0f5f0f5f0f5f0
def w71 : Nat := 0xfa00fa00fa00fa00
def w72 : Nat := 0xfa00fafafa00fafa
def w73 : Nat := 0xfaaafaaafaaafaaa
def w74 : Nat := 0xfafaaaaafafaaaaa
def w75 : Nat := 0xfafaf0f0fafaf0f0
def w76 : Nat := 0xfafafafa00000000
def w77 : Nat := 0xfafafafaaaaaaaaa
def w78 : Nat := 0xfafafafaf0f0f0f0
def w79 : Nat := 0xfafafafafafafafa
def w80 : Nat := 0xfcfcfcfc00000000
def w81 : Nat := 0xfcfcfcfcfcfcfcfc
def w82 : Nat := 0xff000000ff000000
def w83 : Nat := 0xff00ff0000000000
def w84 : Nat := 0xff00ff00ff00ff00
def w85 : Nat := 0xff03ff00ffffff00
def w86 : Nat := 0xff05ff05ff00ff00
def w87 : Nat := 0xff0aff0aff0aff0a
def w88 : Nat := 0xff0fff00ff0fff00
def w89 : Nat := 0xff0fff0f00000000
def w90 : Nat := 0xff0fff0fff00ff00
def w91 : Nat := 0xff50ff50ff50ff50
def w92 : Nat := 0xffa0ffa0ffa0ffa0
def w93 : Nat := 0xffaaff00ffaaff00
def w94 : Nat := 0xffaaffaa00000000
def w95 : Nat := 0xffaaffaaff00ff00
def w96 : Nat := 0xffaaffaaffaaffaa
def w97 : Nat := 0xffccffcc00000000
def w98 : Nat := 0xffccffccffccffcc
def w99 : Nat := 0xfff0fff0f0f0f0f0
def w100 : Nat := 0xfff0fff0fff0fff0
def w101 : Nat := 0xfffafffafffafffa
def w102 : Nat := 0xfffcfffc00000000
def w103 : Nat := 0xfffcfffcf0f0f0f0
def w104 : Nat := 0xfffcfffcff00ff00
def w105 : Nat := 0xfffcfffcfffcfffc
def w106 : Nat := 0xffff000000000000
def w107 : Nat := 0xffff0000ffff0000
def w108 : Nat := 0xfffffcfcffff0000
def w109 : Nat := 0xffffff00ffffff00
def w110 : Nat := 0xffffffccffff0000
def w111 : Nat := 0xffffffff00000000
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := rfl
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w46,w56],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x2c2c2c2c2c2c2c2c
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x98b898b898b898b8
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x000000000000f0f0,4,[3,1,0]) := phaseSlice (w := 4) (flip := true) s1_B s1_L rfl
theorem s2_L : LowN true s2_R s2_T 5 := lowProjected (k := 4) s2_B s2_slice (by decide)
def s3_T : Nat := 0xacacacacacacacac
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,5,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D1 : BTree StP := BL []
theorem s3_I1 : LevelNT true s3_T 1 s3_D1 := levelEmpty
noncomputable def s3_G2x0 : List StP := [([w46,w56,w64],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G2x0_ok : K true s3_T s3_t 1 s3_D1 s3_G2x0 = true := rfl
noncomputable def s3_D2 : BTree StP := (BL s3_G2x0)
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := (LL s3_B s3_W s3_I1 s3_G2x0_ok)
theorem s3_L : LowN true s3_R s3_T 3 := lowSearchT s3_B s3_I2 0 rfl
def s4_T : Nat := 0x88f088f088f088f0
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s4_B s3_B s3_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0xeefaeefaeefaeefa
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s5_B s3_B s3_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x0606060606060606
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x000000000000000f,3,[0,1]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x024a024a024a024a
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
def s7_Z : List SliceD := [(0x000000000000cccc,4,[0,2,3]),(0x00000000000000ff,4,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  unfold s7_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s7_B s6_B s6_L rfl,mkSlice (w := 0) s7_B s1_B s1_L rfl,by simp⟩
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s7_t : Tabs := (2,16,s7_C.map (mkCut true s7_Z),(RN (RN (RN (RN (RL (6,4)) (RL (1,11))) (RN (RL (1,5)) (RL (1,8)))) (RN (RN (RL (6,14)) (RL (1,2))) (RN (RL (6,2)) (RL (9,0))))) (RN (RN (RN (RL (3,11)) (RL (1,4))) (RN (RL (6,7)) (RL (1,13)))) (RN (RN (RL (1,0)) (RL (1,7))) (RN (RL (9,11)) (RL (9,5)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D2 : BTree StP := BL []
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := levelEmpty
noncomputable def s7_G3x0 : List StP := [([0x4c4c4c4c4c4c4c4c,w46,w64,w84],[4,5,1,2,7,3,11,9]),([w46,w56,w64,w92],[4,7,16,1,2,11,6,9]),([w46,0xc8c8c8c8c8c8c8c8,w64,w84],[4,3,6,5,1,13,12,9,14]),([w7,w46,w56,w64],[3,1,2,15,6,9,5,12]),([w17,w30,w56,w84],[3,8,1,2,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G3x0_ok : K true s7_T s7_t 2 s7_D2 s7_G3x0 = true := rfl
noncomputable def s7_D3 : BTree StP := (BL s7_G3x0)
theorem s7_I3 : LevelNT true s7_T 3 s7_D3 := (LL s7_B s7_W s7_I2 s7_G3x0_ok)
noncomputable def s7_G4x0 : List StP := [([w40,w46,w56,w64,w84],[1,2,8,3,6,5,4,10,7,17,18,0]),([w46,w56,w64,w79,w84],[1,2,8,3,10,6,5,4,7,17,18,0]),([w17,w46,w56,w64,w84],[1,8,3,2,4,5,7,6,0]),([w30,w46,w56,w64,w84],[8,1,2,3,6,7,4,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G4x0_ok : K true s7_T s7_t 3 s7_D3 s7_G4x0 = true := rfl
noncomputable def s7_D4 : BTree StP := (BL s7_G4x0)
theorem s7_I4 : LevelNT true s7_T 4 s7_D4 := (LL s7_B s7_W s7_I3 s7_G4x0_ok)
noncomputable def s7_G5x0 : List StP := [([w46,w56,w64,w84],[4,5,3,2,8,7,1,6,17,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G5x0_ok : K true s7_T s7_t 4 s7_D4 s7_G5x0 = true := rfl
noncomputable def s7_D5 : BTree StP := (BL s7_G5x0)
theorem s7_I5 : LevelNT true s7_T 5 s7_D5 := (LL s7_B s7_W s7_I4 s7_G5x0_ok)
theorem s7_L : LowN true s7_R s7_T 6 := lowSearchT s7_B s7_I5 0 rfl
def s8_T : Nat := 0x9898989898989898
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x00000000000000f0,3,[0,1]) := phaseSlice (w := 4) (flip := true) s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0xe8e8e8e8e8e8e8e8
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  intro q h; cases h
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,6,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (3,1)) (RL (6,2))) (RL (5,1))) (RN (RN (RL (3,2)) (RL (6,4))) (RL (5,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0 : List StP := [([w46,w56,w64],[4,2,6,1,5,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G3x0_ok : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
noncomputable def s9_D3 : BTree StP := (BL s9_G3x0)
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_G3x0_ok)
theorem s9_L : LowN true s9_R s9_T 4 := lowSearchT s9_B s9_I3 0 rfl
def s10_T : Nat := 0xebe8ebe8ebe8ebe8
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x0000000000005555,4,[1,2,3]),(0x0000000000000f0f,3,[0,3,1]),(0x000000000000ff00,4,[1,2,0]),(0x00000000000000ff,4,[0,1,2]),(0x0000000000003333,3,[0,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s10_B s8_B s8_L rfl,mkSlice (w := 0) s10_B s3_B s3_L rfl,phaseSlice (w := 8) (flip := true) s6_B s6_L rfl,mkSlice (w := 0) s10_B s9_B s9_L rfl,mkSlice (w := 0) s10_B s3_B s3_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s10_t : Tabs := (5,14,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (5,4)) (RL (6,12))) (RN (RL (3,2)) (RL (11,2)))) (RN (RN (RL (8,0)) (RL (3,10))) (RL (6,4)))) (RN (RN (RN (RL (6,2)) (RL (3,0))) (RN (RL (5,1)) (RL (11,10)))) (RN (RN (RL (3,1)) (RL (5,0))) (RL (6,10))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP := [([0x5454545454545454,w56,w64,w84],[10,5,2,3,1,13,12,9,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
noncomputable def s10_G4x0 : List StP := [([w46,w56,w64,w81,w84],[1,3,5,7,2,11,4,9,6,8,15,16,17,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G4x0_ok : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_G4x0_ok)
noncomputable def s10_G5x0 : List StP := [([w46,w56,w64,w84],[1,14,7,2,4,6,3,17,15,16,18,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G5x0_ok : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_G5x0_ok)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 0 rfl
def s11_T : Nat := 0xacecacecacecacec
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x000000000000ff00,3,[0,1,2]) := mkSlice (w := 8) s11_B s3_B s3_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0xaaecaaecaaecaaec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s12_B s3_B s3_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0xe8a8e8a8e8a8e8a8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_slice : SliceN true s13_R s13_T (0x000000000000ff00,4,[0,1,2]) := mkSlice (w := 8) s13_B s9_B s9_L rfl
theorem s13_L : LowN true s13_R s13_T 5 := lowProjected (k := 4) s13_B s13_slice (by decide)
def s14_T : Nat := 0xeadfea88eadfea88
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,1,9),(4,0,16)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := [(0x0000000033333333,5,[0,3,4,2]),(0x0000000055555555,4,[1,2,4,3]),(0x00000000cccccccc,4,[0,2,4,3]),(0x00000000ffff0000,6,[3,2,0,1]),(0x00000000f0f0f0f0,6,[1,0,3,4]),(0x0000000000ff00ff,4,[1,4,0,2]),(0x000000000f0f0f0f,4,[0,4,1,3]),(0x000000000000ffff,5,[0,1,3,2]),(0x0000000044444444,3,[2,4,3]),(0x0000000003030303,3,[0,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s2_B s2_L rfl,mkSlice (w := 0) s14_B s4_B s4_L rfl,mkSlice (w := 2) s14_B s5_B s5_L rfl,phaseSlice (w := 16) (flip := true) s7_B s7_L rfl,mkSlice (w := 4) s14_B s10_B s10_L rfl,mkSlice (w := 0) s14_B s11_B s11_L rfl,mkSlice (w := 0) s14_B s12_B s12_L rfl,mkSlice (w := 0) s14_B s13_B s13_L rfl,mkSlice (w := 2) s14_B s3_B s3_L rfl,mkSlice (w := 0) s14_B s3_B s3_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(3,0,2)]))) (RL (4,[(0,1,2)]))) (RN (RL (4,[(3,2,3)])) (RL (4,[(1,1,2)])))) (RN (RN (RL (3,[(1,2,3),(0,4,1)])) (RL (9,[]))) (RN (RL (3,[(2,2,3)])) (RL (4,[(3,1,2)]))))) (RN (RN (RN (RL (2,[])) (RL (7,[]))) (RN (RL (4,[(1,1,2),(2,4,0)])) (RL (0,[(3,1,2)])))) (RN (RN (RL (5,[])) (RL (3,[(1,0,2),(2,4,3)]))) (RN (RL (4,[(2,1,2)])) (RL (3,[(1,0,3)])))))) (RN (RN (RN (RN (RN (RL (1,[])) (RL (4,[(1,2,3)]))) (RL (3,[]))) (RN (RL (4,[(3,0,1)])) (RL (3,[(1,0,2)])))) (RN (RN (RL (4,[(1,0,1)])) (RL (4,[(1,1,2),(0,4,0)]))) (RN (RL (4,[])) (RL (4,[(1,0,2)]))))) (RN (RN (RN (RL (0,[(0,0,3)])) (RL (8,[]))) (RN (RL (6,[])) (RL (3,[(3,0,2)])))) (RN (RN (RL (3,[(1,2,3)])) (RL (3,[(1,0,2),(0,4,1)]))) (RN (RL (3,[(0,0,2),(3,4,1)])) (RL (0,[(3,1,3)])))))))
def s14_t : Tabs := (34,47,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (14,26))) (RL (20,4))) (RN (RN (RL (17,21)) (RL (13,5))) (RL (3,6)))) (RN (RN (RN (RL (17,1)) (RL (27,26))) (RL (9,0))) (RN (RN (RL (18,2)) (RL (16,26))) (RL (7,6))))) (RN (RN (RN (RN (RL (16,0)) (RL (16,8))) (RL (3,0))) (RN (RN (RL (13,21)) (RL (14,28))) (RL (18,26)))) (RN (RN (RN (RL (14,12)) (RL (3,4))) (RL (14,4))) (RN (RN (RL (23,21)) (RL (22,6))) (RL (11,1)))))) (RN (RN (RN (RN (RN (RL (3,1)) (RL (16,1))) (RL (3,10))) (RN (RN (RL (14,6)) (RL (13,12))) (RL (7,1)))) (RN (RN (RN (RL (9,8)) (RL (29,21))) (RL (9,12))) (RN (RN (RL (20,21)) (RL (18,10))) (RL (9,10))))) (RN (RN (RN (RN (RL (9,1)) (RL (17,5))) (RL (13,1))) (RN (RN (RL (16,24)) (RL (16,2))) (RL (25,24)))) (RN (RN (RN (RL (3,2)) (RL (7,4))) (RL (16,4))) (RN (RL (7,21)) (RL (11,10))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D3 : BTree StP := BL []
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := levelEmpty
noncomputable def s14_G4x0 : List StP := [([w10,w46,w56,w57,w84],[8,2,1,3,6,10,4,34,16,36,11,25,26]),([w4,w10,w46,w56,w64],[4,5,21,2,23,1,3,8,20,16,24,25]),([w10,w28,w46,w64,w84],[2,19,1,5,6,3,4,23,24,11,26,39]),([w28,w46,w61,w84,w107],[19,2,4,5,7,1,3,6,22,20,33,11]),([w10,w46,w56,w61,w84],[8,2,1,7,3,6,34,16,36,11,22,4,20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := rfl
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w46,w56,w57,w84,w107],[6,2,1,9,10,3,29,12,15,47,5,4,28,51,50,52,0]),([w4,w46,w56,w64,w84,w107],[6,7,1,9,3,8,2,5,4,16,35,0]),([w46,w56,w64,w84,0xff22ff22ff22ff22,w107],[6,3,9,7,8,1,5,4,31,2,43,10,11,58,59]),([w46,0xeecceecceecceecc,w64,w84,w107],[7,14,30,1,9,10,3,12,15,2,5,13,17,54,49]),([0x50f050f050f050f0,w46,w56,w84,w107],[8,1,9,2,4,3,10,14,7,6,17,5,13,63,54]),([w46,0xcc88cc88cc88cc88,w64,w84,w96,w107],[3,1,2,7,5,4,6,18,14,16,12,11,69,58,68]),([w28,w46,w64,w84,w107],[19,7,1,9,23,3,15,28,4,5,45,2,40,17,70,0]),([w28,w46,w64,w84,w96,w107],[5,1,2,7,3,4,6,18,19,23,11,58,69,0]),([w46,w56,w61,w84,w107],[6,7,1,9,12,3,15,41,8,5,2,42,28,27,13,71,59,0]),([w46,w56,w61,w84,w96,w107],[2,3,7,1,5,4,6,22,18,8,16,20,33,12,11,68,72,0]),([w46,0xc0f0c0f0c0f0c0f0,w56,w84,w107],[8,1,9,2,10,3,4,14,15,12,6,5,17,13,54,79,50])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := rfl
noncomputable def s14_G5x1 : List StP := [([w10,w46,w56,w58,w64,w84],[1,5,10,4,3,2,8,16,24,11,30,6,25,7,26,56,54,0]),([w10,w26,w46,w56,w64,w84],[1,9,3,10,4,5,7,44,11,6,2,8,19]),([w10,w46,w56,w64,w84,w96],[2,1,5,7,3,6,4,16,24,11,22,18,8,20,10,74,56,0]),([w3,w10,w46,w56,w64,w84],[7,1,9,2,3,5,8,4,16,35,10,6,21]),([w10,w46,w56,w64,w84,w98],[8,1,9,14,3,13,6,46,7,10,2,4,74])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x1_ok : K true s14_T s14_t 4 s14_D4 s14_G5x1 = true := rfl
noncomputable def s14_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s14_G5x0) (BL [])) (BL [])) (BL s14_G5x1)) (BL [])) (BL [])) (BL []))
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LN (LN (LN (LN (LN (LN (LL s14_B s14_W s14_I4 s14_G5x0_ok) levelEmpty) levelEmpty) (LL s14_B s14_W s14_I4 s14_G5x1_ok)) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s14_G6x0 : List StP := [([w46,w56,w58,w64,w84,w107],[1,10,3,9,12,8,37,2,4,5,7,50,53,48,55,54,0]),([w26,w46,w56,w64,w84,w107],[1,9,10,3,4,7,8,5,37,12,29,17,2,50,48,60,57,54,0]),([w42,w46,w56,w64,w84,w107],[2,1,3,9,10,12,14,15,8,7,13,17,6,4,18,49,54,64,48,65,66,50,0]),([w46,w56,w64,w84,w96,w107],[7,1,3,9,15,6,4,5,38,32,18,72,67,73,54,48,0]),([w3,w46,w56,w64,w84,w107],[7,1,9,3,15,6,10,5,12,13,8,4,32,21,49,62,75,54,48,50,72,0]),([w32,w46,w56,w64,w84,w107],[2,9,1,3,7,14,4,8,13,38,5,15,17,6,21,54,67,72,65,66,48,76]),([w46,w56,w64,w84,w98,w107],[9,5,6,1,14,7,10,27,17,8,2,67,48,78,77,0]),([0x3300330033003300,w46,w56,w64,w84,w107],[9,5,8,1,6,10,27,2,7,4,14,31,15,67,80,54,65,66,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x0_ok : K true s14_T s14_t 5 s14_D5 s14_G6x0 = true := rfl
noncomputable def s14_G6x1 : List StP := [([w10,w46,w56,w64,w84],[8,2,3,4,14,10,7,1,9,13,6,5,11,56,66,74,54,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G6x1_ok : K true s14_T s14_t 5 s14_D5 s14_G6x1 = true := rfl
noncomputable def s14_D6 : BTree StP := (BN (BN (BN (BN (BL s14_G6x0) (BL s14_G6x1)) (BL [])) (BL [])) (BL []))
theorem s14_I6 : LevelNT true s14_T 6 s14_D6 := (LN (LN (LN (LN (LL s14_B s14_W s14_I5 s14_G6x0_ok) (LL s14_B s14_W s14_I5 s14_G6x1_ok)) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s14_G7x0 : List StP := [([w46,w56,w64,w84,w107],[6,2,4,3,7,8,10,1,9,5,13,61,65,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G7x0_ok : K true s14_T s14_t 6 s14_D6 s14_G7x0 = true := rfl
noncomputable def s14_D7 : BTree StP := (BL s14_G7x0)
theorem s14_I7 : LevelNT true s14_T 7 s14_D7 := (LL s14_B s14_W s14_I6 s14_G7x0_ok)
theorem s14_L : LowN true s14_R s14_T 8 := lowSearchT s14_B s14_I7 0 rfl
def s15_T : Nat := 0xaaacaaacaaacaaac
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s15_B s3_B s3_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0xacccacccacccaccc
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_slice : SliceN true s16_R s16_T (0x000000000000f0f0,3,[0,1,3]) := mkSlice (w := 4) s16_B s3_B s3_L rfl
theorem s16_L : LowN true s16_R s16_T 4 := lowProjected (k := 3) s16_B s16_slice (by decide)
def s17_T : Nat := 0x8888b8f08888b8f0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x00000000cccccccc,4,[0,2,3,4]),(0x000000000000ffff,4,[0,2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s17_B s15_B s15_L rfl,mkSlice (w := 0) s17_B s16_B s16_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s17_t : Tabs := (2,14,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RL (4,0)) (RL (12,14))) (RN (RL (6,14)) (RL (19,17)))) (RN (RN (RL (5,1)) (RL (15,14))) (RL (11,10)))) (RN (RN (RN (RL (4,20)) (RL (12,28))) (RN (RL (11,3)) (RL (19,18)))) (RN (RN (RL (6,2)) (RL (19,3))) (RL (12,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D4 : BTree StP := BL []
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := levelEmpty
noncomputable def s17_G5x0 : List StP := [([w46,w56,w64,w84,w107],[9,13,7,1,5,2,12,6,14,3,10,11,4,8,15,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := rfl
noncomputable def s17_D5 : BTree StP := (BL s17_G5x0)
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LL s17_B s17_W s17_I4 s17_G5x0_ok)
theorem s17_L : LowN true s17_R s17_T 6 := lowSearchT s17_B s17_I5 0 rfl
def s18_T : Nat := 0x88b888b888b888b8
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x00000000000000ff,3,[0,2,1]) := mkSlice (w := 0) s18_B s3_B s3_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0x2e2e2e2e2e2e2e2e
def s19_R : List Nat := [0,1,2]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  intro q h; cases h
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s19_t : Tabs := (0,6,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D1 : BTree StP := BL []
theorem s19_I1 : LevelNT true s19_T 1 s19_D1 := levelEmpty
noncomputable def s19_G2x0 : List StP := [([w46,w56,w64],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G2x0_ok : K true s19_T s19_t 1 s19_D1 s19_G2x0 = true := rfl
noncomputable def s19_D2 : BTree StP := (BL s19_G2x0)
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := (LL s19_B s19_W s19_I1 s19_G2x0_ok)
theorem s19_L : LowN true s19_R s19_T 3 := lowSearchT s19_B s19_I2 0 rfl
def s20_T : Nat := 0x024e024e024e024e
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x0000000000000f0f,3,[0,1,3]),(0x00000000000000ff,3,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s19_B s19_L rfl,mkSlice (w := 0) s20_B s19_B s19_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s20_t : Tabs := (2,12,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RN (RL (1,0)) (RL (6,4))) (RL (3,7))) (RN (RN (RL (1,5)) (RL (9,8))) (RL (6,7)))) (RN (RN (RN (RL (2,0)) (RL (6,14))) (RL (3,11))) (RN (RN (RL (2,10)) (RL (9,13))) (RL (9,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D2 : BTree StP := BL []
theorem s20_I2 : LevelNT true s20_T 2 s20_D2 := levelEmpty
noncomputable def s20_G3x0 : List StP := [([w17,w46,w56,w84],[2,8,4,6,1]),([0x00cc00cc00cc00cc,w46,w56,w64],[1,7,3,5,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G3x0_ok : K true s20_T s20_t 2 s20_D2 s20_G3x0 = true := rfl
noncomputable def s20_D3 : BTree StP := (BL s20_G3x0)
theorem s20_I3 : LevelNT true s20_T 3 s20_D3 := (LL s20_B s20_W s20_I2 s20_G3x0_ok)
noncomputable def s20_G4x0 : List StP := [([w46,w56,w64,w84],[1,2,3,4,8,7,6,5,10,11,9,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G4x0_ok : K true s20_T s20_t 3 s20_D3 s20_G4x0 = true := rfl
noncomputable def s20_D4 : BTree StP := (BL s20_G4x0)
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := (LL s20_B s20_W s20_I3 s20_G4x0_ok)
theorem s20_L : LowN true s20_R s20_T 5 := lowSearchT s20_B s20_I4 0 rfl
def s21_T : Nat := 0xeac8eac8eac8eac8
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
def s21_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_Y : ∀ q ∈ s21_Z, SliceN true s21_R s21_T q := by
  intro q h; cases h
def s21_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s21_t : Tabs := (0,9,s21_C.map (mkCut true s21_Z),(RN (RN (RN (RN (RL (3,1)) (RL (9,12))) (RL (6,10))) (RN (RL (6,2)) (RL (9,0)))) (RN (RN (RL (3,2)) (RL (6,12))) (RN (RL (6,4)) (RL (9,1))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_W : TabsP true s21_R s21_T s21_t := ⟨cutsGoodT s21_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s21_D2 : BTree StP := BL []
theorem s21_I2 : LevelNT true s21_T 2 s21_D2 := levelEmpty
noncomputable def s21_G3x0 : List StP := [([w46,w56,w64,w84],[4,2,3,8,1,9,7,6,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_G3x0_ok : K true s21_T s21_t 2 s21_D2 s21_G3x0 = true := rfl
noncomputable def s21_D3 : BTree StP := (BL s21_G3x0)
theorem s21_I3 : LevelNT true s21_T 3 s21_D3 := (LL s21_B s21_W s21_I2 s21_G3x0_ok)
theorem s21_L : LowN true s21_R s21_T 4 := lowSearchT s21_B s21_I3 0 rfl
def s22_T : Nat := 0xeacfeac8eacfeac8
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9),(4,0,16)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000033333333,4,[0,3,4,2]),(0x0000000055555555,4,[1,2,4,3]),(0x000000000f0f0f0f,4,[0,4,1,3]),(0x0000000000550055,3,[1,4,2]),(0x00000000ffff0000,5,[2,3,1,0]),(0x0000000003030303,3,[0,4,3]),(0x000000000000ffff,4,[0,1,2,3]),(0x0000000000ff00ff,4,[1,4,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s18_B s18_L rfl,mkSlice (w := 0) s22_B s18_B s18_L rfl,mkSlice (w := 0) s22_B s12_B s12_L rfl,mkSlice (w := 0) s22_B s3_B s3_L rfl,phaseSlice (w := 16) (flip := true) s20_B s20_L rfl,mkSlice (w := 0) s22_B s3_B s3_L rfl,mkSlice (w := 0) s22_B s21_B s21_L rfl,mkSlice (w := 0) s22_B s12_B s12_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (6,[]))) (RL (3,[]))) (RN (RL (0,[(2,2,3)])) (RL (5,[])))) (RN (RN (RN (RL (1,[])) (RL (7,[]))) (RL (4,[]))) (RN (RL (2,[])) (RL (1,[(2,2,3)])))))
def s22_t : Tabs := (10,41,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RL (3,1)) (RL (7,21))) (RL (17,21))) (RN (RN (RL (17,1)) (RL (25,24))) (RL (6,20)))) (RN (RN (RN (RL (16,0)) (RL (14,24))) (RL (16,20))) (RN (RL (13,12)) (RL (3,8))))) (RN (RN (RN (RN (RL (6,2)) (RL (11,0))) (RL (13,21))) (RN (RL (18,2)) (RL (9,24)))) (RN (RN (RN (RL (9,12)) (RL (16,2))) (RL (3,0))) (RN (RL (14,12)) (RL (6,8)))))) (RN (RN (RN (RN (RN (RL (3,2)) (RL (9,5))) (RL (18,26))) (RN (RL (9,8)) (RL (9,0)))) (RN (RN (RN (RL (6,12)) (RL (16,1))) (RL (16,24))) (RN (RL (14,10)) (RL (6,5))))) (RN (RN (RN (RN (RL (9,1)) (RL (13,20))) (RL (14,26))) (RN (RL (13,5)) (RL (3,4)))) (RN (RN (RN (RL (6,4)) (RL (22,20))) (RL (6,0))) (RN (RL (6,10)) (RL (7,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D3 : BTree StP := BL []
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := levelEmpty
noncomputable def s22_G4x0 : List StP := [([0x3232323232323232,w46,w64,w84,w107],[23,1,4,9,24,8,5,6,7,35,31,37,19]),([w21,w46,w56,w79,w84],[9,1,4,22,5,7,39,28,2,24,6,44]),([0x5544554455445544,w56,w64,w84,w107],[23,2,3,11,26,10,5,7,32,6,16,20,36]),([w10,w46,w56,w64,w98],[2,5,3,21,11,38,6,29,7,26,1,49]),([w46,w56,w64,w84,w88],[8,2,3,10,15,14,1,7,4]),([w46,w56,w64,w68,w84],[8,2,13,4,1,12,6,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := rfl
noncomputable def s22_D4 : BTree StP := (BL s22_G4x0)
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_G4x0_ok)
noncomputable def s22_G5x0 : List StP := [([w46,w56,w58,w64,w84,w107],[17,5,18,3,4,9,1,21,22,30,2,10,8,33,16]),([w46,w56,w64,w79,w84,w107],[8,22,5,4,1,9,17,7,13,2,6,25,3,34,42,0]),([w46,w56,w64,w84,w98,w107],[10,3,5,21,2,11,18,7,27,6,15,1,16,4,43,0]),([w46,w56,w64,w84,w100,w107],[8,2,5,1,10,12,14,7,27,6,25,16,3,20,4,19,47,50]),([w21,w46,w56,w64,w84],[2,1,4,41,3,18,5,15,11,13,12,9,14,20,50,45,44,0]),([w10,w46,w56,w64,w84],[2,1,3,40,17,4,5,13,9,15,12,11,14,19,50,51,49,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_D5 : BTree StP := (BL s22_G5x0)
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_G5x0_ok)
noncomputable def s22_G6x0 : List StP := [([w46,w56,w64,w84,w107],[8,10,3,4,1,18,17,2,12,13,15,14,9,11,47,46,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x0_ok : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
noncomputable def s22_D6 : BTree StP := (BL s22_G6x0)
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_G6x0_ok)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 0 rfl
def s23_T : Nat := 0x8898b8b88898b8b8
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,20,28),(4,5,21)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000ff00ff,5,[0,1,2,4]) := mkSlice (w := 0) s23_B s2_B s2_L rfl
theorem s23_L : LowN true s23_R s23_T 6 := lowProjected (k := 5) s23_B s23_slice (by decide)
def s24_T : Nat := 0x8898889888988898
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s24_B s8_B s8_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x0af80af80af80af8
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s25_B s1_B s1_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x000a50ea000a50ea
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,5,21)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000033333333,6,[0,2,3,4]) := mkSlice (w := 0) s26_B s7_B s7_L rfl
theorem s26_L : LowN true s26_R s26_T 7 := lowProjected (k := 6) s26_B s26_slice (by decide)
def s27_T : Nat := 0xeac8e8c8eac8e8c8
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13),(4,9,25)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x000000000000ffff,5,[1,0,2,3]) := mkSlice (w := 0) s27_B s13_B s13_L rfl
theorem s27_L : LowN true s27_R s27_T 6 := lowProjected (k := 5) s27_B s27_slice (by decide)
def s28_T : Nat := 0xaaacececaaacecec
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,17,25),(4,6,22)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x000000000f0f0f0f,4,[0,1,3,4]),(0x0000000000ff00ff,4,[0,1,2,4]),(0x00000000ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s28_B s16_B s16_L rfl,mkSlice (w := 0) s28_B s11_B s11_L rfl,mkSlice (w := 8) s28_B s12_B s12_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s28_t : Tabs := (3,14,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RL (2,0)) (RL (18,22))) (RN (RL (6,22)) (RL (25,17)))) (RN (RN (RL (5,4)) (RL (23,22))) (RL (13,9)))) (RN (RN (RN (RL (3,1)) (RL (18,26))) (RN (RL (10,8)) (RL (25,24)))) (RN (RN (RL (6,4)) (RL (25,9))) (RL (18,16))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D4 : BTree StP := BL []
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := levelEmpty
noncomputable def s28_G5x0 : List StP := [([w46,w56,w64,w84,w107],[1,3,9,7,10,5,12,14,13,2,11,4,6,8,15,16,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x0_ok : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
noncomputable def s28_D5 : BTree StP := (BL s28_G5x0)
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LL s28_B s28_W s28_I4 s28_G5x0_ok)
theorem s28_L : LowN true s28_R s28_T 6 := lowSearchT s28_B s28_I5 0 rfl
def s29_T : Nat := 0xeae8eae8eae8eae8
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s29_B s9_B s9_L rfl
theorem s29_L : LowN true s29_R s29_T 5 := lowProjected (k := 4) s29_B s29_slice (by decide)
def s30_T : Nat := 0xeaeaebe8eaeaebe8
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x000000000000ffff,6,[0,1,2,3]) := mkSlice (w := 0) s30_B s10_B s10_L rfl
theorem s30_L : LowN true s30_R s30_T 7 := lowProjected (k := 6) s30_B s30_slice (by decide)
def s31_T : Nat := 0xeeeefefaeeeefefa
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10),(4,2,18)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x0000000000ff00ff,4,[0,1,2,4]) := mkSlice (w := 0) s31_B s5_B s5_L rfl
theorem s31_L : LowN true s31_R s31_T 5 := lowProjected (k := 4) s31_B s31_slice (by decide)
def s32_T : Nat := 0x3e3e3e3e3e3e3e3e
def s32_R : List Nat := [0,1,2]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s32_B s0_B s0_L rfl
theorem s32_L : LowN true s32_R s32_T 4 := lowProjected (k := 3) s32_B s32_slice (by decide)
def s33_T : Nat := 0x003e003e003e003e
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x00000000000000ff,4,[0,1,2]) := mkSlice (w := 0) s33_B s32_B s32_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def s34_T : Nat := 0x0aea0aea0aea0aea
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s34_B s19_B s19_L rfl
theorem s34_L : LowN true s34_R s34_T 4 := lowProjected (k := 3) s34_B s34_slice (by decide)
def stop_T : Nat := 0xfaabfaa8f0fff0a0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,33,35),(2,1,5),(3,4,12),(4,0,16),(5,3,35)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x3333333333333333,8,[2,0,5,3,4]),(0x0f0f0f0f0f0f0f0f,6,[0,5,4,1,3]),(0xcccccccccccccccc,7,[0,2,3,5,4]),(0x5555555555555555,6,[2,3,4,1,5]),(0x5555555500000000,5,[2,3,4,1]),(0x5555000055550000,5,[5,1,3,2]),(0x000f000f000f000f,4,[0,4,1,5]),(0xffff0000ffff0000,7,[3,1,5,2,0]),(0x0000ffff0000ffff,6,[0,2,3,5,1]),(0x00ff00ff00ff00ff,6,[0,4,2,1,5]),(0x0000ffff00000000,5,[0,2,3,1]),(0xffffffff00000000,7,[0,2,3,4,1]),(0x0a0a0a0a0a0a0a0a,4,[5,4,1,3]),(0xaaaaaaaaaaaaaaaa,5,[2,5,4,1,3]),(0x00000000cccccccc,4,[2,4,0,3]),(0x0000000033333333,4,[2,4,0,3]),(0x3333333300000000,6,[0,2,3,4]),(0x00ff00ff00000000,4,[0,4,1,2]),(0xffff000000000000,5,[1,2,3,0]),(0x0f0f0f0f00000000,4,[0,4,1,3]),(0x0f0f00000f0f0000,4,[3,1,5,0]),(0x0033003300330033,4,[0,4,2,5]),(0x0303030303030303,4,[0,5,4,3]),(0x0000cccc0000cccc,4,[0,2,3,5]),(0x00cc00cc00cc00cc,4,[0,4,2,5]),(0x0c0c0c0c0c0c0c0c,4,[0,5,4,3]),(0x0000000011111111,3,[2,4,3]),(0x4444444444444444,4,[2,3,4,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s17_B s17_L rfl,mkSlice (w := 2) stop_B s22_B s22_L rfl,mkSlice (w := 0) stop_B s23_B s23_L rfl,mkSlice (w := 32) stop_B s24_B s24_L rfl,phaseSlice (w := 16) (flip := true) s25_B s25_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,phaseSlice (w := 16) (flip := true) s26_B s26_L rfl,mkSlice (w := 0) stop_B s27_B s27_L rfl,mkSlice (w := 0) stop_B s28_B s28_L rfl,mkSlice (w := 32) stop_B s29_B s29_L rfl,mkSlice (w := 32) stop_B s30_B s30_L rfl,mkSlice (w := 1) stop_B s12_B s12_L rfl,mkSlice (w := 1) stop_B s31_B s31_L rfl,mkSlice (w := 2) stop_B s12_B s12_L rfl,mkSlice (w := 0) stop_B s12_B s12_L rfl,mkSlice (w := 32) stop_B s10_B s10_L rfl,mkSlice (w := 32) stop_B s15_B s15_L rfl,phaseSlice (w := 48) (flip := true) s33_B s33_L rfl,mkSlice (w := 32) stop_B s15_B s15_L rfl,phaseSlice (w := 16) (flip := true) s34_B s34_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s4_B s4_L rfl,mkSlice (w := 2) stop_B s21_B s21_L rfl,mkSlice (w := 2) stop_B s12_B s12_L rfl,mkSlice (w := 2) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,mkSlice (w := 2) stop_B s18_B s18_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(3,0,3)]))) (RN (RL (2,[(3,2,4),(1,5,1)])) (RL (0,[(2,2,3),(1,0,2)])))) (RN (RN (RL (1,[(2,1,3)])) (RL (2,[(0,1,3)]))) (RL (0,[(3,1,3),(3,5,2)])))) (RN (RN (RN (RL (0,[(0,0,1)])) (RL (4,[(1,0,3),(3,4,2)]))) (RL (0,[(3,3,4),(0,1,3),(1,1,3)]))) (RN (RN (RL (7,[(3,0,4),(1,5,3)])) (RL (0,[(0,0,3),(3,5,4)]))) (RL (2,[(0,1,2),(1,5,0)]))))) (RN (RN (RN (RN (RL (3,[(3,1,2)])) (RL (0,[(0,0,2),(1,5,3)]))) (RL (1,[(0,0,1),(0,1,3)]))) (RN (RN (RL (0,[(1,0,1),(0,5,3)])) (RL (2,[(1,1,3)]))) (RL (0,[(0,1,4)])))) (RN (RN (RN (RL (0,[(1,0,1),(1,1,3)])) (RL (0,[(2,2,3),(1,5,0)]))) (RL (0,[(3,3,4),(2,1,2),(1,6,3)]))) (RN (RN (RL (0,[(1,3,4)])) (RL (0,[(0,0,4),(1,5,1)]))) (RL (7,[(0,2,4),(1,5,0)])))))) (RN (RN (RN (RN (RN (RL (2,[(0,0,1),(1,5,2)])) (RL (11,[(3,1,2),(1,1,4)]))) (RN (RL (0,[(0,1,3),(3,5,4)])) (RL (0,[(3,3,4),(1,5,1),(0,6,2)])))) (RN (RN (RL (0,[(1,0,3),(2,5,1)])) (RL (11,[(3,2,3),(1,2,4)]))) (RL (0,[(3,1,3),(1,0,3)])))) (RN (RN (RN (RL (7,[(0,3,4)])) (RL (7,[(1,0,3),(1,5,1)]))) (RL (0,[(3,0,3),(1,5,1)]))) (RN (RN (RL (4,[(1,0,3)])) (RL (0,[(3,3,4),(2,5,0)]))) (RL (2,[(0,0,3),(1,5,1)]))))) (RN (RN (RN (RN (RL (2,[(0,0,1),(3,5,4)])) (RL (0,[(3,3,4),(1,0,3),(0,6,2)]))) (RL (0,[(1,3,4),(3,2,3),(1,6,1)]))) (RN (RN (RL (0,[(1,0,1),(3,5,2)])) (RL (11,[(2,1,2)]))) (RL (0,[(3,0,3),(1,5,4)])))) (RN (RN (RN (RL (9,[(1,2,3)])) (RL (0,[(0,2,3),(1,5,0)]))) (RL (18,[(1,2,3)]))) (RN (RN (RL (0,[(1,3,4),(1,0,2),(2,6,1)])) (RL (11,[(3,2,3),(1,5,1)]))) (RL (0,[(3,3,4),(0,1,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (0,[(0,0,1),(1,5,3)])) (RL (0,[(3,3,4),(3,1,2)]))) (RN (RL (0,[(0,2,4)])) (RL (7,[(3,0,2)])))) (RN (RN (RL (7,[(1,3,4)])) (RL (8,[(1,2,4),(0,5,3)]))) (RL (16,[(3,0,2)])))) (RN (RN (RN (RL (7,[(1,0,1)])) (RL (6,[(0,2,3)]))) (RL (16,[(1,0,2),(1,2,3)]))) (RN (RN (RL (0,[(3,0,1),(1,5,3)])) (RL (11,[(1,1,2)]))) (RL (2,[(2,1,2)]))))) (RN (RN (RN (RN (RL (9,[])) (RL (0,[(1,0,3),(3,5,2)]))) (RL (11,[(1,0,2)]))) (RN (RN (RL (0,[(0,1,2)])) (RL (18,[(1,0,2)]))) (RL (11,[(0,0,3),(1,5,1)])))) (RN (RN (RN (RL (13,[])) (RL (0,[(3,0,3),(1,0,3)]))) (RL (0,[(1,0,2),(0,5,1)]))) (RN (RN (RL (0,[(2,0,1),(3,1,2)])) (RL (11,[(3,1,3),(1,5,2)]))) (RL (5,[(1,1,3),(0,4,0)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (0,[(3,0,2)]))) (RN (RL (0,[(1,1,3)])) (RL (0,[(3,3,4),(3,5,0),(3,6,2)])))) (RN (RN (RL (0,[(0,1,3)])) (RL (9,[(0,3,4)]))) (RL (11,[(3,1,3)])))) (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(0,2,3)]))) (RL (11,[(1,0,2),(1,2,3)]))) (RN (RN (RL (0,[(2,0,1),(1,5,3)])) (RL (0,[(2,0,3),(3,3,4)]))) (RL (0,[(2,2,3),(1,0,2),(0,6,1)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(3,5,2)])) (RL (2,[(1,2,3)]))) (RL (1,[(2,3,4)]))) (RN (RN (RL (1,[(1,2,4)])) (RL (5,[(2,0,1)]))) (RL (24,[])))) (RN (RN (RN (RL (15,[])) (RL (19,[(1,2,3)]))) (RL (7,[(3,0,4)]))) (RN (RN (RL (16,[(1,2,3)])) (RL (0,[(1,3,4),(0,0,3),(3,6,2)]))) (RL (0,[(3,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(3,0,1)])) (RL (0,[(3,1,2),(1,3,4)]))) (RN (RL (2,[(3,2,3)])) (RL (0,[(0,3,4),(1,5,1)])))) (RN (RN (RL (8,[(2,3,4)])) (RL (2,[(0,1,3),(3,5,4)]))) (RL (7,[(2,0,4),(3,5,2)])))) (RN (RN (RN (RL (0,[(3,0,3)])) (RL (0,[(3,3,4),(0,0,2)]))) (RL (1,[(2,2,4),(1,3,4)]))) (RN (RN (RL (17,[])) (RL (27,[]))) (RL (26,[]))))) (RN (RN (RN (RN (RL (7,[])) (RL (0,[(1,0,2)]))) (RL (0,[(0,1,2),(1,1,3)]))) (RN (RN (RL (0,[(1,0,1),(2,5,4)])) (RL (0,[(1,3,4),(0,2,3)]))) (RL (8,[(3,1,4)])))) (RN (RN (RN (RL (0,[(2,1,3),(1,0,1)])) (RL (0,[(2,2,3)]))) (RL (0,[(0,2,3),(1,5,1)]))) (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(3,0,4),(1,5,1)]))) (RL (3,[(1,0,3),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (4,[(1,1,3)])) (RL (11,[(1,1,2),(1,5,4)]))) (RN (RL (0,[(2,0,3)])) (RL (0,[(3,3,4),(3,5,1)])))) (RN (RN (RL (0,[(2,1,3)])) (RL (11,[(1,2,4),(1,5,3)]))) (RL (2,[(3,1,4)])))) (RN (RN (RN (RL (2,[(3,2,4)])) (RL (0,[(3,3,4),(1,5,0)]))) (RL (20,[]))) (RN (RN (RL (0,[(3,0,1),(0,5,3)])) (RL (7,[(3,0,3)]))) (RL (0,[(0,0,2),(1,0,2),(0,6,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (2,[(1,2,3),(3,5,4)]))) (RL (2,[(1,0,2),(2,5,1)]))) (RN (RN (RL (0,[(3,3,4),(1,0,1)])) (RL (11,[(3,1,2)]))) (RL (7,[(1,1,3),(2,5,4)])))) (RN (RN (RN (RL (7,[(1,1,3)])) (RL (7,[(1,0,1),(2,5,3)]))) (RL (0,[(2,1,3),(0,5,0)]))) (RN (RN (RL (2,[(3,0,1)])) (RL (11,[(3,1,4),(1,2,3)]))) (RL (0,[(0,1,2),(1,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[])) (RL (0,[(3,0,3),(3,5,4)]))) (RN (RL (18,[(2,1,3)])) (RL (0,[(3,3,4),(1,5,1)])))) (RN (RN (RL (0,[(1,0,1),(2,5,3)])) (RL (7,[(1,0,1),(0,5,2)]))) (RL (2,[(3,0,2)])))) (RN (RN (RN (RL (7,[(0,3,4),(3,5,0)])) (RL (2,[(0,2,4)]))) (RL (0,[(1,3,4),(0,0,1),(1,6,3)]))) (RN (RN (RL (0,[(1,1,3),(2,5,0)])) (RL (0,[(1,0,3),(3,5,4)]))) (RL (0,[(3,1,4)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(3,5,4)])) (RL (17,[(1,2,3)]))) (RL (0,[(1,1,3),(3,1,3),(3,6,2)]))) (RN (RN (RL (0,[(1,3,4),(1,0,1),(0,6,2)])) (RL (11,[(0,1,2)]))) (RL (0,[(0,1,4),(1,5,3)])))) (RN (RN (RN (RL (2,[(1,0,1)])) (RL (0,[(1,0,4),(2,5,3)]))) (RL (0,[(1,1,3),(3,5,2)]))) (RN (RN (RL (0,[(1,0,2),(2,5,1)])) (RL (11,[(1,2,3),(2,5,1)]))) (RL (0,[(0,0,3),(1,5,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(0,3,4),(1,5,0)])) (RL (0,[(3,3,4),(3,0,2)]))) (RN (RL (11,[(0,1,2),(1,5,0)])) (RL (7,[(0,0,2)])))) (RN (RN (RL (0,[(1,0,3),(3,5,1)])) (RL (2,[(1,1,3),(0,5,0)]))) (RL (7,[(2,2,3)])))) (RN (RN (RN (RL (0,[(0,0,3),(1,5,1)])) (RL (2,[(0,2,3)]))) (RL (0,[(3,3,4),(2,5,1)]))) (RN (RN (RL (11,[(3,0,1)])) (RL (7,[(2,0,3)]))) (RL (0,[(0,1,2),(1,5,3)]))))) (RN (RN (RN (RN (RL (7,[(0,3,4),(3,5,2)])) (RL (2,[(3,3,4)]))) (RL (1,[(0,1,3),(1,5,4)]))) (RN (RN (RL (11,[(1,2,3)])) (RL (0,[(0,0,3),(3,5,1)]))) (RL (2,[(0,1,2)])))) (RN (RN (RN (RL (16,[(1,0,1)])) (RL (2,[(0,1,4)]))) (RL (0,[(3,1,3),(3,5,4)]))) (RN (RN (RL (7,[(2,3,4)])) (RL (0,[(3,0,2),(1,2,3)]))) (RL (1,[(1,3,4),(0,5,1)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(1,3,4),(0,0,1),(3,6,2)]))) (RN (RL (0,[(3,3,4),(2,0,1)])) (RL (3,[(0,2,4)])))) (RN (RN (RL (9,[(3,3,4)])) (RL (0,[(0,0,2),(3,5,4)]))) (RL (2,[(3,0,2),(3,5,3)])))) (RN (RN (RN (RL (0,[(1,0,3)])) (RL (11,[(1,1,4),(1,2,3)]))) (RL (0,[(3,3,4),(3,1,3)]))) (RN (RN (RL (11,[(0,0,2),(1,5,1)])) (RL (7,[(0,0,3),(3,5,2)]))) (RL (11,[(0,0,3)]))))) (RN (RN (RN (RN (RL (4,[(3,1,2)])) (RL (11,[(1,1,4),(2,5,2)]))) (RL (1,[(0,0,1),(0,1,3),(1,6,4)]))) (RN (RN (RL (0,[(3,3,4),(1,0,1),(0,6,3)])) (RL (4,[(1,1,3),(3,4,2)]))) (RL (0,[(0,1,4),(1,5,0)])))) (RN (RN (RN (RL (0,[(1,1,3),(1,0,1),(0,6,2)])) (RL (0,[(1,2,3)]))) (RL (0,[(1,1,3),(2,5,4)]))) (RN (RN (RL (2,[(1,2,4)])) (RL (0,[(0,0,4),(1,5,3)]))) (RL (2,[(0,0,3)])))))) (RN (RN (RN (RN (RN (RL (3,[(1,1,3)])) (RL (7,[(2,0,3),(1,1,3),(2,6,0)]))) (RN (RL (10,[(1,1,3)])) (RL (7,[(0,0,4)])))) (RN (RN (RL (0,[(1,0,3),(1,5,1)])) (RL (0,[(3,3,4),(0,0,3)]))) (RL (7,[(2,0,4)])))) (RN (RN (RN (RL (0,[(3,3,4),(3,0,1)])) (RL (11,[(3,2,3),(1,1,4)]))) (RL (7,[(1,0,4)]))) (RN (RN (RL (5,[(1,1,3)])) (RL (0,[(3,3,4),(1,0,3)]))) (RL (0,[(0,1,2),(1,5,0)]))))) (RN (RN (RN (RN (RL (10,[(1,2,3)])) (RL (2,[(1,3,4),(1,5,2)]))) (RL (0,[(3,3,4),(3,2,3),(1,6,1)]))) (RN (RN (RL (1,[(3,0,1)])) (RL (16,[(2,1,2)]))) (RL (23,[])))) (RN (RN (RN (RL (8,[(1,1,4)])) (RL (11,[(1,2,4),(2,5,1)]))) (RL (2,[(2,0,2)]))) (RN (RN (RL (0,[(3,3,4),(1,0,2),(2,6,1)])) (RL (11,[(3,1,4)]))) (RL (0,[(3,3,4),(3,1,3),(3,6,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[])) (RL (0,[(2,0,3),(1,0,3)]))) (RN (RL (18,[])) (RL (0,[(2,2,3),(1,3,4)])))) (RN (RN (RL (11,[(1,0,1)])) (RL (11,[(1,2,4),(1,2,3)]))) (RL (0,[(3,1,3)])))) (RN (RN (RN (RL (11,[(1,2,4)])) (RL (0,[(0,3,4)]))) (RL (0,[(1,1,3),(1,0,3)]))) (RN (RN (RL (0,[(3,0,1),(1,1,3)])) (RL (7,[(1,0,3),(1,5,1),(0,6,2)]))) (RL (2,[(3,1,2)]))))) (RN (RN (RN (RN (RL (0,[(0,0,1),(3,5,3)])) (RL (7,[(1,1,3),(2,5,0)]))) (RL (0,[(0,1,2),(0,0,1),(1,6,3)]))) (RN (RN (RL (0,[(1,0,1),(0,5,2)])) (RL (0,[(0,0,3),(3,5,2)]))) (RL (22,[])))) (RN (RN (RN (RL (3,[(1,0,3)])) (RL (2,[(2,1,2),(3,2,4)]))) (RL (0,[(1,1,3),(2,5,2)]))) (RN (RN (RL (0,[(2,0,1),(0,1,2)])) (RL (4,[(3,0,2)]))) (RL (9,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (5,[])) (RL (0,[(3,0,2),(1,3,4)]))) (RN (RL (11,[(1,1,4),(0,1,2),(1,6,0)])) (RL (0,[(3,3,4),(2,2,3)])))) (RN (RN (RL (0,[(2,1,3),(1,5,0)])) (RL (9,[(0,3,4),(1,5,2)]))) (RL (2,[(3,1,3)])))) (RN (RN (RN (RL (12,[])) (RL (0,[(2,0,3),(3,5,2)]))) (RL (0,[(1,3,4),(0,1,2),(1,6,3)]))) (RN (RN (RL (16,[])) (RL (0,[(3,3,4),(1,0,2),(2,6,3)]))) (RL (2,[(0,0,3),(1,5,2)]))))) (RN (RN (RN (RN (RL (2,[(0,0,1),(3,5,3)])) (RL (2,[(1,3,4)]))) (RL (1,[(0,1,3)]))) (RN (RN (RL (0,[(1,0,1),(1,3,4)])) (RL (7,[(0,0,3),(1,5,4)]))) (RL (25,[])))) (RN (RN (RN (RL (11,[(1,1,4)])) (RL (0,[(3,3,4),(3,0,3)]))) (RL (0,[(3,1,3),(1,5,0)]))) (RN (RN (RL (16,[(3,2,3)])) (RL (0,[(3,3,4),(0,0,3),(3,6,2)]))) (RL (7,[(2,2,4),(1,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[])) (RL (4,[(1,1,2)]))) (RN (RL (2,[(0,3,4)])) (RL (0,[(0,3,4),(1,5,0)])))) (RN (RN (RL (7,[(3,1,2)])) (RL (11,[(3,1,3),(1,2,4)]))) (RL (11,[(3,0,2)])))) (RN (RN (RN (RL (2,[(0,0,1)])) (RL (0,[(0,0,2),(1,3,4)]))) (RL (16,[(1,0,2)]))) (RN (RN (RL (18,[(1,1,3)])) (RL (7,[(1,0,3)]))) (RL (2,[(1,1,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (0,[(3,0,2),(1,5,3)]))) (RL (11,[(1,0,2),(1,2,4)]))) (RN (RN (RL (1,[(0,0,1)])) (RL (11,[(1,2,4),(3,5,3)]))) (RL (21,[])))) (RN (RN (RN (RL (0,[(1,3,4),(0,0,3),(1,6,1)])) (RL (18,[(1,0,1)]))) (RL (0,[(1,1,3),(0,5,2)]))) (RN (RN (RL (7,[(0,2,4)])) (RL (0,[(3,0,4),(1,5,3)]))) (RL (9,[(1,2,3),(0,5,4)])))))) (RN (RN (RN (RN (RN (RL (5,[(1,1,2)])) (RL (0,[(0,0,2)]))) (RN (RL (2,[(0,0,2)])) (RL (0,[(3,3,4),(3,5,0)])))) (RN (RN (RL (0,[(2,0,3),(1,5,1)])) (RL (0,[(3,3,4),(0,2,3)]))) (RL (0,[(3,0,4)])))) (RN (RN (RN (RL (11,[(3,2,3)])) (RL (0,[(3,3,4),(0,5,0)]))) (RL (0,[(1,1,3),(1,3,4)]))) (RN (RN (RL (7,[(3,3,4)])) (RL (0,[(2,0,3),(1,3,4)]))) (RL (0,[(3,3,4),(1,0,2),(0,6,1)]))))) (RN (RN (RN (RN (RL (11,[])) (RL (0,[(1,0,3),(0,5,2)]))) (RL (2,[(1,0,2)]))) (RN (RN (RL (3,[(1,1,2)])) (RL (16,[(3,1,2)]))) (RL (2,[(0,0,4)])))) (RN (RN (RN (RL (14,[])) (RL (0,[(0,2,3),(2,5,0)]))) (RL (0,[(3,3,4),(2,1,3)]))) (RN (RN (RL (16,[(3,0,1)])) (RL (11,[(3,2,3),(3,1,4)]))) (RL (5,[(2,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,3,4)])) (RL (7,[(2,0,3),(1,1,3)]))) (RN (RL (0,[(0,1,3),(1,5,0)])) (RL (10,[(2,0,3)])))) (RN (RN (RL (0,[(3,3,4),(1,0,1),(2,6,3)])) (RL (0,[(3,3,4),(0,1,3)]))) (RL (7,[(1,1,3),(0,5,2)])))) (RN (RN (RN (RL (0,[(3,3,4),(0,0,1),(3,6,3)])) (RL (11,[(1,1,4),(3,2,3),(1,6,1)]))) (RL (0,[(3,0,3),(1,1,3)]))) (RN (RN (RL (2,[(2,0,1)])) (RL (0,[(1,0,3),(1,3,4)]))) (RL (2,[(3,0,4)]))))) (RN (RN (RN (RN (RL (8,[(1,2,4)])) (RL (0,[(1,3,4),(1,0,3),(0,6,2)]))) (RL (0,[(3,2,3),(1,5,1)]))) (RN (RN (RL (0,[(3,3,4),(1,0,1),(0,6,2)])) (RL (16,[(1,1,2)]))) (RL (8,[(3,2,4)])))) (RN (RN (RN (RL (11,[(1,0,1),(1,1,4)])) (RL (11,[(2,1,2),(1,2,4)]))) (RL (0,[(3,1,2),(1,5,3)]))) (RN (RN (RL (7,[(2,2,4)])) (RL (7,[(0,2,3)]))) (RL (0,[(0,1,2),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (1,[(2,2,4)])) (RL (0,[(2,0,3),(0,5,2)]))) (RN (RL (0,[(3,1,2),(1,1,3)])) (RL (11,[(3,2,4)])))) (RN (RN (RL (0,[(0,0,3)])) (RL (2,[(1,1,3),(2,5,0)]))) (RL (18,[(2,2,3)])))) (RN (RN (RN (RL (0,[(3,3,4),(0,0,3),(1,6,1)])) (RL (0,[(0,2,3),(3,5,4)]))) (RL (0,[(3,3,4),(1,1,3)]))) (RN (RN (RL (19,[])) (RL (0,[(0,0,4)]))) (RL (11,[(0,0,1),(1,5,2)]))))) (RN (RN (RN (RN (RL (0,[(3,3,4),(0,0,1),(3,6,2)])) (RL (11,[(1,1,4),(1,5,3)]))) (RL (2,[(3,2,4),(1,0,2)]))) (RN (RN (RL (0,[(3,3,4)])) (RL (7,[(0,0,3)]))) (RL (0,[(0,0,3),(1,5,4)])))) (RN (RN (RN (RL (3,[(3,3,4)])) (RL (0,[(3,0,3),(3,5,2)]))) (RL (3,[(3,1,4)]))) (RN (RN (RL (0,[(2,0,1),(1,3,4)])) (RL (8,[(3,1,3)]))) (RL (7,[(2,2,4),(1,0,1),(0,6,2)]))))))))))
def stop_t : Tabs := (400,233,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (5,4)) (RL (43,1))) (RN (RL (43,9)) (RL (13,24)))) (RN (RN (RL (44,40)) (RL (60,50))) (RN (RL (17,0)) (RL (48,36))))) (RN (RN (RN (RL (35,34)) (RL (5,25))) (RN (RL (57,56)) (RL (28,52)))) (RN (RN (RL (12,24)) (RL (22,4))) (RL (14,8))))) (RN (RN (RN (RN (RL (18,50)) (RL (17,33))) (RN (RL (41,1)) (RL (20,34)))) (RN (RN (RL (12,0)) (RL (18,56))) (RN (RL (35,0)) (RL (57,40))))) (RN (RN (RN (RL (16,8)) (RL (37,4))) (RN (RL (37,52)) (RL (39,33)))) (RN (RN (RL (5,0)) (RL (57,24))) (RL (7,0)))))) (RN (RN (RN (RN (RN (RL (5,1)) (RL (13,11))) (RN (RL (5,6)) (RL (15,1)))) (RN (RN (RL (18,24)) (RL (13,33))) (RN (RL (5,8)) (RL (51,52))))) (RN (RN (RN (RL (16,24)) (RL (13,3))) (RN (RL (5,2)) (RL (35,36)))) (RN (RN (RL (35,1)) (RL (37,50))) (RL (35,50))))) (RN (RN (RN (RN (RL (35,3)) (RL (37,1))) (RN (RL (60,52)) (RL (28,2)))) (RN (RN (RL (48,0)) (RL (20,36))) (RL (16,56)))) (RN (RN (RN (RL (16,50)) (RL (44,4))) (RN (RL (20,0)) (RL (44,8)))) (RN (RN (RL (35,2)) (RL (12,34))) (RL (19,27))))))) (RN (RN (RN (RN (RN (RN (RL (12,4)) (RL (7,11))) (RN (RL (29,25)) (RL (13,40)))) (RN (RN (RL (16,4)) (RL (7,2))) (RN (RL (41,32)) (RL (49,40))))) (RN (RN (RN (RL (51,50)) (RL (12,25))) (RN (RL (35,42)) (RL (30,26)))) (RN (RN (RL (12,9)) (RL (28,6))) (RL (18,52))))) (RN (RN (RN (RN (RL (20,4)) (RL (19,8))) (RN (RL (16,52)) (RL (22,24)))) (RN (RN (RL (17,24)) (RL (19,50))) (RL (16,34)))) (RN (RN (RN (RL (16,2)) (RL (41,24))) (RN (RL (35,32)) (RL (43,8)))) (RN (RN (RL (18,0)) (RL (5,24))) (RL (12,26)))))) (RN (RN (RN (RN (RN (RL (48,50)) (RL (16,25))) (RN (RL (14,4)) (RL (17,26)))) (RN (RN (RL (14,6)) (RL (16,54))) (RN (RL (22,54)) (RL (53,50))))) (RN (RN (RN (RL (17,25)) (RL (20,8))) (RN (RL (7,6)) (RL (37,0)))) (RN (RN (RL (12,40)) (RL (41,34))) (RL (43,11))))) (RN (RN (RN (RN (RL (5,3)) (RL (5,10))) (RN (RL (18,4)) (RL (28,10)))) (RN (RN (RL (18,2)) (RL (21,1))) (RL (20,6)))) (RN (RN (RN (RL (12,36)) (RL (44,50))) (RN (RL (12,52)) (RL (46,40)))) (RN (RN (RL (53,52)) (RL (13,0))) (RL (35,8)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (35,33)) (RL (7,9))) (RN (RL (17,8)) (RL (13,36)))) (RN (RN (RL (19,25)) (RL (60,54))) (RN (RL (48,40)) (RL (49,25))))) (RN (RN (RN (RL (12,6)) (RL (5,34))) (RN (RL (12,2)) (RL (29,24)))) (RN (RN (RL (20,54)) (RL (28,4))) (RL (17,3))))) (RN (RN (RN (RN (RL (17,1)) (RL (18,10))) (RN (RL (57,25)) (RL (21,52)))) (RN (RN (RL (17,9)) (RL (19,26))) (RL (44,54)))) (RN (RN (RN (RL (37,33)) (RL (39,50))) (RN (RL (35,9)) (RL (39,52)))) (RN (RN (RL (44,42)) (RL (62,50))) (RL (7,8)))))) (RN (RN (RN (RN (RN (RL (20,52)) (RL (16,9))) (RN (RL (19,24)) (RL (15,11)))) (RN (RN (RL (7,3)) (RL (16,10))) (RN (RL (13,8)) (RL (51,56))))) (RN (RN (RN (RL (16,1)) (RL (18,26))) (RN (RL (7,1)) (RL (35,56)))) (RN (RN (RL (49,33)) (RL (39,4))) (RL (41,56))))) (RN (RN (RN (RN (RL (41,9)) (RL (44,32))) (RN (RL (12,38)) (RL (28,8)))) (RN (RN (RL (5,36)) (RL (20,38))) (RL (20,24)))) (RN (RN (RN (RL (12,10)) (RL (44,34))) (RN (RL (19,9)) (RL (46,38)))) (RN (RN (RL (35,40)) (RL (12,56))) (RL (20,50))))))) (RN (RN (RN (RN (RN (RN (RL (16,0)) (RL (12,11))) (RN (RL (48,34)) (RL (14,0)))) (RN (RN (RL (7,4)) (RL (12,32))) (RN (RL (48,56)) (RL (49,52))))) (RN (RN (RN (RL (48,32)) (RL (12,54))) (RN (RL (35,38)) (RL (35,11)))) (RN (RN (RL (18,8)) (RL (31,25))) (RL (29,27))))) (RN (RN (RN (RN (RL (41,40)) (RL (28,25))) (RN (RL (28,26)) (RL (28,0)))) (RN (RN (RL (44,36)) (RL (20,2))) (RL (16,40)))) (RN (RN (RN (RL (28,24)) (RL (43,42))) (RN (RL (13,4)) (RL (43,33)))) (RN (RN (RL (37,36)) (RL (12,27))) (RL (14,10)))))) (RN (RN (RN (RN (RN (RL (12,8)) (RL (16,26))) (RN (RL (44,38)) (RL (18,25)))) (RN (RN (RL (5,9)) (RL (17,27))) (RN (RL (41,8)) (RL (55,50))))) (RN (RN (RN (RL (48,52)) (RL (22,52))) (RN (RL (12,42)) (RL (37,34)))) (RN (RN (RL (16,32)) (RL (48,24))) (RL (60,56))))) (RN (RN (RN (RN (RL (41,33)) (RL (5,11))) (RN (RL (43,40)) (RL (28,36)))) (RN (RN (RL (5,33)) (RL (21,25))) (RL (13,1)))) (RN (RN (RN (RL (44,52)) (RL (46,50))) (RN (RL (13,25)) (RL (46,52)))) (RN (RN (RL (13,9)) (RL (13,6))) (RL (37,32))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w30,w36,w84,w103,w107],[146,3,21,11,4,1,55,8,31,57,29,56]),([w45,w64,w96,w104,w107],[5,29,4,2,127,1,48,17,137,101,49,95,379]),([w10,w36,w64,w96,w97],[4,62,6,5,1,53,24,22,68,33,105]),([w10,w49,w64,w96,w98],[4,13,6,5,1,24,22,27,59,15,86,69,36]),([w12,w46,w64,w104,w111],[1,17,4,5,3,14,35,25,56,8,48,107]),([w46,w64,w85,w104,w111],[8,1,4,25,17,44,14,5,22,48,108]),([w34,w64,w84,w110,w111],[57,1,3,11,174,21,4,8,46,215,31,105]),([w46,w64,w85,w100,w102],[1,3,53,4,14,8,102,22,25,134,105,5,55])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w7,w10,w46,w64,w81,w111],[3,10,1,16,13,11,99,14,4,82,56,5,189]),([w7,w10,w46,w64,w98,w111],[18,10,1,82,2,6,13,5,4,17,3,78,11,27,36]),([w7,w10,w46,w56,w60,w111],[3,1,6,10,41,13,4,5,17,71,18,31,27,59,11,69,36,15,86,48]),([w10,w45,w64,w96,w98,w111],[4,5,7,54,2,24,9,26,17,13,15,1,46,6]),([w10,w43,w64,w96,w98,w111],[5,13,6,7,2,24,4,10,52,18,1,15]),([w10,w46,w78,w81,w84,w111],[1,15,7,9,4,16,2,3,30,22,79,25,45,46,88,48]),([w10,w46,w64,w95,w98,w111],[1,4,5,18,90,6,8,62,7,22,35,52,59,3]),([w46,w64,w80,0xfcfffcfc00ff0000,w84,w111],[8,1,3,17,58,44,4,5,83,2,107,56,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w10,w13,w45,w56,w64,w96],[4,16,5,9,2,54,24,73,27,129,26,17,15,1,36]),([w46,w64,w96,w100,w102,w107],[29,10,11,8,23,53,40,3,6,1,43,12,110,5,242]),([w46,w51,w64,0xf2f3f2f3f0f0f0f0,w84,w107],[1,29,3,4,17,21,6,11,43,22,31,53,5]),([w36,w46,w64,w84,w97,w109],[5,33,7,53,25,4,6,1,46,95,45,66,22,14,3]),([w10,w36,w46,w64,w84,w97],[5,53,33,4,3,7,1,6,45,22,35,25,46,31,90,0]),([w8,w10,w46,w64,w84,w111],[1,5,4,14,17,16,3,2,68,44,29,22,35,25,56,48,329]),([w5,w10,w46,w64,w97,w111],[11,1,17,3,158,41,4,2,6,5,44,31,22,68,45,29]),([w46,w64,w84,w101,w102,w107],[29,10,8,1,3,53,4,5,43,17,55,49,21,31,42,388])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w10,w64,w79,w96,w98,w111],[11,13,1,7,6,4,2,5,9,10,122,84,15,17,281]),([w10,w46,w64,w87,w98,w111],[1,10,8,13,6,62,2,4,7,35,5,82,112]),([w10,w17,w64,w96,w98,w111],[4,13,6,7,2,10,122,24,5,17]),([w45,w64,w80,w84,w96,w107],[5,2,4,104,29,43,16,1,48,17,137,88,101,49,3,22,378,0]),([w19,w46,w81,w84,w109,w111],[85,12,15,2,13,14,30,5,88,94,42,27,4,82]),([w10,w19,w46,w81,w84,w111],[15,13,85,2,12,10,82,4,14,27,42,56,30,5,88,41]),([w10,w20,w46,w64,w96,w111],[4,13,6,5,7,2,24,10,15,1]),([w3,w9,w10,w46,w64,w111],[3,4,2,41,9,13,10,15,1,27,79,164]),([w46,w64,w78,w80,w84,w107],[1,29,3,4,21,6,11,2,213,48,17,43,22,5,31,468]),([w45,w46,w64,w84,w104,w107],[5,4,14,8,1,31,29,2,17,48,137,22,49,3,95,477,0]),([w9,w46,w68,w84,w107,w111],[12,8,79,1,14,9,15,3,35,16,499]),([w46,w64,w84,w104,0xfffffffcffffff00,w111],[8,1,14,5,17,44,62,48,25,31,2,107,4,45,515,0]),([w12,w46,w64,w80,w84,w111],[1,5,17,16,4,58,3,68,35,2,25,56,14,107,0]),([w10,w46,w47,w64,w98,w111],[10,13,82,2,5,9,4,6,1,11,27,17,36,3,18]),([w10,w27,w46,w49,w64,w84],[13,5,36,2,6,16,3,59,10,8,79,42,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w10,w46,w64,w96,w97,w111],[4,5,24,2,7,6,10,45,1,62,33,31,3,29,0]),([w6,w10,w46,w56,w64,w111],[3,11,1,41,6,73,4,9,17,71,18,5,22,27,59,69,36,191,82,196]),([w23,w46,w64,w80,w84,w109],[1,6,2,25,4,17,14,8,5,48,108,45,66,22,95,3]),([w10,w23,w46,w64,w80,w84],[1,2,6,3,4,17,14,5,56,22,35,25,48,73,83,41,31]),([w8,w46,w64,w84,w109,w111],[1,5,4,17,25,14,2,8,32,68,29,66,22,48,3,108,45,346]),([w46,w64,w84,w104,w109,w111],[8,1,12,14,5,4,2,48,25,44,95,32,68,45,513]),([w10,w46,w64,w84,w104,w111],[1,5,14,4,8,2,17,44,22,35,32,68,56,62,48,3,31,514]),([0x0003000000ff0000,w46,w64,w84,w104,w111],[1,5,14,8,4,17,44,22,35,68,56,62,2,48,3,31,516,0]),([w46,w64,w80,w84,w85,w111],[8,1,2,14,5,25,4,17,58,66,22,68,53,3,108,45,0]),([0x03030300ffffff00,w46,w64,w80,w84,w111],[1,8,25,44,58,17,4,22,68,56,45,66,53]),([w10,0xa8fca8a8a8fca8a8,w46,w64,w84,w111],[15,13,12,2,4,3,8,14,9,114,22,35,25,1,99,55,530]),([w46,w64,w84,w103,w109,w111],[17,6,25,4,32,11,1,7,66,91,22,33,5,55,3,45,513]),([w10,w46,w64,w84,w103,w111],[1,6,4,3,11,17,7,33,22,25,45,62,91,5,55,16,31,567,514])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w7,w10,w29,w46,w64,w111],[3,10,16,20,26,41,1,60,11,6]),([w56,w78,w96,w100,w107,w111],[101,1,43,4,6,9,11,143,122,69,36,70,199,27,59,110,5,84,22,46,45]),([w20,w46,w64,w95,w107,w111],[1,3,4,62,6,90,2,5,15,21,27,22,41,35,52]),([w10,w46,w64,w90,w98,w111],[1,4,5,18,90,6,8,17,22,35,52,27,59,3,329]),([w10,0x2233222200000000,w46,w49,w64,w84],[1,5,4,16,3,26,7,2,29,53,22,35,25,6,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w7,w10,w46,w56,w68,w111],[3,1,6,13,41,11,5,32,17,71,18,31,89,111,177,4,69,36,15,86]),([w10,w46,w56,w64,w86,w111],[1,4,5,3,13,6,8,22,27,59,35,25,69,36,17,15,86,18,71,31]),([w30,w36,w64,w84,w97,w107],[6,3,105,11,17,21,4,1,8,182,57,31,127,155,0]),([w78,w81,w84,w96,w107,w111],[12,4,7,9,15,1,43,2,16,123,70,48,3,22,46,45,375]),([w3,w10,w49,w56,w64,w84],[9,8,1,104,4,3,5,22,171,69,36,16,27,59,35,25,6,15,86,18,71]),([w9,w46,w78,w84,w107,w111],[1,8,4,9,15,7,21,16,2,3,48,22,46,49,55,45]),([w23,w46,w64,w84,w104,w107],[1,4,17,31,6,2,14,5,48,56,62,22,8,49,3,95,477]),([w9,w10,w13,w46,w64,w111],[3,4,2,1,15,17,20,27,22,79,142,16,9,55,73]),([w10,w46,w64,w65,w84,w111],[1,5,4,3,20,60,26,8,22,35,25,62,16,2,6,90,29]),([w13,w46,w64,w84,w103,w107],[1,4,6,3,21,55,14,7,46,31,45,195,43,22,5,190,488])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w10,w36,w64,w96,w98,w111],[4,5,1,2,24,72,20,7,22,9,15,53,0]),([w9,w19,w46,w84,w107,w111],[8,12,4,85,14,9,15,10,82,27,59,42,41]),([w20,w46,w96,w100,w107,w111],[40,5,9,10,24,13,4,8,3,110,23,27,55,1]),([w10,w50,w64,w96,w98,w111],[5,18,13,2,19,6,62,7,24,4,122,15,394,0]),([w9,w10,w46,w68,w84,w111],[1,14,9,7,8,15,79,35,91,3,181,4,16,99,499]),([w46,w50,w68,w81,w84,w111],[30,7,3,16,9,15,14,2,79,1,35,529]),([w5,w10,w46,w68,w98,w111],[1,2,13,6,17,159,11,18,5,24,89,4,82,41]),([w46,w64,w90,w98,w109,w111],[8,1,52,4,6,5,20,139,69,36,22,46,75,25,148,27,59,152,50,346]),([w34,w64,w84,w103,w107,w111],[3,11,6,21,4,17,1,7,57,55,33,31,105,45,569]),([w34,w64,w84,w97,w107,w111],[57,1,3,11,33,17,72,21,4,91,50,56,45,0]),([w10,0x0333030300000000,w24,w46,w64,w84],[1,5,12,4,24,3,16,20,22,25,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w46,w79,w84,w103,w107,w111],[23,5,10,6,7,3,4,21,17,1,46,55,33,31,45]),([w10,w46,w56,w64,0xfafffafa00000000,w84],[1,5,13,6,16,4,3,22,27,59,35,25,69,36,8,15,86,18,71]),([w10,0x0aff0a0a00000000,w46,w56,w64,w84],[13,1,5,6,3,4,16,22,27,59,35,25,69,36,8,15,86,18,71]),([w46,w64,w84,0xffdcffdc50505050,w107,w111],[17,5,3,4,6,33,21,11,43,1,91,22,182,31,29,45,237]),([w30,w46,w84,w103,w107,w111],[21,4,6,3,11,7,5,1,8,55,33,43,135,22,97,146,31,45,0]),([w36,w64,w84,w96,w97,w107],[5,6,12,53,4,24,33,43,1,3,127,105,22,155,0]),([w19,w46,w80,w84,w107,w111],[57,5,10,58,41,216,158,4,2,43,68,29,42,56,14]),([w46,w64,w96,w104,w107,w111],[8,23,10,90,7,4,5,44,1,62,49,48,31,2,56,392,0]),([w10,w49,w56,w64,w84,w96],[13,5,2,6,4,1,16,24,27,66,22,73,15,36,101,3,0]),([w46,w64,0xfdfcfdfc55005500,w84,w107,w111],[8,1,2,23,44,4,17,14,5,22,49,48,68,29,56]),([w32,w46,w64,w104,w107,w111],[5,4,90,8,1,23,44,17,2,62,3,32,22,49,48,56,294]),([w10,w45,w46,w64,w80,w84],[5,2,4,3,29,16,14,1,137,22,35,25,17,48,8,88,31]),([w36,w46,w64,w84,w103,w107],[3,4,6,1,21,11,33,53,7,46,55,31,45,43,22,5,0]),([w10,w46,w49,w64,w81,w84],[1,13,4,16,3,15,7,9,2,22,79,25,30,126,14,5]),([w46,w64,w65,w84,w109,w111],[8,26,1,25,4,60,32,20,66,22,6,3]),([w10,w46,w49,w64,w84,w98],[1,13,5,6,8,4,18,22,35,52,27,59,69,36,90,3,0]),([0xaaa8aaa8a0a0a0a0,w64,w84,w103,w107,w111],[3,4,6,17,21,11,1,62,91,117,8,55,33,31,29,45,568])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w22,w46,w64,w84,w97],[1,11,3,19,23,14,29,5,33,10,28,72,526,519,520])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w46,w64,w84,w104,w108,w111],[8,1,4,12,14,5,44,68,22,49,48,3,208,2,56,519,0]),([w14,w46,w64,w84,w104,w111],[1,4,5,14,8,44,2,17,22,49,68,56,62,48,3,31,520,0]),([w46,w64,w84,w103,w106,w107],[1,3,55,7,53,21,120,6,146,43,202,22,4,5,209,45]),([w46,w64,w84,w103,w110,w111],[17,3,4,174,21,1,11,68,43,5,201,33,31,45,519,0]),([w1,w46,w64,w84,w103,w111],[1,4,3,6,21,11,17,22,45,43,91,5,55,33,31,53,571,520]),([0x00030000ffff0000,w46,w64,w84,w100,w102],[1,4,53,12,11,14,8,3,17,22,107,40,5,55,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w7,w46,w56,w64,w67,w111],[3,1,41,10,6,13,5,4,17,71,18,31,69,36,15,86,27,59,11]),([w20,w46,w75,w84,w107,w111],[1,67,5,2,34,4,17,9,3,22,41,35,48,31,13]),([w46,w64,w84,w100,w102,0xfffffffcffff0000],[1,12,173,4,107,11,3,17,44,8,40,5,21,53])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BN (BL stop_G5x2) (BL stop_G5x3))) (BN (BN (BL stop_G5x4) (BL stop_G5x5)) (BN (BL stop_G5x6) (BL stop_G5x7)))) (BL [])) (BL stop_G5x8)) (BN (BL stop_G5x9) (BL stop_G5x10)))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x2_ok) (LL stop_B stop_W stop_I4 stop_G5x3_ok))) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x4_ok) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x8_ok)) (LN (LL stop_B stop_W stop_I4 stop_G5x9_ok) (LL stop_B stop_W stop_I4 stop_G5x10_ok)))
noncomputable def stop_G6x0 : List StP := [([w10,w56,w64,w79,w84,w96,w111],[13,2,4,5,12,1,16,6,11,27,42,10,15,80,36,8,40,84,83,9,3,73,281,0]),([w10,w46,w64,w79,w81,w84,w111],[13,10,16,7,3,11,9,2,4,15,1,25,132,17,30,5,6,14,290,0]),([w10,w46,w64,w79,w84,w98,w111],[13,10,7,18,6,2,4,5,1,9,11,52,51,17,8,149,15,3,78,254,0]),([0x05ff000005ff0000,w46,w56,w64,w79,w84,w111],[10,3,13,7,6,16,2,4,5,21,9,1,11,51,17,15,18,8]),([w10,w46,w56,w64,w71,w79,w111],[13,7,10,1,5,16,9,2,4,3,6,11,42,51,17,15,18,24,305]),([w10,w46,w56,w64,w84,w101,w111],[13,7,1,10,8,3,9,2,4,5,6,11,42,83,17,15,18,24,31,305]),([w7,w46,w56,w64,w82,w107,w111],[1,41,6,81,3,10,21,9,28,71,18,5,23,4,69,36,15,86,37,136,27,59,184,13,305]),([w7,w10,w46,w56,w64,w111],[3,4,99,7,41,9,87,6,2,38,10,16,13,11,39,63,47,20,26,252,305,0]),([w46,w56,w64,w76,w84,w109,w111],[1,8,7,26,25,4,54,60,2,32,66,15,52,29,6,3,320]),([0x00fafafa00fafafa,w46,w56,w64,w84,w107,w111],[81,7,1,28,21,4,9,2,5,6,3,10,15,18,31,13]),([w10,w46,w56,w60,w79,w84,w111],[13,7,1,16,10,5,9,2,4,3,11,25,51,17,15,18,6,8,48,24,0]),([w46,w56,w68,w79,w84,w107,w111],[5,16,9,7,11,2,13,3,24,1,51,17,89,18,6,4,186,35,32,330]),([w10,w46,w56,w64,w84,w87,w111],[1,8,13,2,6,24,12,7,10,4,16,42,30,3,73,0]),([w10,w17,w56,w64,w84,w96,w111],[13,2,6,4,8,16,10,24,12,27,42,80,5,83,17,30,1,36,3,73,0]),([w10,w17,w46,w64,w81,w84,w111],[13,4,3,16,7,2,9,10,30,79,25,17,15,1,85,8,88,14]),([w10,w17,w46,w64,w84,w98,w111],[13,6,4,18,7,2,10,8,24,1,52,17,5,57,3,78,254,0]),([w30,w36,w64,w84,w98,w107,w111],[11,1,57,17,61,18,7,20,37,8,36,153,128,183,91,9,85,48,3,127,59,352,0]),([w31,w46,w56,w64,w84,w107,w111],[17,2,5,16,11,13,6,3,7,24,19,4,15,18,32,253]),([w10,w46,w64,w81,w84,w96,w111],[13,4,15,2,12,16,9,7,10,30,14,79,42,83,1,5,88,3,249,393,0]),([w10,w46,w64,w96,w98,w107,w111],[24,7,5,9,13,2,62,18,34,70,4,1,214,233,15,179,6,270]),([w10,w46,w56,w64,w96,w100,w111],[4,13,6,2,12,3,11,40,16,10,27,80,101,1,83,144,71,5,249,393]),([w10,w19,w46,w56,w64,w84,w111],[13,1,7,6,3,4,16,12,2,10,24,93,42,5,18,0]),([w10,w46,w56,w64,w66,w84,w111],[1,13,7,10,12,3,5,2,4,6,9,11,25,15,18,8,112,16,31,305]),([w3,w5,w10,w46,w56,w64,w111],[10,2,9,11,3,41,7,13,6,16,99,1,112,92,71,5,51,82,305]),([w9,w36,w46,w64,w84,w107,w111],[15,4,33,2,21,7,16,20,14,100,1,3,53,17,9,22,61,49]),([w20,w36,w46,w64,w84,w107,w111],[37,4,44,2,5,24,7,20,1,13,15,17,9,70,22,61,294]),([w9,w10,w46,w64,w84,w111],[12,8,14,6,1,4,2,15,11,16,7,19,10,20,3,25,33,246,454,511,0]),([w46,w68,w81,w84,w107,w111],[1,3,12,16,79,7,9,14,76,15,2,371,497,362,0]),([w46,w64,w68,w81,w84,w107,w111],[17,11,16,3,9,14,1,2,7,15,24,79,126,115,497,496]),([w46,w69,w81,w84,w107,w111],[12,4,3,126,14,23,19,7,2,30,10,11,15,76,512,234]),([w46,w64,w69,w81,w84,w107,w111],[17,4,21,14,6,3,11,12,1,2,22,15,26,510]),([w5,w10,w46,w64,w98,w111],[11,1,6,19,13,2,18,82,7,10,47,20,5,72,149,41,158,396,543,270,329,0]),([w10,w20,w46,w64,w84,w107,w111],[1,13,19,6,3,2,5,7,24,37,4,15,62,41,178,31,329,548]),([w13,w20,w46,w64,w84,w107,w111],[1,4,2,5,17,37,26,20,3,14,44,9,15,27,70,22,35,169,294]),([w46,w53,w64,w84,w98,w107,w111],[8,11,9,5,18,7,10,6,2,13,37,1,70,200,3,78,445,237]),([w46,w55,w64,w84,w98,w107,w111],[8,4,6,5,13,18,34,7,10,2,1,49,3,78,445,237]),([w46,w50,w64,w84,w98,w107,w111],[8,10,9,5,18,7,34,2,13,6,1,22,19,4,49,3,78,293,310,424,271]),([w46,w64,w68,w84,w98,w107,w111],[17,11,9,1,18,2,24,7,13,6,62,89,5,161,35,37,4,3,106,78,362,544,496]),([w46,w56,w68,w84,w100,w107,w111],[1,8,11,2,6,13,3,17,24,12,89,30,18,111,40,4,16,32,31,35,362]),([w10,w46,w47,w56,w64,w84,w111],[13,8,7,1,10,16,5,9,2,4,6,11,25,17,92,3,15,73,305,0]),([w10,w46,w56,w64,w77,w84,w111],[5,13,2,4,16,3,7,9,10,8,35,25,1,15,18,14,48]),([w46,w56,w64,0xf0fff0f000ff0000,w84,w111],[1,173,11,3,13,7,2,8,60,16,38,87,10,47,39,225,44,20,246,610]),([w10,w46,w56,w64,0xfaaafafafaaafafa,w84,w111],[24,13,7,6,16,10,5,2,4,3,25,17,15,18,315,422])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w29,w64,w79,w84,w96,w107,w111],[20,5,12,2,29,16,1,10,23,26,60,80,6,8,40,84,147,43,50,3,280]),([w29,w46,w64,w84,w101,w107,w111],[10,1,2,29,26,16,3,7,53,8,4,6,17,24,49,21,42]),([w29,w46,w64,w84,w91,w107,w111],[12,26,20,8,11,44,17,3,29,2,50,6,22,105,21,32,343,237]),([w29,w46,w64,w96,w100,w107,w111],[20,2,29,12,3,33,16,10,40,23,44,80,6,1,43,53,110,5,145,238]),([w46,w56,w64,w84,w94,w109,w111],[1,8,7,12,26,25,2,6,4,54,15,52,29,32,3,95,13,407]),([w29,w46,w64,w70,w84,w107,w111],[1,16,20,3,11,17,2,29,50,60,8,33,6,22,5,42,343,237]),([0x2233223300000000,w46,w51,w64,w84,w107],[1,5,3,4,16,7,29,19,65,28,2,26,20,21,60,10,50,11,6,299,426,427,0]),([w29,w46,w51,w64,w84,w107],[5,4,3,1,53,28,50,7,19,21,2,26,16,20,10,11,430,299,427]),([w29,w32,w46,w64,w100,w107,w111],[4,1,40,33,23,3,16,44,60,20,6,12,21,32,17,22,5,145]),([w10,w13,w45,w46,w56,w64,w84],[5,2,4,9,1,14,3,54,6,8,27,35,25,46,31,17,65,26,73,36,15,18,483,0]),([w46,w64,w84,0xff03ff0300000000,w107,w111],[12,33,20,29,3,5,10,16,1,53,7,11,23,2,19,28,6,14,454,508,505]),([w46,w64,w80,w83,w84,w107],[12,8,19,6,53,14,3,11,23,5,10,58,74,28,31,109,526,294,476,517]),([w46,w63,w64,w84,w97,w107],[60,72,23,19,6,8,29,53,28,75,55,526,460,517,558,0]),([w29,w46,w64,w73,w84,w107,w111],[26,16,21,4,7,29,2,24,53,10,5,6,1,40]),([w29,w33,w46,w64,w84,w107,w111],[26,16,4,3,8,2,29,7,11,53,50,6,1,22,97,42,343,237]),([w29,w46,w47,w64,w84,w107,w111],[26,16,21,8,10,1,2,7,29,53,4,6,17,49]),([w29,w46,w52,w64,w84,w107,w111],[26,16,10,3,2,29,7,53,24,4,5,6,1,42]),([w46,w64,w84,w100,w102,w107],[1,6,11,14,3,19,8,77,10,64,12,40,5,33,28,21,526,517,588,591,451,0]),([w15,w23,w46,w64,w84,w109,w111],[1,12,25,4,98,20,8,5,58,29,6,75,3,612,0]),([w10,w27,w46,w50,w64,w84,w111],[24,13,8,19,2,16,3,6,7,59,5,42,625,624,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([0x005f0000005f0000,w46,w56,w64,w92,w111],[40,2,10,14,9,24,7,12,19,47,3,131,39,25,251,246,248]),([w10,w46,w56,w64,w92,w111],[40,2,10,14,9,24,7,12,19,47,3,131,39,25,251,246,252]),([w10,w39,w46,w56,w64,w84],[5,2,10,14,9,16,7,39,1,19,47,24,38,25,251,246,264]),([w41,w46,w56,w64,w84,w111],[10,8,89,14,2,24,9,7,16,17,47,124,39,25,251,246,272]),([w56,w64,w79,w84,w96,w109,w111],[2,6,5,12,1,4,42,13,51,10,15,80,94,36,27,8,84,9,66,25,16,14,285]),([w3,w10,w56,w64,w79,w84,w111],[9,2,10,51,13,3,4,5,12,6,1,36,17,16,27,11,25,15,80,18,8,31,254]),([w46,w64,w79,w81,w84,w109,w111],[9,7,42,10,14,2,15,25,4,133,132,1,17,30,5,6,52,3,13]),([w46,w64,w79,w84,w98,w109,w111],[9,10,7,94,1,5,2,6,52,4,64,13,51,17,8,25,18,148]),([w46,w56,w64,w84,w101,w109,w111],[7,6,1,8,12,2,5,9,4,42,10,17,15,94,24,25,3,95,13]),([w7,w46,w56,w64,w84,w109,w111],[12,7,1,8,9,5,2,6,4,10,25,42,15,52,14,13,305]),([w7,w10,w46,w56,w64,w84,w111],[12,7,8,9,4,1,2,5,6,10,14,3,11,25,15,305,0]),([w7,w10,w46,w56,w64,w107,w111],[3,1,41,6,13,2,7,63,21,5,17,178,31,186,4,15,49,204,252]),([w7,w10,w46,w56,w64,w79,w111],[10,13,7,3,9,2,4,5,16,6,1,11,51,99,15,41,315]),([w10,w46,w56,w64,w76,w84,w111],[1,5,7,4,16,3,54,60,2,26,35,25,8,15,18,29,6,321]),([w46,w56,w64,w84,w86,w107,w111],[1,8,4,2,6,14,12,7,5,100,20,22,15,50,49,3,293,0]),([w10,w46,w56,w64,w72,w84,w111],[1,24,13,7,19,16,6,5,2,3,10,25,15,18,315,252]),([w36,w56,w64,w84,w91,w107,w111],[2,57,20,12,104,3,1,11,17,61,8,128,9,85,18,36,27,48,21,32]),([w10,w30,w45,w56,w64,w84,w111],[11,3,16,6,26,9,17,1,4,12,117,27,59,25,45,60,36,69,8,57,61,85,121,18,71]),([w30,w46,w56,w68,w84,w107,w111],[2,3,11,9,16,12,5,24,13,6,1,8,35,91,57,154,15,18,111,4,32,362]),([w10,w45,w56,w64,w84,w96,w111],[5,2,4,6,54,16,24,12,1,27,66,80,26,83,17,13,15,36,29,101,3,46,0]),([w36,w64,w84,w96,w98,w107,w111],[5,20,33,1,12,13,2,70,7,4,24,62,9,18,43,127,22,61,385,0]),([w46,w64,w81,w84,w96,w109,w111],[9,30,2,4,14,15,7,10,42,12,66,1,13,5,88,94,25,16,326,0]),([w10,w46,w64,w96,w98,w111],[4,5,2,13,6,24,7,62,18,10,11,20,72,1,393,270,254,396,0]),([w46,w56,w64,w96,w100,w109,w111],[2,4,9,12,32,8,42,13,6,10,11,80,51,1,66,30,224,94,27,151,5,400]),([w19,w23,w46,w56,w84,w107,w111],[5,57,10,2,16,12,20,41,75,24,15,141,9,121,82,27,167,42,261,388]),([w19,w46,w56,w64,w84,w109,w111],[1,7,12,9,32,4,42,2,13,24,10,6,5,94,93,3,0]),([w10,w43,w56,w64,w84,w96,w111],[5,13,2,6,7,24,16,4,10,66,19,97,12,8,83,1,15,3,73,0]),([w10,w46,w56,w64,w84,w94,w111],[1,5,7,4,3,12,54,16,2,26,35,25,15,18,6,29,13]),([w3,w10,w46,w64,w81,w84,w111],[9,4,30,7,15,14,2,10,13,3,1,16,79,25,12,92,5,88,0]),([w46,w48,w64,w81,w84,w111],[23,1,12,3,4,9,116,7,14,10,30,15,2,11,5,6,371,290,424]),([w10,w46,w56,w64,w78,w84,w111],[1,9,2,4,16,26,7,6,11,3,22,25,45,84,17,46,18,5,469,254,0]),([w10,w46,w56,w64,w84,w95,w111],[1,5,2,6,14,4,8,12,7,54,35,15,16,29,3,407,0]),([w45,w46,w64,w80,w84,w107],[2,16,5,4,58,14,44,1,54,6,17,48,11,478,294,477,378,0]),([w10,w45,w46,w64,w81,w84,w111],[4,3,16,15,7,54,2,9,30,79,25,17,13,46,1,5,88,249,0]),([w10,w45,w46,w64,w84,w98,w111],[5,4,7,18,54,2,26,8,9,1,35,52,17,13,46,3,78,6,254,0]),([w9,w23,w46,w64,w84,w107,w111],[12,4,1,2,21,16,15,20,6,8,3,27,33,9,22,49,115,294]),([w9,w46,w64,w84,w109,w111],[12,1,8,14,15,6,4,7,25,2,11,13,10,20,52,42,33,16,98,246,454,511,0]),([w9,w10,w46,w64,w84,w107,w111],[15,14,1,9,2,7,19,16,8,3,4,99,55,511,390,0]),([w9,w13,w46,w64,w84,w107,w111],[12,15,4,2,1,14,20,8,17,21,3,27,16,9,22,49,55,109,294,512,0]),([0x00fcfcfc00fcfcfc,w46,w64,w84,w107,w111],[21,1,28,12,4,3,14,6,7,15,2,23,10,11,371,267,511]),([w10,w43,w46,w64,w81,w84,w111],[13,15,7,3,16,2,9,30,4,10,19,97,79,25,1,5,88,14]),([w10,w46,w60,w81,w84,w111],[1,13,12,2,3,16,4,30,15,7,14,10,9,79,47,25,5,371,246,533]),([w5,w10,w46,w64,w98,w107,w111],[1,19,6,13,7,18,82,2,37,5,179,161,4,41,49,205,270,329]),([w20,w23,w46,w64,w84,w107,w111],[1,37,4,17,2,3,6,20,5,15,27,26,9,70,22,35,75,31,294,550]),([w20,w46,w64,w84,w109,w111],[1,12,6,13,32,94,4,7,24,5,2,10,11,20,15,3,445,347,548,0]),([w10,w20,w46,w64,w84,w111],[1,13,19,3,6,4,2,5,24,7,10,11,20,44,52,15,62,41,445,548,276,329,396,0]),([w46,w64,w74,w84,w98,w107,w111],[8,4,9,5,18,7,34,2,13,10,6,1,49,3,78]),([w46,w64,w84,w88,w98,w107,w111],[8,1,11,12,9,5,6,14,2,7,37,89,93,18,21,4,257,346]),([w46,w64,w90,w98,w107,w111],[1,11,8,18,19,6,90,7,2,5,34,10,47,28,550,234]),([w46,w64,w84,w90,w98,w107,w111],[8,1,4,6,14,5,17,2,20,62,183,22,49,18,16,27,510,0]),([w10,w43,w46,w64,w84,w98,w111],[5,13,6,8,7,2,18,4,19,10,97,35,52,1,3,78,270,395,0]),([w56,w64,0xfaaa0000faaa0000,w73,w84,w107,w111],[5,2,21,6,74,4,1,140,23,17,13,15,37,27,19,10,22,16,458,280]),([w46,w47,w56,w64,w84,w109,w111],[8,9,7,5,14,10,42,2,25,4,17,6,15,52,16,13]),([w5,w46,w56,w68,w84,w107,w111],[17,2,11,9,1,16,8,24,6,13,5,3,35,99,89,30,161,111,41,4,160,73,362]),([0x00af00aa00af00aa,w46,w56,w64,w84,w107,w111],[12,2,8,11,6,19,13,5,10,3,21,15,18,114,32,31,234,237]),([w46,w56,w64,w77,w84,w109,w111],[2,8,13,5,60,42,10,7,9,25,4,14,1,15,52,48,3]),([w46,w56,w64,w84,0xff0fff00ffffff00,w111],[1,14,11,7,8,12,2,13,38,25,87,10,138,47,42,9,3,246,606,253]),([0x0f0f0f00ffffff00,w46,w56,w64,w84,w111],[1,11,14,2,44,12,5,7,13,138,10,47,8,87,38,9,42,246,608]),([w10,w15,w23,w46,w64,w84,w111],[1,12,4,3,16,20,5,22,35,25,58,29,6,75,613,0]),([w10,w46,w49,w50,w56,w64,w84],[24,7,13,16,3,6,5,2,8,22,10,19,4,42,1,15,18,277,626,0]),([w10,w46,w56,w64,0xfaf0fafafaf0fafa,w84,w111],[1,13,7,19,16,4,11,3,6,2,9,25,5,15,18,8,315,596]),([w10,w24,w46,w56,w64,w84],[1,11,6,13,19,3,2,5,7,16,24,20,10,47,38,39,25,246,587,630,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w7,w29,w46,w64,w84,w107,w111],[12,8,4,1,26,7,29,2,10,100,53,21,3,6,49,0]),([w18,w29,w46,w64,w96,w107,w111],[20,12,2,29,26,10,23,24,16,53,5,43,40,21,80,3,44,6,1]),([w19,w29,w46,w64,w84,w107,w111],[1,3,4,12,16,7,29,2,10,53,24,5,23,6,93,167,388]),([w46,w64,w80,w84,w109,w111],[8,17,7,14,25,4,5,12,32,58,1,2,20,42,10,11,29,3,523,433,478,346,347,524,477,0]),([w10,w46,w64,w80,w84,w111],[1,3,19,5,4,7,16,14,8,44,11,2,12,10,25,56,29,371,525,524,276,477,0]),([w46,w64,w65,w84,w107,w111],[60,26,44,20,23,28,19,7,29,14,2,12,10,11,6,294,547,539,0]),([w46,w64,w84,w97,w109,w111],[8,17,4,6,25,5,7,1,12,2,10,11,42,106,33,3,29,445,559,560,526,0]),([w10,w46,w64,w84,w97,w111],[1,5,19,3,4,33,2,6,72,7,24,20,10,11,25,62,29,445,562,560,558,526,0]),([w29,w64,w73,w84,w107,w111],[5,1,21,4,16,24,12,2,29,65,7,20,51,10,19,6,298,299,280]),([w25,w29,w46,w64,w84,w107],[29,2,1,5,3,4,16,12,65,28,26,20,7,10,21,19,6,298,299,575]),([0x0333033300000000,w25,w46,w64,w84,w107],[1,5,3,4,16,12,7,29,65,28,26,2,20,10,21,50,19,11,6,299,575,298]),([w46,w49,w56,w64,w84,w107],[2,5,16,14,1,19,8,3,4,6,9,11,485,293,626,286])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w39,w46,w64,w84,w98,w107],[5,10,28,34,1,9,2,18,12,6,7,47,13,19,3,244,246,263]),([w56,w64,w76,w84,w96,w107,w111],[5,2,4,12,9,43,1,16,26,15,80,70,36,27,101,84,49,17,118,6,3,22,171,45,283]),([w29,w46,w64,w79,w84,w109,w111],[2,29,32,10,25,1,26,7,53,4,64,6,51,17,42,8,3]),([w10,w29,w46,w64,w79,w84,w111],[4,16,2,29,3,7,10,26,50,1,20,11,25,60,5,6,51,17,8,299,0]),([w46,w56,w64,w84,0xfffafffaff00ff00,w107,w111],[1,8,4,2,14,9,12,7,5,54,16,15,72,49,55,3,32]),([w10,w46,w56,w64,0xfafffafafafffafa,w84,w111],[13,2,1,5,16,6,11,3,10,114,4,42,36,51,17,15,18,8,315,276,252,277,0]),([w45,w56,w64,w84,w91,w107,w111],[2,26,4,8,12,6,17,3,1,11,117,61,85,18,36,27,29,21,32,31,46,45]),([w13,w30,w45,w56,w64,w84,w107],[4,6,3,17,9,21,11,104,26,1,31,45,60,36,69,8,57,117,85,121,18,71,27,59]),([w10,w30,w36,w56,w64,w84,w111],[1,57,11,3,20,17,61,16,12,104,27,59,25,36,69,8,153,128,9,85,121,18,71,48,355]),([w29,w30,w46,w64,w84,w109,w111],[2,29,32,20,25,11,12,50,26,91,5,6,1,8,57,134,97,105,3,358,347]),([w10,w29,w30,w46,w64,w84,w111],[4,16,3,2,29,11,12,50,20,26,22,25,91,5,6,1,8,57,105,359,276]),([w56,w64,w78,w84,w96,w107,w111],[2,4,6,26,12,43,1,16,9,11,80,70,36,27,5,84,3,22,46,45,376,0]),([w45,w64,w81,w84,w96,w107,w111],[4,15,2,43,9,7,16,1,12,17,118,13,5,143,123,88,70,3,22,46,45,317,0]),([w45,w64,w84,w96,w98,w107,w111],[5,4,7,9,70,2,24,12,1,26,17,118,13,122,15,18,43,22,46,6,45,254,381,0]),([w45,w56,w64,w96,w100,w107,w111],[2,4,101,43,1,16,6,12,9,80,17,118,13,143,36,70,27,110,5,187,22,46,45,383,0]),([w13,w45,w56,w64,w84,w96,w107],[4,2,26,9,104,1,43,24,6,16,46,45,219,73,17,155,15,70,36,27,101,3,22,384,0]),([w29,w46,w64,w84,w96,w109,w111],[26,8,2,29,7,53,4,10,42,24,12,6,66,1,25,16,65,398]),([w10,w29,w46,w64,w84,w96,w111],[5,24,4,2,29,7,53,10,16,42,12,6,8,83,1,3,129,393]),([w46,w56,w64,w84,0xfffafffaf0f0f0f0,w107,w111],[1,3,4,9,2,26,7,6,21,11,84,43,17,22,46,58,18,5,31,45,414]),([w46,w56,w64,w84,0xfffafff0fffafff0,w107,w111],[1,4,2,6,13,3,17,11,8,43,22,30,18,27,40,5,21,42,31,237,234]),([0x00fa00f000fa00f0,w46,w56,w64,w84,w107,w111],[17,2,8,4,9,1,21,6,11,16,5,3,22,30,37,27,41,13,237,234,330]),([w46,w64,w81,w84,w93,w107,w111],[12,4,1,9,14,30,2,15,23,22,5,123,88,34,27,3,10,237,447,291,346]),([w18,w46,w56,w64,w93,w107,w111],[1,4,14,9,5,12,3,23,34,168,8,21,69,36,22,15,86,18,71,27,59,41,35,48,32,253]),([0x0f0a0f000f0a0f00,w46,w56,w64,w84,w107,w111],[1,2,3,4,9,12,23,14,5,8,10,36,22,15,18,27,35,48,450,237]),([w46,w78,w81,w84,w107,w111],[16,15,2,229,58,20,9,23,1,11,6,48,339,293,289,317,0]),([w46,w64,w78,w81,w84,w107,w111],[1,3,4,9,21,11,7,6,2,43,22,46,15,26,31,45,317,0]),([w46,w64,w78,w84,w98,w107,w111],[1,4,9,26,18,2,37,6,7,11,84,17,70,22,46,5,3,78,45,414,466]),([w46,w56,w78,w84,w100,w107,w111],[1,8,4,9,2,3,26,6,11,36,102,84,22,46,113,18,27,40,21,32,31,45,466,331,0]),([w46,w56,w64,w84,0xfffafffafff0fff0,w107,w111],[1,4,9,7,14,8,3,2,11,102,83,17,22,30,18,6,40,5,21,32,261]),([w6,w46,w56,w64,w84,w107,w111],[12,7,8,4,9,1,26,2,14,11,6,21,3,22,30,37,0]),([w13,w46,w56,w64,w78,w84,w107],[1,4,2,9,3,6,21,11,26,14,46,31,45,84,43,22,293,470]),([w46,w64,w81,w84,w95,w107,w111],[12,4,1,9,14,30,2,15,7,54,16,5,123,88,3,471,339]),([w18,w46,w56,w64,w95,w107,w111],[1,2,4,9,12,14,5,3,16,8,21,36,22,15,71,27,41,35,165,32,471,474]),([0x0f0a0f0a0f000f00,w46,w56,w64,w84,w107,w111],[1,7,3,4,9,12,16,2,54,14,5,8,15,18,35,6,32]),([w45,w56,w64,w73,w84,w107,w111],[7,5,21,4,16,54,2,24,6,26,17,13,15,37,29,40,46,1]),([w45,w52,w56,w64,w84,w107,w111],[2,26,3,4,16,1,5,9,12,17,80,118,13,36,8,22,46,15,18,27,6,193,66,45]),([w10,w46,w50,w64,w81,w84,w111],[13,15,7,16,3,10,19,30,2,9,22,4,42,1,5,88,14,276,531,0]),([w10,w46,w50,w64,w84,w98,w111],[24,13,8,19,7,18,6,2,22,10,4,5,94,1,3,78,270,395,561,562,0]),([w29,w46,w64,w84,w100,w109,w111],[1,12,2,65,20,11,29,8,33,32,17,106,6,151,5,25,3,358,347]),([w10,w29,w46,w64,w84,w100,w111],[1,4,2,29,12,11,50,3,20,8,44,17,22,32,33,6,40,5,16,359,276]),([w56,w64,0xfaaafaaa00000000,w73,w84,w107,w111],[5,7,21,4,16,54,2,24,6,26,15,37,29,40,17,13,46,1]),([w5,w10,w46,w56,w68,w84,w111],[1,2,9,17,11,16,24,13,8,6,35,5,3,89,111,4,160,99,30,41,73,362,0]),([w5,w10,w13,w46,w56,w64,w111],[11,1,17,2,20,3,41,16,73,71,5,157,22,27,142,9,82,129,55,599,543]),([w10,w46,w55,w56,w64,w84,w111],[5,13,2,6,3,4,16,10,8,27,35,25,1,12,91,15,18,329,276]),([w13,w46,w64,0xf0f3f0f3f0f0f0f0,w84,w107,w111],[1,4,17,26,2,20,3,21,14,44,29,43,22,11,109,294])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w10,w41,w46,w56,w64,w84,w111],[17,2,8,13,24,6,7,3,19,4,51,83,30,18,31,272,273]),([w10,w46,w56,w68,w79,w84,w111],[9,2,1,24,13,16,7,3,11,5,89,4,35,32,51,17,18,6,253,0]),([w46,w56,w64,w72,w84,w107,w111],[1,5,3,19,7,6,4,13,21,2,24,43,15,18,10,31,253]),([w30,w45,w64,w84,w98,w107,w111],[11,18,7,6,57,1,17,37,4,26,60,8,36,46,62,91,117,61,85,3,78,59,29,45]),([w30,w36,w56,w64,w84,w109,w111],[1,57,17,61,32,11,25,12,104,4,36,69,8,153,128,9,85,121,52,166,27,59,48,3,354]),([w10,w31,w46,w56,w64,w84,w111],[19,5,9,2,24,16,13,7,3,17,4,32,15,18,6]),([w37,w46,w64,w81,w84,w111],[21,1,12,4,76,3,13,7,15,6,14,10,11,2,16,5,371,290,370]),([w18,w45,w56,w64,w96,w107,w111],[2,4,26,6,43,24,16,1,12,70,101,21,80,5,17,118,13,15,36,27,29,22,46,45]),([w10,w13,w46,w56,w64,w96,w111],[4,5,2,24,12,3,20,16,73,10,27,83,9,80,1,15,71,129,157,393,410,0]),([w46,w64,w84,w93,w98,w107,w111],[8,1,4,12,9,5,14,2,6,22,49,23,94,27,257,346]),([w46,w56,w64,w93,w100,w107,w111],[1,4,3,6,13,8,23,12,11,69,36,43,22,30,113,18,71,34,168,27,59,40,5,32,31,248]),([0x5454fcfc5454fcfc,w46,w64,w84,w107,w111],[67,21,81,14,6,1,7,4,58,16,15,2,10,20,451,447,452]),([0x5544ffcc5544ffcc,w46,w64,w84,w107,w111],[23,6,63,5,14,28,72,7,4,12,1,2,26,10,11,20,451,445]),([w5,w46,w56,w78,w84,w107,w111],[1,2,11,6,8,21,26,16,9,4,84,5,3,36,102,22,46,113,37,27,45,466]),([w46,w64,w95,w98,w107,w111],[8,62,18,7,4,9,1,54,5,2,90,34,6,11,230,28,26,72,47,471,381,0]),([w46,w64,w84,w95,w98,w107,w111],[8,1,4,12,9,5,14,7,2,54,6,49,18,16,245,0]),([w46,w56,w64,w95,w100,w107,w111],[1,4,3,2,6,8,16,14,12,9,11,36,83,22,30,71,27,40,5,32,471,473]),([w9,w45,w46,w64,w84,w107,w111],[15,4,7,21,16,54,2,8,9,3,17,13,46,1,49,55,294,390,0]),([w20,w45,w46,w64,w84,w107,w111],[37,4,7,5,54,2,24,3,6,26,1,15,29,17,13,70,46,31,479,0]),([w46,w56,w64,0xfaaafaaaf000f000,w84,w107,w111],[1,24,21,4,9,7,16,2,26,54,6,17,46,15,37,40,13,280,480]),([w33,w45,w56,w64,w84,w107,w111],[57,3,11,7,16,1,6,2,26,4,60,36,8,46,117,17,61,85,18,29,134,45]),([w46,0xaafaaafa00f000f0,w56,w64,w84,w107,w111],[1,8,21,4,9,7,26,16,2,11,6,17,22,46,30,37,45,261]),([w46,0xafaaafaa0f000f00,w56,w64,w84,w107,w111],[1,4,7,5,3,9,14,12,2,26,16,54,15,18,35,32]),([w23,w46,w64,w80,w84,w107],[17,16,20,6,8,2,44,5,14,10,11,21,1,12,19,28,48,74,294,476,295,477,0]),([w23,w46,w64,w81,w84,w109,w111],[1,12,2,25,4,98,20,30,15,6,58,9,5,115,52,27,3,503,0]),([w10,w23,w46,w64,w81,w84,w111],[1,12,4,3,16,2,20,15,6,22,79,27,25,58,9,5,115,504,0]),([w13,w46,w64,w81,w84,w109,w111],[1,12,15,2,4,20,30,14,17,25,32,9,5,88,52,27,65,3,108,512,347,0]),([w10,w46,w64,w68,w81,w84,w111],[1,9,14,2,3,16,7,17,11,89,79,4,32,15,24,126,115,249]),([w10,w13,w46,w64,w81,w84,w111],[1,4,15,2,12,20,14,3,17,22,79,27,25,16,9,5,82,88,65,73,512,276,0]),([w23,w46,w64,w84,w98,w109,w111],[1,2,4,17,52,20,8,5,6,26,9,139,22,75,25,18,148,27,50,445,347,0]),([w10,w23,w46,w64,w84,w98,w111],[1,4,17,18,2,20,5,6,22,35,52,27,26,9,62,82,15,75,3,78,50,445,276,0]),([w10,w46,w64,w68,w84,w98,w111],[1,9,2,24,13,18,7,17,11,6,89,35,4,106,62,5,3,78,362,563,270,0]),([w13,w46,w64,w84,w97,w107],[14,8,12,4,3,23,1,7,10,11,5,19,28,31,55,332,294,0]),([w5,w10,w29,w46,w64,w84,w111],[17,4,2,29,1,11,50,16,20,33,5,3,22,25,60,8,6,99,41,129,543,359]),([w13,w46,w56,w64,w100,w109,w111],[1,2,3,17,20,32,14,8,25,106,95,22,30,52,18,65,5,55,108,326]),([w0,w46,w56,w64,w84,w109,w111],[1,2,4,17,25,5,20,6,8,26,98,9,66,22,15,52,27,50,75,3,95,346,347]),([w10,w46,w56,w68,w84,w100,w111],[1,9,2,24,8,11,12,3,13,17,6,89,111,4,32,35,30,18,40,16,31,362]),([w0,w10,w46,w56,w64,w84,w111],[1,2,4,17,5,3,20,6,26,16,9,22,27,35,25,12,15,18,50,41,75,31,329,276]),([w46,w56,w64,w84,w89,w109,w111],[1,8,2,25,4,17,6,33,98,20,5,66,22,15,52,27,50,3,9,346,347]),([w10,w46,w56,w64,w84,w89,w111],[1,5,2,4,3,17,16,20,33,22,27,35,25,15,18,6,50,9,329,276]),([w46,w55,w56,w64,w84,w109,w111],[2,5,13,8,6,25,4,42,10,1,12,91,15,52,27,3,95,346,347]),([w46,w56,w64,w84,w90,w109,w111],[1,8,2,12,6,5,14,4,20,36,15,98,27,50,25,16,346,347,0]),([w10,w46,w56,w64,w84,w90,w111],[1,5,2,6,14,4,8,17,20,16,22,27,35,98,99,15,50,3,329,276,0]),([w13,w23,w46,w56,w64,w84,w109],[1,2,6,5,14,4,17,25,20,8,50,75,95,65,55,108,66,22,15,52,27,3,614]),([w10,w13,w23,w46,w56,w64,w84],[1,2,4,5,14,6,17,3,20,22,27,35,25,50,75,31,65,55,73,12,15,18,41,615])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w46,w64,w92,0xffecffecffecffec,w107,w111],[40,10,24,34,17,2,9,18,7,13,6,47,19,3,244,246,242]),([w46,w64,w92,w98,w107,w111],[130,10,24,34,17,2,9,18,7,13,6,47,19,3,244,246,242]),([0x5f4c5f4c5f4c5f4c,w46,w64,w84,w107,w111],[5,10,28,34,1,2,6,14,18,7,12,47,3,19,244,246,255]),([w64,w79,w84,w96,w98,w107,w111],[4,9,5,12,1,7,34,2,6,10,13,8,130,84,15,147,70,18,23,90,280,0]),([w3,w64,w79,w81,w84,w107,w111],[10,9,7,21,3,1,14,2,132,4,15,17,23,46,30,5,188,6]),([w3,w64,w79,w84,w98,w107,w111],[10,9,51,7,5,2,13,4,37,18,6,17,34,8,147,3,78]),([w7,w46,w64,w81,w84,w107,w111],[12,4,1,9,30,7,15,14,2,10,6,21,3,5,123,37,0]),([w9,w46,w64,w79,w84,w107,w111],[14,10,9,7,23,2,15,21,4,64,1,3,51,17,8,96,6,16]),([w20,w46,w64,w79,w84,w107,w111],[37,6,10,2,3,13,7,4,1,5,9,15,228,17,34,24,11,31]),([w46,w64,w84,w98,w101,w107,w111],[10,9,8,1,7,5,2,6,18,4,13,70,17,24,49,3,37,94,78]),([w7,w46,w64,w84,w98,w107,w111],[12,8,4,1,9,5,6,7,2,10,14,18,49,21,52,0]),([w7,w46,w56,w64,w100,w107,w111],[3,1,10,6,13,8,21,11,17,71,18,40,4,31,69,36,102,135,30,113,37,136,27,59,5,234]),([w7,w18,w46,w56,w64,w107,w111],[1,10,6,14,3,41,12,21,4,9,23,71,18,5,37,136,8,69,36,15,86,27,59,11,0]),([w16,w46,w56,w64,w84,w109,w111],[2,25,4,8,1,6,7,98,20,5,17,33,9,66,22,46,15,52,50,75,3]),([w10,w16,w46,w56,w64,w84,w111],[2,4,3,1,5,6,7,20,16,22,35,25,17,33,9,8,46,15,18,50,75,254,0]),([w46,w56,w79,w84,w99,w107,w111],[23,5,10,9,2,1,33,3,6,4,13,36,17,51,223,18,15,27,21,31,96,331]),([0x00fa00fafafafafa,w46,w56,w64,w84,w107,w111],[12,7,33,21,4,9,1,2,5,3,10,6,15,18,96,31,13]),([w46,w64,w84,w87,w98,w107,w111],[8,1,10,12,24,9,7,4,2,13,34,18,23,90,6,0]),([w17,w64,w84,w96,w98,w107,w111],[10,9,7,24,8,12,2,13,34,4,5,70,17,18,23,90,6,0]),([w17,w18,w46,w81,w84,w107,w111],[2,10,13,15,85,30,82,9,14,7,4,17,207,41,159,279,236]),([w9,w17,w46,w64,w84,w107,w111],[14,4,9,7,21,2,8,16,10,3,17,15,1,85,41,49,55,236]),([w17,w20,w46,w64,w84,w107,w111],[3,4,9,34,7,2,13,10,6,24,17,5,8,1,57,93,31]),([w10,0x0aff0a0a0aff0a0a,w46,w56,w64,w84,w111],[1,24,13,2,19,8,3,16,6,4,10,114,42,30,18,329,276,277,0]),([w46,w54,w56,w64,w84,w109,w111],[1,2,5,25,4,17,26,98,20,8,66,22,9,15,52,27,6,50,3,346,347]),([w10,w46,w54,w56,w64,w84,w111],[1,5,2,4,3,17,16,20,26,22,27,35,25,9,15,18,6,50,329,276]),([w46,0xaf8caf8caf8caf8c,w64,w84,w107,w111],[1,6,14,11,3,19,34,7,2,24,38,10,47,20,44,246,294]),([w10,w30,w46,w56,w68,w84,w111],[9,2,17,3,16,11,13,24,5,6,35,154,111,4,32,1,8,12,57,15,18,362]),([0x54fc54fc54fc54fc,w46,w64,w84,w107,w111],[23,10,64,3,12,11,1,14,6,7,2,15,76,19,338,290,234]),([w36,w56,w64,w84,w96,w109,w111],[2,33,12,104,5,1,13,4,66,80,227,20,9,15,139,36,27,24,25,16,22,61,386]),([w10,w36,w56,w64,w84,w96,w111],[5,2,4,1,12,104,33,16,20,24,13,27,66,22,80,83,9,15,36,3,61,387,0]),([w19,w46,w81,w84,w107,w111],[85,30,7,82,4,9,14,23,12,2,10,15,76,58,231,47,16,20,388,0]),([w9,w46,w64,w84,w96,w107,w111],[15,14,10,9,2,7,8,4,23,12,34,43,1,49,55,21,16,390,0]),([w46,w64,w96,w98,w100,w107,w111],[7,10,9,11,8,34,2,13,6,130,18,1,70,12,203,5,23,238,0]),([w19,w46,w64,w84,w98,w107,w111],[1,4,12,9,18,7,34,2,10,13,24,6,5,93,3,78,388]),([w20,w46,w64,w84,w96,w107,w111],[6,10,13,7,5,2,34,24,4,15,23,12,70,1,3,90,0]),([w46,w64,w96,w100,w105,w107,w111],[10,9,11,12,3,6,7,13,8,34,2,40,1,70,110,15,23,242,0]),([w19,w46,w56,w84,w100,w107,w111],[1,8,10,13,2,6,3,24,12,4,30,40,36,57,18,27,41,32,31,93,388]),([w2,w46,w56,w64,w84,w109,w111],[2,5,24,4,1,25,7,20,13,14,17,32,9,66,22,61,15,52,8,3]),([w10,w50,w56,w64,w84,w96,w111],[24,13,2,8,19,12,6,16,7,4,10,42,22,80,83,15,3,73,329,0]),([w2,w10,w46,w56,w64,w84,w111],[2,5,4,24,1,3,20,7,13,14,17,44,9,22,25,83,61,15,18,41]),([w46,w64,w66,w81,w84,w107,w111],[1,10,12,3,6,14,21,11,4,7,2,30,5]),([w46,w64,w66,w84,w98,w107,w111],[1,10,12,9,5,18,7,37,6,4,2,8,15,11,3,78,13]),([w46,w56,w66,w84,w100,w107,w111],[1,8,10,6,5,3,13,12,4,69,36,84,30,113,18,71,15,86,27,59,9,40,112,32,31,11,234]),([w5,w46,w56,w66,w84,w107,w111],[1,11,9,8,21,5,6,112,4,13,84,15,86,24,3,69,36,102,10,30,113,149,197,27,59,165]),([w3,w9,w46,w64,w84,w107,w111],[8,4,9,15,14,7,2,10,13,21,1,23,3,12,135,49,55,0]),([w3,w20,w46,w64,w84,w107,w111],[4,9,7,24,5,2,13,37,10,3,1,34,15,6,12,92,31]),([w3,w47,w56,w64,w84,w107,w111],[8,10,9,2,5,12,92,13,4,6,17,1,36,23,80,3,15,192,27,49,25,194]),([w3,w10,w50,w56,w64,w84,w111],[7,5,9,8,10,12,19,3,2,13,24,22,1,16,4,134,80,92,15,18,6,31,0]),([w46,w51,w64,w81,w84,w107],[16,20,17,30,9,15,7,3,14,2,23,10,11,1,19,6,76,5,293,290,426]),([0xa8fca8fca8fca8fc,w46,w64,w84,w107,w111],[12,14,6,11,7,8,21,1,10,2,15,16,125,19,20,28,33,246,294]),([w9,w44,w46,w64,w84,w107,w111],[15,14,2,21,67,12,1,4,74,23,16,3,27,29,19,10,22,55,454,447]),([w20,w44,w46,w64,w84,w107,w111],[37,6,74,2,5,4,1,3,34,17,15,27,19,10,22,35,13,455,445,0]),([w44,w56,w64,w73,w84,w107,w111],[2,5,21,9,74,4,67,23,1,17,19,10,15,37,27,48,22,16,13,458,280]),([w46,0xaafa00f0aafa00f0,w56,w64,w84,w107,w111],[17,23,4,2,8,9,1,6,16,67,11,21,22,30,37,27,41,13,237,234]),([w9,w35,w46,w64,w84,w107,w111],[15,14,28,9,2,7,23,21,10,3,19,4,1,97,55,16]),([w20,w35,w46,w64,w84,w107,w111],[37,6,13,3,2,7,5,24,34,15,19,4,1,10,97,31]),([w36,w46,w64,w81,w84,w109,w111],[15,58,2,25,4,7,32,20,1,13,17,9,66,22,61,5,14,3]),([w10,w36,w46,w64,w81,w84,w111],[4,3,15,2,58,7,16,20,1,44,13,22,79,25,17,9,61,5,14]),([w36,w46,w64,w84,w98,w109,w111],[5,33,2,4,52,7,106,20,1,13,17,9,139,22,61,25,18,0]),([w10,w36,w46,w64,w84,w98,w111],[5,33,4,2,18,7,20,72,1,13,22,35,52,17,9,61,3,0]),([w23,w36,w46,w56,w64,w84,w109],[6,1,13,5,14,25,4,8,61,48,46,152,50,75,95,20,69,36,66,22,15,86,52,166,27,59,3,491]),([w9,w46,w64,w100,w107,w111],[3,12,4,14,2,9,8,21,11,19,16,1,6,7,64,10,28,33,20,290,495]),([w9,w18,w46,w64,w107,w111],[12,4,14,6,1,3,41,7,21,16,11,15,10,2,19,142,20,37,8,290,499,456,495]),([w46,w64,w80,w84,w104,w107,w111],[8,1,4,17,44,14,5,58,83,22,49,2,65,32,56,294,371,433,0]),([w10,w46,w68,w81,w84,w111],[1,3,12,16,7,13,9,30,15,79,14,2,181,4,159,371,362,249,497,0]),([0x00fc00fcfcfcfcfc,w46,w64,w84,w107,w111],[12,7,33,21,4,14,6,1,15,3,11,2,16,10,19,76,20,290,505,535]),([w20,w46,w84,w100,w107,w111],[1,8,4,6,2,19,3,13,5,24,77,47,28,10,11,20,12,41,479,542,241,0]),([w46,w47,w64,w84,w98,w107,w111],[8,10,9,5,1,34,7,2,6,4,37,13,17,49,21,90,0]),([w5,w20,w46,w84,w107,w111],[17,4,9,8,41,1,24,5,2,14,37,6,47,112,10,11,28,12,19,142,20,15,3,479,241,456]),([w46,w64,w77,w84,w98,w107,w111],[8,10,13,5,18,2,34,7,9,4,1,49,48,3,90,460]),([0x0f0c0f0cffccffcc,w46,w64,w84,w107,w111],[1,6,14,11,44,34,19,7,2,5,28,47,10,20,26,246,549,553]),([w46,w64,w84,w97,w103,w107,w111],[17,3,4,6,1,21,11,72,33,43,22,2,50,45,294,244,0]),([w46,w64,w84,w101,w105,w107,w111],[10,9,1,8,7,3,2,13,4,15,70,17,5,49,55,37,23,94,31,388,0]),([0x00fa00aa00fa00aa,w46,w56,w64,w84,w107,w111],[12,7,8,4,9,63,2,5,6,3,10,13,23,15,18,49,25,31]),([w46,w50,w56,w64,w68,w84,w111],[2,16,3,13,6,11,89,24,10,1,218,154,22,177,35,114,18,5,249,610,0]),([w10,0x0a0f0a0a0a0f0a0a,w46,w56,w64,w84,w111],[13,1,2,19,3,6,16,11,10,114,42,5,30,8,18,329,276]),([w10,0x5055505050555050,w46,w56,w64,w84,w111],[13,2,5,6,16,10,3,11,7,24,42,1,15,18])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w46,w64,w79,w80,w84,w107,w111],[23,10,44,2,14,7,5,4,1,21,51,17,60,8,96,48,29,56,278,294,295]),([w46,w64,w79,w84,w97,w107,w111],[23,10,72,2,6,7,5,4,1,21,51,17,46,8,96,141,29,45,294,271,0]),([w30,w46,w64,w84,w97,w107,w111],[21,4,72,2,6,17,11,5,7,1,8,57,43,22,141,29,45,294,271,0]),([w46,w64,w80,w84,w96,w107,w111],[8,10,2,14,12,23,7,4,5,58,16,43,1,49,29,3,56,391,294,295,0]),([w46,w64,w84,w96,w97,w107,w111],[8,10,7,6,24,12,23,2,4,5,43,1,33,3,226,29,45,374,271,294,0]),([w32,w46,w64,w80,w84,w107,w111],[5,4,58,2,14,1,23,17,16,12,3,92,22,49,68,29,56,294,371,433,0]),([w46,w64,w84,w93,0xffeeffccffeeffcc,w107,w111],[8,1,4,12,14,6,5,22,49,42,27,257,449,347]),([w36,w46,w64,w84,w97,w107],[5,10,23,14,33,3,1,11,7,28,46,244,294,489,0]),([w10,w23,w36,w46,w56,w64,w84],[4,3,13,5,1,6,14,20,8,22,27,59,35,25,61,48,46,152,50,75,31,69,36,16,15,86,18,71,265]),([w46,w64,w80,w84,w100,w107,w111],[1,4,2,14,17,3,8,11,58,44,12,22,40,5,68,29,21,32,56,267,294,295]),([w18,w46,w64,w80,w84,w107,w111],[1,4,12,2,14,5,3,44,8,21,91,22,41,35,48,68,29,32,56,371,500,501,433,477,268]),([w8,w46,w64,w84,w107,w111],[1,5,4,19,3,14,23,7,28,2,12,10,11,29,294,507,506,0]),([w46,w64,w84,w104,w107,w111],[8,17,4,14,44,7,5,1,2,12,10,11,77,19,28,3,31,74,500,392,294,518,268,477,0]),([0x03000300ff00ff00,w46,w64,w80,w84,w107,w111],[1,5,4,12,14,58,2,44,8,3,91,22,49,220,68,29,32,56,477,506,433,371]),([w46,w64,w84,w97,w100,w107,w111],[1,4,12,2,6,8,3,11,17,33,72,22,40,5,21,106,68,29,45,267,294,271]),([w5,w46,w64,w84,w97,w107,w111],[17,4,1,2,6,21,11,8,33,5,3,43,22,41,184,68,29,45,488,500,534,372,0]),([0x0f0c0f0c00000000,w46,w64,w84,w107,w111],[1,3,4,12,8,6,26,7,23,2,10,11,20,19,28,44,33,29,445,294,547,546]),([w46,w64,w84,w103,w107,w111],[17,3,4,6,23,33,7,1,2,11,10,12,19,120,5,55,500,567,294,570,488,372,0]),([0x00300030f0f0f0f0,w46,w64,w84,w97,w107,w111],[17,21,4,1,72,6,11,3,2,33,5,43,22,217,68,29,45,488,546]),([w5,w29,w46,w64,w84,w109,w111],[17,2,29,4,1,11,50,98,33,25,20,5,32,60,8,6,66,22,160,16,358,347]),([w46,w64,w84,w100,w102,w107,w111],[1,4,12,2,8,3,11,17,22,40,5,21,32,68,29,500,294]),([w23,w46,w64,w84,0xff03ff03ff00ff00,w107,w111],[1,4,12,16,2,20,8,6,5,33,29,22,49,75,98,294]),([w10,w46,w49,w56,w64,w84],[1,13,2,5,19,3,6,4,16,24,7,54,38,39,47,11,14,8,25,626,428,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w22,w46,w64,w84,w98,w111],[1,11,14,19,5,2,28,18,7,9,34,10,47,3,246,557,556,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w17,w46,w56,w64,w67,w84,w111],[7,4,3,9,16,2,13,10,8,6,17,5,1,57,30,18,35,25]),([w21,w46,w51,w56,w64,w84,w107],[1,6,2,3,19,21,9,7,11,5,28,4,43,31,13,15,18,93]),([w46,w64,w75,w81,w84,w107,w111],[1,4,12,21,6,14,3,11,2,22,15,67,443]),([w46,w64,w75,0xfefefcfcfefefcfc,w84,w107,w111],[1,4,12,21,6,14,3,11,22,15,444]),([w46,w64,w75,w84,w98,w107,w111],[1,4,6,13,34,17,2,18,11,37,67,22,5,3,78,27,237,445,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w46,w64,w80,w84,w108,w111],[58,44,17,5,1,20,3,23,14,68,11,12,2,107,460,521,433,0]),([w14,w46,w64,w80,w84,w111],[21,1,28,81,44,20,5,2,23,10,11,68,17,53,371,294,522,0]),([w11,w46,w64,w81,w84,w111],[1,4,3,13,12,23,15,2,6,76,14,11,7,19,10,5,531,290,537]),([w46,w64,w84,w97,w110,w111],[33,72,17,5,1,20,23,3,11,12,68,2,107,460,564,565,560,0]),([w1,w46,w64,w84,w97,w111],[1,5,3,12,4,33,6,23,2,72,63,28,10,11,68,53,294,573,572,560,571,0]),([w46,w64,w84,w97,w106,w107],[8,17,3,14,5,23,4,1,12,7,10,55,11,45,574,294,558,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w46,w56,w64,w67,w79,w84,w111],[10,16,9,7,1,5,2,6,4,3,13,51,17,15,18,11,8,25,254,0]),([w19,w21,w46,w56,w84,w107,w111],[5,57,13,7,23,2,41,9,93,24,8,175,232,4,89,82,6,164,252]),([w46,w64,w67,w81,w84,w111],[1,3,12,4,16,9,30,7,14,15,11,10,2,5,6,25,371,290,496]),([w9,w21,w46,w64,w84,w107,w111],[14,1,9,2,16,19,7,21,15,8,3,28,4,11,172,55]),([w20,w21,w46,w64,w84,w107,w111],[37,6,1,19,3,9,2,7,11,15,24,4,70,5,93,31,13]),([0x0f0cffcc0f0cffcc,w46,w64,w84,w107,w111],[1,5,8,4,12,77,6,14,7,34,2,259,548,267])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w46,w56,w59,w75,w84,w107,w111],[1,4,6,23,5,67,13,17,21,22,116,180,15,86,37,136,27,59,8,3,35,145,212,239,253,446]),([w18,w46,w56,w75,w84,w107,w111],[1,5,4,14,9,67,3,17,12,180,116,21,96,22,15,86,18,71,27,59,41,35,48,32,330]),([w46,w56,w64,0xfaaaf000faaaf000,w84,w107,w111],[1,23,4,9,5,2,74,67,21,36,140,19,22,15,37,27,6,10,16,13,280,237,457])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w38,w46,w64,w84,w98,w111],[5,13,28,19,34,1,6,18,2,12,3,14,245,259,258,241,256]),([w46,0xafaa0f00afaa0f00,w56,w64,w84,w107,w111],[1,4,2,5,3,9,14,23,12,67,36,22,10,15,18,27,48,450,237])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w11,w46,w56,w64,w79,w84,w111],[10,3,13,7,6,23,2,4,5,9,21,1,96,51,17,15,18,8,31]),([w9,w46,w64,w84,w106,w107,w111],[12,8,2,21,19,120,7,14,15,100,4,1,3,53,16,20,9,56]),([w20,w46,w64,w84,w106,w107,w111],[1,37,19,77,2,5,24,7,3,13,15,70,20,9,56,4,294]),([w56,w64,w73,w84,w106,w107,w111],[5,1,21,2,19,24,16,7,14,100,15,37,53,40,4,20,9,56])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BN (BN (BN (BL stop_G6x11) (BL stop_G6x12)) (BL stop_G6x13)) (BL stop_G6x14))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LL stop_B stop_W stop_I5 stop_G6x12_ok)) (LL stop_B stop_W stop_I5 stop_G6x13_ok)) (LL stop_B stop_W stop_I5 stop_G6x14_ok))))
noncomputable def stop_G7x0 : List StP := [([w10,w40,w46,w56,w64,w84,w111],[10,8,12,14,2,24,9,7,19,47,3,124,39,25,1,5,51,251,246,253,275,276,274,254,277,0]),([w10,w46,w56,w64,w79,w84,w111],[2,13,4,3,1,5,6,7,16,10,63,9,11,20,64,26,14,25,51,15,18,324,250,249,254,253,302,277,0]),([w10,w17,w46,w56,w64,w84,w111],[2,10,8,13,16,6,39,1,24,7,11,63,25,17,5,57,30,14,251,275,341,253,324,254,249,0]),([w30,w36,w56,w64,w84,w107,w111],[3,11,2,17,61,185,1,57,12,7,20,44,21,39,87,19,163,47,210,8,128,9,323,344,286,353,350,0]),([w10,w30,w46,w56,w64,w84,w111],[11,6,12,13,16,39,2,19,5,7,10,20,25,1,8,57,15,26,246,363,253,360,324,276,277,250,0]),([w10,w46,w56,w64,w84,w96,w111],[2,5,13,6,4,12,24,16,7,10,11,20,42,15,40,14,254,409,250,403,249,277,408,252,0]),([w46,w56,w64,w84,0xffaa0000ffaa0000,w96,w107,w111],[2,5,9,74,28,4,12,23,7,81,24,16,43,1,13,15,34,3,10,411,389,403,253]),([w36,w46,w56,w64,w84,w100,w107,w111],[2,4,8,3,1,13,7,14,33,20,11,44,17,9,102,61,30,18,5,32,279,240,490,486]),([w23,w36,w46,w56,w64,w84,w107],[20,7,44,38,13,74,28,21,2,46,18,279,294,240,293,0]),([w23,w46,w64,w81,w84,w107,w111],[1,3,11,2,16,7,30,10,21,15,12,19,6,58,9,5,76,115,345,293,502,0]),([w10,w46,w64,w81,w84,w107,w111],[19,3,13,16,7,76,6,15,12,14,1,2,4,5,371,292,276,279,287,235,329,0]),([w13,w46,w64,w81,w84,w107,w111],[20,17,23,58,3,2,14,15,12,10,11,1,7,19,76,9,5,119,293,295,279,287,235,237,292,291,540,0]),([w23,w46,w64,w84,w98,w107,w111],[20,17,5,72,34,2,28,6,1,10,12,7,19,11,9,3,103,293,271,254,243,237,270,257,502,0]),([w10,w46,w64,w84,w98,w107,w111],[19,24,13,7,6,18,1,8,12,5,2,3,259,270,254,276,243,241,0]),([w13,w46,w64,w84,w98,w107,w111],[8,1,4,19,18,34,5,2,11,7,10,14,28,72,9,3,169,332,293,540,0]),([w25,w46,w56,w64,w84,w107,w111],[17,26,16,20,2,28,39,7,10,21,1,12,19,11,15,294,576,254,575,239,286,237,252,253,235,0]),([w10,w46,w56,w64,w84,w100,w111],[1,11,6,19,13,2,3,8,7,10,20,44,32,64,12,30,18,40,5,33,16,246,595,589,594,250,276,277,0]),([w0,w46,w56,w64,w84,w107,w111],[17,20,38,39,2,23,28,6,14,7,10,1,12,19,11,26,16,9,103,294,538,293,239,286,237,509,252,253,0]),([w46,w56,w64,w84,w89,w107,w111],[17,33,16,20,7,38,39,6,2,23,10,12,19,28,103,294,235,578,239,286,293,234,237,252,253,0]),([w5,w10,w46,w56,w64,w84,w107,w111],[17,2,9,8,1,16,6,13,19,7,5,3,4,99,30,41,73,596,253,276,329,235,0]),([w5,w13,w46,w56,w64,w84,w107,w111],[17,2,4,1,14,8,21,11,3,16,9,43,22,30,37,27,65,109,332,294,505,364,462,0]),([w18,w23,w46,w56,w64,w84,w107,w111],[1,2,4,12,6,3,5,8,26,9,36,22,15,18,27,50,35,75,32,345,294,439,440,260,268,463]),([w46,w56,w64,w74,w84,w107,w111],[2,13,16,39,5,63,7,8,9,15,6,14,247,260,602,286,235,254,0]),([w46,w53,w56,w64,w84,w107,w111],[3,11,8,38,7,6,13,18,14,279,260,604,247,237,254,0]),([w46,w56,w64,w84,w88,w107,w111],[1,28,2,21,13,38,23,7,12,11,9,37,14,404,260,605,239,286,596,0]),([w10,w46,w56,w63,w64,w84,w111],[3,1,11,19,5,13,7,16,2,9,60,38,39,14,44,10,47,25,8,6,246,260,276,329,250,0]),([w46,w55,w56,w64,w84,w107,w111],[6,38,7,39,23,14,47,28,1,2,13,460,279,322,237,0]),([w46,w56,w64,w84,w90,w107,w111],[1,11,7,8,100,6,14,38,2,16,19,12,10,103,28,3,345,509,239,286,237,510,253,252,0]),([w10,w46,w56,w60,w64,w84,w111],[1,3,4,16,19,6,24,13,7,10,2,11,25,18,246,260,629,250,276,0]),([w46,w50,w56,w64,w84,w107,w111],[3,28,7,38,9,14,39,63,279,260,247,624,237,0]),([w46,0xaaffaaffaaaaaaaa,w56,w64,w84,w107,w111],[11,3,8,7,13,38,74,2,60,23,19,39,47,1,46,9,28,279,332,426,237,253,252])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w29,w46,w64,w79,w84,w107,w111],[3,4,1,5,21,10,7,29,67,65,2,11,16,6,17,63,50,296,240,288,298,299,300,301,0]),([w29,w30,w46,w64,w84,w107,w111],[3,4,17,5,50,65,2,12,11,10,21,7,16,19,67,6,1,8,57,357,298,356,278,299,301,300,297,0]),([w29,w46,w64,w84,w96,w107,w111],[5,4,23,24,156,10,29,7,65,2,16,8,11,6,1,81,50,397,240,389,299,298,300,301,0]),([w29,w32,w46,w64,w84,w107,w111],[5,4,28,1,23,19,2,29,7,16,10,53,11,6,12,3,92,50,430,299,432,301,260,374,298,297,0]),([w29,w46,w59,w64,w84,w107,w111],[1,4,21,16,12,5,20,24,7,29,65,2,10,19,6,8,3,40,298,299,456,240,301,260,576,343,0]),([w29,w46,w64,w84,w100,w107,w111],[1,4,8,3,19,11,7,29,65,12,77,2,64,10,28,6,40,50,577,298,299,461,297,300,301,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w23,w46,w56,w64,w79,w84,w107,w111],[2,3,4,1,16,6,5,7,20,10,21,26,9,51,17,46,15,18,50,8,96,141,286,239,278,288,294,261]),([w46,w56,w64,0xfafa0000fafa0000,w79,w84,w107,w111],[23,2,6,13,3,1,5,7,63,67,9,21,51,17,15,18,8,10,4,31,316,288,302,253]),([w16,w46,w56,w64,w84,w107,w111],[100,20,63,26,28,2,3,7,1,11,17,9,43,6,13,293,240,286,322,254,252,253,0]),([w46,w56,w64,w79,w82,w84,w107,w111],[9,7,1,5,74,10,16,2,67,4,51,17,3,15,18,6,8,21,25,13,286,254,324,239,288,0]),([w46,w56,w64,w79,w84,w109,w111],[2,13,42,5,4,138,6,32,10,9,1,7,64,26,14,17,63,15,11,3,20,247,327,326,254,328,324,0]),([w10,w46,w56,w64,w79,w84,w107,w111],[2,13,1,5,7,9,16,63,3,6,4,51,17,15,18,8,302,253,235,286,254,0]),([w13,w46,w56,w64,w79,w84,w107,w111],[2,4,1,5,23,14,7,60,26,20,3,10,21,16,9,51,17,15,18,65,8,96,109,294,332,278,288]),([w46,w54,w56,w64,w84,w107,w111],[39,1,26,47,23,19,28,7,2,12,10,6,9,15,103,294,345,318,237,293,0]),([w30,w46,w56,w64,w84,w109,w111],[42,2,11,6,32,13,5,12,1,17,15,52,26,3,20,246,247,361,347,328,0]),([w10,w30,w46,w56,w64,w84,w107,w111],[2,13,6,16,17,5,7,3,19,4,1,8,57,15,18,360,253,235,276,329,0]),([w13,w30,w46,w56,w64,w84,w107,w111],[2,4,12,5,21,14,17,3,26,20,11,16,9,1,8,57,22,15,18,27,65,109,294,332,348,356,364,0]),([w36,w56,w64,w84,w96,w107,w111],[11,5,7,43,1,104,2,170,13,16,33,38,47,24,9,87,185,279,240,377,353,0]),([w23,w46,w56,w64,w84,w96,w107,w111],[2,4,12,23,5,6,16,7,20,8,26,43,1,15,34,50,49,3,279,345,239,374,389,294,0]),([w46,w56,w64,w84,w96,w109,w111],[2,5,13,42,6,4,24,10,12,7,8,15,94,11,16,14,247,405,254,406,326,0]),([w10,w46,w56,w64,w84,w96,w107,w111],[2,5,13,6,7,24,12,16,4,83,1,15,40,3,73,403,253,286,239,0]),([w13,w46,w56,w64,w84,w96,w107,w111],[2,5,4,24,12,14,23,7,20,10,16,9,8,43,1,15,34,65,3,73,286,239,374,389,294,261,0]),([w2,w46,w56,w64,w84,w107,w111],[20,24,7,3,5,13,74,12,23,17,2,44,9,1,81,8,279,293,416,417,252,253,0]),([w3,w10,w46,w56,w64,w84,w111],[5,2,10,9,3,12,14,8,24,7,13,11,16,25,15,18,6,251,421,254,252,408,249,422,0]),([w46,w48,w56,w64,w84,w111],[23,67,1,7,39,4,19,9,8,13,11,15,6,260,424,254,286,250,0]),([w46,w51,w56,w64,w84,w107,w111],[17,16,38,47,28,39,7,10,1,2,23,19,11,9,294,332,426,237,293,0]),([w23,w32,w46,w56,w64,w84,w107,w111],[2,4,1,23,17,5,6,16,20,8,26,9,12,3,92,22,15,34,27,50,49,75,294,345,431,432,439,440,260]),([w10,w45,w46,w56,w64,w84,w111],[2,5,16,54,39,9,1,11,26,8,27,25,13,15,6,260,250,482,481,249,254,0]),([w36,w46,w64,w81,w84,w107,w111],[23,10,15,3,2,76,17,7,9,13,61,5,14,338,293,279,0]),([w36,w46,w64,w84,w98,w107,w111],[5,10,34,18,2,28,1,13,11,17,7,9,61,3,244,293,487,486,0]),([w18,w36,w46,w56,w64,w84,w107,w111],[2,4,1,13,5,3,24,14,7,20,44,8,17,9,61,15,18,32,279,240,490,486,353,260]),([w46,w64,w81,w82,w84,w107,w111],[81,74,76,1,15,4,16,7,2,3,10,9,13,5,21,25,371,246,528,279,287,329,0]),([w46,w64,w81,w84,w109,w111],[17,9,25,15,2,32,58,14,1,12,11,42,6,20,10,5,3,292,347,246,339,523,346,329,0]),([w10,w46,w64,w81,w84,w111],[1,13,12,4,3,16,15,6,58,7,19,11,14,10,20,2,5,276,371,246,292,329,0]),([w46,w64,w84,w98,w109,w111],[8,26,17,9,2,1,52,4,13,106,6,94,10,11,25,18,270,254,347,245,559,246,0]),([w10,w46,w64,w84,w98,w111],[1,5,13,19,6,4,18,24,7,10,11,20,52,2,62,8,3,78,276,254,259,246,270,0]),([w23,w46,w56,w64,w84,w100,w107,w111],[1,2,4,17,3,6,8,11,33,9,12,22,30,18,27,50,5,221,32,345,294,267,461,439]),([w46,w56,w64,w84,w100,w109,w111],[1,6,11,13,7,32,2,8,12,10,20,64,30,106,151,5,33,25,3,14,246,593,589,325,347,328,0]),([w10,w46,w56,w64,w84,w100,w107,w111],[1,2,13,19,6,8,3,7,4,12,30,18,40,5,16,31,589,253,235,276,329,0]),([w13,w46,w56,w64,w84,w100,w107,w111],[1,2,4,17,8,14,3,11,44,9,12,22,30,18,27,65,21,157,332,294,267,461,364,0]),([0x000f0000000f0000,w46,w56,w64,w84,w100,w107,w111],[1,2,6,19,9,11,3,7,8,4,12,30,18,40,5,16,31,13,589,451,404,592,0]),([w0,w46,w56,w64,w84,w100,w107,w111],[1,2,4,17,6,3,8,20,11,14,9,12,22,30,18,27,50,40,5,21,32,332,293,510,461,345,590]),([w5,w46,w56,w64,w84,w109,w111],[17,2,9,4,1,8,25,6,12,7,13,11,10,98,20,32,64,42,30,52,33,16,326,254,597,596,325,347,328,0]),([w5,w10,w46,w56,w64,w84,w111],[17,2,9,4,1,8,14,16,7,11,6,19,10,20,3,25,64,12,30,33,249,254,598,252,594,250,276,277,596,0]),([w46,w56,w64,0xf0fff0ff00000000,w84,w107,w111],[17,26,44,20,7,23,28,14,2,10,1,19,11,15,18,119,294,254,580,239,286,293,234,237,252,253]),([w46,w56,w63,w64,w84,w109,w111],[60,14,11,7,25,8,2,9,38,12,10,32,42,52,6,3,246,328,525,609,325,347,0]),([w46,w56,w64,w84,0xffaaaaaaffaaaaaa,w107,w111],[3,7,28,4,9,38,14,39,8,279,260,247,620,254]),([w10,w43,w46,w56,w64,w84,w111],[5,2,16,13,39,4,19,6,38,47,11,63,8,10,25,14,260,250,628,627,249,252,395,0]),([w46,w56,w64,w68,w84,w107,w111],[1,7,3,17,16,11,9,24,14,2,12,6,18,260,600,532,239,286,313,0]),([w46,w56,w64,w69,w84,w107,w111],[12,4,3,7,6,24,14,23,2,26,19,1,10,11,18,103,5,332,538,239,286,237,510,253,252,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w5,w29,w46,w64,w84,w107,w111],[1,4,21,8,16,50,2,11,10,65,7,12,19,5,3,6,64,41,28,579,298,462,297,267,301,300,299,0]),([w18,w29,w46,w64,w84,w107,w111],[1,4,12,5,3,24,65,2,10,50,7,19,11,77,8,21,6,41,581,299,463,301,260,297,267,298,0]),([w13,w23,w46,w56,w64,w84,w107],[17,20,38,39,2,23,28,6,14,7,10,1,12,19,11,103,75,31,119,55,109,74,294,254,279,293,616,617,425,618,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w39,w46,w56,w64,w84,w107],[5,10,2,3,13,16,1,33,14,12,15,18,240,247,262,235,0]),([w46,w56,w64,w76,w79,w84,w107,w111],[23,10,7,1,5,2,9,16,60,4,26,54,21,51,3,15,18,8,96,6,303,317,319,286]),([w45,w56,w64,w84,w96,w107,w111],[2,26,16,6,1,4,38,170,54,9,12,7,8,24,87,17,13,11,247,382,380,332,317,286,0]),([w46,w56,w64,w84,w94,w107,w111],[12,26,16,54,28,7,1,9,11,2,3,23,81,6,13,293,382,413,235,252,253,0]),([w46,w56,w64,w84,w93,w107,w111],[28,1,7,38,23,81,9,14,4,69,34,6,260,448,239,403,235,237,0]),([w46,w56,w64,w84,w95,w107,w111],[2,5,14,16,9,1,8,4,81,7,54,15,11,6,247,472,382,235,0]),([w45,w46,w64,w81,w84,w107,w111],[16,54,15,2,58,1,9,3,11,13,5,339,293,295,235,290,317,318,0]),([w45,w46,w64,w84,w98,w107,w111],[26,54,2,72,34,1,9,8,11,6,17,13,46,3,245,293,254,271,241,318,0]),([w5,w45,w46,w56,w64,w84,w107,w111],[2,4,1,9,8,21,16,6,7,54,11,5,3,17,13,46,30,37,41,317,239,475,318,0]),([w18,w45,w46,w56,w64,w84,w107,w111],[2,4,1,9,5,3,7,54,26,24,8,21,17,13,46,15,18,6,41,32,31,294,254,260,239,475,349,0]),([w13,w45,w46,w56,w64,w84,w107],[2,26,54,23,14,3,1,9,6,8,11,46,31,17,73,485,293,254,294,484,0]),([w25,w46,w56,w64,w84,w107],[9,17,39,47,8,14,26,2,16,10,1,20,7,15,49,25,575,235,254,587,460,332,279,0]),([w15,w23,w46,w64,w84,w107,w111],[1,3,11,7,12,2,16,8,10,21,5,19,58,29,6,28,75,345,294,611,0]),([w10,w46,w50,w56,w64,w84,w111],[7,5,3,16,13,8,19,6,10,63,2,24,42,15,18,14,260,624,250,435,249,276,252,395,0]),([0x0033003300000000,w13,w46,w64,w84,w107,w111],[8,1,4,7,19,3,23,2,26,11,10,28,72,29,14,109,332,294,633,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w46,w56,w64,w76,w84,w107,w111],[60,26,16,54,28,7,2,23,3,11,63,9,6,293,240,319,317,254,252,253,0]),([w30,w45,w56,w64,w84,w107,w111],[2,16,39,9,26,1,6,4,163,54,87,12,17,60,61,47,102,247,317,344,351,0]),([w37,w46,w56,w64,w84,w111],[28,21,1,7,38,4,13,12,39,19,6,11,260,370,239,254,0]),([w46,w56,w64,w84,w94,w96,w107,w111],[2,5,10,12,23,9,7,24,16,4,54,26,8,43,1,15,34,6,3,286,380,415]),([w46,w56,w64,w78,w84,w107,w111],[2,16,26,9,6,1,39,4,23,11,7,17,22,247,467,303,317,254,0]),([w45,w46,w56,w59,w64,w84,w107,w111],[7,4,5,21,16,54,2,24,9,1,26,17,13,46,15,37,6,8,3,40,294,260,254,239,475,349,0]),([w45,w46,w56,w64,w84,w100,w107,w111],[7,4,8,3,1,9,2,54,6,11,17,13,102,46,30,18,40,5,21,32,31,246,239,475,318,0]),([w10,w29,w46,w64,w84,w111],[1,5,4,3,16,12,8,2,53,10,11,50,25,6,65,359,260,251,299,276,346,0]),([w23,w46,w56,w64,w84,w109,w111],[1,2,12,25,4,8,6,38,98,20,7,42,32,9,10,52,103,11,3,503,328,440,325,254,326,347,504,0]),([w10,w23,w46,w56,w64,w84,w111],[1,7,3,19,16,4,5,20,8,103,11,12,10,2,25,9,15,18,260,504,250,254,249,503,276,0]),([w13,w46,w56,w64,w84,w109,w111],[8,1,4,38,2,12,7,14,25,10,11,32,9,42,52,119,3,108,332,623,622,485,347,326,0]),([w10,w13,w46,w56,w64,w84,w111],[8,4,1,19,2,14,3,7,38,11,10,25,9,12,18,119,332,260,631,250,276,249,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w46,w56,w64,w92,w107,w111],[40,23,10,2,39,13,12,17,144,24,14,240,247,238,235,0]),([w46,w56,w64,w84,w92,w107,w111],[64,12,10,24,14,2,9,30,246,240,247,238,237,253,0]),([0x5f005f005f005f00,w46,w56,w64,w107,w111],[23,5,10,2,39,9,14,7,28,1,19,15,240,255,254,235]),([w40,w46,w64,w84,w98,w107,w111],[10,8,12,24,14,2,6,7,18,34,1,5,51,19,3,244,246,269,270,254,257,271,0]),([w56,w64,w79,w84,w96,w107,w111],[7,4,6,5,23,12,16,1,14,9,140,2,63,20,15,34,8,84,26,43,81,3,279,282,254,284,0]),([w3,w56,w64,w79,w84,w107,w111],[10,2,3,5,21,9,12,7,14,47,140,1,38,39,63,156,11,81,87,23,6,240,246,284,282,247,0]),([w46,w64,w79,w81,w84,w107,w111],[7,3,4,9,14,21,15,1,11,116,132,17,2,63,30,5,6,279,288,289,290,291,292,293,0]),([w46,w64,w79,w84,w98,w107,w111],[4,9,18,7,1,5,14,2,37,67,10,6,63,34,11,26,72,20,51,3,288,243,241,254,257,270,293,271,278,0]),([w46,w56,w64,w79,w84,w100,w107,w111],[10,9,7,1,3,6,11,2,64,4,51,17,133,18,8,5,32,31,13,279,239,288,278,254,0]),([w18,w46,w56,w64,w79,w84,w107,w111],[2,4,9,14,1,3,5,7,10,64,84,17,15,18,24,11,48,32,279,239,288,278,302,254,0]),([w46,w56,w64,w71,w79,w84,w107,w111],[10,9,2,14,5,1,21,7,4,64,51,17,15,37,6,24,96,286,284,288,304,302,0]),([w46,w56,w64,w84,w101,w107,w111],[7,3,4,9,8,14,1,38,23,2,12,28,26,16,20,17,63,18,24,21,279,307,304,253,252,294,261,0]),([w7,w46,w56,w64,w84,w107,w111],[12,7,8,4,9,87,21,38,14,2,10,6,11,63,28,26,100,20,37,304,286,311,253,252,294,261,309,310,312,313,0]),([w7,w46,w56,w64,w79,w84,w107,w111],[7,4,9,1,64,14,2,10,21,5,6,51,12,15,37,8,96,286,284,314,0]),([w46,w56,w64,w79,w83,w84,w107,w111],[10,7,1,5,23,9,2,6,3,4,21,13,51,17,15,18,8,96,16,14,31,286,239,288,278,235,254,302,0]),([w46,w56,w64,w84,w87,w107,w111],[6,11,7,64,23,24,16,2,13,1,12,30,34,14,279,240,334,247,0]),([w17,w56,w64,w84,w96,w107,w111],[6,11,7,23,8,24,16,2,13,5,17,30,34,1,14,63,279,240,335,247,0]),([w17,w46,w64,w81,w84,w107,w111],[23,10,3,6,11,7,14,2,30,17,15,1,85,8,76,338,279,337,339,0]),([w17,w46,w64,w84,w98,w107,w111],[10,34,8,2,9,24,1,18,14,11,6,17,5,57,3,244,337,245,241,278,254,236,0]),([w17,w46,w56,w64,w84,w100,w107,w111],[7,4,9,3,6,11,8,1,17,2,64,13,102,30,18,24,32,31,279,239,340,337]),([w17,w18,w46,w56,w64,w84,w107,w111],[7,4,9,14,3,24,1,17,2,5,8,57,18,93,75,32,279,239,340,337,341,0]),([w46,w56,w64,w84,w91,w107,w111],[12,6,11,8,13,7,3,38,2,19,77,10,20,18,28,26,21,246,342,286,308,237,252,253,261,294,0]),([w30,w46,w64,w84,w98,w107,w111],[11,6,14,12,37,2,5,7,72,10,19,20,1,8,57,34,67,26,3,246,356,278,270,257,271,293,243,0]),([w46,w56,w64,0xfaf0faf0faf0faf0,w84,w107,w111],[11,3,1,19,21,6,47,13,198,7,2,43,18,67,246,240,369,237,252,253]),([w42,w46,w64,w81,w84,w107,w111],[14,133,10,21,9,3,2,76,12,23,17,7,43,19,5,338,246,373,292,291,0]),([w46,w64,w81,w84,w96,w107,w111],[11,6,7,14,30,23,12,16,20,15,2,43,1,81,5,76,58,3,279,389,290,235,308,291,292,293,295,0]),([w46,w64,w84,w96,w98,w107,w111],[8,4,9,24,7,14,12,2,34,10,6,5,81,11,20,18,23,254,389,381,243,241,257,270,293,0]),([w46,w56,w64,w96,w100,w107,w111],[6,11,7,13,8,23,12,3,47,16,131,125,2,77,20,1,43,81,110,5,176,33,279,399,246,254,238,0]),([w46,w56,w64,w84,w96,w100,w107,w111],[2,10,9,14,8,11,12,7,51,30,6,3,23,254,239,286,399,389,235,0]),([w18,w46,w56,w64,w96,w107,w111],[11,6,7,23,24,38,16,12,14,2,3,77,20,34,40,21,9,81,279,401,254,0]),([w19,w46,w56,w64,w84,w107,w111],[3,6,11,7,1,12,13,24,23,14,2,16,20,5,63,18,279,336,402,312,253,252,294,261,0]),([w46,w56,w64,w66,w84,w107,w111],[10,2,3,5,21,1,9,7,12,47,6,15,18,11,14,240,311,247,313,307,304,268,0]),([w3,w46,w64,w81,w84,w107,w111],[10,15,3,2,9,21,12,11,14,76,7,13,1,23,92,5,6,338,419,339,290,235,374,308,0]),([w3,w46,w64,w84,w98,w107,w111],[5,10,28,9,2,12,18,37,13,11,6,34,7,81,3,244,419,254,241,270,257,0]),([w3,w46,w56,w64,w84,w100,w107,w111],[7,4,9,8,12,3,2,13,6,10,11,51,30,18,110,5,21,32,31,246,399,307,312,419,308,0]),([w3,w5,w46,w56,w64,w84,w107,w111],[7,4,9,8,12,21,2,13,6,10,11,1,23,5,3,51,135,30,37,41,14,235,239,420,304,419,0]),([w46,w56,w64,w70,w84,w107,w111],[1,6,11,3,19,13,23,7,2,8,10,16,20,30,18,5,28,33,246,423,286,236,237,252,253,261,294,0]),([w46,w51,w56,w64,w84,w107],[9,38,39,47,17,14,28,23,1,7,10,6,2,11,16,426,254,332,428,294,425,286,246,0]),([w32,w46,w64,w81,w84,w107,w111],[1,11,6,14,23,2,15,7,10,76,19,16,20,12,3,92,5,58,246,432,292,295,374,291,293,287,0]),([w32,w46,w56,w64,w100,w107,w111],[1,6,11,19,13,3,2,40,7,23,77,33,39,10,131,125,47,16,20,12,21,5,176,246,399,239,434,0]),([w44,w46,w64,w81,w84,w107,w111],[23,116,1,3,9,12,4,74,7,15,2,30,10,5,6,13,371,292,453,235,290,442,0]),([w44,w46,w64,w84,w98,w107,w111],[67,34,1,12,9,5,4,7,18,74,6,2,8,10,3,13,259,270,453,241,254,442,0]),([w44,w46,w56,w59,w64,w84,w107,w111],[2,9,5,21,1,4,74,23,17,19,10,22,15,37,27,8,3,40,35,48,16,13,460,235,456,313,253,453,252,459,0]),([w44,w46,w56,w64,w84,w100,w107,w111],[2,9,8,3,74,4,1,67,17,11,19,10,12,22,30,18,27,40,5,55,21,32,13,246,461,267,253,453,442,0]),([w5,w44,w46,w56,w64,w84,w107,w111],[2,9,17,4,8,21,1,6,11,23,74,67,5,3,19,10,22,30,37,27,41,16,13,253,235,453,442,462,372,0]),([w18,w44,w46,w56,w64,w84,w107,w111],[2,9,1,4,74,5,3,12,8,21,14,19,10,36,22,15,18,27,41,35,48,32,253,254,453,442,252,463,268,235,0]),([w35,w46,w64,w81,w84,w107,w111],[23,13,3,15,2,17,14,76,12,19,4,1,10,97,5,6,339,371,464,465,0]),([w35,w46,w64,w84,w98,w107,w111],[5,13,28,17,34,2,6,18,1,19,4,12,10,97,3,14,245,259,465,464,0]),([w35,w46,w56,w64,w84,w100,w107,w111],[2,13,6,3,8,7,77,1,28,17,10,19,4,12,97,30,18,40,5,21,253,247,465,464]),([w18,w35,w46,w56,w64,w84,w107,w111],[2,9,14,5,3,24,7,1,10,12,77,8,21,19,4,97,15,18,41,253,247,465,464]),([w36,w46,w56,w64,w84,w109,w111],[5,2,42,10,33,13,1,32,17,9,61,15,52,14,11,3,493,492,353,326,254,494,0]),([w10,w36,w46,w56,w64,w84,w111],[5,2,10,3,1,13,16,11,8,27,25,9,15,18,14,251,494,260,492,249,254,0]),([w46,w64,w81,w84,w100,w107,w111],[1,11,6,14,12,7,3,10,30,2,77,19,20,133,144,15,76,58,21,246,267,279,461,287,292,291,295,293,0]),([w18,w46,w64,w81,w84,w107,w111],[1,4,9,12,14,2,3,15,11,7,10,77,19,20,30,5,126,290,235,463,279,292,498,287,267,291,293,497,0]),([w9,w46,w64,w84,w107,w111],[12,8,4,14,6,1,7,21,15,16,2,10,11,3,454,447,511,507,234,237,246,0]),([w46,w64,w81,w83,w84,w107,w111],[12,11,6,1,3,7,23,10,30,13,2,19,58,15,5,76,14,246,295,536,292,279,287,291,0]),([w46,w64,w84,w98,w100,w107,w111],[1,11,6,14,19,7,8,18,2,162,10,20,64,12,130,5,28,33,3,37,246,461,243,267,270,257,271,293,0]),([w5,w46,w64,w84,w98,w107,w111],[17,4,9,2,1,8,37,6,14,7,11,10,34,19,20,18,64,28,33,21,241,254,462,545,243,267,270,257,293,0]),([w20,w46,w64,w84,w107,w111],[1,3,4,6,14,34,19,7,24,5,2,12,10,11,15,455,445,547,548,237,234,246,0]),([w46,w63,w64,w84,w98,w107,w111],[60,11,14,18,7,8,2,9,34,19,5,10,72,6,28,3,246,271,554,270,243,257,0]),([w56,w64,w73,w84,w107,w111],[87,47,9,38,150,16,14,24,19,2,7,10,20,40,280,235,254,583,286,376,0]),([w46,w56,w64,w73,w84,w107,w111],[7,24,21,4,9,38,14,16,2,20,37,40,286,235,280,254,583,376,253,294,0]),([0x0aaa0aaa0aaa0aaa,w56,w64,w84,w107,w111],[5,23,10,2,39,9,28,14,7,1,19,15,240,584,235,254]),([w46,w56,w64,w84,w100,w101,w107,w111],[10,2,6,1,9,12,11,3,7,8,4,17,30,18,40,5,23,32,31,13,246,307,312,0]),([0x000a000a000a000a,w46,w56,w64,w84,w100,w107,w111],[7,4,9,1,8,3,2,13,6,10,11,12,17,30,18,40,24,21,32,31,279,246,588,312,0]),([w33,w46,w56,w64,w84,w107,w111],[11,6,23,13,39,2,5,17,7,28,10,19,16,20,1,15,26,246,306,286,237,252,253,261,294,0]),([w46,w64,w84,w100,w105,w107,w111],[1,11,6,7,14,3,2,10,8,19,77,20,64,12,40,15,28,33,37,246,461,588,267,530,451,500,293,0]),([w46,w56,w64,w84,0xfff0fff000000000,w107,w111],[12,33,44,20,7,23,10,9,2,5,19,13,28,6,293,246,517,252,253,239,286,237]),([w46,w47,w56,w64,w84,w107,w111],[7,8,21,4,9,14,38,1,16,2,63,28,26,20,37,286,235,309,310,304,253,252,294,261,0]),([w46,w52,w56,w64,w84,w107,w111],[3,6,11,7,24,38,13,12,2,23,16,20,81,18,279,254,402,253,252,294,261,0]),([w46,w56,w64,w84,0xfff0ff00fff0ff00,w107,w111],[28,12,38,14,19,9,7,77,4,162,246,260,603,279,239,237,346]),([w46,w56,w64,w77,w84,w107,w111],[38,16,7,10,9,14,2,28,23,39,11,1,48,460,286,235,0]),([w46,w56,w64,w84,0xfff0fff0ff00ff00,w107,w111],[12,14,8,9,11,7,38,2,44,19,10,222,47,77,28,3,246,590,506,279,252,253,239,237]),([w10,w46,w56,w64,w68,w84,w111],[1,7,3,17,16,13,6,24,2,11,12,89,32,18,14,260,532,249,600,250,252,551,0]),([w46,w56,w64,w84,0xffaaffaaaaaaaaaa,w107,w111],[3,6,11,7,8,38,2,23,13,39,47,28,279,240,254,412,253,252]),([w46,w56,w64,w84,w99,w107,w111],[1,6,11,3,19,13,23,7,2,33,10,58,18,5,120,246,590,546,286,239,237,252,253,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w46,w64,w80,w84,w107,w111],[1,3,4,8,19,23,7,2,5,14,11,44,12,10,29,295,460,433,371,391,501,237,0]),([w46,w64,w84,w97,w107,w111],[8,1,4,3,12,23,7,2,5,6,10,33,11,29,271,460,560,259,566,534,237,0]),([w29,w46,w64,w84,w109,w111],[1,5,8,12,25,4,7,29,32,42,65,2,6,10,11,50,3,358,301,582,299,347,329,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w22,w46,w56,w64,w84,w111],[1,3,23,19,47,28,2,38,13,12,10,7,9,18,14,438,555,253,235,607,279,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w21,w46,w64,w81,w84,w107,w111],[21,19,13,12,3,2,30,15,14,7,6,23,76,4,11,5,172,371,404,436,0]),([w21,w46,w64,w84,w98,w107,w111],[19,37,8,7,6,5,14,1,11,34,18,2,9,12,4,3,259,270,436,243,254,437,0]),([w46,w56,w64,w67,w84,w111],[87,8,47,39,38,9,19,16,7,13,11,2,10,6,25,260,496,254,249,0]),([w18,w21,w46,w56,w64,w84,w107,w111],[1,2,9,14,11,12,3,5,8,19,24,4,15,18,93,48,404,253,436,437]),([w23,w46,w56,w64,w84,w106,w107],[19,100,2,38,13,8,16,1,4,39,14,12,7,10,11,20,294,367,293,619,617]),([w46,w56,w64,w84,0xfff0f0f0fff0f0f0,w107,w111],[1,3,11,16,6,19,13,7,211,2,67,10,18,25,246,260,621,239,286,237]),([w11,w46,w56,w64,w84,w111],[1,5,28,47,21,19,2,13,23,39,6,10,7,11,15,277,537,254,253,251,246,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w38,w46,w56,w64,w84,w111],[5,23,2,13,39,19,28,12,15,14,247,260,256,235,0]),([w21,w46,w56,w64,w79,w84,w107,w111],[2,3,6,1,21,7,9,11,5,13,67,4,51,17,23,89,15,18,8,175,31,286,239,253,252]),([w21,w46,w56,w64,w84,w96,w107,w111],[2,6,12,16,13,7,5,23,81,11,9,8,28,4,43,1,15,34,93,3,404,253,0]),([w21,w32,w46,w56,w64,w84,w107,w111],[2,6,1,16,19,5,11,23,9,7,8,28,4,12,3,92,15,34,93,13,253,404,436,437,438,0]),([w46,w56,w64,w75,w84,w107,w111],[23,1,7,67,17,4,39,9,6,21,11,14,12,22,116,260,443,239,254,237,302,0]),([w46,w62,w64,w84,w98,w107,w111],[63,6,162,14,34,5,7,8,2,4,10,28,11,49,3,259,246,552,243,0]),([0x0fff00000fff0000,w46,w56,w64,w84,w111],[21,19,38,47,1,13,24,9,23,39,10,2,7,260,586,254,235]),([w21,w46,w56,w64,w84,w100,w107,w111],[1,2,6,19,3,9,11,8,28,4,12,30,18,5,206,31,13,404,253,436,437])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w46,w56,w64,w79,w84,w106,w107,w111],[23,7,1,5,2,3,14,4,21,51,17,15,18,53,8,10,20,9,56,333,294]),([w30,w46,w56,w64,w84,w106,w107,w111],[2,21,4,13,12,5,3,19,1,11,15,18,14,20,368,247,294,365]),([w46,w56,w64,w84,w96,w106,w107,w111],[2,5,24,23,12,7,13,4,8,1,15,34,14,16,10,20,418,247,294]),([w32,w46,w56,w64,w84,w106,w107,w111],[2,5,1,23,8,4,13,12,3,36,92,15,34,14,16,20,9,56,441,294,365,253]),([w46,w64,w81,w84,w106,w107,w111],[1,3,30,12,2,23,15,4,13,7,10,5,11,14,20,9,56,541,293,291,366,0]),([w46,w64,w84,w98,w106,w107,w111],[8,1,18,5,34,2,12,4,13,7,10,11,3,20,9,56,574,293,257,366,0]),([w46,w56,w59,w64,w84,w106,w107,w111],[1,2,21,19,5,14,4,24,7,100,16,15,37,53,8,3,40,20,9,56,367,294,247,365,253,0]),([w46,w56,w64,w84,w100,w106,w107,w111],[1,2,19,3,8,14,4,120,77,7,13,11,12,30,18,40,5,21,20,9,56,253,367,365,366]),([w5,w46,w56,w64,w84,w106,w107,w111],[17,2,4,13,21,8,1,120,19,7,100,11,16,5,3,30,37,14,41,20,9,56,294,367,365]),([w18,w46,w56,w64,w84,w106,w107,w111],[1,2,4,13,12,5,3,14,19,24,7,77,8,21,15,18,41,20,9,56,253,367,365,366])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL [])) (BL stop_G7x8)) (BN (BL stop_G7x9) (BN (BL stop_G7x10) (BN (BL []) (BN (BN (BL []) (BL stop_G7x11)) (BL []))))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LN levelEmpty (LN (LN levelEmpty (LL stop_B stop_W stop_I6 stop_G7x11_ok)) levelEmpty)))))
noncomputable def stop_G8x0 : List StP := [([w36,w46,w56,w64,w84,w107,w111],[5,23,10,2,39,13,28,1,11,7,9,61,15,14,240,486,353,260,279,235,254,0]),([w29,w46,w64,w84,w107,w111],[1,5,3,4,28,16,19,7,29,21,65,12,10,11,2,6,50,343,260,301,240,237,0]),([w23,w46,w56,w64,w84,w107,w111],[1,2,3,4,19,16,38,28,103,20,12,10,11,9,7,18,25,261,502,345,440,240,260,294,254,235,237,0]),([w46,w56,w64,w82,w84,w107,w111],[28,81,74,87,7,4,38,39,16,9,2,10,13,6,11,25,260,254,527,247,246,237,235,329,0]),([w46,w56,w64,w84,w109,w111],[1,7,8,9,12,26,138,47,32,14,2,42,6,10,13,15,11,3,346,252,328,247,254,329,0]),([w10,w46,w56,w64,w84,w111],[1,2,5,13,19,39,47,16,24,6,10,7,11,20,12,8,14,15,329,260,254,252,0]),([w10,w46,w56,w64,w84,w107,w111],[19,7,24,13,39,6,16,38,1,12,8,2,14,260,329,252,247,254,235,0]),([w13,w46,w56,w64,w84,w107,w111],[1,2,5,4,19,39,23,28,119,26,20,12,10,11,9,7,15,261,540,332,622,240,260,294,235,254,237,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w45,w46,w56,w64,w84,w107,w111],[2,26,16,4,39,54,8,1,9,13,15,6,11,247,261,318,235,254,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w40,w46,w56,w64,w84,w107,w111],[23,10,39,13,124,2,1,5,12,17,51,24,14,240,235,266,247,237,254,252,261,0]),([w46,w56,w64,w79,w84,w107,w111],[7,3,4,9,14,38,87,21,11,67,2,63,6,51,23,18,278,286,303,239,235,302,254,253,0]),([w17,w46,w56,w64,w84,w107,w111],[23,10,2,13,8,39,1,24,5,57,30,6,11,14,240,247,236,235,278,254,0]),([w30,w46,w56,w64,w84,w107,w111],[3,11,6,17,14,2,23,38,10,12,1,9,7,57,18,64,235,348,344,360,239,286,246,278,237,254,253,0]),([w42,w46,w56,w64,w84,w107,w111],[64,10,14,2,39,12,23,9,1,17,43,15,21,11,6,240,254,247,310,237,235,252,0]),([w46,w56,w64,w84,w96,w107,w111],[7,8,4,9,14,24,156,125,16,38,2,10,6,11,43,374,279,239,254,403,382,235,253,0]),([w3,w46,w56,w64,w84,w107,w111],[5,10,2,13,3,8,12,21,23,92,15,18,6,11,14,240,247,308,254,235,374,0]),([w32,w46,w56,w64,w84,w107,w111],[8,14,87,47,19,6,125,2,26,11,16,20,12,9,92,15,254,431,435,239,286,429,246,374,237,235,252,253,261,0]),([w44,w46,w56,w64,w84,w107,w111],[67,23,74,2,38,47,39,13,1,12,10,6,260,239,442,252,237,235,254,0]),([w35,w46,w56,w64,w84,w107,w111],[5,23,13,2,39,28,1,12,19,4,10,97,15,6,14,247,260,464,279,0]),([w46,w64,w81,w84,w107,w111],[17,3,4,9,23,14,30,15,7,1,12,10,11,6,2,5,237,295,292,235,234,0]),([w46,w64,w84,w98,w107,w111],[8,17,4,9,26,18,14,34,1,7,10,11,6,12,2,3,237,270,271,254,234,0]),([w46,w56,w59,w64,w84,w107,w111],[12,14,38,47,24,9,19,150,16,7,1,20,2,8,3,40,254,313,235,279,585,576,239,237,252,253,261,0]),([w46,w56,w64,w84,w100,w107,w111],[1,7,4,9,19,14,124,39,11,77,2,12,6,64,10,40,267,246,590,589,235,254,239,253,237,0]),([w5,w46,w56,w64,w84,w107,w111],[1,11,6,150,16,19,13,124,2,7,12,10,14,3,64,41,235,372,578,254,596,279,239,237,267,253,0]),([w18,w46,w56,w64,w84,w107,w111],[12,14,38,47,24,9,39,87,2,10,11,6,8,7,41,32,254,268,600,580,235,239,237,267,252,253,0]),([w46,w56,w63,w64,w84,w107,w111],[60,44,11,23,7,9,38,2,14,10,28,12,18,6,235,261,501,609,260,240,279,237,254,252,0]),([w46,w56,w64,w83,w84,w107,w111],[12,33,9,47,87,39,38,23,2,10,11,13,6,14,254,534,261,632,240,260,246,237,235,252,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w46,w56,w62,w64,w84,w107,w111],[63,23,6,39,13,7,38,2,8,12,4,77,10,11,49,14,260,235,601,247,279,237,254,252,0]),([w21,w46,w56,w64,w84,w107,w111],[21,19,7,6,8,38,13,11,23,39,1,9,12,2,93,14,260,437,247,235,252,254,0]),([w46,w56,w64,w84,w106,w107,w111],[1,8,3,2,38,23,13,12,4,7,18,14,20,56,367,366,253,247,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BN (BL stop_G8x2) (BL [])))) (BL [])) (BL [])) (BL stop_G8x3))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) levelEmpty))) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x3_ok))
noncomputable def stop_G9x0 : List StP := [([w46,w56,w64,w84,w107,w111],[1,7,8,3,4,9,19,23,14,26,2,11,12,10,6,15,18,234,261,252,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
theorem stop_L : LowN true stop_R stop_T 10 := lowSearchT stop_B stop_I9 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (18062806334004261024 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xfaabfaa8f0fff0a0
def sample (r : Row) (i : Fin 6) : Bool := bit r (inputWords.getD i.val zero)

theorem sampled (r : Row) : List.ofFn (sample r) = inputWords.map (bit r) := by
  have h : List.ofFn (fun i : Fin 6 => inputWords.getD i.val zero) = inputWords := rfl
  rw [← h, List.map_ofFn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem sampleOK : ∀ r : Row, bit r raw = target (sample r) := by
  unfold target
  decide +kernel

theorem executeGoal (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x) :
    (execute C.gates inputWords).getD C.output zero = raw := by
  apply bit_ext
  intro r
  have h : bit r ((execute C.gates inputWords).getD C.output zero) =
      (C.wires (List.ofFn (sample r))).getD C.output false := by
    rw [← b_read, execute_bits _ _ _ (fun g hg => (legal g hg).1), sampled]
    rfl
  exact h.trans ((correct (sample r)).trans (sampleOK r).symm)

theorem gatePartition (gs : List Gate) :
    gs.countP isNot + gs.countP (fun g => !isNot g) = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    cases isNot g <;> simp <;> omega

set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 11 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 1 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨16, by decide⟩
    let r1 : Row := ⟨24, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    exact one_drop_implies_one_not (fun g hg => (legal g hg).1) h0 b0 b1 goal
  have bp := baseOK_ok stop_B
  have normalized : nrm true raw = W stop_T := by decide +kernel
  have represented := get_rep (u := true) (execute C.gates inputWords) C.output
  rw [goal] at represented
  unfold Repr at represented
  rw [normalized] at represented
  obtain ⟨b, S, hb, live, subset⟩ := extract (u := true) C.gates inputWords legal (by simp) bp.prop
    (represented.resolve_right (fun hc => hc bp.prop))
  have plain : inputWords.all plainWord = true := bp.plainR
  rw [nrm_map plain] at subset
  have eq : S = inputWords.toFinset := by
    ext a
    constructor
    · exact fun ha => List.mem_toFinset.mpr (subset a ha)
    · intro ha
      obtain ⟨r, s, diff, only⟩ := bp.ess a (List.mem_toFinset.mp ha)
      exact raw_required live inputWords a subset r s diff only
  have steps := list_run (eq ▸ live) inputWords bp.nodup rfl
  obtain ⟨p, bank, run, hit, cost⟩ := contraction (observe_proper bp.prop) steps
    (inputWords.map observe) Reach.start (fun _ hw => Or.inl hw)
  have bound := stop_L p bank run hit
  have part := gatePartition C.gates
  omega

def witness : Circuit := ⟨[⟨.or, [0,3]⟩,⟨.and, [2,6]⟩,⟨.or, [1,2]⟩,⟨.and, [0,5]⟩,⟨.and, [8,5]⟩,⟨.or, [10,3]⟩,⟨.or, [11,4]⟩,⟨.not, [11]⟩,⟨.or, [9,13]⟩,⟨.and, [14,12]⟩,⟨.or, [15,7]⟩], 16⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128306__k11

theorem PEqualNP.Outside.V_meta_128306__k11 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062806334004261024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062806334004261024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128306__k11.LB.upper, PEqualNP.Outside.V_meta_128306__k11.LB.lower⟩
