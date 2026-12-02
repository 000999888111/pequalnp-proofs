import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128271__k13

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

def w0 : Nat := 0x0000000050505050
def w1 : Nat := 0x0000000055555000
def w2 : Nat := 0x00000000f0f0f0f0
def w3 : Nat := 0x00000000ffffa0a0
def w4 : Nat := 0x00000000fffff000
def w5 : Nat := 0x00000000fffff0f0
def w6 : Nat := 0x00000f0f00000a0a
def w7 : Nat := 0x0000333000003330
def w8 : Nat := 0x0000aaaa0000aaaa
def w9 : Nat := 0x0000f0f00000a0a0
def w10 : Nat := 0x0000f0f00000f0f0
def w11 : Nat := 0x0000fccc0000fccc
def w12 : Nat := 0x0000fcfc0000fcfc
def w13 : Nat := 0x0000ff000000ff00
def w14 : Nat := 0x0000fff00000fff0
def w15 : Nat := 0x0000fffc0000fffc
def w16 : Nat := 0x0000ffff00000000
def w17 : Nat := 0x0000ffff0000aaaa
def w18 : Nat := 0x0000ffff0000faaa
def w19 : Nat := 0x0000ffff0000fafa
def w20 : Nat := 0x000f000c000f000c
def w21 : Nat := 0x00fc00fc00fc00fc
def w22 : Nat := 0x00ff000000ff0000
def w23 : Nat := 0x0a0a0a0a0a0a0a0a
def w24 : Nat := 0x0a0a0f0f0a0a0a0a
def w25 : Nat := 0x0aaa0aaa0aaa0aaa
def w26 : Nat := 0x0c0c0c0c0c0c0c0c
def w27 : Nat := 0x0f000f000f000f00
def w28 : Nat := 0x0f0a0a0a0f0a0a0a
def w29 : Nat := 0x0f0f0c0c0f0f0c0c
def w30 : Nat := 0x0f0f0f0f00000000
def w31 : Nat := 0x0f0f0f0f0a0a0a0a
def w32 : Nat := 0x0f0f0f0f0f0f0a0a
def w33 : Nat := 0x0fff00000fff0000
def w34 : Nat := 0x0fff0fff00000000
def w35 : Nat := 0x0fff0fff0aaa0aaa
def w36 : Nat := 0x0fff0fff0fff0aaa
def w37 : Nat := 0x1010101010101010
def w38 : Nat := 0x1100110011001100
def w39 : Nat := 0x2222222222222222
def w40 : Nat := 0x3000300030003000
def w41 : Nat := 0x3030303030303030
def w42 : Nat := 0x3300000033000000
def w43 : Nat := 0x3300330033003300
def w44 : Nat := 0x3330333033303330
def w45 : Nat := 0x3333000033330000
def w46 : Nat := 0x3333303033333030
def w47 : Nat := 0x333330303fff30f0
def w48 : Nat := 0x3333333033333330
def w49 : Nat := 0x4444444444444444
def w50 : Nat := 0x5000500050005000
def w51 : Nat := 0x5050505050505050
def w52 : Nat := 0x5500550055005500
def w53 : Nat := 0x5555000055550000
def w54 : Nat := 0x5555444455554444
def w55 : Nat := 0x5f005f005f005f00
def w56 : Nat := 0x888a888a888a888a
def w57 : Nat := 0xa000a000a000a000
def w58 : Nat := 0xa0a0a0a0a0a0a0a0
def w59 : Nat := 0xa0f0a0f0a0f0a0f0
def w60 : Nat := 0xa2a2a2a2a2a2a2a2
def w61 : Nat := 0xaa00aa00aa00aa00
def w62 : Nat := 0xaaa0aaa0aaa0aaa0
def w63 : Nat := 0xaaaa0000aaaa0000
def w64 : Nat := 0xaaaa8888aaaa8888
def w65 : Nat := 0xaaaaa0a0aaaaa0a0
def w66 : Nat := 0xaaaaaaaaaaaaaaaa
def w67 : Nat := 0xaaaaffffaaaaaaaa
def w68 : Nat := 0xaaff0000aaff0000
def w69 : Nat := 0xaf00af00af00af00
def w70 : Nat := 0xafffa0f0aaaaa0a0
def w71 : Nat := 0xafffafffaaaaaaaa
def w72 : Nat := 0xbabababababababa
def w73 : Nat := 0xbbaabbaabbaabbaa
def w74 : Nat := 0xccccc0c0ccccc0c0
def w75 : Nat := 0xccccccccc000c000
def w76 : Nat := 0xccccccccc0c0c0c0
def w77 : Nat := 0xccccccccc8c8c8c8
def w78 : Nat := 0xcccccccccccccccc
def w79 : Nat := 0xccccfcfcccccfcfc
def w80 : Nat := 0xcf00cf00cf00cf00
def w81 : Nat := 0xcfcccfcccfcccfcc
def w82 : Nat := 0xe0e0e0e0e0e0e0e0
def w83 : Nat := 0xee00ee00ee00ee00
def w84 : Nat := 0xeeee0000eeee0000
def w85 : Nat := 0xeeeecccceeeecccc
def w86 : Nat := 0xeeeeeeeeeeeeeeee
def w87 : Nat := 0xf000f000f000f000
def w88 : Nat := 0xf000f000f500f500
def w89 : Nat := 0xf000f000ffffaaaa
def w90 : Nat := 0xf000fffff000faaa
def w91 : Nat := 0xf0f00000f0f00000
def w92 : Nat := 0xf0f00000f0f05050
def w93 : Nat := 0xf0f0f0f000000000
def w94 : Nat := 0xf0f0f0f0a0a0a0a0
def w95 : Nat := 0xf0f0f0f0f0f0a0a0
def w96 : Nat := 0xf0f0f0f0f0f0f0f0
def w97 : Nat := 0xf0f0fffff0f0fafa
def w98 : Nat := 0xfaaafaaafaaafaaa
def w99 : Nat := 0xfafaaaaafafaaaaa
def w100 : Nat := 0xfafafafaaaaaaaaa
def w101 : Nat := 0xfc00fc00fc00fc00
def w102 : Nat := 0xfcccfcccfcccfccc
def w103 : Nat := 0xfcfcfcfcfcfcfcfc
def w104 : Nat := 0xff000000ff000000
def w105 : Nat := 0xff00cc00ff00cc00
def w106 : Nat := 0xff00f000ff00f000
def w107 : Nat := 0xff00ff00f000f000
def w108 : Nat := 0xff00ff00fa00fa00
def w109 : Nat := 0xff00ff00ff00ff00
def w110 : Nat := 0xffaaaaaaffaaaaaa
def w111 : Nat := 0xffccccccffcccccc
def w112 : Nat := 0xffccffccffccffcc
def w113 : Nat := 0xfff0ccc0fff0ccc0
def w114 : Nat := 0xfff0f0f0fff0f0f0
def w115 : Nat := 0xfff0fff0fff0fff0
def w116 : Nat := 0xfffcfffcfffcfffc
def w117 : Nat := 0xffff0000ffff0000
def w118 : Nat := 0xffff0000ffff5050
def w119 : Nat := 0xffff0000fffff0f0
def w120 : Nat := 0xffff0c0cffff0c0c
def w121 : Nat := 0xffff0f0faaaa0a0a
def w122 : Nat := 0xffff0f0fffff0a0a
def w123 : Nat := 0xffff0fffffff0000
def w124 : Nat := 0xffff0fffffff0aaa
def w125 : Nat := 0xffff3330ffff3330
def w126 : Nat := 0xffffaaaaffffaaaa
def w127 : Nat := 0xffffafffffffaaaa
def w128 : Nat := 0xffffccccffffcccc
def w129 : Nat := 0xffffeeeeffffeeee
def w130 : Nat := 0xfffff000aaaaa000
def w131 : Nat := 0xfffff000fffff000
def w132 : Nat := 0xfffff0f0aaaaa0a0
def w133 : Nat := 0xfffff0f0ffff0000
def w134 : Nat := 0xfffff0f0ffffa0a0
def w135 : Nat := 0xfffff0f0fffff0f0
def w136 : Nat := 0xfffffcfcfffffcfc
def w137 : Nat := 0xfffffff0fffffff0
def w138 : Nat := 0xfffffffcfffffffc
def w139 : Nat := 0xffffffff00000000
def w140 : Nat := 0xffffffffaaaaaaaa
def w141 : Nat := 0xfffffffff000f000
def w142 : Nat := 0xfffffffff0f0f0f0
def w143 : Nat := 0xfffffffffaaafaaa
def w144 : Nat := 0xfffffffffafafafa
def w145 : Nat := 0xffffffffffff0000
def w146 : Nat := 0xffffffffffffaaaa
def w147 : Nat := 0xfffffffffffffaaa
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
noncomputable def s0_G2x0 : List StP := [([w66,w78],[1,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := rfl
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0x6a6a6a6a6a6a6a6a
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_slice : SliceN true s1_R s1_T (0x00000000000000cc,3,[0,2]) := mkSlice (w := 2) s1_B s0_B s0_L rfl
theorem s1_L : LowN true s1_R s1_T 4 := lowProjected (k := 3) s1_B s1_slice (by decide)
def s2_T : Nat := 0x2828282828282828
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x2c2c2c2c2c2c2c2c
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x28cc28cc28cc28cc
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x000000000000aaaa,4,[1,2,3]),(0x000000000000ff00,4,[0,1,2]),(0x000000000000f0f0,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s4_B s1_B s1_L rfl,mkSlice (w := 8) s4_B s2_B s2_L rfl,mkSlice (w := 4) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,7,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RL (2,0)) (RL (13,5))) (RN (RL (11,10)) (RL (13,12)))) (RN (RN (RL (2,10)) (RL (13,9))) (RL (11,15)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP := [([w66,w78,w96,w109],[1,2,3,7,4,6,5,8,10,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0x3eee3eee3eee3eee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s5_B s1_B s1_L rfl
theorem s5_L : LowN true s5_R s5_T 5 := lowProjected (k := 4) s5_B s5_slice (by decide)
def s6_T : Nat := 0x1a1a1a1a1a1a1a1a
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x3e3e3e3e3e3e3e3e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s7_B s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0xbcbcbcbcbcbcbcbc
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x0bec0bec0bec0bec
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000005555,4,[1,2,3]),(0x0000000000000f0f,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  unfold s9_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s9_B s3_B s3_L rfl,mkSlice (w := 1) s9_B s7_B s7_L rfl,mkSlice (w := 0) s9_B s6_B s6_L rfl,mkSlice (w := 0) s9_B s8_B s8_L rfl,by simp⟩
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (3,[])) (RL (3,[(3,0,2)])))) (RN (RN (RL (2,[])) (RL (0,[(2,0,1)]))) (RL (3,[(3,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (2,[(3,1,2)]))) (RN (RL (2,[(1,0,1)])) (RL (3,[(0,0,2)])))) (RN (RN (RL (1,[(1,0,1)])) (RL (0,[(1,0,1)]))) (RL (3,[(0,0,1)])))))
def s9_t : Tabs := (14,31,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RN (RN (RL (5,4)) (RL (2,14))) (RN (RL (6,4)) (RL (5,12)))) (RN (RN (RL (5,1)) (RL (5,15))) (RN (RL (6,14)) (RL (6,12))))) (RN (RN (RN (RL (2,0)) (RL (3,10))) (RN (RL (8,0)) (RL (3,0)))) (RN (RN (RL (5,13)) (RL (11,13))) (RN (RL (8,13)) (RL (9,0)))))) (RN (RN (RN (RN (RL (2,10)) (RL (3,1))) (RN (RL (2,4)) (RL (7,15)))) (RN (RN (RL (8,12)) (RL (9,10))) (RN (RL (6,10)) (RL (8,1))))) (RN (RN (RN (RL (11,10)) (RL (5,0))) (RN (RL (11,15)) (RL (3,14)))) (RN (RN (RL (8,10)) (RL (2,12))) (RL (2,1)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D2 : BTree StP := BL []
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := levelEmpty
noncomputable def s9_G3x0 : List StP := [([w66,w96,w101,w112],[4,1,5,2,14,10,3,7]),([w21,w27,w66,w78],[1,8,10,2,17,28,30,11,22])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G3x0_ok : K true s9_T s9_t 2 s9_D2 s9_G3x0 = true := rfl
noncomputable def s9_D3 : BTree StP := (BL s9_G3x0)
theorem s9_I3 : LevelNT true s9_T 3 s9_D3 := (LL s9_B s9_W s9_I2 s9_G3x0_ok)
noncomputable def s9_G4x0 : List StP := [([0xa8a8a8a8a8a8a8a8,w78,w96,w103,w109],[2,7,1,4,11,10,9,12,3,6,38]),([0x5454545454545454,w78,w96,w103,w109],[2,7,1,4,11,9,10,12,27,20,39]),([w66,w96,w103,w109,w112],[4,1,8,23,2,9,5,24,10,7,40,36,0]),([w27,w66,w78,w103,w109],[1,4,5,10,12,7,23,2,3,24,32,41,0]),([w66,w78,w96,w101,w109],[3,4,1,5,12,8,11,2,36,0]),([w66,w78,w96,w109,w116],[1,9,6,2,8,22,15,19,3,17,5,11,34,33]),([w21,w66,w78,w96,w109],[4,1,8,9,6,5,2,11,32,0]),([0x0300030003000300,w66,w78,w96,w109],[1,4,3,5,2,7,8,6,11,10,33,34]),([w43,w66,w96,w109,w112],[1,6,5,8,29,19,2,16,3,21,40]),([0x0f0c0f0c0f0c0f0c,w66,w78,w96,w109],[1,4,9,8,7,2,6]),([w43,w73,w78,w96,w109],[5,4,1,6,3,25,2,10,21,42,40]),([w43,0x88aa88aa88aa88aa,w78,w96,w109],[5,6,3,2,1,8,11,16,19,10,21,43]),([w66,w78,w96,0xf3f0f3f0f3f0f3f0,w109],[3,1,4,2,7,9,5]),([w62,w78,w96,w109,w115],[3,1,9,13,6,7,22,15,14,2,44,41]),([0x5550555055505550,w78,w96,w109,w115],[3,9,1,13,6,7,15,14,20,31,45]),([w44,w66,w78,w96,w109],[4,1,12,2,7,6,9]),([w27,w66,w78,w109,w115],[1,8,3,15,6,14,16,25,13,20,17,41]),([w66,w78,w81,w96,w109],[1,4,12,5,7,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G4x0_ok : K true s9_T s9_t 3 s9_D3 s9_G4x0 = true := rfl
noncomputable def s9_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s9_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s9_I4 : LevelNT true s9_T 4 s9_D4 := (LN (LN (LN (LN (LN (LN (LL s9_B s9_W s9_I3 s9_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s9_G5x0 : List StP := [([w66,w78,w96,w103,w109],[1,2,4,7,9,12,11,36,32,35,37,34,33,0]),([w66,w78,w96,w109,w112],[1,4,6,5,8,2,26,23,3,32,40,34,36,0]),([w43,w66,w78,w96,w109],[1,5,6,4,3,2,26,9,8,18,32,34,33,36,0]),([w66,w78,w96,w109,w115],[3,1,4,9,13,6,7,12,18,8,5,36,34,33,32,0]),([w27,w66,w78,w96,w109],[1,4,3,8,5,13,7,18,6,10,36,41,33,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G5x0_ok : K true s9_T s9_t 4 s9_D4 s9_G5x0 = true := rfl
noncomputable def s9_D5 : BTree StP := (BL s9_G5x0)
theorem s9_I5 : LevelNT true s9_T 5 s9_D5 := (LL s9_B s9_W s9_I4 s9_G5x0_ok)
noncomputable def s9_G6x0 : List StP := [([w66,w78,w96,w109],[3,1,4,6,2,7,12,5,9,8,33,34,32,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G6x0_ok : K true s9_T s9_t 5 s9_D5 s9_G6x0 = true := rfl
noncomputable def s9_D6 : BTree StP := (BL s9_G6x0)
theorem s9_I6 : LevelNT true s9_T 6 s9_D6 := (LL s9_B s9_W s9_I5 s9_G6x0_ok)
theorem s9_L : LowN true s9_R s9_T 7 := lowSearchT s9_B s9_I6 0 rfl
def s10_T : Nat := 0x88fa88fa88fa88fa
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  intro q h; cases h
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,11,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (1,0)) (RL (4,14))) (RL (3,9))) (RN (RN (RL (1,9)) (RL (11,14))) (RL (4,2)))) (RN (RN (RN (RL (1,2)) (RL (6,0))) (RL (4,0))) (RN (RL (3,0)) (RL (4,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D2 : BTree StP := BL []
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := levelEmpty
noncomputable def s10_G3x0 : List StP := [([w66,w78,w96,w109],[1,6,8,3,2,4,11,7,10,5,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := rfl
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchT s10_B s10_I3 0 rfl
def s11_T : Nat := 0xacacacacacacacac
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
def s11_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  intro q h; cases h
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s11_t : Tabs := (0,5,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D1 : BTree StP := BL []
theorem s11_I1 : LevelNT true s11_T 1 s11_D1 := levelEmpty
noncomputable def s11_G2x0 : List StP := [([w66,w78,w96],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G2x0_ok : K true s11_T s11_t 1 s11_D1 s11_G2x0 = true := rfl
noncomputable def s11_D2 : BTree StP := (BL s11_G2x0)
theorem s11_I2 : LevelNT true s11_T 2 s11_D2 := (LL s11_B s11_W s11_I1 s11_G2x0_ok)
theorem s11_L : LowN true s11_R s11_T 3 := lowSearchT s11_B s11_I2 0 rfl
def s12_T : Nat := 0x0aec0aec0aec0aec
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
def s12_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,3,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s12_B s2_B s2_L rfl,mkSlice (w := 1) s12_B s7_B s7_L rfl,mkSlice (w := 0) s12_B s11_B s11_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (1,[(1,0,2)]))) (RN (RL (1,[])) (RL (2,[]))))
def s12_t : Tabs := (4,20,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RN (RL (2,0)) (RL (7,13))) (RL (9,13))) (RN (RL (9,8)) (RL (2,14)))) (RN (RN (RN (RL (5,13)) (RL (11,10))) (RL (2,8))) (RN (RL (2,4)) (RL (6,0))))) (RN (RN (RN (RN (RL (5,4)) (RL (9,10))) (RL (2,1))) (RN (RL (2,10)) (RL (3,1)))) (RN (RN (RN (RL (5,1)) (RL (11,15))) (RL (6,12))) (RN (RL (6,4)) (RL (6,10)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w62,w78,w96,w109],[1,2,5,3,6,18,7,15]),([w66,w81,w96,w109],[1,5,2,4,11,3,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := rfl
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w66,w96,w109,w112],[5,2,4,9,11,17,1,14,8,3,23,21]),([w66,w78,w96,w109,w115],[1,5,2,8,3,10,12,16,9,4,6,22,0]),([w27,w66,w78,w96,w109],[2,1,5,4,3,9,6,10,7,12,13,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := rfl
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
noncomputable def s12_G5x0 : List StP := [([w66,w78,w96,w109],[1,6,3,2,19,20,4,8,22,21,24,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x0_ok : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := rfl
noncomputable def s12_D5 : BTree StP := (BL s12_G5x0)
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_G5x0_ok)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 0 rfl
def s13_T : Nat := 0x0abbeccc0abbeccc
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000033333333,6,[0,4,2,3]),(0x00000000aaaaaaaa,5,[1,4,2,3]),(0x0000000005050505,4,[1,3,4]),(0x00000000f0f0f0f0,7,[0,1,3,4]),(0x00000000000f000f,4,[0,1,4]),(0x00000000ffff0000,4,[3,2,1,0]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x00000000aa00aa00,4,[1,2,4]),(0x0000000022222222,4,[4,2,3]),(0x0000000000050005,3,[1,4]),(0x00000000a0a0a0a0,4,[1,3,4]),(0x0000000033003300,4,[0,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s4_B s4_L rfl,mkSlice (w := 1) s13_B s5_B s5_L rfl,mkSlice (w := 0) s13_B s6_B s6_L rfl,mkSlice (w := 4) s13_B s9_B s9_L rfl,mkSlice (w := 0) s13_B s8_B s8_L rfl,phaseSlice (w := 16) (flip := true) s10_B s10_L rfl,mkSlice (w := 8) s13_B s12_B s12_L rfl,mkSlice (w := 9) s13_B s7_B s7_L rfl,mkSlice (w := 1) s13_B s1_B s1_L rfl,mkSlice (w := 0) s13_B s0_B s0_L rfl,mkSlice (w := 5) s13_B s7_B s7_L rfl,mkSlice (w := 8) s13_B s2_B s2_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(2,1,3)]))) (RL (1,[(3,2,3)]))) (RN (RN (RL (4,[])) (RL (6,[(3,2,3),(1,4,1)]))) (RL (6,[(0,0,3)])))) (RN (RN (RN (RL (5,[])) (RL (3,[(2,1,3),(1,4,2)]))) (RL (3,[(3,1,3)]))) (RN (RL (9,[])) (RL (3,[(3,1,3),(1,1,3)]))))) (RN (RN (RN (RN (RL (0,[(2,0,1)])) (RL (6,[(2,0,2)]))) (RL (3,[(1,0,3)]))) (RN (RN (RL (3,[(1,0,1),(0,4,3)])) (RL (3,[(2,2,3),(1,4,1)]))) (RL (3,[(3,0,3),(2,0,3)])))) (RN (RN (RN (RL (3,[(0,0,3),(1,4,1)])) (RL (6,[(1,1,2)]))) (RL (3,[(3,2,3),(1,4,0)]))) (RN (RL (1,[(0,2,3)])) (RL (3,[(1,1,3),(2,4,2)])))))) (RN (RN (RN (RN (RN (RL (0,[(0,0,1)])) (RL (3,[(1,1,2),(3,4,3)]))) (RL (0,[(0,0,2),(0,0,1)]))) (RN (RN (RL (3,[(0,0,3)])) (RL (3,[(3,2,3)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (1,[(1,0,1)])) (RL (3,[(2,2,3)]))) (RL (6,[(2,0,3)]))) (RN (RL (10,[])) (RL (3,[(0,2,3),(1,4,1)]))))) (RN (RN (RN (RN (RL (3,[(0,0,3),(1,0,1)])) (RL (0,[(1,1,3)]))) (RL (10,[(1,0,2)]))) (RN (RN (RL (3,[(1,0,1),(2,4,3)])) (RL (0,[(3,1,3)]))) (RL (11,[])))) (RN (RN (RN (RL (0,[(0,0,2)])) (RL (6,[(1,2,3),(2,4,0)]))) (RL (3,[(1,2,3)]))) (RN (RL (6,[(0,0,2)])) (RL (0,[(2,1,3),(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (3,[(3,1,3),(3,4,0)]))) (RL (3,[(3,0,3)]))) (RN (RN (RL (6,[])) (RL (3,[(0,1,2)]))) (RL (3,[(0,0,3),(1,0,3),(3,4,5)])))) (RN (RN (RN (RL (3,[(3,0,1),(1,1,3)])) (RL (3,[(0,1,3),(1,4,2)]))) (RL (0,[(0,0,3)]))) (RN (RL (3,[])) (RL (3,[(1,1,2),(1,1,3)]))))) (RN (RN (RN (RN (RL (0,[(3,0,1)])) (RL (3,[(0,2,3),(2,4,1)]))) (RL (3,[(1,1,3)]))) (RN (RN (RL (7,[])) (RL (3,[(0,1,3)]))) (RL (4,[(3,0,2)])))) (RN (RN (RN (RL (7,[(1,0,2)])) (RL (3,[(1,2,3),(0,4,0)]))) (RL (3,[(3,0,2),(3,4,3)]))) (RN (RL (6,[(0,0,2),(1,1,3)])) (RL (0,[(0,2,3),(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (6,[(3,1,3)]))) (RL (0,[(3,0,1),(0,0,2)]))) (RN (RN (RL (3,[(2,0,3)])) (RL (6,[(3,2,3)]))) (RL (3,[(2,0,3),(1,4,1)])))) (RN (RN (RN (RL (6,[(1,1,3)])) (RL (3,[(0,2,3)]))) (RL (3,[(3,0,2),(1,4,3)]))) (RN (RL (0,[(0,2,3),(0,4,0)])) (RL (0,[(0,2,3)]))))) (RN (RN (RN (RN (RL (4,[(0,0,2)])) (RL (0,[(0,2,3),(3,4,0)]))) (RL (3,[(1,1,3),(2,4,0)]))) (RN (RL (8,[])) (RL (3,[(3,1,2)])))) (RN (RN (RN (RL (3,[(1,0,1)])) (RL (6,[(1,2,3)]))) (RL (8,[(0,1,2)]))) (RN (RL (0,[(0,0,2),(3,4,3)])) (RL (0,[(0,1,3)]))))))))
def s13_t : Tabs := (87,81,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RN (RN (RL (16,24)) (RL (20,22))) (RL (2,1))) (RN (RN (RL (23,31)) (RL (27,26))) (RL (19,1)))) (RN (RN (RN (RL (25,29)) (RL (14,24))) (RL (3,18))) (RN (RL (13,31)) (RL (10,18))))) (RN (RN (RN (RN (RL (13,12)) (RL (10,9))) (RL (20,18))) (RN (RL (14,12)) (RL (3,0)))) (RN (RN (RN (RL (13,29)) (RL (20,4))) (RL (14,30))) (RN (RL (2,26)) (RL (17,0)))))) (RN (RN (RN (RN (RN (RL (13,9)) (RL (2,24))) (RL (17,1))) (RN (RL (13,8)) (RL (25,1)))) (RN (RN (RN (RL (27,31)) (RL (15,26))) (RL (11,9))) (RN (RL (17,18)) (RL (13,30))))) (RN (RN (RN (RN (RL (2,0)) (RL (13,4))) (RL (15,29))) (RN (RL (10,26)) (RL (6,22)))) (RN (RN (RN (RL (13,1)) (RL (21,22))) (RL (2,5))) (RN (RL (23,29)) (RL (17,26))))))) (RN (RN (RN (RN (RN (RN (RL (16,18)) (RL (25,31))) (RL (7,5))) (RN (RL (10,24)) (RL (19,29)))) (RN (RN (RN (RL (25,24)) (RL (14,28))) (RL (6,4))) (RN (RL (2,4)) (RL (10,28))))) (RN (RN (RN (RN (RL (2,18)) (RL (10,30))) (RL (14,31))) (RN (RL (10,8)) (RL (6,18)))) (RN (RN (RN (RL (15,31)) (RL (20,28))) (RL (23,18))) (RN (RL (16,28)) (RL (17,22)))))) (RN (RN (RN (RN (RN (RL (19,18)) (RL (6,5))) (RL (19,31))) (RN (RL (2,8)) (RL (2,12)))) (RN (RN (RN (RL (16,0)) (RL (19,24))) (RL (13,0))) (RN (RL (21,29)) (RL (14,29))))) (RN (RN (RN (RN (RL (13,5)) (RL (13,28))) (RL (17,24))) (RN (RL (23,22)) (RL (10,0)))) (RN (RN (RN (RL (3,1)) (RL (25,18))) (RL (10,12))) (RN (RL (27,29)) (RL (17,29)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0 : List StP := [([w45,w66,w87,w111,w117],[5,15,9,7,1,4,76,80,67]),([w11,w33,w66,w78,w109],[5,4,2,48,1,6,70,15,12,51])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := rfl
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w64,w86,w96,w109,w117,w128],[3,8,1,6,2,5,27,10,62,63,60,16,54,47,33,59]),([0x5555aaaa5555aaaa,w78,w96,w109,w117],[7,5,4,9,28,38,41,2,1,3,11,17,8,42,22,72,85,131]),([w66,w78,w87,w105,w117,w128],[5,15,4,1,9,2,6,40,32,18,7,29,12,93])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_G5x1 : List StP := [([0x0fff0ccc0fff0ccc,w66,w78,w87,w109,w117],[5,4,21,2,13,6,1,9,15,142]),([0x0333000003330000,w66,w78,w87,w109,w117],[5,4,1,7,6,13,10,2,9,12,3,148]),([w11,w66,w78,w87,w109,w117],[4,5,2,21,9,1,12,3,6,30,51,154,157,0]),([0x3333300033333000,w66,w78,w87,w109,w117],[4,5,6,13,11,9,1,21,20,7,30,137,148]),([w66,w78,0xcfffcccccfffcccc,w87,w109,w117],[5,4,6,13,2,11,3,1,7,15,162,163])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x1_ok : K true s13_T s13_t 4 s13_D4 s13_G5x1 = true := rfl
noncomputable def s13_G5x2 : List StP := [([w66,w68,w78,w87,w117],[36,5,4,15,7,2,1,29,45,21,129,126,128]),([w66,w78,w87,w109,w117,0xfffffcccfffffccc],[5,4,21,2,6,13,1,7,30,3,12,142,85,110]),([w45,w66,w96,w109,w111,w117],[5,3,8,10,9,7,6,31,2,18,4,20,57,25,93,0]),([w66,w78,w87,0xf333f000f333f000,w109,w117],[7,4,5,6,13,21,1,3,30,148]),([w66,w78,w87,0xfccc0000fccc0000,w109,w117],[7,4,5,3,11,1,12,2,20,18,15,6,51,140,155,156])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x2_ok : K true s13_T s13_t 4 s13_D4 s13_G5x2 = true := rfl
noncomputable def s13_G5x3 : List StP := [([w66,w85,w96,w109,w117,w128],[5,27,3,28,8,9,2,18,6,7,1,12]),([w58,w64,w78,w109,w117,w128],[19,1,9,2,8,10,4,6,32,14,31,18,7,12,121]),([w45,w58,w66,w109,w117,w128],[1,8,3,9,10,2,27,18,19,6,14,7,53,25,107]),([w45,w66,w85,w96,w109,w117],[5,7,3,8,1,9,4,27,2,39,20,6,25,92]),([w45,w66,w87,w109,w117,w128],[5,10,1,3,9,2,18,4,15,6,29,7,56,25,93]),([w42,w45,w66,w78,w87,w117],[5,9,10,15,7,2,12,33,52,6,25,144,0]),([w33,w66,w78,w109,w117,w131],[5,7,1,4,2,9,19,20,13,15,98,85])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x3_ok : K true s13_T s13_t 4 s13_D4 s13_G5x3 = true := rfl
noncomputable def s13_G5x4 : List StP := [([w66,w84,w85,w96,w109,w117],[5,27,3,8,9,28,2,6,18,12,7,1]),([0x5555500055555000,w78,w87,w109,w117,w131],[7,21,4,5,13,1,74,30,19,135,159,160])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x4_ok : K true s13_T s13_t 4 s13_D4 s13_G5x4 = true := rfl
noncomputable def s13_G5x5 : List StP := [([w66,w84,w96,w109,w117,w128],[5,27,3,28,8,37,2,6,1,73,18,26,7,12,87]),([w45,w57,w66,w78,w109,w117],[4,1,3,10,9,6,7,14,2,13,19,11,15,20,25,98,112]),([w45,w55,w66,w78,w109,w117],[4,10,3,15,9,64,22,7,6,2,13,1,14,25]),([w45,w58,w63,w78,w109,w117],[19,8,9,4,10,1,7,2,12,47,14,20,6,116]),([w45,w66,w78,w87,w104,w117],[5,15,10,9,7,1,2,12,33,52,6,49,29,151,148,0]),([w66,w87,w111,w117],[39,4,5,21,12,15,50,2,106,93,143]),([w66,w78,w87,w111,w117],[14,12,5,4,15,36,1,106,143,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x5_ok : K true s13_T s13_t 4 s13_D4 s13_G5x5 = true := rfl
noncomputable def s13_G5x6 : List StP := [([w33,w66,w78,w102,w109,w117],[5,1,4,3,48,11,13,32,10,58,98,154,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x6_ok : K true s13_T s13_t 4 s13_D4 s13_G5x6 = true := rfl
noncomputable def s13_G5x7 : List StP := [([w63,w86,w96,w109,w117,w128],[3,8,1,2,5,27,10,62,63,60,6,54,47,33,59,87]),([w57,w66,w78,w109,w117,w128],[10,1,3,2,14,6,9,4,19,32,15,18,7,13,111,85,110,98]),([w55,w66,w78,w109,w117,w128],[10,3,15,2,23,9,4,64,66,1,14,50,18,7,13,85,114]),([w58,w63,w78,w109,w117,w128],[19,1,9,2,8,10,4,32,14,31,18,6,7,12,117]),([w25,w66,w78,w109,w117,w128],[1,3,19,2,6,9,4,66,44,18,7,13,95,119,85,98]),([w66,w87,w102,w109,w117,w128],[4,5,2,6,21,1,32,10,3,50,58,48,18,29,13,98,139]),([w66,w78,w87,w104,w117,w128],[5,15,4,9,2,1,40,32,6,7,29,12,93,143,144]),([w25,w45,w66,w78,w109,w117],[1,3,19,9,16,6,7,4,2,13,44,75,20,25,29,122,110,85,98,150])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x7_ok : K true s13_T s13_t 4 s13_D4 s13_G5x7 = true := rfl
noncomputable def s13_D5 : BTree StP := (BN (BN (BN (BN (BL s13_G5x0) (BN (BL s13_G5x1) (BL s13_G5x2))) (BL [])) (BL s13_G5x3)) (BN (BN (BL s13_G5x4) (BL s13_G5x5)) (BN (BL s13_G5x6) (BL s13_G5x7))))
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LN (LN (LN (LN (LL s13_B s13_W s13_I4 s13_G5x0_ok) (LN (LL s13_B s13_W s13_I4 s13_G5x1_ok) (LL s13_B s13_W s13_I4 s13_G5x2_ok))) levelEmpty) (LL s13_B s13_W s13_I4 s13_G5x3_ok)) (LN (LN (LL s13_B s13_W s13_I4 s13_G5x4_ok) (LL s13_B s13_W s13_I4 s13_G5x5_ok)) (LN (LL s13_B s13_W s13_I4 s13_G5x6_ok) (LL s13_B s13_W s13_I4 s13_G5x7_ok))))
noncomputable def s13_G6x0 : List StP := [([w63,w78,w86,w96,w109,w117],[28,55,3,12,68,5,4,8,11,17,1,69,23,10,81,85,83,84,88,89,90,0]),([w66,w78,w82,w109,w117],[8,13,34,24,17,2,3,11,85,96,98,83]),([w57,w66,w78,w109,w117],[13,6,7,3,11,1,2,19,15,10,4,85,103,109,98,0]),([w55,w66,w78,w109,w117],[4,22,23,10,13,3,11,15,36,2,1,106,113,108,0]),([w58,w63,w78,w109,w117],[19,1,11,17,23,12,4,7,10,2,8,13,106,116,115,0]),([w53,w58,w78,w109,w117],[2,1,61,7,46,8,6,19,11,108,103,105,100]),([w59,w66,w78,w109,w117],[55,17,16,11,3,24,8,2,85,105,112]),([w52,w66,w78,w87,w117],[23,7,36,1,15,16,5,20,4,44,2,129,85,107,0]),([w63,w78,w96,w109,w117,w126],[11,17,7,3,8,2,5,27,1,106,105,0]),([w8,w53,w78,w96,w109,w117],[8,16,1,11,3,2,24,22,61,38,5,10,105,85,134,135,0]),([w43,w66,w78,w87,w117],[13,4,5,36,6,20,3,7,2,106,136]),([0x2222000022220000,w45,w66,w78,w96,w109,w117],[3,8,5,9,28,4,7,10,2,26,20,6,1,105,85,0]),([w25,w66,w78,w109,w117],[16,1,35,23,3,19,11,2,4,44,106,103,153,107,0]),([w66,w78,w87,w102,w109,w117],[5,13,21,10,12,1,4,11,6,36,98,141,85,158,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x0_ok : K true s13_T s13_t 5 s13_D5 s13_G6x0 = true := rfl
noncomputable def s13_G6x1 : List StP := [([w45,w66,0xcc00ff00cc00ff00,w78,w96,w109,w117],[5,3,4,9,1,7,6,22,23,10,2,12,8,26,25,30,149,98])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x1_ok : K true s13_T s13_t 5 s13_D5 s13_G6x1 = true := rfl
noncomputable def s13_G6x2 : List StP := [([w66,w78,w96,w109,w117,0xffff5500ffff5500],[7,3,8,10,24,1,23,42,5,45,105,90,124,125]),([w66,w68,w78,w96,w109,w117],[11,17,5,4,3,8,7,23,2,105,127,130,0]),([w66,w78,0xf0f0a0a0f0f0a0a0,w109,w117],[17,34,13,6,3,24,8,11,2,85,105,98]),([w66,w78,w96,0xff00aa00ff00aa00,w117],[13,1,43,8,11,2,10,3,24,106,105]),([0xa0a0f0f0a0a0f0f0,w66,w78,w109,w117],[5,11,4,17,3,7,8,2,1,98,105]),([w45,0x8888aaaa8888aaaa,w66,w78,w96,w109,w117],[3,8,1,7,9,10,6,16,14,2,5,26,20,105,85,147]),([w66,w78,w87,w104,w117],[5,15,11,16,10,2,1,6,35,4,29,106,143,103,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x2_ok : K true s13_T s13_t 5 s13_D5 s13_G6x2 = true := rfl
noncomputable def s13_G6x3 : List StP := [([w66,w78,w84,w96,w109,w117],[7,3,11,5,4,1,12,17,8,18,103,84,102,94,0]),([0x0000eeee0000eeee,w66,w78,w96,w109,w117],[2,34,8,3,4,1,12,24,5,77,103,90,86,104]),([w64,w66,w78,w96,w109,w117,w128],[3,8,2,6,14,1,9,5,28,4,37,31,18,7,12,90,91,121,0]),([w45,w66,w96,w109,w117,w128],[5,3,8,1,10,9,2,6,14,7,65,4,16,42,22,82,92,93,138,0]),([w66,w78,w96,w105,w109,w117,w128],[5,3,4,2,6,9,8,23,10,37,18,7,1,12,93,90,0]),([w42,w45,w66,w78,w96,w109,w117],[5,3,10,8,9,7,4,6,1,2,12,26,25,149,146,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x3_ok : K true s13_T s13_t 5 s13_D5 s13_G6x3 = true := rfl
noncomputable def s13_G6x4 : List StP := [([w45,w58,w66,w78,w109,w117],[8,1,11,6,4,10,14,9,7,3,22,2,19,34,105,98,108,112,122,0]),([w8,w45,w66,w78,w96,w109,w117],[9,1,8,7,3,4,16,10,6,5,14,2,12,46,38,26,20,132,86]),([w45,w66,w78,w87,w109,w117],[5,4,3,1,7,6,14,9,21,10,2,16,15,141,149,85,129,98,122,0]),([w13,w45,w66,w78,w96,w109,w117],[4,9,5,7,3,17,1,22,10,6,8,23,2,12,26,49,29,152]),([w66,w78,w87,w109,w117,w131],[5,21,45,16,13,1,4,2,9,11,30,3,98,85,161,141,103,0]),([w66,w96,w109,w111,w117],[39,4,5,3,9,12,8,2,106,93,145,0]),([w66,w78,w96,w109,w111,w117],[14,5,4,12,3,8,11,17,106,145,93,0]),([w66,w78,0xccccffccccccffcc,w96,w109,w117],[5,14,12,21,3,10,1,17,43,9,4,11,98,90,85,83,149,166,167])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x4_ok : K true s13_T s13_t 5 s13_D5 s13_G6x4 = true := rfl
noncomputable def s13_G6x5 : List StP := [([w33,w66,w78,w87,w109,w117],[5,21,4,2,45,1,13,9,3,98,85,164,141,165,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x5_ok : K true s13_T s13_t 5 s13_D5 s13_G6x5 = true := rfl
noncomputable def s13_G6x6 : List StP := [([w45,w61,w66,w78,w96,w109,w117],[3,4,1,7,6,14,43,9,2,13,5,8,46,40,26,25,30,103,98,85,122,0]),([w66,w85,w96,w109,w117],[39,5,27,3,22,1,9,12,8,2,28,106,84,92,0]),([w66,w78,w85,w96,w109,w117],[14,5,4,12,3,1,11,17,8,106,84,92,0]),([w45,w63,w66,w78,w96,w109,w117],[3,8,5,9,1,7,28,6,2,4,14,33,41,26,20,84,83,85,0]),([w66,w78,0xcccceeeecccceeee,w96,w109,w117],[17,14,11,16,1,8,6,9,10,3,24,43,105,85,98,99,90,133]),([w66,w78,w96,w104,w109,w117,w128],[5,3,4,2,9,8,10,6,37,7,1,12,93,145,146,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x6_ok : K true s13_T s13_t 5 s13_D5 s13_G6x6 = true := rfl
noncomputable def s13_G6x7 : List StP := [([w66,w86,w96,w109,w117,w128],[1,8,3,9,27,2,6,79,39,16,65,34,33,18,95,82,94,0]),([w58,w66,w78,w109,w117,w128],[1,11,8,3,6,10,2,14,4,19,31,7,105,98,120,111,119,85,0]),([w61,w66,w78,w96,w109,w117,w128],[3,2,6,14,4,1,9,5,8,46,40,37,18,7,30,13,95,98,119,85,0]),([w63,w66,w78,w96,w109,w117,w128],[3,8,2,1,9,5,28,6,14,37,31,18,7,12,90,87,0]),([w66,w78,w87,w109,w117,w128],[5,4,3,1,11,2,6,14,7,15,93,141,85,95,129,119,98,0]),([w45,w66,w78,w96,w104,w109,w117],[5,3,10,8,9,7,4,6,2,12,26,20,49,1,23,57,99,98,82,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G6x7_ok : K true s13_T s13_t 5 s13_D5 s13_G6x7 = true := rfl
noncomputable def s13_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G6x0) (BL [])) (BL s13_G6x1)) (BL s13_G6x2)) (BL [])) (BL s13_G6x3)) (BN (BL s13_G6x4) (BN (BL s13_G6x5) (BN (BL s13_G6x6) (BL s13_G6x7)))))
theorem s13_I6 : LevelNT true s13_T 6 s13_D6 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I5 s13_G6x0_ok) levelEmpty) (LL s13_B s13_W s13_I5 s13_G6x1_ok)) (LL s13_B s13_W s13_I5 s13_G6x2_ok)) levelEmpty) (LL s13_B s13_W s13_I5 s13_G6x3_ok)) (LN (LL s13_B s13_W s13_I5 s13_G6x4_ok) (LN (LL s13_B s13_W s13_I5 s13_G6x5_ok) (LN (LL s13_B s13_W s13_I5 s13_G6x6_ok) (LL s13_B s13_W s13_I5 s13_G6x7_ok)))))
noncomputable def s13_G7x0 : List StP := [([w66,w78,w86,w96,w109,w117],[12,1,16,4,8,3,6,7,11,103,97,82,0]),([w39,w66,w78,w96,w109,w117],[1,11,8,22,3,4,2,5,16,53,24,106,105]),([w58,w66,w78,w109,w117],[7,1,6,13,17,34,3,10,11,8,4,2,19,98,108,112,85,107,96,0]),([w61,w66,w78,w96,w109,w117],[42,6,13,24,3,1,11,2,5,8,40,78,103,98,123,107,85,0]),([w52,w66,w78,w96,w109,w117],[23,11,22,4,3,8,5,1,16,24,71,17,2,106,105,107,0]),([w63,w66,w78,w96,w109,w117],[3,8,5,11,17,16,2,1,6,12,4,13,41,106,84,82,115,0]),([w66,w78,w96,w109,w117,w126],[7,1,10,35,2,3,8,41,5,11,6,105,103,118,99,101,0]),([w8,w66,w78,w96,w109,w117],[9,1,16,8,3,10,2,24,6,11,17,12,5,13,38,106,86,118,90,0]),([w53,w66,w78,w96,w109,w117],[1,7,2,35,5,4,3,8,6,38,11,105,115,103,100,0]),([w43,w66,w78,w96,w109,w117],[4,11,5,3,6,17,22,8,7,56,2,106,136,0]),([w66,w78,w87,w109,w117],[7,5,4,6,13,21,3,11,16,1,2,15,99,85,141,103,107,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G7x0_ok : K true s13_T s13_t 6 s13_D6 s13_G7x0 = true := rfl
noncomputable def s13_G7x1 : List StP := [([w66,w78,w96,w104,w109,w117],[5,3,4,11,22,8,2,10,6,35,1,106,99,145,82,0]),([w13,w66,w78,w96,w109,w117],[4,5,22,9,3,1,2,6,35,11,17,8,106,99,168,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G7x1_ok : K true s13_T s13_t 6 s13_D6 s13_G7x1 = true := rfl
noncomputable def s13_G7x2 : List StP := [([w66,w78,w96,w109,w117,w128],[5,4,3,1,8,6,2,14,11,31,7,119,82,90,93,105,85,98,0]),([w45,w66,w78,w96,w109,w117],[5,3,8,1,4,6,10,7,14,9,2,16,20,122,82,149,105,85,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G7x2_ok : K true s13_T s13_t 6 s13_D6 s13_G7x2 = true := rfl
noncomputable def s13_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s13_G7x0) (BL [])) (BL [])) (BL s13_G7x1)) (BL [])) (BL [])) (BL s13_G7x2))
theorem s13_I7 : LevelNT true s13_T 7 s13_D7 := (LN (LN (LN (LN (LN (LN (LL s13_B s13_W s13_I6 s13_G7x0_ok) levelEmpty) levelEmpty) (LL s13_B s13_W s13_I6 s13_G7x1_ok)) levelEmpty) levelEmpty) (LL s13_B s13_W s13_I6 s13_G7x2_ok))
noncomputable def s13_G8x0 : List StP := [([w66,w78,w96,w109,w117],[7,4,1,6,5,13,17,3,16,8,11,2,107,99,82,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G8x0_ok : K true s13_T s13_t 7 s13_D7 s13_G8x0 = true := rfl
noncomputable def s13_D8 : BTree StP := (BL s13_G8x0)
theorem s13_I8 : LevelNT true s13_T 8 s13_D8 := (LL s13_B s13_W s13_I7 s13_G8x0_ok)
theorem s13_L : LowN true s13_R s13_T 9 := lowSearchT s13_B s13_I8 0 rfl
def s14_T : Nat := 0x1e1e1e1e1e1e1e1e
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_slice : SliceN true s14_R s14_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s14_B s0_B s0_L rfl
theorem s14_L : LowN true s14_R s14_T 4 := lowProjected (k := 3) s14_B s14_slice (by decide)
def s15_T : Nat := 0x1aee1aee1aee1aee
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
def s15_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x0000000000005555,4,[2,1,3]),(0x000000000000f0f0,4,[0,1,3]),(0x000000000000ff00,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s15_B s1_B s1_L rfl,mkSlice (w := 0) s15_B s3_B s3_L rfl,mkSlice (w := 4) s15_B s14_B s14_L rfl,mkSlice (w := 8) s15_B s6_B s6_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (0,[(3,1,2)]))) (RN (RL (0,[(0,1,2)])) (RL (2,[])))) (RN (RN (RL (2,[(1,0,1)])) (RL (2,[(3,0,1)]))) (RL (1,[(2,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (3,[]))) (RN (RL (1,[(0,0,2)])) (RL (3,[(3,1,2)])))) (RN (RN (RL (3,[(1,0,1)])) (RL (3,[(3,0,1)]))) (RL (1,[(3,0,2)])))))
def s15_t : Tabs := (14,43,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RN (RN (RL (2,0)) (RL (11,14))) (RL (9,8))) (RN (RN (RL (1,13)) (RL (6,13))) (RL (1,10)))) (RN (RN (RN (RL (12,8)) (RL (3,10))) (RL (11,13))) (RN (RL (12,4)) (RL (6,10))))) (RN (RN (RN (RN (RL (2,10)) (RL (2,13))) (RL (2,4))) (RN (RN (RL (11,15)) (RL (7,13))) (RL (12,0)))) (RN (RN (RN (RL (12,14)) (RL (3,15))) (RL (6,0))) (RN (RL (5,0)) (RL (7,15)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (1,15))) (RL (1,8))) (RN (RN (RL (11,10)) (RL (6,15))) (RL (2,8)))) (RN (RN (RN (RL (9,10)) (RL (3,13))) (RL (1,4))) (RN (RL (2,14)) (RL (6,14))))) (RN (RN (RN (RN (RL (9,13)) (RL (2,15))) (RL (6,4))) (RN (RL (12,13)) (RL (5,15)))) (RN (RN (RN (RL (5,13)) (RL (6,8))) (RL (9,15))) (RN (RL (5,4)) (RL (9,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D2 : BTree StP := BL []
theorem s15_I2 : LevelNT true s15_T 2 s15_D2 := levelEmpty
noncomputable def s15_G3x0 : List StP := [([w52,w83,w86,w96],[6,13,5,8,2,32,9,22]),([w52,w86,w87],[2,7,25,9,5,48,46]),([w52,w86,w87,w96],[2,7,25,9,46]),([w72,w86,w96,w109],[1,6,4,8,16,3,5,13]),([w66,w83,w86,w87],[4,27,25,3,2,7,48]),([w73,w86,w96,w109],[1,6,4,17,8,3,23,46]),([w86,w87,w98,w109],[1,12,25,5,9,3,46]),([w86,w96,w98,w109],[1,12,6,4,3,8,5]),([w52,w78,w86,w87],[3,5,9,1,35,34,48]),([w66,w78,w83,w87],[2,1,3,4,27,6,37,7,21]),([0x4f444f444f444f44,w66,w109],[2,17,1,4,9,26]),([w66,0xefccefccefccefcc,w96,w109],[2,1,26,17,22,15,19,23,8,40,14]),([w66,w69,w78,w87],[2,3,1,14,4,18,6,48]),([w52,w78,w87,w98],[1,7,12,3,36]),([w66,w78,w80,w87],[2,1,3,9,6,18,27,7,38,4]),([w66,0xb0a0b0a0b0a0b0a0,w78,w109],[2,4,1,3,8,15,6,21])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G3x0_ok : K true s15_T s15_t 2 s15_D2 s15_G3x0 = true := rfl
noncomputable def s15_D3 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s15_G3x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I2 s15_G3x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s15_G4x0 : List StP := [([w52,w86,w96,w109],[2,7,4,5,8,6,25,47,46,44,45,0]),([w66,w82,w86,w96,w109],[8,3,6,1,2,4,13,46]),([w37,w66,w86,w96,w109],[3,13,6,4,20,5,2,8,1,23,50,0]),([w66,w83,w86,w96,w109],[4,5,6,13,2,7,3,26,1,45,44,0]),([w38,w66,w86,w96,w109],[4,5,3,8,7,13,2,1,47,0]),([w66,w86,w87,w109],[6,1,7,5,4,3,2,9,49,47,48,46,0]),([w66,w86,w87,w96,w109],[6,1,7,3,2,4,46,45,0]),([w27,w66,w86,w109],[5,4,14,6,1,9,27,7,3,2,46,47,52]),([w52,w78,w86,w96,w109],[5,10,8,2,4,6,3,1,21,24,41,28,32,44,0]),([w41,w66,w86,w96,w109],[3,8,1,6,24,20,4,2,23,13,50,0]),([w43,w66,w86,w96,w109],[4,10,1,28,5,3,6,7,24,21,8,2,53,0]),([w66,w78,w82,w96,w109],[2,1,3,8,5,6,16,22,20,19,4,44,45]),([w37,w66,w78,w96,w109],[3,13,2,1,4,16,20,5,6,15,18,21]),([w66,w78,w83,w96,w109],[2,1,5,10,4,13,7,19,26,3,45,0]),([w38,w66,w78,w96,w109],[4,2,1,5,3,8,17,7,13,6,19]),([w66,w78,w86,w87,w109],[4,3,5,10,1,21,24,9,48,53,0]),([w27,w66,w78,w86,w109],[5,14,4,9,27,24,21,3,6,10,2,1,52]),([w49,w66,w87,w109],[1,7,2,12,4,3,5,6,9,48,49,54]),([w49,w66,w87,w96,w109],[1,7,2,12,6,4,8,29,3,54]),([w27,w49,w66,w109],[1,2,17,4,9,14,5,7,3,6,54,52,48,51,0]),([w66,w78,0xdcdcdcdcdcdcdcdc,w96,w109],[2,4,10,8,3,11,15,1]),([w50,w66,w78,w96,w109],[1,7,2,3,8,12,5,30,6,22,15]),([w66,w69,w78,w96,w109],[2,1,4,17,30,6,15,5,3,19,13,52,0]),([w51,w66,w78,w87,w109],[1,7,2,4,3,22,5,29,6,18,9,45,0]),([w66,w78,0xddccddccddccddcc,w96,w109],[2,4,10,8,3,11,15,1]),([w59,w66,w78,w96,w109],[2,1,3,8,16,20,4,6]),([w52,w66,w78,w87],[1,9,5,7,2,3,39,18,49,48,53,56,0]),([w52,w66,w78,w87,w96],[1,7,2,3,8,18,29,42,22,15,9,56,0]),([w66,w72,w78,w96,w109],[1,4,8,3,16,2,22,20,5,21,44,0]),([w40,w66,w78,w96,w109],[2,12,1,3,7,4,8,6,19,23,28,29,14]),([w66,w78,w80,w96,w109],[2,1,11,17,8,6,15,7,23,43,4,3,56,0]),([w41,w66,w78,w87,w109],[2,12,1,11,3,19,6,14,48,53,0]),([w66,w73,w78,w96,w109],[1,4,8,3,17,2,5,7,19,44,56,0]),([w66,0xc0f0c0f0c0f0c0f0,w78,w96,w109],[2,1,3,16,20,30,6,18,11,28]),([w66,w78,w87,w98,w109],[1,7,12,3,33,4,2,5,9,49,56,0]),([w50,w66,w78,w87,w109],[1,7,2,12,5,6,4,18,3,9,49,0]),([w66,w78,w87,w102,w109],[2,10,3,12,11,1,14,48]),([w40,w66,w78,w87,w109],[2,12,1,7,4,6,11,24,26,14,48,0]),([w66,w78,w96,w98,w109],[1,4,3,8,7,12,33,2,5,49,0]),([w66,w78,w96,w102,w109],[2,11,10,3,15,1,14,48])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := rfl
noncomputable def s15_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s15_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I3 s15_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s15_G5x0 : List StP := [([w66,w86,w96,w109],[5,3,4,8,1,7,6,13,2,45,46,47,44,0]),([w66,w78,w86,w96,w109],[5,3,11,8,10,13,44,45,46,47,0]),([w49,w66,w96,w109],[4,8,3,1,7,2,6,16,17,45,44,54,55,0]),([w51,w66,w78,w96,w109],[1,3,8,7,2,4,10,30,11,56,45,44,53,0]),([w52,w66,w78,w96,w109],[1,4,7,5,2,8,11,16,31,53,45,44,56,0]),([w41,w66,w78,w96,w109],[2,3,8,16,1,11,10,56,44,50,57,0]),([w43,w66,w78,w96,w109],[2,11,5,17,1,3,31,16,10,20,44,53,45,56,0]),([w66,w78,w87,w109],[2,1,12,7,5,11,10,3,9,53,48,49,56,0]),([w66,w78,w87,w96,w109],[2,1,12,7,3,10,56,53,48,49,0]),([w27,w66,w78,w109],[2,10,1,5,11,14,9,3,53,56,51,52,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := rfl
noncomputable def s15_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s15_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LN (LN (LN (LN (LN (LN (LL s15_B s15_W s15_I4 s15_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s15_G6x0 : List StP := [([w66,w78,w96,w109],[2,1,5,3,8,11,10,7,56,44,45,53,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G6x0_ok : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := rfl
noncomputable def s15_D6 : BTree StP := (BL s15_G6x0)
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_G6x0_ok)
theorem s15_L : LowN true s15_R s15_T 7 := lowSearchT s15_B s15_I6 0 rfl
def s16_T : Nat := 0x03ec03ec03ec03ec
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s3_B s3_L rfl,mkSlice (w := 1) s16_B s14_B s14_L rfl,mkSlice (w := 0) s16_B s0_B s0_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s16_t : Tabs := (3,7,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RL (2,1)) (RL (6,4))) (RN (RL (5,4)) (RL (8,12)))) (RN (RN (RL (5,1)) (RL (8,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D4 : BTree StP := BL []
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := levelEmpty
noncomputable def s16_G5x0 : List StP := [([w66,w78,w96,w109],[4,3,5,7,2,6,1,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0x88f088f088f088f0
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s17_B s11_B s11_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0xbebebebebebebebe
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s18_B s0_B s0_L rfl
theorem s18_L : LowN true s18_R s18_T 4 := lowProjected (k := 3) s18_B s18_slice (by decide)
def s19_T : Nat := 0xabeeabeeabeeabee
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_slice : SliceN true s19_R s19_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s19_B s18_B s18_L rfl
theorem s19_L : LowN true s19_R s19_T 5 := lowProjected (k := 4) s19_B s19_slice (by decide)
def s20_T : Nat := 0x03de03de03de03de
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
def s20_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x0000000000000f0f,4,[0,1,3]),(0x00000000000000ff,4,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_Y : ∀ q ∈ s20_Z, SliceN true s20_R s20_T q := by
  unfold s20_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s20_B s14_B s14_L rfl,mkSlice (w := 0) s20_B s7_B s7_L rfl,mkSlice (w := 0) s20_B s18_B s18_L rfl,by simp⟩
def s20_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s20_t : Tabs := (3,8,s20_C.map (mkCut true s20_Z),(RN (RN (RN (RL (1,0)) (RL (3,11))) (RN (RL (2,0)) (RL (4,12)))) (RN (RN (RL (1,5)) (RL (4,0))) (RN (RL (2,10)) (RL (7,5))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_W : TabsP true s20_R s20_T s20_t := ⟨cutsGoodT s20_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s20_D4 : BTree StP := BL []
theorem s20_I4 : LevelNT true s20_T 4 s20_D4 := levelEmpty
noncomputable def s20_G5x0 : List StP := [([w66,w78,w96,w109],[1,3,6,4,8,5,2,7,9,10,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_G5x0_ok : K true s20_T s20_t 4 s20_D4 s20_G5x0 = true := rfl
noncomputable def s20_D5 : BTree StP := (BL s20_G5x0)
theorem s20_I5 : LevelNT true s20_T 5 s20_D5 := (LL s20_B s20_W s20_I4 s20_G5x0_ok)
theorem s20_L : LowN true s20_R s20_T 6 := lowSearchT s20_B s20_I5 0 rfl
def s21_T : Nat := 0x03ce03ce03ce03ce
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s21_B s7_B s7_L rfl
theorem s21_L : LowN true s21_R s21_T 5 := lowProjected (k := 4) s21_B s21_slice (by decide)
def s22_T : Nat := 0x03cedede03cedede
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,16,24),(4,4,20)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000055555555,7,[1,2,3,4]),(0x0000000033333333,6,[3,0,4,2]),(0x0000000011111111,4,[3,2,4]),(0x00000000aaaaaaaa,4,[3,4,2,1]),(0x000000000f0f0f0f,5,[0,1,3,4]),(0x000000000f0f0000,4,[0,1,3]),(0x0000000000ff00ff,5,[1,0,4,2]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x00000000000000ff,4,[1,0,2]),(0x00000000aaaa0000,3,[3,2,1]),(0x0000000000330033,4,[0,4,2]),(0x00000000ffff0000,5,[0,1,2,3]),(0x0000000000000033,3,[0,2]),(0x000000000f000f00,4,[0,1,4]),(0x00000000aa00aa00,3,[4,2,1]),(0x00000000f0f0f0f0,4,[4,3,0,1]),(0x0000000033003300,4,[0,4,2]),(0x000000000000ff00,4,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s15_B s15_L rfl,mkSlice (w := 0) s22_B s16_B s16_L rfl,mkSlice (w := 0) s22_B s3_B s3_L rfl,phaseSlice (w := 1) (flip := true) s17_B s17_L rfl,mkSlice (w := 0) s22_B s5_B s5_L rfl,mkSlice (w := 16) s22_B s7_B s7_L rfl,mkSlice (w := 0) s22_B s19_B s19_L rfl,mkSlice (w := 8) s22_B s20_B s20_L rfl,mkSlice (w := 0) s22_B s18_B s18_L rfl,phaseSlice (w := 17) (flip := true) s11_B s11_L rfl,mkSlice (w := 0) s22_B s6_B s6_L rfl,mkSlice (w := 16) s22_B s21_B s21_L rfl,mkSlice (w := 0) s22_B s0_B s0_L rfl,mkSlice (w := 8) s22_B s7_B s7_L rfl,phaseSlice (w := 9) (flip := true) s11_B s11_L rfl,phaseSlice (w := 4) (flip := true) s10_B s10_L rfl,mkSlice (w := 8) s22_B s14_B s14_L rfl,mkSlice (w := 8) s22_B s18_B s18_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (4,[(0,2,3)]))) (RN (RL (0,[(2,1,3)])) (RL (13,[(1,0,2)])))) (RN (RN (RL (1,[(3,1,3)])) (RL (0,[(1,0,3),(0,4,2)]))) (RL (7,[(1,1,2)])))) (RN (RN (RN (RL (5,[(1,0,1)])) (RL (1,[(2,0,3)]))) (RL (0,[(3,2,3)]))) (RN (RN (RL (10,[(1,0,1)])) (RL (0,[(1,1,3),(0,4,2)]))) (RL (0,[(1,0,1),(0,2,3)]))))) (RN (RN (RN (RN (RL (1,[(1,1,3)])) (RL (1,[(1,0,3)]))) (RL (0,[(0,2,3)]))) (RN (RN (RL (7,[(1,1,3),(1,4,0)])) (RL (0,[(0,1,3)]))) (RL (0,[(1,0,1),(2,4,3)])))) (RN (RN (RN (RL (8,[(1,0,1)])) (RL (6,[]))) (RL (0,[(3,0,1),(1,0,1)]))) (RN (RN (RL (0,[(1,1,3),(2,4,0)])) (RL (0,[(0,2,3),(2,1,3),(1,5,4)]))) (RL (0,[(1,0,1),(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (11,[]))) (RN (RL (10,[(3,1,2)])) (RL (17,[])))) (RN (RN (RL (1,[(1,1,2)])) (RL (0,[(0,1,2)]))) (RL (15,[])))) (RN (RN (RN (RL (6,[(1,0,1)])) (RL (0,[(3,2,3),(3,0,1)]))) (RL (14,[]))) (RN (RN (RL (0,[(1,1,3)])) (RL (0,[(0,2,3),(2,1,3),(1,5,0)]))) (RL (13,[]))))) (RN (RN (RN (RN (RL (3,[])) (RL (0,[(3,0,1),(1,4,2),(0,5,3)]))) (RL (2,[(0,0,2)]))) (RN (RN (RL (0,[(3,0,3),(0,2,3)])) (RL (7,[(1,2,3)]))) (RL (0,[(1,0,1),(0,2,3),(2,4,3)])))) (RN (RN (RN (RL (10,[])) (RL (0,[(3,0,2)]))) (RL (7,[(3,1,2),(1,1,2)]))) (RN (RN (RL (0,[(3,1,3)])) (RL (5,[(1,0,2)]))) (RL (1,[(0,2,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (1,[(0,2,3),(0,0,2)]))) (RN (RL (4,[(1,0,1),(0,2,3)])) (RL (0,[(2,2,3)])))) (RN (RN (RL (0,[(1,0,3)])) (RL (0,[(3,0,3),(1,4,1)]))) (RL (0,[(1,0,1),(1,4,3)])))) (RN (RN (RN (RL (0,[(2,0,1)])) (RL (0,[(3,0,1),(0,2,3)]))) (RL (13,[(1,0,1)]))) (RN (RN (RL (12,[])) (RL (0,[(2,1,3),(1,4,0)]))) (RL (0,[(3,2,3),(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[(3,0,1)])) (RL (7,[(3,1,2)]))) (RL (1,[(0,0,2)]))) (RN (RN (RL (0,[(0,2,3),(1,0,3)])) (RL (0,[(0,1,3),(0,2,3)]))) (RL (0,[(1,0,1),(0,4,3)])))) (RN (RN (RN (RL (9,[])) (RL (8,[]))) (RL (4,[]))) (RN (RN (RL (8,[(3,0,2),(1,0,1)])) (RL (4,[(0,2,3),(1,4,0)]))) (RL (0,[(2,1,3),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (0,[(1,0,1)])) (RL (0,[(3,0,1),(1,4,2)]))) (RL (0,[(2,1,3),(0,2,3)]))) (RN (RN (RL (0,[(3,0,3)])) (RL (0,[(3,1,2)]))) (RL (11,[(1,1,2)])))) (RN (RN (RN (RL (7,[(1,0,1)])) (RL (7,[]))) (RL (2,[(3,0,2)]))) (RN (RN (RL (1,[(1,2,3)])) (RL (0,[(2,1,3),(3,4,2)]))) (RL (8,[(1,0,2)]))))) (RN (RN (RN (RN (RL (4,[(1,0,1)])) (RL (0,[(3,0,1),(3,4,2)]))) (RL (1,[(3,0,2)]))) (RN (RN (RL (3,[(0,0,1)])) (RL (8,[(3,0,2)]))) (RL (0,[(1,0,1),(0,2,3),(0,4,3)])))) (RN (RN (RN (RL (11,[(1,0,1)])) (RL (16,[]))) (RL (5,[]))) (RN (RN (RL (1,[(3,2,3)])) (RL (0,[(0,2,3),(1,4,1)]))) (RL (0,[(2,1,3),(1,0,1),(0,2,3)]))))))))
def s22_t : Tabs := (99,66,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RN (RL (4,5)) (RL (24,29))) (RL (3,27))) (RN (RL (2,26)) (RL (2,5)))) (RN (RN (RL (24,28)) (RL (15,31))) (RN (RL (9,13)) (RL (11,5))))) (RN (RN (RN (RL (7,5)) (RL (23,30))) (RN (RL (25,26)) (RL (7,21)))) (RN (RN (RL (10,26)) (RL (2,16))) (RN (RL (18,16)) (RL (15,30)))))) (RN (RN (RN (RN (RL (2,0)) (RL (11,13))) (RN (RL (3,5)) (RL (4,8)))) (RN (RN (RL (17,21)) (RL (6,30))) (RN (RL (3,26)) (RL (14,26))))) (RN (RN (RN (RL (1,5)) (RL (1,8))) (RN (RL (24,26)) (RL (9,26)))) (RN (RN (RL (4,0)) (RL (11,26))) (RN (RL (19,26)) (RL (22,26))))))) (RN (RN (RN (RN (RN (RN (RL (4,20)) (RL (25,28))) (RL (4,16))) (RN (RL (11,27)) (RL (2,20)))) (RN (RN (RL (18,26)) (RL (22,20))) (RN (RL (24,0)) (RL (12,28))))) (RN (RN (RN (RL (24,16)) (RL (25,27))) (RN (RL (4,28)) (RL (7,31)))) (RN (RN (RL (17,16)) (RL (7,30))) (RN (RL (1,21)) (RL (17,20)))))) (RN (RN (RN (RN (RL (1,0)) (RL (18,20))) (RN (RL (6,5)) (RL (4,13)))) (RN (RN (RL (9,8)) (RL (14,30))) (RN (RL (10,8)) (RL (15,27))))) (RN (RN (RN (RL (22,30)) (RL (15,13))) (RN (RL (24,8)) (RL (10,0)))) (RN (RN (RL (19,27)) (RL (12,13))) (RN (RL (1,16)) (RL (23,21)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0 : List StP := [([w78,w86,w96,w104,w129],[7,6,43,15,45,49,4,22,75,91,89,88]),([w46,w86,w96,w109,w117],[4,20,11,10,55,2,21,1,6,9,12,8,82,95,94,96]),([w46,w66,w103,w109,w117],[4,36,3,10,13,11,35,6,2,14,16,12,18,28,117,118]),([w12,w66,w78,w103,w104],[4,1,36,10,19,9,26,7,17,31,101,121,114,122]),([w41,w66,w78,0xff300000ff300000],[17,2,4,1,19,21,27,92,137,131]),([w78,w96,w99,w104],[3,66,5,26,46,15,92,131]),([w28,w78,w96,w104,w110,w117],[3,23,2,15,37,31,1,7,5,8,27,161,144,80]),([w28,w78,w96,w109,w110,w117],[3,37,2,47,23,31,5,1,7,4,15,52,73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_G5x1 : List StP := [([w10,w78,w86,w96,w104],[8,26,20,1,2,7,22,3,30,9,100,101,90,102]),([w10,w66,w78,w103,w104],[4,1,50,17,5,9,26,7,22,27,101,130,131,132]),([w66,w78,w79,w96,w104],[4,1,17,5,26,9,27,101,157,131]),([w66,w78,w96,w104,0xff00f0f0ff00f0f0],[4,3,1,5,9,22,54,101,159,131]),([w10,w78,w96,w104,w110],[3,5,1,23,9,7,46,17,160,101,80])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x1_ok : K true s22_T s22_t 4 s22_D4 s22_G5x1 = true := rfl
noncomputable def s22_D5 : BTree StP := (BN (BL s22_G5x0) (BL s22_G5x1))
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LN (LL s22_B s22_W s22_I4 s22_G5x0_ok) (LL s22_B s22_W s22_I4 s22_G5x1_ok))
noncomputable def s22_G6x0 : List StP := [([w78,w86,w96,0xfefefefefefefefe,w109,w117],[6,2,7,20,21,13,8,1,25,24,42,62,4,48,15,80,71,72,74,76,77,78]),([w37,w78,w86,w96,w109,w117],[13,2,8,6,7,20,21,4,12,15,3,65,25,75,70,78,81,72,83,73]),([w41,w66,w103,w109,w117],[1,3,13,38,2,16,36,35,12,6,24,114,111,81,113]),([w41,w66,w78,0xff30ff30ff30ff30,w117],[1,3,13,2,16,57,7,21,6,114,136,134,135,0]),([w41,w66,w78,w80,w117],[1,2,3,38,18,15,19,51,11,14,125,81,138]),([w66,w78,w80,w96,w117],[11,16,5,18,2,8,4,1,144,138,139]),([w78,w96,w104,w110,w117],[23,9,14,15,3,5,2,1,31,37,10,27,144,81,161,103,80,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x0_ok : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := rfl
noncomputable def s22_G6x1 : List StP := [([w78,w86,w96,w104,w117],[9,21,20,14,7,6,8,2,1,3,17,92,75,103,80,105,0]),([w12,w66,w78,w103,w109,w117],[4,10,19,6,1,24,9,11,12,35,7,2,30,114,119,98,115,81,120,117,101,0]),([w66,w78,w103,w104,w117],[9,36,14,19,16,1,6,2,3,17,92,123,114,0]),([w66,w78,w96,w103,w104,w117],[14,1,10,2,6,5,31,63,17,92,123,114,0]),([w22,w66,w78,w96,w103,w117],[4,22,42,10,5,1,33,26,14,6,8,2,125,124,106,118,126,123]),([w41,w66,w78,w104,w117],[9,3,7,38,4,10,16,19,2,17,114,81,140]),([w78,w96,w99,w109,w117],[3,6,24,8,61,5,7,15,92,112,0]),([w46,w66,w78,w96,w109,w117],[4,11,10,13,2,3,1,6,9,16,8,12,28,133,94,95,154,142,117,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x1_ok : K true s22_T s22_t 5 s22_D5 s22_G6x1 = true := rfl
noncomputable def s22_G6x2 : List StP := [([w22,w78,w86,w96,w117],[7,4,10,17,14,11,22,20,21,15,1,8,2,3,106,78,110,109,108,103,107,82,79]),([w66,w78,w103,w109,w117,w136],[4,10,19,6,2,11,18,9,12,35,29,34,7,24,118,116,117,94,81,115,0]),([w22,w66,w78,w103,w117],[4,16,33,6,26,19,7,2,1,3,124,115,118,106,126,123,125]),([w22,w41,w66,w78,w117],[14,29,22,7,33,11,4,3,2,19,21,125,141,106,140]),([w66,w78,w96,0xf3f3f0f0f3f3f0f0,w109,w117],[12,28,18,2,10,5,144,117,94,148]),([w78,w96,w109,w110,w117],[47,25,12,3,2,5,31,15,1,28,37,81,144,163,73,103,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x2_ok : K true s22_T s22_t 5 s22_D5 s22_G6x2 = true := rfl
noncomputable def s22_G6x3 : List StP := [([w78,w86,w96,w109,w117,w129],[7,8,6,13,20,15,21,14,29,32,4,25,59,2,75,85,73,91,78,86,87,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x3_ok : K true s22_T s22_t 5 s22_D5 s22_G6x3 = true := rfl
noncomputable def s22_G6x4 : List StP := [([w78,w86,w96,w109,w117,w135],[6,8,11,4,20,2,21,9,44,1,12,3,34,7,13,82,94,81,78,93,69,73,74,97,0]),([w66,w78,w103,w109,w117,w135],[4,10,5,6,2,11,60,9,12,3,40,34,7,13,118,127,94,117,81,115,0]),([w66,w78,w96,w105,w117],[7,18,16,9,5,4,23,8,1,2,104,147,133,143]),([w66,w78,w91,w96,w104],[3,17,42,8,4,1,20,27,26,30,92,152,102,0]),([w66,w78,w79,w96,w109,w117],[4,9,10,13,5,1,11,6,12,40,44,98,133,156,112,101,142,0]),([w10,w66,w78,w96,w104],[1,5,8,26,23,7,22,9,27,131,102,101,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x4_ok : K true s22_T s22_t 5 s22_D5 s22_G6x4 = true := rfl
noncomputable def s22_G6x5 : List StP := [([w10,w78,w86,w96,w109,w117],[10,20,1,24,11,21,6,13,9,12,7,2,3,30,74,82,98,78,81,73,69,99,101,0]),([w10,w66,w78,w103,w109,w117],[4,10,5,6,1,13,24,9,11,12,40,7,2,3,118,128,98,115,81,112,129,101,0]),([w66,w78,w96,w104,w128],[9,7,53,23,4,33,1,2,3,43,22,81,88,133,131]),([w45,w66,w78,w96,w104],[9,14,17,5,3,1,2,45,27,43,144,104,89,131]),([w66,w78,w96,w106,w117],[41,5,7,16,3,8,4,1,6,81,155,133,131]),([w66,w78,w96,0xff000f00ff000f00,w117],[18,5,7,16,9,4,14,6,29,81,158,112,107]),([w66,w78,w96,w104,w114,w117],[23,14,9,1,5,2,3,37,22,144,81,162,131]),([w66,w78,w96,w109,w114,w117],[41,12,3,9,1,5,8,28,81,144,162,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x5_ok : K true s22_T s22_t 5 s22_D5 s22_G6x5 = true := rfl
noncomputable def s22_D6 : BTree StP := (BN (BN (BN (BN (BL s22_G6x0) (BN (BL s22_G6x1) (BL s22_G6x2))) (BL [])) (BL s22_G6x3)) (BN (BL s22_G6x4) (BL s22_G6x5)))
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LN (LN (LN (LN (LL s22_B s22_W s22_I5 s22_G6x0_ok) (LN (LL s22_B s22_W s22_I5 s22_G6x1_ok) (LL s22_B s22_W s22_I5 s22_G6x2_ok))) levelEmpty) (LL s22_B s22_W s22_I5 s22_G6x3_ok)) (LN (LL s22_B s22_W s22_I5 s22_G6x4_ok) (LL s22_B s22_W s22_I5 s22_G6x5_ok)))
noncomputable def s22_G7x0 : List StP := [([w78,w86,w96,w109,w117],[7,6,2,13,8,21,20,12,15,1,14,25,11,3,92,68,69,78,67,0]),([w66,w78,w103,w109,w117],[4,10,2,18,6,19,25,24,36,12,35,11,1,14,3,70,92,68,115,0]),([w66,w78,w96,w103,w109,w117],[4,10,2,18,5,6,1,8,24,39,19,70,92,114,115,68,0]),([w41,w66,w78,w109,w117],[4,10,13,2,7,25,11,3,38,12,1,19,32,72,68,114,136,81,0]),([w41,w66,w78,w96,w109,w117],[1,13,8,2,38,12,5,3,114,68,72,142,81,136,0]),([w43,w66,w78,w96,w109,w117],[2,18,5,4,3,1,28,6,10,56,146,144,145]),([w66,w78,w87,w96,w109,w117],[48,18,3,58,40,4,10,8,81,149,144,142]),([w27,w66,w78,w96,w109,w117],[13,12,3,28,5,2,1,8,10,32,81,150,144,142])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x0_ok : K true s22_T s22_t 6 s22_D6 s22_G7x0 = true := rfl
noncomputable def s22_G7x1 : List StP := [([w66,w78,w96,w104,w117],[4,3,15,23,9,16,5,2,1,6,8,32,103,114,81,142,144,0]),([w66,w78,w96,w104,w109,w117],[23,9,5,12,1,2,32,10,144,103,81,142,125,0]),([w13,w66,w78,w96,w109,w117],[29,14,11,5,13,1,10,2,17,165,81,164,103,133]),([w22,w66,w78,w96,w117],[4,3,7,29,11,16,33,5,22,8,2,1,107,142,106,133,144,103,125,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x1_ok : K true s22_T s22_t 6 s22_D6 s22_G7x1 = true := rfl
noncomputable def s22_G7x2 : List StP := [([w66,w78,w96,w109,w117,w128],[1,15,8,13,64,11,12,23,3,25,114,68,84,81,142,0]),([w45,w66,w78,w96,w109,w117],[14,11,10,5,13,6,3,8,29,1,39,44,144,86,68,112,0]),([w66,w78,w91,w96,w109,w117],[3,10,42,18,8,12,1,20,6,11,2,34,92,151,112,0]),([w66,w78,w96,w109,w117,w135],[4,3,8,11,2,41,6,5,39,34,13,114,93,153,144,94,142,0]),([w10,w66,w78,w96,w109,w117],[1,5,10,9,7,2,11,13,6,24,30,125,133,99,68,142,0]),([0x0f0f00000f0f0000,w66,w78,w96,w109,w117],[5,8,28,15,7,16,2,11,13,41,30,92,114])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G7x2_ok : K true s22_T s22_t 6 s22_D6 s22_G7x2 = true := rfl
noncomputable def s22_D7 : BTree StP := (BN (BN (BN (BN (BL s22_G7x0) (BL s22_G7x1)) (BL [])) (BL [])) (BL s22_G7x2))
theorem s22_I7 : LevelNT true s22_T 7 s22_D7 := (LN (LN (LN (LN (LL s22_B s22_W s22_I6 s22_G7x0_ok) (LL s22_B s22_W s22_I6 s22_G7x1_ok)) levelEmpty) levelEmpty) (LL s22_B s22_W s22_I6 s22_G7x2_ok))
noncomputable def s22_G8x0 : List StP := [([w66,w78,w96,w109,w117],[4,3,15,10,2,18,5,25,6,29,8,11,1,39,14,67,142,68,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G8x0_ok : K true s22_T s22_t 7 s22_D7 s22_G8x0 = true := rfl
noncomputable def s22_D8 : BTree StP := (BL s22_G8x0)
theorem s22_I8 : LevelNT true s22_T 8 s22_D8 := (LL s22_B s22_W s22_I7 s22_G8x0_ok)
theorem s22_L : LowN true s22_R s22_T 9 := lowSearchT s22_B s22_I8 0 rfl
def s23_T : Nat := 0x02fc02fc02fc02fc
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s23_B s3_B s3_L rfl
theorem s23_L : LowN true s23_R s23_T 5 := lowProjected (k := 4) s23_B s23_slice (by decide)
def s24_T : Nat := 0x0256025602560256
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000000000ff,4,[1,2,0]) := mkSlice (w := 0) s24_B s14_B s14_L rfl
theorem s24_L : LowN true s24_R s24_T 5 := lowProjected (k := 4) s24_B s24_slice (by decide)
def s25_T : Nat := 0x8bfc8bfc8bfc8bfc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
def s25_Z : List SliceD := [(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,4,[0,1,3]),(0x0000000000001111,3,[2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s25_B s18_B s18_L rfl,mkSlice (w := 0) s25_B s8_B s8_L rfl,mkSlice (w := 0) s25_B s0_B s0_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s25_t : Tabs := (3,6,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RL (2,0)) (RL (11,10))) (RL (5,13))) (RN (RN (RL (5,1)) (RL (15,13))) (RL (8,12)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D4 : BTree StP := BL []
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := levelEmpty
noncomputable def s25_G5x0 : List StP := [([w66,w78,w96,w109],[1,2,6,3,5,4,9,8,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := rfl
noncomputable def s25_D5 : BTree StP := (BL s25_G5x0)
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LL s25_B s25_W s25_I4 s25_G5x0_ok)
theorem s25_L : LowN true s25_R s25_T 6 := lowSearchT s25_B s25_I5 0 rfl
def s26_T : Nat := 0x2e2e2e2e2e2e2e2e
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
def s26_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  intro q h; cases h
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s26_t : Tabs := (0,6,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D1 : BTree StP := BL []
theorem s26_I1 : LevelNT true s26_T 1 s26_D1 := levelEmpty
noncomputable def s26_G2x0 : List StP := [([w66,w78,w96],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G2x0_ok : K true s26_T s26_t 1 s26_D1 s26_G2x0 = true := rfl
noncomputable def s26_D2 : BTree StP := (BL s26_G2x0)
theorem s26_I2 : LevelNT true s26_T 2 s26_D2 := (LL s26_B s26_W s26_I1 s26_G2x0_ok)
theorem s26_L : LowN true s26_R s26_T 3 := lowSearchT s26_B s26_I2 0 rfl
def s27_T : Nat := 0xacfcacfcacfcacfc
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s27_B s26_B s26_L rfl
theorem s27_L : LowN true s27_R s27_T 4 := lowProjected (k := 3) s27_B s27_slice (by decide)
def s28_T : Nat := 0x000eb3bc000eb3bc
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8),(4,1,17)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
def s28_Z : List SliceD := [(0x0000000033333333,5,[0,2,3,4]),(0x0000000000ff00ff,7,[0,1,4,2]),(0x0000000003030303,4,[0,3,4]),(0x0000000000005555,4,[2,3,1]),(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x000000000f0f0f0f,6,[0,1,4,3]),(0x0000000005050505,4,[1,4,3]),(0x0000000055555555,5,[1,2,3,4]),(0x000000000a0a0a0a,4,[1,4,3]),(0x000000000000ffff,6,[0,2,3,1]),(0x000000000000aaaa,4,[2,1,3]),(0x00000000cccccccc,4,[4,3,2,0]),(0x0000000000000505,3,[1,3]),(0x0000000022222222,4,[2,3,4]),(0x0000000000330033,4,[0,2,4]),(0x00000000000000ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_Y : ∀ q ∈ s28_Z, SliceN true s28_R s28_T q := by
  unfold s28_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s28_B s23_B s23_L rfl,mkSlice (w := 0) s28_B s9_B s9_L rfl,mkSlice (w := 0) s28_B s3_B s3_L rfl,mkSlice (w := 0) s28_B s14_B s14_L rfl,mkSlice (w := 1) s28_B s20_B s20_L rfl,mkSlice (w := 0) s28_B s16_B s16_L rfl,mkSlice (w := 0) s28_B s6_B s6_L rfl,mkSlice (w := 0) s28_B s24_B s24_L rfl,mkSlice (w := 1) s28_B s14_B s14_L rfl,mkSlice (w := 0) s28_B s25_B s25_L rfl,mkSlice (w := 1) s28_B s18_B s18_L rfl,phaseSlice (w := 2) (flip := true) s27_B s27_L rfl,mkSlice (w := 0) s28_B s0_B s0_L rfl,mkSlice (w := 1) s28_B s14_B s14_L rfl,mkSlice (w := 0) s28_B s3_B s3_L rfl,mkSlice (w := 0) s28_B s8_B s8_L rfl,by simp⟩
def s28_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (1,[(1,2,3),(3,4,1)]))) (RL (1,[(1,2,3),(1,4,1)]))) (RN (RN (RL (4,[(1,1,2)])) (RL (1,[(1,2,3)]))) (RL (13,[])))) (RN (RN (RN (RL (6,[])) (RL (4,[(2,0,3)]))) (RL (4,[(1,1,2),(2,0,1),(1,5,3)]))) (RN (RN (RL (1,[(2,0,2),(1,1,2)])) (RL (15,[]))) (RL (1,[(1,1,2),(0,4,0)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (1,[(1,1,2),(0,4,3)]))) (RL (4,[(2,0,1),(1,1,2)]))) (RN (RN (RL (1,[(2,0,2)])) (RL (2,[(0,0,2)]))) (RL (1,[(3,1,2),(1,4,3)])))) (RN (RN (RN (RL (0,[(1,1,2)])) (RL (1,[(3,1,3),(3,4,0)]))) (RL (9,[(3,1,3)]))) (RN (RN (RL (9,[(1,1,3)])) (RL (5,[(0,0,2)]))) (RL (9,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (1,[(3,2,3),(1,1,2)]))) (RL (4,[(2,0,1)]))) (RN (RN (RL (9,[])) (RL (4,[(1,1,2),(1,1,3)]))) (RL (13,[(1,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (14,[]))) (RL (5,[(2,1,3),(1,1,2)]))) (RN (RN (RL (11,[])) (RL (1,[(3,1,2),(3,4,3)]))) (RL (1,[(1,1,2),(2,4,0)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (4,[(1,0,3),(2,4,1)]))) (RL (4,[(2,0,1),(1,4,3)]))) (RN (RN (RL (4,[(1,0,3)])) (RL (1,[(1,2,3),(0,4,0)]))) (RL (9,[(0,0,3)])))) (RN (RN (RN (RL (1,[])) (RL (5,[(3,1,3),(3,4,0)]))) (RL (1,[(3,2,3)]))) (RN (RL (1,[(1,1,3),(1,1,2)])) (RL (1,[(0,2,3),(1,4,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(2,0,1)])) (RL (4,[(1,1,2),(1,0,3),(2,5,1)]))) (RL (1,[(1,1,3),(2,4,2)]))) (RN (RN (RL (4,[(0,0,1),(1,1,2)])) (RL (1,[(2,1,2),(0,4,3)]))) (RL (9,[(0,1,3),(1,1,2)])))) (RN (RN (RN (RL (7,[])) (RL (1,[(2,1,3),(3,1,3)]))) (RL (9,[(1,1,2),(3,1,3)]))) (RN (RN (RL (4,[(1,0,1)])) (RL (1,[(3,2,3),(2,2,3)]))) (RL (5,[(1,1,2),(2,4,0)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (1,[(1,1,2),(2,4,3)]))) (RL (1,[(2,1,3)]))) (RN (RN (RL (5,[(1,1,2)])) (RL (7,[(1,1,2),(2,4,3)]))) (RL (1,[(3,2,3),(2,1,3)])))) (RN (RN (RN (RL (7,[(1,1,2)])) (RL (1,[(3,1,3),(1,4,0)]))) (RL (1,[(0,2,3)]))) (RN (RN (RL (1,[(2,1,3),(1,1,2)])) (RL (9,[(0,0,1)]))) (RL (5,[(1,1,3),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (1,[(0,0,1)])) (RL (6,[(3,1,2)]))) (RL (1,[(2,1,3),(3,4,0)]))) (RN (RN (RL (10,[])) (RL (9,[(1,1,2),(0,1,3),(0,5,0)]))) (RL (1,[(2,1,3),(3,1,3),(1,5,0)])))) (RN (RN (RN (RL (1,[(2,0,3)])) (RL (9,[(0,0,1),(1,1,2)]))) (RL (1,[(3,2,3),(1,1,2),(2,5,3)]))) (RN (RN (RL (1,[(1,1,3)])) (RL (5,[(3,2,3)]))) (RL (1,[(1,1,2)]))))) (RN (RN (RN (RN (RL (5,[(2,0,1)])) (RL (1,[(2,1,2)]))) (RL (1,[(2,1,3),(1,4,2)]))) (RN (RN (RL (6,[(1,0,1)])) (RL (15,[(3,0,2)]))) (RL (0,[(0,0,3)])))) (RN (RN (RN (RL (3,[(1,0,1)])) (RL (1,[(3,1,3)]))) (RL (12,[]))) (RN (RL (4,[(1,1,3),(1,4,0)])) (RL (1,[(0,1,3)]))))))))
def s28_t : Tabs := (94,66,s28_C.map (mkCut true s28_Z),(RN (RN (RN (RN (RN (RN (RN (RL (17,16)) (RL (17,20))) (RL (7,1))) (RN (RL (7,21)) (RL (8,10)))) (RN (RN (RL (2,0)) (RL (4,24))) (RN (RL (2,1)) (RL (5,10))))) (RN (RN (RN (RL (4,20)) (RL (8,11))) (RN (RL (15,14)) (RL (15,31)))) (RN (RN (RL (18,16)) (RL (17,23))) (RN (RL (3,0)) (RL (12,21)))))) (RN (RN (RN (RN (RL (2,10)) (RL (3,16))) (RN (RL (4,10)) (RL (9,11)))) (RN (RN (RL (17,1)) (RL (5,6))) (RN (RL (3,1)) (RL (9,21))))) (RN (RN (RN (RL (7,23)) (RL (3,10))) (RN (RL (8,24)) (RL (4,11)))) (RN (RN (RL (8,0)) (RL (2,24))) (RN (RL (18,22)) (RL (15,29))))))) (RN (RN (RN (RN (RN (RN (RL (7,6)) (RL (18,24))) (RL (2,11))) (RN (RL (2,26)) (RL (8,16)))) (RN (RN (RL (4,0)) (RL (5,1))) (RN (RL (2,22)) (RL (9,1))))) (RN (RN (RN (RL (7,11)) (RL (18,20))) (RN (RL (3,11)) (RL (2,27)))) (RN (RN (RL (17,21)) (RL (17,27))) (RN (RL (4,21)) (RL (15,23)))))) (RN (RN (RN (RN (RL (4,6)) (RL (5,21))) (RN (RL (8,20)) (RL (12,14)))) (RN (RN (RL (17,25)) (RL (5,20))) (RN (RL (17,0)) (RL (12,10))))) (RN (RN (RN (RL (2,6)) (RL (4,16))) (RN (RL (15,11)) (RL (4,23)))) (RN (RN (RL (2,16)) (RL (5,0))) (RN (RL (18,26)) (RL (17,11)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_W : TabsP true s28_R s28_T s28_t := ⟨cutsGoodT s28_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s28_D2 : BTree StP := BL []
theorem s28_I2 : LevelNT true s28_T 2 s28_D2 := levelEmpty
noncomputable def s28_G3x0 : List StP := [([w48,w66,w115,w120],[16,3,9,4,35,43,39,34,25,29,5]),([w15,w65,w78,w115],[5,4,8,14,28,2,9]),([0xbbbab3b0bbbab3b0,w78,w115,w117],[9,1,2,8,65,16,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G3x0_ok : K true s28_T s28_t 2 s28_D2 s28_G3x0 = true := rfl
noncomputable def s28_D3 : BTree StP := (BL s28_G3x0)
theorem s28_I3 : LevelNT true s28_T 3 s28_D3 := (LL s28_B s28_W s28_I2 s28_G3x0_ok)
noncomputable def s28_G4x0 : List StP := [([w66,w78,0xfff00c00fff00c00,w115,w120],[16,2,4,10,11,35,48,28,3,5,8,107,90,108,109]),([0x0000f3f00000f3f0,w66,w78,w115,w120],[1,2,16,4,10,5,11,3,110]),([w44,0x3f3c3f3c3f3c3f3c,w66,w115,w117],[5,7,33,3,19,9,4,55,57,38,25,29,18]),([w26,w44,w56,w115,w117],[5,9,33,7,3,19,25,29,16,10,18,118]),([w26,w48,w66,w115,w117],[33,5,1,9,4,3,19,25,43,10,17,30,18,0]),([w29,w54,w78,w115,w117],[2,1,6,3,30,10,56,18,124]),([w14,w29,w66,w78,w115],[11,4,2,16,6,5,44,3,28,35,18,54]),([w14,w20,w66,w78,w96],[4,1,2,16,5,15,3,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G4x0_ok : K true s28_T s28_t 3 s28_D3 s28_G4x0 = true := rfl
noncomputable def s28_G4x1 : List StP := [([w20,w66,w78,w115,w120],[2,1,4,16,3,11,10,5,110]),([w14,w66,w78,w115,w120],[1,2,16,4,11,6,3]),([w65,w78,w115,w116,w117],[1,2,5,4,8,38,9,17,10,26,142,0]),([w15,w66,w78,w115,w135],[5,4,14,3,6,2,44,9,20,37,19,0]),([w14,w65,w78,w115],[28,2,9,4,5,7,26,14,8,142,152])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G4x1_ok : K true s28_T s28_t 3 s28_D3 s28_G4x1 = true := rfl
noncomputable def s28_G4x2 : List StP := [([w66,w78,w115,w120,w138],[2,16,4,3,5,35,34,44,8,10,11,90,107,0]),([w66,w78,w115,w120,w137],[4,1,6,2,14,64,9,16,40,3,11,90,107,81,0]),([w14,w26,w66,w115,w128],[1,16,6,4,11,2,3,9]),([w26,w66,w113,w115,w117],[9,17,6,1,2,11,16,3]),([w7,w26,w66,w115,w117],[2,9,33,17,3,19,4,10,5,25,16,28,18,103]),([w26,w66,w115,w117,w125],[9,33,1,13,14,3,25,5,30,4,43,17]),([w66,w96,w113,w116,w117],[1,2,17,11,3,4,10,12]),([w44,w65,w78,w115,w117],[2,7,5,1,8,4,10,9,45,26,150,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G4x2_ok : K true s28_T s28_t 3 s28_D3 s28_G4x2 = true := rfl
noncomputable def s28_D4 : BTree StP := (BN (BL s28_G4x0) (BN (BL s28_G4x1) (BL s28_G4x2)))
theorem s28_I4 : LevelNT true s28_T 4 s28_D4 := (LN (LL s28_B s28_W s28_I3 s28_G4x0_ok) (LN (LL s28_B s28_W s28_I3 s28_G4x1_ok) (LL s28_B s28_W s28_I3 s28_G4x2_ok)))
noncomputable def s28_G5x0 : List StP := [([w23,w66,w78,w115,w116,w117],[5,11,4,6,2,8,22,51,1,38,9,17,10,80,83]),([w23,w44,w66,w78,w115,w117],[5,6,2,7,8,9,27,22,1,59,4,10,46,26,84,80]),([w60,w78,w115,w117],[14,1,2,13,8,5,4,11,82,79]),([w26,w44,w66,w115,w117],[5,11,2,9,3,4,6,13,1,45,19,117,0]),([w44,w66,w96,w115,w116,w117],[5,11,1,2,4,37,6,19,66,8,46,140]),([w44,0xbbbabbbabbbabbba,w78,w96,w115,w117],[7,6,1,2,5,3,37,8,20,18,117,143]),([w44,w56,w78,w96,w115,w117],[7,6,5,1,2,9,3,4,15,46,8,20,18,144,143,145,0]),([0x5555555055555550,w78,w96,w115,w117,w137],[9,4,2,1,5,17,14,41,20,50,12,34,28,153,154])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x0_ok : K true s28_T s28_t 4 s28_D4 s28_G5x0 = true := rfl
noncomputable def s28_G5x1 : List StP := [([w14,w66,w78,w96,w115,w137],[4,1,9,2,5,20,41,50,28,14,18,134,156])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x1_ok : K true s28_T s28_t 4 s28_D4 s28_G5x1 = true := rfl
noncomputable def s28_G5x2 : List StP := [([w26,w66,w78,w115,w117,w137],[2,6,4,1,14,5,32,9,17,40,3,11,79,82,119,75,103,0]),([w14,w26,w66,w78,w115,w117],[1,2,6,4,14,11,32,3,5,9,18,120,79,82,0]),([w29,w66,w78,w115,w117],[2,1,6,4,10,5,13,12,7,3,88,131,80,132,108,0]),([w66,w78,w96,w115,w117,w138],[1,2,4,5,6,12,3,19,16,9,8,20,15,11,80,83,136]),([w20,w66,w78,w96,w115,w117],[2,1,4,13,5,3,11,10,41,20,15,99,106,0]),([w15,w66,w78,w96,w115,w117],[1,2,13,4,6,12,3,5,8,11,113,131,0]),([w48,w66,w78,w96,w115,w117],[2,1,7,6,3,12,5,4,9,8,20,119,130,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x2_ok : K true s28_T s28_t 4 s28_D4 s28_G5x2 = true := rfl
noncomputable def s28_G5x3 : List StP := [([w29,w54,w78,w96,w109,w117],[2,13,15,1,30,3,10,61,124,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x3_ok : K true s28_T s28_t 4 s28_D4 s28_G5x3 = true := rfl
noncomputable def s28_G5x4 : List StP := [([w66,w78,w115,w120],[16,1,2,3,5,11,4,10,79,107,90,0]),([w66,w78,w115,w117,w120],[4,1,2,3,13,14,6,10,79,108,90,107,112,113,0]),([w54,w78,w96,w115,w117,w128],[1,2,6,3,15,7,13,16,29,8,18,30,124,123,117,0]),([w7,w66,w78,w96,w115,w117],[2,1,6,9,11,7,4,15,5,3,12,8,135,83,80,0]),([w66,w78,w115,w116,w117,w135],[1,2,6,5,4,3,31,38,9,17,19,15,20,127,131,0]),([w44,w66,w78,w115,w117,w135],[2,7,6,5,3,9,31,4,15,29,34,45,13,20,149,82,147,116,0]),([w14,w66,w78,w115,w135],[4,27,1,11,2,6,5,7,31,14,114,0]),([w66,w78,0xccccfffcccccfffc,w96,w115,w117],[1,2,7,11,4,6,12,3,9,19,8,157,104])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x4_ok : K true s28_T s28_t 4 s28_D4 s28_G5x4 = true := rfl
noncomputable def s28_G5x5 : List StP := [([w26,w66,w115,w117,w128],[14,2,13,6,10,4,17,1,114,117,0]),([w66,w96,w115,w116,w117,w128],[1,2,4,17,6,3,13,37,8,19,15,47,16,5,96,128,129,0]),([w29,w66,w78,w115,w117,w128],[2,3,1,10,6,7,13,18,5,114,88,0]),([w14,w66,w78,w96,w115,w128],[1,2,11,16,7,6,12,17,3,47,9,26,133,106,134,0]),([w66,w78,w96,w113,w115,w117],[9,1,2,11,7,6,4,15,10,3,129,135,0]),([w66,w78,w96,w115,w117,w125],[9,1,2,6,3,12,13,8,5,20,7,147,148,0]),([w65,w78,w115,w117],[13,1,14,8,2,5,4,7,142,80,151,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G5x5_ok : K true s28_T s28_t 4 s28_D4 s28_G5x5 = true := rfl
noncomputable def s28_D5 : BTree StP := (BN (BN (BN (BN (BN (BL s28_G5x0) (BL s28_G5x1)) (BL s28_G5x2)) (BL [])) (BL s28_G5x3)) (BN (BL s28_G5x4) (BL s28_G5x5)))
theorem s28_I5 : LevelNT true s28_T 5 s28_D5 := (LN (LN (LN (LN (LN (LL s28_B s28_W s28_I4 s28_G5x0_ok) (LL s28_B s28_W s28_I4 s28_G5x1_ok)) (LL s28_B s28_W s28_I4 s28_G5x2_ok)) levelEmpty) (LL s28_B s28_W s28_I4 s28_G5x3_ok)) (LN (LL s28_B s28_W s28_I4 s28_G5x4_ok) (LL s28_B s28_W s28_I4 s28_G5x5_ok)))
noncomputable def s28_G6x0 : List StP := [([w23,w66,w78,w115,w117],[12,27,5,11,8,6,2,4,7,82,69,83,0]),([w60,w78,w96,w109,w117],[5,21,7,3,12,8,9,13,1,14,74,102,76,67,0]),([w26,w66,w78,w115,w117],[3,2,7,1,6,14,4,11,79,75,103,108,81,0]),([w64,w78,w96,w109,w117,w128],[12,8,1,21,14,13,24,10,15,5,114,93,123,89]),([w66,w78,w96,w115,w116,w117],[1,2,5,11,4,3,51,6,22,32,9,17,69,141,80,83,127,0]),([w44,w66,w78,w96,w115,w117],[2,7,5,3,6,1,9,11,22,32,4,27,13,69,146,83,75,127,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G6x0_ok : K true s28_T s28_t 5 s28_D5 s28_G6x0 = true := rfl
noncomputable def s28_G6x1 : List StP := [([w66,w78,w96,w109,w117,w136],[1,3,21,4,8,5,14,12,24,36,13,15,9,10,23,93,99,88,98,76,72,100]),([w29,w66,w78,w96,w109,w117],[2,4,15,5,1,22,10,7,12,13,88,136,137,93,76,111,0]),([w66,w78,w96,w115,w117,w137],[1,4,27,2,5,32,6,12,7,23,11,114,155,79,83,0]),([w14,w66,w78,w96,w115,w117],[1,2,9,6,4,11,32,12,27,5,16,127,113,82,83,79,158,134,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G6x1_ok : K true s28_T s28_t 5 s28_D5 s28_G6x1 = true := rfl
noncomputable def s28_G6x2 : List StP := [([w66,w78,w96,w109,w120],[2,1,52,3,7,26,15,5,39,10,88,106,105,90,67,0]),([w66,w78,w96,w109,w117,w120],[4,1,21,10,3,13,31,12,15,88,106,67,105,90,0]),([w64,w78,w96,w109,w117],[7,22,4,1,8,23,24,15,49,21,10,75,121,93,122]),([w54,w78,w96,w109,w117,w128],[10,22,24,1,21,7,14,53,15,12,29,115,93,125,124,123,0]),([w66,w78,w115,w117,w135],[14,1,13,2,3,6,5,4,7,114,69,147,0]),([w65,w78,w96,w109,w117],[4,21,12,1,3,5,7,8,14,159,153,160,76,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G6x2_ok : K true s28_T s28_t 5 s28_D5 s28_G6x2 = true := rfl
noncomputable def s28_G6x3 : List StP := [([w8,w66,w78,w96,w109,w128],[22,8,42,15,7,1,17,6,90,91,89,85,67]),([w66,w96,w103,w109,w117,w128],[1,3,21,4,17,8,13,12,24,63,52,10,5,93,88,95,92,89,90,97]),([w26,w66,w96,w109,w117,w128],[12,2,10,14,15,13,8,3,1,114,96,115,89,0]),([w66,w78,w96,w115,w117,w128],[12,1,2,6,13,15,3,7,8,114,69,83,126,0]),([w29,w66,w78,w96,w109,w117,w128],[2,15,1,13,7,3,10,8,39,62,5,114,88,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G6x3_ok : K true s28_T s28_t 5 s28_D5 s28_G6x3 = true := rfl
noncomputable def s28_D6 : BTree StP := (BN (BN (BN (BN (BL s28_G6x0) (BL s28_G6x1)) (BL [])) (BL [])) (BN (BL s28_G6x2) (BL s28_G6x3)))
theorem s28_I6 : LevelNT true s28_T 6 s28_D6 := (LN (LN (LN (LN (LL s28_B s28_W s28_I5 s28_G6x0_ok) (LL s28_B s28_W s28_I5 s28_G6x1_ok)) levelEmpty) levelEmpty) (LN (LL s28_B s28_W s28_I5 s28_G6x2_ok) (LL s28_B s28_W s28_I5 s28_G6x3_ok)))
noncomputable def s28_G7x0 : List StP := [([0x8888888888888888,w66,w78,w96,w109,w117],[7,24,22,10,23,2,27,25,69,71,70]),([w39,w66,w78,w96,w109,w117],[36,58,8,14,3,2,7,1,6,23,75,68,71,72]),([w23,w66,w78,w96,w109,w117],[5,4,49,7,12,1,42,3,2,8,48,10,77,71,78,0]),([w8,w66,w78,w96,w109,w117],[8,13,12,14,3,2,36,1,5,30,6,86,75,87,0]),([w66,w78,w96,w103,w109,w117],[2,7,3,24,23,4,12,1,31,60,10,69,94,92,75,95,0]),([w26,w66,w78,w96,w109,w117],[3,2,7,23,4,12,1,10,14,8,67,73,104,101,75,85,72,0]),([w66,w78,w96,w115,w117],[9,1,2,5,11,4,3,12,6,7,13,8,73,83,75,69,127,81,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G7x0_ok : K true s28_T s28_t 6 s28_D6 s28_G7x0 = true := rfl
noncomputable def s28_G7x1 : List StP := [([w66,w78,w96,w109,w117,w128],[1,8,3,21,42,13,15,53,6,14,126,85,89,88,71,67,93,72,0]),([0x0000cccc0000cccc,w66,w78,w96,w109,w117],[2,3,10,24,5,12,13,36,7,69,138,85,139,76]),([w66,w78,w96,w109,w117,w135],[1,12,21,4,5,31,3,7,14,40,8,23,114,147,72,67,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G7x1_ok : K true s28_T s28_t 6 s28_D6 s28_G7x1 = true := rfl
noncomputable def s28_D7 : BTree StP := (BN (BL s28_G7x0) (BL s28_G7x1))
theorem s28_I7 : LevelNT true s28_T 7 s28_D7 := (LN (LL s28_B s28_W s28_I6 s28_G7x0_ok) (LL s28_B s28_W s28_I6 s28_G7x1_ok))
noncomputable def s28_G8x0 : List StP := [([w66,w78,w96,w109,w117],[9,1,21,8,3,5,14,7,12,4,13,6,81,72,73,85,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_G8x0_ok : K true s28_T s28_t 7 s28_D7 s28_G8x0 = true := rfl
noncomputable def s28_D8 : BTree StP := (BL s28_G8x0)
theorem s28_I8 : LevelNT true s28_T 8 s28_D8 := (LL s28_B s28_W s28_I7 s28_G8x0_ok)
theorem s28_L : LowN true s28_R s28_T 9 := lowSearchT s28_B s28_I8 0 rfl
def s29_T : Nat := 0x0288fcfc0288fcfc
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,17,25),(4,2,18)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x00000000aaaaaaaa,7,[1,2,3,4]) := mkSlice (w := 1) s29_B s15_B s15_L rfl
theorem s29_L : LowN true s29_R s29_T 8 := lowProjected (k := 7) s29_B s29_slice (by decide)
def s30_T : Nat := 0x888fb8bc888fb8bc
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_slice : SliceN true s30_R s30_T (0x0000000000ff00ff,6,[0,1,4,2]) := mkSlice (w := 0) s30_B s25_B s25_L rfl
theorem s30_L : LowN true s30_R s30_T 7 := lowProjected (k := 6) s30_B s30_slice (by decide)
def s31_T : Nat := 0x000ff8f0000ff8f0
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s31_B s16_B s16_L rfl
theorem s31_L : LowN true s31_R s31_T 7 := lowProjected (k := 6) s31_B s31_slice (by decide)
def s32_T : Nat := 0xabccabccabccabcc
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s32_B s8_B s8_L rfl
theorem s32_L : LowN true s32_R s32_T 5 := lowProjected (k := 4) s32_B s32_slice (by decide)
def s33_T : Nat := 0x08f008f008f008f0
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s33_B s3_B s3_L rfl
theorem s33_L : LowN true s33_R s33_T 5 := lowProjected (k := 4) s33_B s33_slice (by decide)
def s34_T : Nat := 0x000ea0ac000ea0ac
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,1,17)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x0000000000ff00ff,6,[0,1,4,2]) := mkSlice (w := 0) s34_B s12_B s12_L rfl
theorem s34_L : LowN true s34_R s34_T 7 := lowProjected (k := 6) s34_B s34_slice (by decide)
def s35_T : Nat := 0x88fafafa88fafafa
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,0,4),(3,17,25),(4,9,25)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x00000000ff00ff00,4,[0,1,2,4]) := mkSlice (w := 8) s35_B s10_B s10_L rfl
theorem s35_L : LowN true s35_R s35_T 5 := lowProjected (k := 4) s35_B s35_slice (by decide)
def s36_T : Nat := 0x0288028802880288
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,1,9)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s36_B s2_B s2_L rfl
theorem s36_L : LowN true s36_R s36_T 5 := lowProjected (k := 4) s36_B s36_slice (by decide)
def s37_T : Nat := 0x88f0fff088f0fff0
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,26,27),(1,25,27),(2,0,4),(3,0,8),(4,8,24)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_slice : SliceN true s37_R s37_T (0x00000000aaaaaaaa,4,[1,2,3,4]) := mkSlice (w := 1) s37_B s27_B s27_L rfl
theorem s37_L : LowN true s37_R s37_T 5 := lowProjected (k := 4) s37_B s37_slice (by decide)
def stop_T : Nat := 0x0ccc0fcf55554a0a
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,1,5),(3,6,14),(4,0,16),(5,0,32)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0x5555555555555555,9,[1,4,3,2,5]),(0xcccccccccccccccc,9,[4,5,0,3,2]),(0xff00ff00ff00ff00,9,[1,4,5,0,2]),(0x0000ffff0000ffff,8,[1,5,0,3,2]),(0x00ff00ff00ff00ff,7,[1,5,4,2,0]),(0x00000000ffffffff,7,[1,3,4,2,0]),(0x0055005500550055,5,[1,4,2,5]),(0x000f000f000f000f,6,[1,5,0,4]),(0x5500550055005500,7,[1,4,2,5]),(0x0033003300330033,5,[4,0,5,2]),(0x0000000000330033,4,[4,2,0]),(0x000000000000ffff,5,[1,3,0,2]),(0xf0f0f0f0f0f0f0f0,7,[1,4,5,0,3]),(0x0000555500005555,6,[1,5,3,2]),(0x00000000ff00ff00,6,[1,4,2,0]),(0x0000ff000000ff00,5,[1,0,5,2]),(0x0000000000030003,3,[0,4]),(0x0003000300030003,4,[0,5,4]),(0xaaaaaaaaaaaaaaaa,5,[2,3,4,1,5]),(0x5555555500000000,4,[2,3,4,1]),(0x0000f0f00000f0f0,5,[1,5,0,3]),(0x000000ff000000ff,4,[5,1,0,2]),(0xf0f00000f0f00000,4,[3,0,5,1]),(0x00000000cccccccc,6,[3,4,2,0]),(0xffff0000ffff0000,5,[2,3,0,5,1]),(0xc0c0c0c0c0c0c0c0,5,[4,5,0,3]),(0x0005000500050005,4,[1,4,5]),(0x5050505050505050,6,[1,4,3,5]),(0xcccc0000cccc0000,4,[2,3,0,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) stop_B s13_B s13_L rfl,mkSlice (w := 2) stop_B s22_B s22_L rfl,mkSlice (w := 8) stop_B s28_B s28_L rfl,mkSlice (w := 0) stop_B s29_B s29_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 0) stop_B s31_B s31_L rfl,mkSlice (w := 0) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 8) stop_B s9_B s9_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s6_B s6_L rfl,mkSlice (w := 0) stop_B s33_B s33_L rfl,mkSlice (w := 4) stop_B s34_B s34_L rfl,mkSlice (w := 0) stop_B s4_B s4_L rfl,mkSlice (w := 8) stop_B s16_B s16_L rfl,mkSlice (w := 8) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s0_B s0_L rfl,mkSlice (w := 0) stop_B s14_B s14_L rfl,phaseSlice (w := 1) (flip := true) s35_B s35_L rfl,phaseSlice (w := 32) (flip := true) s10_B s10_L rfl,mkSlice (w := 4) stop_B s36_B s36_L rfl,mkSlice (w := 0) stop_B s10_B s10_L rfl,phaseSlice (w := 20) (flip := true) s27_B s27_L rfl,mkSlice (w := 2) stop_B s16_B s16_L rfl,phaseSlice (w := 16) (flip := true) s37_B s37_L rfl,mkSlice (w := 6) stop_B s21_B s21_L rfl,mkSlice (w := 0) stop_B s8_B s8_L rfl,mkSlice (w := 4) stop_B s12_B s12_L rfl,phaseSlice (w := 18) (flip := true) s17_B s17_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (0,[(1,1,4),(0,5,3)]))) (RN (RL (0,[(3,1,4),(0,2,3)])) (RL (1,[(3,1,4),(1,5,0)])))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(3,5,1),(2,6,4)])) (RL (1,[(0,3,4),(1,0,4),(3,5,1)]))) (RL (3,[(1,1,2),(1,1,4),(0,6,0)])))) (RN (RN (RN (RL (12,[(1,2,3),(1,2,4),(0,6,0)])) (RL (14,[(1,1,2)]))) (RL (5,[]))) (RN (RN (RL (0,[(0,2,3),(0,3,4),(1,6,1)])) (RL (2,[(0,2,4),(1,1,4)]))) (RL (3,[(1,1,2),(1,5,4),(0,3,6)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(1,1,3),(3,6,4)])) (RL (21,[]))) (RN (RL (0,[(0,3,4),(1,1,3)])) (RL (28,[])))) (RN (RN (RL (0,[(2,1,4),(0,2,3)])) (RL (12,[(3,1,2),(1,5,3)]))) (RL (0,[(2,3,4),(3,1,4)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,1,2),(3,5,1)])) (RL (3,[(0,3,4),(3,5,1),(1,6,2)]))) (RL (0,[(1,1,3)]))) (RN (RN (RL (5,[(0,1,3),(0,3,4),(1,6,2)])) (RL (7,[(1,2,3)]))) (RL (1,[(1,1,2),(2,5,4),(1,6,0)])))))) (RN (RN (RN (RN (RN (RL (5,[(0,1,3),(1,5,2)])) (RL (2,[]))) (RN (RL (3,[(1,1,2),(3,5,4)])) (RL (2,[(2,2,4),(1,5,3)])))) (RN (RN (RL (0,[(0,2,3),(1,2,4),(0,6,3)])) (RL (2,[(2,1,4),(1,1,2)]))) (RL (1,[(1,1,2),(2,5,0)])))) (RN (RN (RN (RL (10,[(1,0,1)])) (RL (2,[(1,2,4)]))) (RL (0,[(0,1,4)]))) (RN (RN (RL (0,[(0,2,3),(3,3,4),(1,6,1)])) (RL (0,[(3,1,3),(1,5,4),(0,0,6)]))) (RL (1,[(1,1,2),(2,5,4),(3,5,4)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3),(1,1,4),(3,6,5)])) (RL (0,[(0,2,3),(1,5,1),(1,6,4)]))) (RN (RL (5,[(1,2,3),(1,2,4)])) (RL (1,[(3,0,1),(1,5,2),(2,6,4)])))) (RN (RN (RL (1,[(0,3,4),(1,0,4),(1,1,2),(1,7,0)])) (RL (3,[(0,0,4)]))) (RL (0,[(0,3,4),(1,3,4),(3,5,6)])))) (RN (RN (RN (RL (2,[(3,1,4),(2,2,4),(1,2,3)])) (RL (4,[(1,1,2)]))) (RL (0,[(1,1,3),(3,5,4)]))) (RN (RN (RL (0,[(0,2,3),(1,1,4)])) (RL (1,[(1,1,4),(0,5,3)]))) (RL (1,[(1,1,2),(1,0,1),(2,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(0,3,4),(1,1,2)])) (RL (0,[(3,1,4),(3,5,3)]))) (RN (RL (1,[(1,0,4),(1,1,2)])) (RL (12,[(3,1,2)])))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(1,5,6)])) (RL (12,[]))) (RL (0,[(1,3,4),(0,5,2)])))) (RN (RN (RN (RL (9,[(1,1,2),(2,4,3)])) (RL (7,[(0,0,1),(3,4,3)]))) (RL (0,[(2,3,4)]))) (RN (RN (RL (3,[(0,3,4),(1,1,2),(0,6,4)])) (RL (1,[(1,0,4),(2,5,1)]))) (RL (2,[(1,2,3),(1,5,4),(3,1,6)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(0,1,4),(1,6,3)])) (RL (0,[(0,2,3),(1,5,1),(1,1,4)]))) (RN (RL (0,[(1,1,4),(1,1,3),(0,6,4)])) (RL (1,[(3,0,1),(1,5,2)])))) (RN (RN (RL (12,[(1,2,3)])) (RL (1,[(0,3,4),(3,0,1),(1,6,2),(2,7,4)]))) (RL (0,[(2,1,4),(3,1,4)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,1,3)])) (RL (1,[(0,3,4),(3,5,1)]))) (RL (0,[(3,1,3),(1,5,4)]))) (RN (RN (RL (0,[(0,2,3),(0,3,4)])) (RL (1,[(1,1,4)]))) (RL (5,[(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (8,[(2,1,3),(1,4,2)])) (RL (4,[]))) (RN (RL (1,[(1,1,2),(1,0,4),(2,6,1),(0,5,4)])) (RL (1,[(2,1,4),(1,5,0)])))) (RN (RN (RL (2,[(1,2,3),(2,5,4)])) (RL (2,[(1,1,2)]))) (RL (5,[(1,3,4)])))) (RN (RN (RN (RL (10,[(3,1,2)])) (RL (8,[(3,2,3)]))) (RL (1,[(1,1,2),(1,0,4),(2,6,5)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(0,6,4),(1,7,0),(2,8,1)])) (RL (1,[(3,0,4),(2,1,4)]))) (RL (1,[(1,1,2),(2,5,4)]))))) (RN (RN (RN (RN (RL (9,[(1,0,3),(1,1,2)])) (RL (3,[(0,3,4),(1,5,1)]))) (RN (RL (0,[(2,1,4),(1,1,3),(0,6,4)])) (RL (2,[(3,1,2)])))) (RN (RN (RL (12,[(1,2,3),(3,5,1)])) (RL (2,[(1,1,4),(0,5,0)]))) (RL (0,[(3,1,3),(0,5,4)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,1,3),(0,5,4)])) (RL (2,[(2,1,4),(2,2,4),(1,6,1)]))) (RL (0,[(3,1,3),(3,3,4)]))) (RN (RN (RL (0,[(0,2,3),(1,1,4),(0,6,3)])) (RL (0,[(1,3,4),(1,1,4)]))) (RL (5,[(1,2,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,[(0,3,4),(1,1,2)])) (RL (1,[(1,1,2),(1,5,0),(2,5,0)]))) (RN (RL (0,[(0,2,3)])) (RL (1,[(1,0,1),(3,1,4),(1,6,0)])))) (RN (RN (RL (0,[(3,3,4),(0,2,3),(0,6,4)])) (RL (4,[(1,2,3)]))) (RL (1,[(1,1,2),(1,1,4),(0,6,3)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,5,4),(0,0,6),(0,3,4),(1,8,1)])) (RL (2,[(1,2,4),(0,5,0)]))) (RL (2,[(1,2,3),(1,1,4),(2,6,2)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(1,0,4),(0,7,6)])) (RL (1,[(1,0,4),(0,5,3)]))) (RL (1,[(1,1,2),(1,5,4),(3,0,6)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(1,1,3),(1,1,4)])) (RL (2,[(2,2,4),(0,2,4)]))) (RN (RL (0,[(1,1,3),(0,5,2)])) (RL (1,[(1,0,1),(1,5,4),(0,3,6)])))) (RN (RN (RL (15,[(1,1,2)])) (RL (14,[(1,2,3)]))) (RL (5,[(0,3,4),(1,5,2)])))) (RN (RN (RN (RL (0,[(0,2,3),(0,5,4)])) (RL (1,[(0,3,4),(1,0,4),(3,5,1),(1,7,2)]))) (RL (1,[(1,1,2),(3,0,4),(1,6,5)]))) (RN (RN (RL (0,[(2,1,4),(0,2,3),(0,3,4)])) (RL (1,[(0,1,4)]))) (RL (0,[(1,1,4)])))))) (RN (RN (RN (RN (RN (RL (3,[(0,3,4),(1,1,2),(3,5,1)])) (RL (1,[(0,3,4),(1,5,0)]))) (RN (RL (0,[(2,1,4),(0,3,4),(1,1,3)])) (RL (1,[(2,1,4)])))) (RN (RN (RL (0,[(3,3,4),(0,2,3),(2,6,4)])) (RL (1,[(3,0,4),(0,3,4)]))) (RL (1,[(1,1,2),(3,1,4),(1,6,0)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,1,3),(1,5,4)])) (RL (12,[(1,2,4)]))) (RL (0,[(2,1,4)]))) (RN (RN (RL (0,[(3,1,3),(0,2,3)])) (RL (3,[(1,1,4),(0,5,0)]))) (RL (5,[(2,3,4)]))))) (RN (RN (RN (RN (RL (7,[(0,0,1),(1,1,2)])) (RL (2,[(1,1,2),(1,5,4)]))) (RN (RL (1,[(1,0,4),(1,1,2),(0,5,6),(1,6,0)])) (RL (2,[(3,1,2),(1,5,3),(2,6,4)])))) (RN (RN (RL (2,[(2,1,4),(1,2,3),(1,6,1)])) (RL (1,[(3,3,4),(1,0,4)]))) (RL (0,[(2,3,4),(0,3,4)])))) (RN (RN (RN (RL (5,[(1,2,3),(0,1,3)])) (RL (1,[(0,3,4),(1,0,4),(3,5,1),(1,7,0)]))) (RL (1,[(3,0,4),(1,1,2),(2,6,4)]))) (RN (RN (RL (2,[(1,2,3),(1,5,1)])) (RL (0,[(1,1,4),(1,3,4),(0,6,2)]))) (RL (2,[(1,2,3),(1,1,2),(2,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (4,[(1,1,4)])) (RL (1,[]))) (RN (RL (0,[(1,1,3),(0,5,0)])) (RL (1,[(3,1,4),(1,0,1)])))) (RN (RN (RL (1,[(0,3,4),(1,0,4),(1,1,2)])) (RL (1,[(0,3,4),(1,0,4),(1,0,1)]))) (RL (0,[(3,1,4)])))) (RN (RN (RN (RL (3,[(0,3,4),(1,1,2),(1,5,1)])) (RL (12,[(1,2,4),(0,5,0)]))) (RL (1,[(1,1,2),(1,0,4),(0,6,5)]))) (RN (RN (RL (1,[(3,0,4),(0,3,4),(1,1,2)])) (RL (2,[(1,1,4),(2,5,2)]))) (RL (1,[(1,1,2),(3,5,4)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(1,1,4),(2,6,3)])) (RL (11,[(0,1,3)]))) (RN (RL (1,[(1,0,4),(1,1,2),(1,6,0)])) (RL (2,[(3,1,2),(1,5,3)])))) (RN (RN (RL (12,[(1,2,3),(1,1,2)])) (RL (3,[]))) (RL (0,[(3,3,4),(1,3,4)])))) (RN (RN (RN (RL (0,[(0,2,3),(3,5,4),(1,2,4),(0,7,3)])) (RL (1,[(0,3,4),(3,5,1),(1,6,0)]))) (RL (1,[(1,1,2),(3,0,4),(3,6,5)]))) (RN (RN (RL (0,[(2,1,4),(3,3,4),(0,2,3)])) (RL (12,[(0,0,4)]))) (RL (1,[(1,1,2),(1,0,1)])))))) (RN (RN (RN (RN (RN (RL (2,[(2,2,4),(1,2,3)])) (RL (3,[(0,3,4),(3,5,1)]))) (RN (RL (0,[(3,3,4),(1,1,3),(2,6,4)])) (RL (1,[(1,0,1),(1,5,4)])))) (RN (RN (RL (2,[(0,1,4),(1,2,3)])) (RL (1,[(0,3,4),(1,0,1),(3,5,6)]))) (RL (3,[(3,1,4),(1,1,2),(2,6,4)])))) (RN (RN (RN (RL (13,[(0,2,3)])) (RL (2,[(0,3,4),(2,2,4),(1,6,3)]))) (RL (2,[(1,2,3),(1,1,4),(2,6,5)]))) (RN (RN (RL (1,[(1,1,2),(0,5,4),(1,6,0),(2,7,1),(0,3,4),(1,8,9)])) (RL (3,[(0,1,4),(1,5,2)]))) (RL (0,[(2,1,4),(3,3,4),(3,6,2)]))))) (RN (RN (RN (RN (RL (3,[(0,3,4),(1,1,2),(1,5,1),(0,0,7),(3,8,4)])) (RL (0,[(0,2,3),(1,5,1),(2,6,4)]))) (RL (0,[(2,1,4),(0,3,4),(1,6,1)]))) (RN (RN (RL (0,[(2,1,4),(0,2,3),(1,1,3),(0,7,4)])) (RL (25,[]))) (RL (3,[(1,1,2),(1,5,4),(0,0,6)])))) (RN (RN (RN (RL (0,[(0,2,3),(3,5,4),(0,3,4),(1,7,1)])) (RL (2,[(3,1,4)]))) (RL (1,[(1,1,2),(1,1,4)]))) (RN (RN (RL (0,[(2,1,4),(3,1,4),(0,2,3)])) (RL (2,[(1,2,4),(1,1,2)]))) (RL (0,[(1,1,4),(2,5,3)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,2)])) (RL (13,[(2,1,3)]))) (RN (RL (2,[(1,2,3),(2,5,1)])) (RL (0,[(1,1,4),(2,3,4),(1,6,1)])))) (RN (RN (RL (5,[(3,3,4),(0,1,3)])) (RL (12,[(2,2,4)]))) (RL (0,[(1,3,4),(0,5,0)])))) (RN (RN (RN (RL (0,[(3,1,3),(0,2,3),(1,6,4),(0,0,7)])) (RL (0,[(0,2,3),(1,5,4),(0,0,6)]))) (RL (1,[(1,1,2),(1,0,4),(2,6,1)]))) (RN (RN (RL (0,[(2,1,4),(0,2,3),(0,3,4),(1,7,1)])) (RL (0,[(3,1,3),(0,3,4)]))) (RL (5,[(1,3,4),(0,5,1)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (0,[(0,2,3),(3,5,4),(1,5,1),(2,7,4)]))) (RN (RL (1,[(1,1,2),(1,0,4),(0,6,3)])) (RL (0,[(1,1,4),(1,5,3),(0,2,6)])))) (RN (RN (RL (0,[(0,2,3),(3,5,4)])) (RL (0,[(3,1,4),(0,2,3),(0,5,3)]))) (RL (1,[(1,1,2),(0,5,4),(1,6,0),(2,7,1)])))) (RN (RN (RN (RL (5,[(0,1,3)])) (RL (2,[(2,2,4),(1,5,3),(0,3,4),(1,7,1)]))) (RL (5,[(3,2,3)]))) (RN (RN (RL (0,[(2,1,4),(0,2,3),(1,1,3),(3,7,4)])) (RL (26,[]))) (RL (2,[(1,2,3),(2,5,4),(1,6,1)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (3,[(0,3,4)]))) (RN (RL (3,[(1,1,2),(2,5,4)])) (RL (27,[])))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(2,6,4)])) (RL (24,[(0,0,1)]))) (RL (1,[(3,1,4),(1,1,2)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,5,4),(0,3,4),(1,7,1)])) (RL (1,[(0,3,4),(1,0,4),(1,5,1)]))) (RL (0,[(1,1,3),(0,5,4),(1,1,6)]))) (RN (RN (RL (0,[(0,2,3),(3,1,3),(3,6,4)])) (RL (2,[(3,1,4),(1,5,2),(0,0,6)]))) (RL (3,[(1,1,2),(3,5,4),(2,5,4)]))))) (RN (RN (RN (RN (RL (0,[(0,2,3),(1,5,1)])) (RL (1,[(0,3,4),(1,5,0),(1,6,1)]))) (RN (RL (13,[(0,1,3)])) (RL (0,[(3,1,4),(2,5,3)])))) (RN (RN (RL (12,[(1,2,3),(1,5,1)])) (RL (0,[(1,1,3),(0,5,0),(0,6,2)]))) (RL (0,[(0,3,4),(1,3,4)])))) (RN (RN (RN (RL (1,[(0,3,4),(1,0,4),(1,1,2),(3,5,1)])) (RL (0,[(0,2,3),(1,1,3),(3,5,4),(1,7,1)]))) (RL (0,[(3,1,3),(3,5,4)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(1,6,0)])) (RL (3,[(1,1,4),(0,5,3)]))) (RL (0,[(3,1,4),(1,1,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(1,1,4),(1,2,3)])) (RL (5,[(3,2,4)]))) (RN (RL (3,[(0,0,4),(1,1,2)])) (RL (0,[(2,3,4),(1,1,4)])))) (RN (RN (RL (2,[(1,2,3),(1,5,4)])) (RL (2,[(2,1,4)]))) (RL (3,[(1,1,2),(1,1,4)])))) (RN (RN (RN (RL (2,[(1,2,3),(1,2,4),(2,5,4)])) (RL (0,[(0,2,3),(1,5,4),(0,0,6),(1,1,3),(3,7,8)]))) (RL (19,[]))) (RN (RN (RL (0,[(0,2,3),(1,1,3),(0,6,4)])) (RL (3,[(3,1,4)]))) (RL (0,[(1,3,4),(2,5,1)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3),(3,5,4)])) (RL (2,[(1,1,4),(1,1,2)]))) (RN (RL (0,[(1,1,3),(1,1,4)])) (RL (1,[(3,0,1),(1,5,2),(1,6,4)])))) (RN (RN (RL (2,[(2,1,4),(1,2,3)])) (RL (0,[(3,1,4),(3,2,3)]))) (RL (0,[(3,3,4)])))) (RN (RN (RN (RL (14,[(0,1,3),(1,4,2)])) (RL (0,[(0,2,3),(3,5,4),(1,6,1)]))) (RL (0,[(1,1,4),(3,5,3)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(2,6,4),(1,7,0)])) (RL (0,[(1,3,4),(0,5,0),(0,6,2)]))) (RL (0,[(2,1,4),(3,3,4)])))))) (RN (RN (RN (RN (RN (RL (9,[(1,1,2)])) (RL (1,[(0,3,4),(3,5,1),(1,5,0)]))) (RN (RL (3,[(3,1,4),(1,1,2)])) (RL (1,[(1,0,1)])))) (RN (RN (RL (0,[(2,1,4),(0,2,3),(1,1,3)])) (RL (0,[(0,2,3),(1,1,4),(3,5,6)]))) (RL (1,[(3,1,4),(1,1,2),(2,6,4)])))) (RN (RN (RN (RL (0,[(3,3,4),(0,2,3),(1,6,4)])) (RL (12,[(2,2,4),(1,5,3)]))) (RL (0,[(0,3,4)]))) (RN (RN (RL (17,[(1,0,1)])) (RL (1,[(0,1,4),(1,5,2)]))) (RL (3,[(1,1,2),(2,5,4),(3,6,3)]))))) (RN (RN (RN (RN (RL (11,[(0,0,1),(3,4,3)])) (RL (22,[]))) (RL (0,[(0,3,4),(1,5,1)]))) (RN (RN (RL (3,[(0,3,4),(1,1,2),(2,6,4)])) (RL (9,[]))) (RL (1,[(1,1,2),(1,5,4)])))) (RN (RN (RN (RL (4,[(1,2,3),(1,1,4)])) (RL (2,[(0,1,4)]))) (RL (0,[(3,1,3)]))) (RN (RN (RL (13,[(2,1,3),(0,2,3)])) (RL (1,[(1,1,4),(1,0,1)]))) (RL (0,[(2,1,3),(1,1,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (2,[(1,2,3)])) (RL (2,[(1,2,3),(1,5,1),(2,5,1)]))) (RN (RL (3,[(1,1,2)])) (RL (24,[])))) (RN (RN (RL (4,[(1,1,4),(2,5,3)])) (RL (1,[(0,3,4),(1,0,4)]))) (RL (3,[(1,1,2),(1,1,4),(0,6,3)])))) (RN (RN (RN (RL (3,[(0,3,4),(1,1,2),(1,5,1),(0,0,7)])) (RL (0,[(0,2,3),(1,1,3),(1,5,4),(0,0,7)]))) (RL (0,[(1,1,3),(2,5,4)]))) (RN (RN (RL (0,[(0,2,3),(1,1,3),(0,6,4),(1,1,7)])) (RL (1,[(1,0,4),(1,0,1)]))) (RL (0,[(3,1,4),(1,5,3)]))))) (RN (RN (RN (RN (RL (0,[(2,1,4),(0,2,3),(1,6,1)])) (RL (1,[(0,3,4),(1,5,0),(2,6,1),(3,5,1)]))) (RN (RL (1,[(1,0,4),(1,1,2),(1,0,1)])) (RL (1,[(1,0,1),(3,5,4)])))) (RN (RN (RL (0,[(0,2,3),(1,1,3),(3,5,4)])) (RL (0,[(3,1,4),(0,2,3),(2,5,3)]))) (RL (0,[(2,1,4),(1,1,3),(3,6,4)])))) (RN (RN (RN (RL (1,[(1,1,2),(0,3,4),(3,6,1),(1,6,5)])) (RL (2,[(2,1,4),(2,2,4),(1,6,3)]))) (RL (3,[(1,1,2),(1,5,4)]))) (RN (RN (RL (0,[(0,2,3),(3,1,3),(0,6,4)])) (RL (1,[(0,1,4),(1,5,0)]))) (RL (3,[(0,1,4),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (7,[(1,1,2)])) (RL (2,[(1,1,4)]))) (RN (RL (3,[(1,1,2),(0,5,4)])) (RL (1,[(2,1,4),(3,5,3)])))) (RN (RN (RL (2,[(3,1,4),(1,2,3)])) (RL (1,[(0,3,4),(1,0,1)]))) (RL (0,[(2,3,4),(1,5,1)])))) (RN (RN (RN (RL (0,[(0,2,3),(0,3,4),(1,5,4)])) (RL (1,[(0,3,4),(3,5,1),(1,6,2)]))) (RL (0,[(1,1,3),(0,5,4)]))) (RN (RN (RL (16,[])) (RL (3,[(1,1,4)]))) (RL (0,[(3,1,4),(1,3,4)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3),(2,5,4),(1,2,4),(0,7,0)])) (RL (2,[(1,1,4),(1,5,2)]))) (RN (RL (2,[(1,1,4),(1,2,3),(0,5,6),(1,6,1)])) (RL (1,[(3,0,1)])))) (RN (RN (RL (1,[(0,3,4),(1,0,4),(1,1,2),(0,6,7),(1,7,0)])) (RL (3,[(0,0,4),(0,5,3)]))) (RL (0,[(2,1,4),(0,3,4)])))) (RN (RN (RN (RL (12,[(2,2,4),(1,2,3)])) (RL (12,[(2,2,4),(1,5,1)]))) (RL (20,[(1,1,2)]))) (RN (RN (RL (2,[(1,2,3),(1,5,1),(3,4,6)])) (RL (1,[(1,0,1),(1,1,4),(0,6,3)]))) (RL (1,[(1,1,2),(1,5,0)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,1,2),(0,3,4),(3,6,1),(1,6,0)])) (RL (1,[(0,3,4)]))) (RN (RL (5,[(1,2,3)])) (RL (1,[(2,1,4),(1,5,2)])))) (RN (RN (RL (0,[(0,2,3),(1,1,3),(2,5,4)])) (RL (12,[(1,1,2)]))) (RL (0,[(1,3,4)])))) (RN (RN (RN (RL (12,[(1,2,3),(1,2,4)])) (RL (7,[(0,0,1)]))) (RL (2,[(1,2,3),(1,1,4),(0,6,5)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(3,0,4),(3,7,6)])) (RL (1,[(3,0,4)]))) (RL (1,[(1,1,2),(3,5,4),(1,6,0)]))))) (RN (RN (RN (RN (RL (2,[(1,2,3),(0,5,4)])) (RL (7,[(1,1,3)]))) (RN (RL (2,[(1,1,4),(1,2,3),(1,6,1)])) (RL (0,[(3,1,4),(0,5,3)])))) (RN (RN (RL (0,[(0,2,3),(1,1,4),(1,1,3),(0,7,4)])) (RL (1,[(1,0,4)]))) (RL (1,[(1,1,2),(0,5,4),(1,5,4),(3,6,7)])))) (RN (RN (RN (RL (0,[(3,3,4),(0,2,3)])) (RL (2,[(2,2,4),(1,5,1)]))) (RL (0,[(3,3,4),(1,5,1)]))) (RN (RN (RL (2,[(1,2,3),(1,1,2)])) (RL (0,[(1,1,4),(1,3,4),(0,6,0)]))) (RL (11,[])))))) (RN (RN (RN (RN (RN (RL (0,[(0,2,3),(3,5,4),(1,5,1)])) (RL (7,[]))) (RN (RL (18,[])) (RL (11,[(0,0,3)])))) (RN (RN (RL (2,[(1,2,3),(3,1,4),(3,6,2)])) (RL (2,[(1,1,2),(2,5,4)]))) (RL (0,[(2,3,4),(3,3,4)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,5,4)])) (RL (23,[(0,0,2),(3,2,3)]))) (RL (0,[(1,1,4),(1,5,3)]))) (RN (RN (RL (7,[(3,1,3),(1,1,2)])) (RL (1,[(0,1,4),(1,5,2),(1,6,0)]))) (RL (0,[(3,3,4),(3,5,2)]))))) (RN (RN (RN (RN (RL (7,[(1,1,2),(0,0,1),(3,5,3)])) (RL (2,[(2,1,2),(1,5,4)]))) (RL (13,[]))) (RN (RN (RL (13,[(0,2,3),(0,1,3)])) (RL (1,[(0,1,4),(1,0,4)]))) (RL (1,[(1,1,2),(1,5,4),(0,3,6)])))) (RN (RN (RN (RL (0,[(0,2,3),(0,3,4),(3,5,4)])) (RL (2,[(2,2,4)]))) (RL (5,[(0,0,3)]))) (RN (RN (RL (1,[(0,3,4),(1,1,2),(2,6,0)])) (RL (1,[(3,1,4)]))) (RL (13,[(2,1,3),(3,4,2)]))))))))))
def stop_t : Tabs := (413,157,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RL (14,12)) (RL (14,5))) (RL (28,29))) (RN (RL (16,2)) (RL (50,36)))) (RN (RN (RN (RL (1,13)) (RL (34,2))) (RL (38,31))) (RN (RL (16,52)) (RL (28,4))))) (RN (RN (RN (RN (RL (1,17)) (RL (24,17))) (RL (50,17))) (RN (RL (39,37)) (RL (1,19)))) (RN (RN (RN (RL (16,4)) (RL (54,7))) (RL (20,29))) (RN (RL (54,23)) (RL (50,63)))))) (RN (RN (RN (RN (RN (RL (14,15)) (RL (16,29))) (RL (42,46))) (RN (RL (38,5)) (RL (20,48)))) (RN (RN (RN (RL (28,12)) (RL (39,23))) (RL (28,21))) (RN (RL (39,7)) (RL (33,17))))) (RN (RN (RN (RN (RL (50,19)) (RL (32,12))) (RL (16,13))) (RN (RL (51,19)) (RL (9,56)))) (RN (RN (RN (RL (38,15)) (RL (58,63))) (RL (38,2))) (RN (RL (32,13)) (RL (1,25))))))) (RN (RN (RN (RN (RN (RN (RL (14,6)) (RL (14,52))) (RL (16,6))) (RN (RL (32,0)) (RL (1,29)))) (RN (RN (RN (RL (32,36)) (RL (34,48))) (RL (58,27))) (RN (RL (28,13)) (RL (28,48))))) (RN (RN (RN (RN (RL (16,0)) (RL (28,52))) (RL (3,5))) (RN (RL (39,47)) (RL (3,0)))) (RN (RN (RN (RL (20,4)) (RL (55,63))) (RL (28,44))) (RN (RL (1,48)) (RL (54,15)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (20,13))) (RL (24,56))) (RN (RL (20,5)) (RL (54,63)))) (RN (RN (RN (RL (1,36)) (RL (40,48))) (RL (9,17))) (RN (RL (58,46)) (RL (39,19))))) (RN (RN (RN (RN (RL (54,62)) (RL (32,60))) (RL (33,49))) (RN (RL (38,19)) (RL (20,6)))) (RN (RN (RL (3,17)) (RL (40,56))) (RN (RL (1,2)) (RL (9,5)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (1,5)) (RL (14,13))) (RL (14,4))) (RN (RL (16,12)) (RL (1,21)))) (RN (RN (RN (RL (14,46)) (RL (34,17))) (RL (50,31))) (RN (RL (20,52)) (RL (28,17))))) (RN (RN (RN (RN (RL (38,36)) (RL (28,0))) (RL (3,2))) (RN (RL (3,7)) (RL (1,37)))) (RN (RN (RN (RL (1,7)) (RL (54,47))) (RL (20,36))) (RN (RL (54,46)) (RL (51,49)))))) (RN (RN (RN (RN (RN (RL (38,7)) (RL (18,5))) (RL (1,4))) (RN (RL (16,5)) (RL (38,17)))) (RN (RN (RN (RL (58,62)) (RL (39,63))) (RL (1,15))) (RN (RL (32,5)) (RL (38,23))))) (RN (RN (RN (RN (RL (16,48)) (RL (32,21))) (RL (22,6))) (RN (RL (1,12)) (RL (20,0)))) (RN (RN (RL (32,17)) (RL (38,47))) (RN (RL (54,31)) (RL (3,21))))))) (RN (RN (RN (RN (RN (RN (RL (16,17)) (RL (14,62))) (RL (20,17))) (RN (RL (20,21)) (RL (9,8)))) (RN (RN (RN (RL (14,10)) (RL (38,0))) (RL (16,36))) (RN (RL (28,60)) (RL (32,44))))) (RN (RN (RN (RN (RL (38,46)) (RL (32,4))) (RL (14,0))) (RN (RL (20,12)) (RL (9,21)))) (RN (RN (RN (RL (16,21)) (RL (58,19))) (RL (32,49))) (RN (RL (9,25)) (RL (59,62)))))) (RN (RN (RN (RN (RN (RL (50,48)) (RL (24,8))) (RL (28,5))) (RN (RL (16,8)) (RL (59,63)))) (RN (RN (RN (RL (14,2)) (RL (50,23))) (RL (18,6))) (RN (RL (14,7)) (RL (50,46))))) (RN (RN (RN (RN (RL (32,48)) (RL (33,37))) (RL (38,13))) (RN (RL (50,62)) (RL (20,60)))) (RN (RN (RL (14,31)) (RL (50,7))) (RN (RL (3,19)) (RL (9,12))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w35,w75,w117,w132],[7,37,11,76,2,81,5,102,77]),([w47,w87,w140,w146],[2,1,76,86,7]),([w75,w87,w132,w146],[37,1,2,7,72,17,46,138,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w34,w78,w122,w131,w140],[1,2,9,24,6,4,5,37,23,30,14,26]),([w1,w31,w34,w78,w117],[9,1,7,34,93,46,49,28,24,23,63,148,30,31]),([0x0fff0fff55555000,w78,w96,w117,w140],[3,2,44,7,9,66,23,56,75,26,31,105,63,107,49,171]),([w78,w87,w122,w130,w139],[10,24,7,9,93,5,1,63,46,82,23,30]),([w47,w87,w117,w140],[2,86,25,7,1,4,82,76,189,187,188,0]),([w36,w75,w96,w117,w140],[66,29,2,9,5,4,113,37,17,76,146]),([w78,w87,w124,w132,w139],[10,1,24,7,2,6,5,46,81,35,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_G4x1 : List StP := [([w78,w89,w96,w131,w140],[1,44,2,9,3,4,37,26,131,23,7,77]),([w78,w87,w89,w135,w140],[10,25,38,3,2,1,35,67,26,34,17,72,23]),([w34,w78,w87,w132,w146],[1,10,2,24,6,29,23,35,72,7,46,5]),([w78,0xf000f000fffff0a0,w134,w140],[10,1,24,23,7,34,6,38,74,268]),([w70,w78,w87,w127,w139],[143,1,52,24,2,18,75,72,5,54,7,63])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x1_ok : K true stop_T stop_t 3 stop_D3 stop_G4x1 = true := rfl
noncomputable def stop_G4x2 : List StP := [([w35,w75,w117,w135,w140],[66,25,2,37,29,5,81,17,7,102,76,9,77,0]),([w75,w87,w135,w140,w146],[37,1,2,38,25,17,72,77,34,113,7,192,0]),([w75,w87,w117,w132,w140],[37,11,1,29,2,7,102,34,17,5,192,0]),([w75,w87,w117,w122,w140],[37,82,4,5,73,29,1,11]),([w35,w78,w117,w132,w141],[7,11,2,5,24,1,63,81,46,33,51,34,0]),([w78,w87,w132,w141,w146],[1,29,2,7,51,21,80,75,37,63,24,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x2_ok : K true stop_T stop_t 3 stop_D3 stop_G4x2 = true := rfl
noncomputable def stop_D4 : BTree StP := (BN (BL stop_G4x0) (BN (BL stop_G4x1) (BL stop_G4x2)))
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LN (LL stop_B stop_W stop_I3 stop_G4x0_ok) (LN (LL stop_B stop_W stop_I3 stop_G4x1_ok) (LL stop_B stop_W stop_I3 stop_G4x2_ok)))
noncomputable def stop_G5x0 : List StP := [([w78,w87,w117,0xffffff0ffffffa0a,w139,w140],[1,17,9,2,6,4,5,86,31,75,37,34,24,61,11,30,23,18,161]),([0x00000000fffffaaa,w78,w87,w96,w117,w140],[6,1,9,4,5,21,10,2,3,23,11,18,26,31,17,170]),([w35,w75,w96,w117,w140],[27,66,9,2,29,5,73,62,89,184,171,185,0]),([w31,w75,w87,w117,w140],[21,1,73,9,5,2,29,28,17,7,62,194,190,184,185,0]),([w36,w78,w96,w117,w140,w141],[1,29,2,9,5,4,3,21,80,61,6,26,31,23,0]),([w47,w66,w87,w117,w139],[5,4,18,86,8,14,21,2,48,1,198,451,187,450,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w34,w78,w96,w117,w140,w147],[1,2,9,6,4,56,37,23,30,14,26,31,66,34,24,11,7,170,171,172]),([w31,w34,w78,w117,w140,w143],[9,1,11,6,2,23,26,46,37,30,139,31,129,85,76,28,212,213,202]),([w18,w34,w78,w96,w117,w140],[8,1,2,3,11,6,13,56,4,9,14,25,214])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w1,w34,w78,w96,w117,w140],[10,2,44,1,9,3,24,56,54,23,30,59,35,26,31,7,0]),([w1,w35,w78,w96,w117,w139],[2,9,1,7,12,44,6,89,56,3,24,18,26,31,37,23,30]),([w1,w31,w78,w87,w117,w139],[1,9,21,10,93,28,5,7,4,18,63,17,23,31,29,30,0]),([w78,w87,w96,w117,0xffffffff55555000,w140],[10,9,21,6,7,18,1,2,26,31,17,29,3,23,171]),([w78,w87,w132,w134,w139,w140],[10,1,24,12,6,11,2,38,7,35,257,252,245])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w78,w87,w132,w139,w140,w145],[10,1,24,12,2,19,7,5,6,11,245])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w78,w87,w122,w131,w139,w140],[10,2,1,21,6,4,5,9,26,99,82,23,30,18,0]),([w75,w87,w96,w117,w140,w146],[37,2,29,1,9,4,73,17,123,89,28,39,11,7,184,190,0]),([w17,w75,w87,w96,w117,w140],[1,73,62,2,29,4,37,11,9,7,17,89,25,28,32,184,190]),([w78,w87,w89,w96,w117,w140],[10,9,6,4,3,2,1,26,31,17,85,23,11,14,28,39,171,170,0]),([w78,w87,w124,w135,w139,w140],[10,25,1,2,3,6,5,38,26,34,99,81,23,18,161,235,0]),([w78,0xf0f00f0ff0f05a5a,w109,w117,w139,w140],[2,10,3,98,1,11,20,6,126,23,108,29,46,70,142,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w35,w78,w117,w135,w140,w141],[1,3,29,65,25,2,6,5,80,81,61,7,67,26,9,34,23,0]),([w78,w87,w135,w140,w141,w146],[1,2,38,25,51,21,80,29,26,134,37,67,61,3,54,23,7,199,0]),([w78,w87,w117,w132,w140,w141],[1,11,29,6,2,7,21,80,33,75,63,61,24,5,23,35,199,0]),([w78,w87,w117,w122,w140,w141],[1,4,5,29,9,2,82,80,31,26,37,24,11,30,59,23,54,0]),([w34,w78,w117,w135,w140,w143],[1,25,2,6,114,3,56,37,47,23,115,67,26,9,34,46,7,210,198,211]),([w78,w87,w117,w132,w139,w143],[10,11,46,2,1,21,6,33,7,107,56,141,24,51,47,23,4,35]),([w78,w87,w117,0xfffff0f0faaaf0a0,w139,w140],[10,11,1,2,6,7,21,5,33,26,17,29,47,51,23,18,211]),([w78,w87,w132,w139,w140,w146],[10,1,24,12,2,54,23,38,7,251,245,252])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w17,w78,w87,w134,w139,w140],[1,10,24,12,11,2,96,47,7,54,23,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w31,w34,w78,w117,w131,w140],[1,8,24,34,2,6,13,5,17,7,49,10,9,77,0]),([w75,w87,w117,w135,w140],[5,37,21,7,1,4,29,73,2,82,17,9,186,190,193,0]),([w78,w87,w132,w139,w146],[10,1,24,12,2,6,7,19,51,21,5,249,253,245,250,251,0]),([w71,w78,w87,w127,w135,w139],[1,6,10,2,18,3,38,25,72,7,26,34,17,23,463,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w34,w78,w96,w131,w140,w146],[1,2,9,10,3,6,23,30,14,26,4,77,34,44,7,0]),([w31,w78,w87,w117,w130,w139],[11,5,10,93,7,24,28,13,1,63,46,33,34,62,161,0]),([w34,w78,w87,w135,w140,w146],[1,10,2,3,38,25,6,29,23,84,26,17,72,34,7,220,0]),([w34,w78,w87,w117,w132,w140],[1,11,10,2,24,6,7,29,47,23,35,33,34,46,5,211,220,0]),([w34,w78,w90,w96,w117,w140],[1,8,3,2,11,6,13,56,4,14,9,25,172]),([w35,w78,w87,w117,w132,w139],[11,2,6,10,1,5,7,24,46,35,33,34,51,47,23,0]),([w70,w71,w78,w87,w117,w139],[94,11,6,10,1,24,18,5,2,7,33,34,91,463,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_G5x9 : List StP := [([w34,w78,w87,w117,w122,w140],[1,9,2,10,24,4,5,6,29,30,23,14,31,26,17,11,0]),([w78,w87,w134,w139,w140,w146],[10,1,24,12,2,54,23,38,11,84,7,245,255]),([w71,w78,w87,w117,w122,w139],[1,4,24,6,52,5,121,10,31,9,26,2,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x9_ok : K true stop_T stop_t 4 stop_D4 stop_G5x9 = true := rfl
noncomputable def stop_G5x10 : List StP := [([w3,w78,w87,w134,w140],[1,24,7,51,10,6,23,12,2,266,253,269,267,270,254,271,0]),([w17,w78,w87,w122,w139,w140],[24,11,10,1,9,2,6,99,30,5,26,17,29,114,4,23,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x10_ok : K true stop_T stop_t 4 stop_D4 stop_G5x10 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BL stop_G5x3)) (BL stop_G5x4)) (BN (BN (BL stop_G5x5) (BL stop_G5x6)) (BN (BN (BN (BL stop_G5x7) (BL stop_G5x8)) (BL stop_G5x9)) (BL stop_G5x10))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok)) (LL stop_B stop_W stop_I4 stop_G5x3_ok)) (LL stop_B stop_W stop_I4 stop_G5x4_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x5_ok) (LL stop_B stop_W stop_I4 stop_G5x6_ok)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x7_ok) (LL stop_B stop_W stop_I4 stop_G5x8_ok)) (LL stop_B stop_W stop_I4 stop_G5x9_ok)) (LL stop_B stop_W stop_I4 stop_G5x10_ok))))
noncomputable def stop_G6x0 : List StP := [([w78,w87,w96,w117,w139,w140,w147],[10,2,9,1,21,6,4,5,26,31,17,29,3,23,30,11,18,7,171,160,161,180,0]),([w35,w78,w96,w117,w139,w140,w143],[1,2,9,10,11,6,12,31,66,25,5,24,30,18,169,175,167]),([w31,w78,w87,w117,w139,w140,w143],[9,10,11,1,6,12,2,26,17,23,31,21,56,5,24,30,18,28,201,230,202,231,232,0]),([w18,w78,w87,w96,w117,w139,w140],[8,1,15,2,13,4,5,6,12,9,17,25,11,18,233,174,0]),([w36,w78,w87,w96,w117,w139,w140],[1,21,10,2,9,6,5,4,12,26,31,24,3,23,30,18,281,239,204,0]),([w78,w87,w95,w117,w139,w140,w146],[10,24,1,12,9,2,4,31,58,54,28,30,59,39,11,253,180,0]),([w5,w78,w94,w109,w117,w140],[10,100,20,1,109,23,88,12,4,22,6,3,8,74,5,15,269,298,299,300]),([w19,w78,w94,w109,w117,w139,w140],[8,15,3,1,2,22,20,6,13,70,4,9,5,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w17,w78,w87,w96,w139,w140,w146],[10,1,2,12,3,9,59,30,39,26,17,54,23,4,28,11,110,14,32,247,284]),([w4,w34,w66,w78,w96,w117],[4,1,15,2,16,8,5,3,35,44,19,53,41,42,14,112,17,79,430,166,431,432,433])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w1,w78,w87,w96,w117,w139,w140],[10,9,1,2,12,21,6,7,3,5,26,31,17,23,30,35,162,181,0]),([w75,w87,w96,w117,w140],[21,1,5,9,29,2,73,4,17,62,184,171,193,0]),([w31,w34,w78,w87,w117,w140],[1,8,11,16,24,2,6,28,5,13,21,19,17,7,29,49,222,225,217,223,221,224,0]),([w78,w96,w109,w132,w134,w139,w140],[10,3,20,1,55,12,6,11,97,9,4,7,35,327,314,306,0]),([w31,w71,w78,w87,w117,w139],[16,21,1,8,94,18,13,28,5,2,24,103,7,17,461,459,460,225,0]),([w71,w78,w87,w96,w117,w127,w139],[1,6,3,2,10,9,18,94,4,28,39,7,26,31,17,154,23,11,52,169,459,0]),([0x0000afff0000aaaa,w71,w78,w87,w96,w117,w139],[1,18,3,2,10,94,11,6,4,7,9,28,32,26,33,17,44,25,23,91,458,459])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w35,w78,w96,w117,w140,w141],[42,64,21,29,5,3,1,13,8,62,65,175,169,195,0]),([w31,w78,w87,w117,w140,w141],[21,1,64,8,6,5,13,2,29,28,61,7,62,24,202,197,201,195,203,0]),([w34,w78,w96,w117,w140,w143],[19,16,27,1,8,3,85,56,6,13,175,169,167,209,0]),([0x0f0f0f0f5a5a5a5a,w78,w109,w117,w139,w140],[2,10,12,11,1,22,28,6,128,83,64,3,60,15,16,20,8,49,373,374])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w78,w87,w135,w139,w140,w145],[5,10,1,19,3,12,4,7,25,42,17,84,198,244,162,176,0]),([w78,w96,w109,w132,w139,w140,w145],[10,3,20,1,55,12,16,11,97,30,118,5,9,6,7,306,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w78,w87,w96,w117,w140,w141,w146],[1,2,6,29,9,4,10,65,26,31,61,123,3,23,39,30,11,7,169,197,204,0]),([w34,w78,w87,w96,w117,w140,w146],[1,2,10,9,3,4,6,29,23,30,14,26,31,17,85,28,39,11,7,169,217,0]),([w78,w87,w94,w117,w139,w140,w146],[10,24,1,12,9,2,31,58,54,23,28,30,59,4,11,14,7,251,258,272,0]),([w32,w78,w87,w117,w139,w140,w146],[10,24,2,1,9,12,4,6,26,17,23,28,31,58,30,39,110,14,5,247,282,283]),([w78,w88,w96,w117,w139,w140,w146],[10,3,2,1,9,12,20,6,31,58,4,23,30,39,11,14,7,247,396]),([w78,0xf000f000f000f500,w96,w117,w139,w140,w146],[10,3,2,1,9,12,20,6,31,58,4,23,30,39,11,14,7,247,413]),([w24,w67,w78,w87,w117,w139],[1,122,11,14,28,24,92,45,5,2,48,42,19,12,52,7,17,64,21,251,494,498,495,496,497])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w17,w78,w87,w96,w117,w140,w141],[1,2,13,62,10,6,29,4,11,65,9,7,26,33,61,3,25,32,169,197,0]),([w17,w34,w78,w87,w96,w117,w140],[1,2,10,11,3,13,6,4,9,7,29,14,26,33,17,44,85,25,28,32,169,217,0]),([w17,w78,w87,w94,w117,w139,w140],[1,24,10,12,11,2,13,6,9,7,33,34,28,4,14,258,174,0]),([w17,w76,w96,w109,w117,w139,w140],[1,22,3,2,10,12,11,57,6,4,9,7,111,28,40,32,14]),([w17,w78,w96,w107,w117,w139,w140],[1,22,3,2,10,12,11,13,6,4,9,7,33,28,44,32,14]),([w17,w77,w96,w109,w117,w139,w140],[1,22,3,2,10,12,11,13,6,4,9,7,111,28,40,32,14]),([w17,w78,w96,w108,w117,w139,w140],[1,22,3,2,10,12,11,13,6,4,9,7,33,28,44,32,14]),([w17,w78,w88,w96,w117,w139,w140],[1,3,20,10,12,2,11,13,6,9,7,33,40,25,4,32,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w31,w78,w87,w117,w139,w140,w146],[10,24,9,1,12,2,6,26,17,23,4,31,58,28,30,38,11,49,5,247,258,276]),([w17,w31,w78,w87,w117,w139,w140],[1,24,13,2,10,12,6,11,9,5,26,17,4,33,34,28,32,49,174,273,0]),([w31,w78,w109,w117,w118,w139,w140],[10,3,2,22,1,25,12,20,13,6,28,7,67,34,9,32,49,300]),([w9,w78,w97,w109,w117,w139,w140],[8,3,1,20,98,6,13,11,2,70,75,127,5,7,108,29,46,14,247,169,0]),([w6,w78,w92,w109,w117,w139,w140],[10,3,20,11,1,12,2,6,4,26,17,9,23,7,33,25,152,5,40,47,32,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w66,w78,w87,w123,w135,w139],[7,1,25,18,41,19,42,3,150,119,5,4,88,21,84,17,216,473,471,472,474])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w78,w87,w96,w131,w139,w140,w146],[10,1,2,9,58,6,4,21,51,26,120,3,44,23,30,39,14,7,169,176,177,0]),([0x00000fff00000aaa,w78,w87,w96,w117,w139,w140],[1,2,10,11,13,6,3,5,4,12,9,7,26,33,62,18,182]),([w78,w87,w117,w135,w140,w141],[5,10,21,6,42,29,7,4,1,8,61,3,9,19,198,197,196,200,0]),([w78,w87,w96,w117,w124,w139,w140],[10,3,2,15,1,9,4,5,6,26,31,24,23,11,30,18,236,180,237,238,0]),([w78,w87,w135,w139,w140,w146],[10,1,2,3,12,6,38,25,51,21,19,17,247,246,204,248,254,0]),([w78,w87,w117,w122,w139,w140],[10,24,48,9,2,1,6,4,5,8,13,16,19,11,18,275,251,262,242,273,0]),([w78,w94,w109,w135,w139,w140,w146],[1,3,10,9,12,20,96,47,2,38,30,59,14,7,295,296]),([w17,w78,w96,w109,w134,w139,w140],[1,20,10,3,12,11,13,6,4,55,9,7,8,25,68,32,14,247,370,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w35,w78,w96,w117,w131,w139,w140],[1,2,8,3,44,15,6,5,13,10,58,135,18,169,162,0]),([w31,w78,w87,w117,w131,w139,w140],[10,6,21,1,2,28,13,15,8,5,48,7,34,24,9,18,174,0]),([w78,w87,w96,w117,w130,w139,w140],[10,11,3,2,15,1,8,13,6,7,24,25,9,39,5,35,178,179,164,0]),([w35,w78,w87,w117,w135,w139,w140],[1,25,10,2,6,3,5,12,7,67,26,34,24,133,9,47,51,23,18,174,162,240,241,0]),([w78,w87,w117,w132,w139,w140],[10,24,11,1,48,2,6,7,19,21,47,5,258,256,259,242,240,254,0]),([w78,w87,w90,w96,w117,w139,w140],[10,11,6,4,5,21,8,13,1,2,3,17,29,18,161,174,0]),([w9,w17,w78,w87,w117,w139,w140],[12,1,10,24,13,6,11,9,7,33,34,4,32,14,251,0]),([w78,w96,w109,w132,w139,w140,w146],[10,3,55,1,20,12,9,97,6,59,4,7,295,306,314,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w17,w78,w87,w96,w139,w140,w145],[1,10,2,3,12,16,19,4,11,13,30,7,26,17,28,14,6,32,244]),([w17,0xccccc0c0ccccc4c4,w96,w109,w117,w139,w140],[1,20,3,10,2,12,11,13,6,9,7,33,25,40,4,32,14]),([w17,w78,w96,0xff00f000ff00f500,w117,w139,w140],[1,20,3,10,2,12,11,13,6,9,7,33,25,40,4,32,14])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w78,w87,w134,w139,w140],[10,1,24,12,19,21,7,51,6,84,265,258,247,254,0]),([w78,w87,w117,w134,w139,w140],[10,65,74,24,48,1,6,19,8,13,14,265,258,253,174,0]),([w78,w96,w109,w132,w139,w146],[8,1,20,3,9,6,55,12,7,83,16,60,100,5,312,247,311,313,250,295,0]),([w17,w78,w96,w109,w122,w139,w140],[20,11,8,3,1,9,6,13,4,105,98,125,5,2,68,40,29,137,32,14,158,0]),([w17,w78,0xf000ff00f000fa00,w96,w117,w139,w140],[1,3,2,10,12,11,13,6,4,9,7,26,33,17,44,25,28,32,14,169,242]),([w66,w75,w87,w117,w135,w139],[5,18,1,8,14,7,12,4,48,35,17,9,198,449,452,191,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w34,w78,w96,w117,w131,w140],[1,2,8,3,44,6,7,13,5,10,4,14,169,165,166,168,167,0]),([w34,w78,w87,w117,w135,w140],[1,8,25,7,2,5,6,3,19,42,21,29,47,14,17,9,38,168,217,215,216,219,218,0]),([w78,w87,w117,w121,w139,w140],[10,24,9,48,2,1,6,21,8,5,13,16,169,261,251,263]),([w6,w17,w78,w87,w117,w139,w140],[1,24,13,10,12,6,11,2,26,17,23,5,33,34,4,32,14,258,247,0]),([w78,w95,w109,w135,w139,w140,w146],[1,3,10,9,12,20,96,47,4,39,2,27,30,59,14,7,311]),([w3,w78,w96,w109,w134,w140],[1,39,74,3,6,20,8,109,12,156,9,55,269,311,367,267,368,315,369,0]),([w71,w78,w87,w117,w135,w139],[7,1,18,8,3,25,5,2,121,6,52,4,42,19,88,21,17,9,459,216,462,464,465,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w78,w87,w117,w135,w139,w140,w143],[10,25,2,1,21,6,5,12,67,26,17,56,3,9,47,51,23,18,7,198,228,174,229,0]),([w78,w96,w109,w134,w139,w140,w146],[10,3,55,1,20,12,9,97,6,4,59,11,14,7,306,316,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w31,w78,w87,w117,w139,w140,w145],[10,24,2,1,16,12,19,5,28,26,17,7,147,58,30,13,9,49,6,244]),([w31,w78,w109,w117,w119,w139,w140],[1,3,19,13,22,10,25,12,5,20,23,7,67,34,9,153,38,49,300])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BL stop_G6x1)) (BN (BL stop_G6x2) (BL stop_G6x3))) (BL stop_G6x4)) (BN (BN (BN (BL stop_G6x5) (BL stop_G6x6)) (BL stop_G6x7)) (BL stop_G6x8))) (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BL stop_G6x11)) (BN (BN (BL stop_G6x12) (BN (BL stop_G6x13) (BL stop_G6x14))) (BL stop_G6x15))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x5_ok) (LL stop_B stop_W stop_I5 stop_G6x6_ok)) (LL stop_B stop_W stop_I5 stop_G6x7_ok)) (LL stop_B stop_W stop_I5 stop_G6x8_ok))) (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x13_ok) (LL stop_B stop_W stop_I5 stop_G6x14_ok))) (LL stop_B stop_W stop_I5 stop_G6x15_ok))))
noncomputable def stop_G7x0 : List StP := [([w78,w87,w96,w117,w140,w141],[5,21,1,64,6,29,2,8,4,61,62,3,13,175,169,196,205,0]),([w34,w78,w87,w96,w117,w140],[1,21,8,5,16,6,2,3,4,29,13,14,17,169,206,207,168,208,0]),([w78,w87,w94,w117,w139,w140],[10,24,15,1,16,2,21,8,6,7,13,4,5,14,265,258,213,274,0]),([w78,w96,w107,w117,w139,w140],[1,21,16,2,3,8,15,5,22,4,6,13,18,169,352,207,353,242,323,354,0]),([w78,w96,w108,w117,w139,w140],[1,27,3,16,15,8,2,22,5,6,13,4,18,169,381,323,382,354,242,383,0]),([w78,w88,w96,w117,w139,w140],[20,5,1,8,136,16,3,15,6,4,2,25,13,18,175,169,395,242,397,0]),([w71,w78,w87,w96,w117,w139],[1,21,18,5,8,16,3,2,4,103,52,17,169,457,207,462,0]),([w66,w78,w96,w109,w119,w139,w145],[1,5,41,19,71,95,3,45,27,7,69,78,132,437,545,293,543,544])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w5,w78,w96,w109,w117,w140],[8,15,4,1,13,59,23,3,27,7,299,320,242,319,321,293,0]),([w76,w96,w109,w117,w139,w140],[2,8,1,3,5,22,15,16,78,4,6,57,18,265,350,242,323,351,0]),([w77,w96,w109,w117,w139,w140],[2,8,1,3,5,22,15,16,27,4,6,13,18,265,380,242,301,351,0]),([w19,w78,w96,w109,w117,w139,w140],[8,1,22,15,2,3,4,5,13,11,6,18,242,384,386,323,385,326,387,0]),([w4,w66,w78,w87,w96,w117,w139],[5,1,21,19,79,8,7,12,53,18,35,175,430,444,446,445,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w78,w95,w96,w109,w117,w139,w140,w146],[1,3,8,12,9,20,13,6,4,36,10,2,87,39,11,14,7,301,411,412,311,0]),([w17,w78,w96,w109,w139,w140,w146],[1,20,19,3,10,12,9,13,4,11,6,36,27,16,8,317,416,417,247,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w78,w87,w96,w117,w139,w140,w143],[42,64,10,21,6,5,1,11,12,65,13,8,17,15,3,175,169,167,226,162,213,0]),([w35,w78,w87,w96,w117,w139,w140],[42,64,21,1,8,6,65,3,5,13,12,175,169,234,239,162,0]),([0x0000000055555050,w78,w96,w109,w117,w139,w140],[10,2,12,9,1,22,3,13,7,27,20,16,35,294,301,330,242,332,333,321]),([w78,w94,w109,w117,w139,w140,w144],[1,3,16,15,11,10,2,20,22,8,70,68,6,13,101,265,242,375,376,0]),([w66,w78,w87,w96,w117,w139,0xfffffffffffff000],[5,19,1,21,79,8,7,2,18,45,4,35,175,438,441,436,439,442,430])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w31,w78,w87,w117,w139,w140],[1,8,11,6,24,16,15,13,5,19,28,21,17,7,231,242,202,251,213,227,274,234,0]),([w5,w78,w96,w109,w117,w139,w140],[1,3,27,8,19,22,7,5,21,16,78,15,6,4,35,323,293,319,320,242]),([w2,w31,w78,w109,w117,w139,w140],[1,27,8,16,12,5,69,3,13,36,15,2,20,22,49,169,363,242,364,365,0]),([w0,w31,w78,w109,w117,w139,w140],[1,27,8,16,12,22,3,6,2,13,28,15,20,49,169,390,242,372,391,365,0]),([w66,w75,w87,w96,w117,w139],[5,18,21,1,4,8,14,12,19,17,15,175,453,447,0]),([0x0fff0fff0fff0000,w66,w78,w87,w96,w117,w139],[8,4,18,5,45,1,21,79,19,3,42,17,436,492,491,440,493]),([w66,0xcc00cc00c000c000,w76,w96,w117,w139],[69,5,18,78,14,9,3,4,15,10,6,66,8,22,175,531,532])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w78,w96,w109,w135,w139,w140,w145],[5,8,3,1,55,95,12,27,4,7,13,14,265,244,289,305,307,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w78,w87,w96,w117,w139,w140,w146],[10,3,2,15,1,9,6,4,8,13,65,19,17,16,11,279,162,204,169,247,280,242,0]),([w17,w78,w87,w96,w117,w139,w140],[1,8,3,2,13,11,12,6,4,65,21,10,19,9,17,162,285,169,286,242,287,0]),([w2,w17,w78,w96,w109,w117,w139,w140],[10,12,1,11,3,22,19,4,13,36,27,2,6,9,33,23,40,366,299,337]),([w78,w94,w96,w109,w117,w139,w140,w146],[1,3,8,12,9,20,13,6,10,4,2,36,68,87,11,14,7,295,242,169,297,377,0]),([w78,w96,w109,w117,w118,w139,w140],[1,21,10,6,36,3,74,83,2,22,12,8,15,14,169,389,323,326,356,361,0]),([w0,w17,w78,w96,w109,w117,w139,w140],[10,12,1,11,3,22,2,13,6,27,4,20,36,9,7,33,28,40,14,337,393,294]),([w32,w78,w96,w109,w117,w139,w140,w146],[1,8,3,9,20,12,6,13,36,4,2,87,39,27,14,5,247,280,414,301,415,0]),([w67,w78,w96,0xfafafffffafafafa,w109,w117,w139],[8,11,14,36,3,1,5,6,2,15,104,64,60,71,92,70,7,20,494,301,563,175,564,337,385,366])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w78,w96,w109,w117,w139,w140,0xffffffffaaaafafa],[1,60,2,8,3,11,6,5,22,83,15,16,20,18,169,301,336,337,339,175,161,338]),([w31,w78,w96,w109,w117,w139,w140,w146],[1,8,3,9,20,12,6,13,36,2,4,28,87,39,11,50,5,247,280,297,169,403,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w17,w78,w94,w96,w109,w117,w139,w140],[1,3,13,10,20,12,6,11,8,4,9,2,36,25,68,40,14,297,242,169,0]),([w78,w96,w100,w109,w117,0xfffffafaffffaaaa,w139],[1,6,71,3,20,8,60,4,124,2,145,11,526,301,525,410,524]),([w24,w67,w78,w96,w109,w117,w139],[122,92,45,1,3,36,5,71,20,60,12,7,2,11,28,22,494,295,566,568,565,175,301,567,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w17,w78,w96,w109,w117,w139,w140,w142],[1,3,22,11,10,12,19,57,4,6,36,27,9,7,33,54,2,40,32,50,13,356,357,294,358,287,0]),([w17,w78,w96,w109,w117,w139,w140,w144],[1,3,22,2,10,11,12,13,6,36,27,9,5,33,68,20,40,32,50,4,294,358,287,366,0]),([w17,w31,w78,w96,w109,w117,w139,w140],[1,3,8,13,6,20,12,11,10,36,9,5,2,4,25,28,40,32,50,242,169,287,289,0]),([w66,w78,w87,w96,w131,w139,w145],[5,19,1,41,21,7,58,4,2,16,13,120,91,175,437,434,423,436,430]),([w66,w78,w87,w135,w139,w145],[7,2,43,3,1,41,19,119,4,91,21,5,17,484,176,485,198,423,486,487,436,0]),([w67,w78,w87,w96,w117,w139],[1,5,14,6,21,8,3,12,9,10,2,17,265,162,0]),([w66,0xcc00c000cc00c000,w74,w96,w117,w139],[22,5,14,18,4,8,11,6,66,58,175,505,503,504]),([w66,0xcccccccc0000c0c0,w96,w109,w117,w139],[69,5,53,1,8,3,4,14,27,15,175,518,520,519])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w78,w87,w96,w117,w131,w139,w140],[5,42,10,6,21,7,1,13,15,8,48,4,18,175,162,169,183,0]),([w78,w87,w117,w135,w139,w140],[10,25,7,6,3,48,1,2,5,19,21,17,9,47,38,228,242,162,198,210,243,0]),([w78,w94,w109,w117,w135,w139,w140],[1,3,74,6,4,15,10,20,13,88,22,2,14,265,242,297,301,302,0]),([w78,w96,w109,w135,w139,w140,w146],[8,1,3,12,9,55,16,4,96,25,247,308,309,317,310,315,0]),([w78,w96,w109,w117,w122,w139,w140],[8,1,20,3,9,6,4,5,83,22,15,16,18,242,398,399,295,378,341,343,400,328,0]),([w6,w17,w78,w96,w109,w117,w139,w140],[1,3,6,20,8,12,13,11,10,4,2,5,25,68,40,32,14,297,247,358,287,356,401,0]),([w66,w78,w87,w117,w135,w139,w141],[5,1,18,21,19,8,42,12,38,52,116,115,3,9,14,198,200,456,442,455,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([w78,w96,w109,w117,w132,w139,w140],[8,1,20,3,11,6,22,15,7,83,242,324,297,325,329,315,0]),([w10,w31,w78,w109,w117,w139,w140],[8,15,1,11,16,3,2,25,22,18,345,169,344,346])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w17,w78,w96,w109,w139,w140,w145],[1,20,19,3,10,12,16,11,13,4,57,36,27,8,14,289,406,408,244,407,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w74,w96,w109,w117,w139,w140],[2,8,1,3,5,22,15,16,78,18,265,291,242,292]),([w78,w96,w109,w134,w139,w140],[8,1,20,3,55,12,16,27,7,39,6,14,265,297,247,315,0]),([w78,w96,w109,w117,w134,w139,w140],[8,1,20,100,36,3,22,15,6,13,265,297,311,342,0]),([w66,w78,w87,w96,w117,w123,w139],[7,1,18,45,8,3,19,155,16,42,5,4,17,428,468,467,207,470,473,469,475,476,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w10,w78,w87,w117,w139,w140],[1,8,48,2,3,9,19,16,11,25,5,169,162,260,264,0]),([w78,w96,w106,w117,w139,w140],[1,21,8,22,3,15,16,2,5,169,162,303,304,242]),([w78,w96,w109,w117,w121,w139,w140],[1,27,8,16,3,20,15,6,22,169,340,295,343,0]),([w9,w17,w78,w96,w109,w117,w139,w140],[1,3,13,10,6,12,20,11,8,4,2,9,7,25,68,40,32,14,295,169,0]),([w17,w78,w92,w96,w109,w117,w139,w140],[1,3,13,10,2,12,11,6,4,27,36,57,9,7,26,33,20,17,40,32,14,385,169,0]),([w34,w66,w78,w96,w117,w131,w139],[10,19,7,8,5,15,44,18,3,112,103,4,166,429,428,173,427,430,0]),([w34,w66,w78,w87,w117,w135,w139],[7,1,8,5,25,19,18,3,42,21,12,38,52,17,9,216,428,241,478,479,480,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w78,w87,w96,w117,w139,w140,w145],[5,10,3,2,4,15,1,19,8,17,265,162,278,0]),([w78,w96,w109,w117,w119,w139,w140],[1,5,21,57,10,3,7,12,19,69,4,14,169,299,360,323,293,326,356,361,0]),([w31,w78,w96,w109,w117,w139,w140,w145],[1,8,3,16,20,12,57,5,13,36,2,7,28,151,30,9,50,6,244,277,175,400,401,169,0]),([w17,w78,w96,w97,w109,w117,w139,w140],[1,3,8,13,6,2,12,27,4,11,36,10,5,20,17,40,32,14,247,418,287,0]),([w66,w76,w96,w109,w117,w139,w145],[69,5,4,1,3,8,95,2,43,57,175,533,485,520]),([w66,w78,w96,w107,w117,w139,w145],[7,1,19,3,8,16,14,42,43,5,4,22,45,52,95,535,536,537,485,207,470]),([w66,0xccccccccccccc0c0,w96,w109,w117,w139,w145],[15,4,8,22,5,2,14,1,43,45,41,16,50,71,90,9,18,557,558,485]),([w66,w78,w96,0xff00ff00ff00f000,w117,w139,w145],[8,4,22,15,5,1,14,16,2,45,90,9,18,436,559,560,485,470])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BL stop_G7x2)) (BN (BL stop_G7x3) (BL stop_G7x4))) (BL stop_G7x5)) (BN (BN (BL stop_G7x6) (BL stop_G7x7)) (BN (BL stop_G7x8) (BL stop_G7x9)))) (BN (BN (BN (BL stop_G7x10) (BL stop_G7x11)) (BL stop_G7x12)) (BN (BN (BL stop_G7x13) (BL stop_G7x14)) (BL stop_G7x15))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LL stop_B stop_W stop_I6 stop_G7x2_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok))) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok)) (LL stop_B stop_W stop_I6 stop_G7x15_ok))))
noncomputable def stop_G8x0 : List StP := [([w78,w87,w96,w117,w139,w140],[10,9,2,3,15,7,6,21,13,1,5,19,16,4,8,17,160,169,162,242,288,175,161,0]),([w2,w78,w96,w109,w117,w139,w140],[1,27,5,12,16,19,8,3,22,15,4,6,13,14,169,359,318,299,357,323,322,0]),([w78,w94,w96,w109,w117,w139,w140],[1,3,8,15,20,16,27,6,13,10,7,4,2,5,70,14,265,297,289,371,331,0]),([w0,w78,w96,w109,w117,w139,w140],[1,27,12,16,3,2,8,22,13,15,4,20,28,169,388,294,357,322,323,392,0]),([w66,w78,w87,w96,w117,w139,w141],[5,1,21,18,8,19,4,52,12,116,15,3,175,429,205,421,442,0]),([w34,w66,w78,w87,w96,w117,w139],[10,16,5,19,4,21,18,1,12,3,8,52,17,429,207,239,466,423,0]),([w5,w66,w78,w96,w109,w117,w139],[4,8,16,1,12,3,27,7,19,2,35,515,516,514,321,482,293,0]),([0xafafafafaaaaaaaa,w78,w96,w109,w117,w139],[9,8,13,7,2,18,1,20,3,4,157,15,551,550,549,318])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w78,w96,w109,w117,w139,w140,w142],[8,3,5,1,27,15,16,19,4,69,6,54,2,57,18,13,265,242,355,348,161,323,357,0]),([w78,w96,w109,w117,w139,w140,w144],[11,16,2,8,1,3,15,22,36,13,70,20,242,379,227,337,357,322,323,362,0]),([w31,w78,w96,w109,w117,w139,w140],[8,9,13,36,1,20,11,15,16,3,2,7,28,242,234,394,295,371,331,402,0]),([w78,w96,w100,w109,w117,w139],[1,5,27,6,71,3,4,2,60,20,15,8,10,124,429,523,318,524,527,0]),([w66,w76,w96,w109,w117,w139],[41,2,43,9,53,14,22,7,8,78,16,4,15,351,448,482,349,508,507,520,0]),([w66,w78,w96,w107,w117,w139],[41,2,43,9,53,22,14,7,1,3,15,16,4,8,354,534,426,482,207,535,0]),([0x0000ffff0000f0f0,w66,w78,w96,w109,w117,w139],[5,14,8,1,22,15,53,144,3,4,27,265,387,521]),([w66,w78,0xf000f000ff00ff00,w96,w117,w139],[1,5,18,60,19,14,3,4,20,6,8,15,25,429,397,553,318,482])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w78,w96,w109,w117,w139,w140,w146],[2,8,20,15,1,3,22,13,4,9,6,36,11,409,280,289,323,317,410,169,242,0]),([w17,w78,w96,w109,w117,w139,w140],[8,22,15,2,13,4,1,20,10,3,12,6,36,9,11,27,289,287,358,356,169,242,419,0]),([w66,w78,w96,w109,w135,w139,w145],[7,16,14,8,55,43,27,4,118,25,117,18,485,513,435,307,405,500,315,0]),([w66,w78,w96,w109,w133,w139],[1,5,149,27,41,3,35,43,20,4,2,55,429,315,318,529]),([w66,w78,w96,w109,w117,w133,w139],[1,5,50,4,43,20,8,22,35,3,15,2,13,429,318,529,315]),([0x000000000000f0f0,w66,w78,w96,w109,w117,w139,w145],[15,10,5,4,22,1,3,16,45,19,90,9,35,437,405,339,561,521,0]),([w67,w78,w96,w109,w117,w139],[8,22,15,2,14,1,5,4,6,10,64,27,3,12,92,289,265,564,562,356,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w78,w96,w109,w117,w135,w139,w140],[8,7,13,27,1,22,3,15,9,4,242,163,289,290,334,293,318,0]),([w10,w78,w96,w109,w117,w139,w140],[8,1,15,5,3,13,6,22,9,11,27,18,265,289,347,0]),([w66,w74,w96,w109,w117,w139],[4,14,8,53,2,11,22,1,130,3,43,16,502,506,292,508,482,507,0]),([w66,w78,w96,w106,w117,w139],[4,8,14,18,1,11,5,22,15,3,2,6,16,423,512,304,482,426,0]),([w10,w30,w66,w78,w109,w117,w139],[5,8,16,15,3,1,104,4,53,19,25,49,429,335,522,346,521,482]),([w66,w78,w96,w109,w117,w119,w139],[1,5,50,15,41,27,7,19,3,43,4,13,69,429,515,542,361,546,293,0]),([w66,w78,w96,w109,w117,w139,w145,0xfffffffffffff0f0],[8,15,4,22,5,14,7,19,16,13,90,27,18,405,485,440,333,556,265,515,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w66,w78,w87,w96,w117,w131,w139],[1,5,18,21,41,53,7,15,19,2,4,14,48,429,183,424,423,207,430,443,0]),([w66,w78,w87,w117,w135,w139],[7,14,2,8,48,1,3,5,25,19,18,38,6,21,17,9,481,210,423,482,480,483,0]),([w10,w66,w78,w87,w117,w139],[5,1,18,8,48,9,16,7,19,2,3,25,6,429,423,264,488,0]),([w66,w78,w93,w109,w117,w135,w139],[41,43,45,7,4,35,104,25,2,8,19,15,9,293,302,510,509,482,500,511]),([w66,w78,w96,w109,w117,0xffff0f0fffff0000,w139],[41,43,2,22,79,53,7,4,8,14,15,341,318,469,554,482])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w78,w96,w109,w117,w139,w140,w145],[8,22,15,4,1,16,20,13,5,2,3,57,30,6,405,277,404,265,400,323,242,0]),([w66,w78,w87,w96,w117,w139,w145],[7,2,14,15,3,19,8,1,52,5,4,16,13,17,489,278,423,437,485,175,490,443,436,0]),([w16,w66,w78,w87,w96,w117,w139],[1,19,5,8,3,45,12,9,21,7,10,16,17,52,175,286,423,482,429,499,0]),([w66,w78,w96,w109,w117,w139,0xffffffff0000f0f0],[1,19,5,3,18,16,8,22,15,4,6,140,2,14,265,338,521,420,426,422,0]),([w66,w78,w96,w109,w117,w139,w142,w145],[8,15,22,5,79,1,19,4,57,14,18,265,405,538,539,485,540,0]),([w2,w66,w78,w96,w109,w117,w139,w145],[15,10,5,4,22,1,3,16,45,50,19,117,9,35,437,405,547,548,333,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BL [])) (BL stop_G8x2)) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x2_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok))))
noncomputable def stop_G9x0 : List StP := [([w78,w96,w109,w117,w139,w140],[2,9,7,6,8,27,13,1,3,22,20,15,5,16,4,159,161,289,158,318,0]),([w66,w78,w87,w96,w117,w139],[7,11,14,18,2,21,1,43,8,3,5,19,4,15,16,6,17,421,288,429,423,482,422,0]),([w66,w78,w93,w96,w109,w117,w139],[1,5,43,41,20,45,60,35,2,4,8,19,18,25,101,15,429,318,331,528,500,0]),([w66,w78,w96,w109,w117,w139,w142],[7,11,50,19,53,41,3,4,15,16,8,22,101,14,482,530,454,357,318,521,322,0]),([w2,w66,w78,w96,w109,w117,w139],[5,1,27,71,12,19,3,4,35,8,22,15,16,18,13,106,429,541,322,318,515,357,0]),([w30,w66,w78,w96,w109,w117,w139],[8,16,7,53,2,4,1,19,3,14,50,106,15,318,477,482,371,552,500,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w66,w78,w96,w109,w117,w135,w139],[7,35,27,8,22,1,3,43,4,6,14,9,482,501,425,500,334,318,0]),([w10,w66,w78,w96,w109,w117,w139],[5,1,18,60,15,3,41,22,16,27,6,429,347,517,500,318,0]),([w66,w78,w96,w109,w117,w139,w145],[7,2,22,14,8,15,1,3,4,50,5,16,13,555,490,400,500,318,429,405,482,0]),([w16,w66,w78,w96,w109,w117,w139],[10,19,12,9,7,45,5,27,16,8,50,318,356,570,569,500,482,429,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BL stop_G9x0) (BL stop_G9x1))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x1_ok))
noncomputable def stop_G10x0 : List StP := [([w66,w78,w96,w109,w117,w139],[7,2,11,14,53,22,41,3,4,8,27,15,16,1,5,420,422,158,500,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (922129406868408842 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0x0ccc0fcf55554a0a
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
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target t) : 13 ≤ t := by
  obtain ⟨C, legal, length, correct⟩ := h
  change C.gates.length ≤ t at length
  have goal := executeGoal C legal correct
  have nots : 2 ≤ C.gates.countP isNot := by
    let r0 : Row := ⟨1, by decide⟩
    let r1 : Row := ⟨5, by decide⟩
    let r2 : Row := ⟨39, by decide⟩
    let r3 : Row := ⟨47, by decide⟩
    have h0 : wiresLe r0 r1 inputWords := wiresLe_of_all (by decide +kernel)
    have h1 : wiresLe r1 r2 inputWords := wiresLe_of_all (by decide +kernel)
    have h2 : wiresLe r2 r3 inputWords := wiresLe_of_all (by decide +kernel)
    have b0 : bit r0 raw = true := by decide +kernel
    have b1 : bit r1 raw = false := by decide +kernel
    have b2 : bit r2 raw = true := by decide +kernel
    have b3 : bit r3 raw = false := by decide +kernel
    exact two_drops_implies_two_nots (fun g hg => (legal g hg).1) h0 h1 h2 b0 b1 b2 b3 goal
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

def witness : Circuit := ⟨[⟨.and, [1,5]⟩,⟨.and, [1,3]⟩,⟨.and, [7,2]⟩,⟨.not, [8]⟩,⟨.and, [9,6]⟩,⟨.or, [8,4]⟩,⟨.or, [0,5]⟩,⟨.or, [11,12]⟩,⟨.or, [2,4]⟩,⟨.and, [14,12]⟩,⟨.not, [15]⟩,⟨.or, [10,16]⟩,⟨.and, [17,13]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_128271__k13

theorem PEqualNP.Outside.V_meta_128271__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922129406868408842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (922129406868408842 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128271__k13.LB.upper, PEqualNP.Outside.V_meta_128271__k13.LB.lower⟩
