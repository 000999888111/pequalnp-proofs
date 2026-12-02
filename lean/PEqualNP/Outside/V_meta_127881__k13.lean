import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127881__k13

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

def w0 : Nat := 0x000000000f000f00
def w1 : Nat := 0x00000000cccccccc
def w2 : Nat := 0x00000000f0f0f0f0
def w3 : Nat := 0x00000000fafaf0f0
def w4 : Nat := 0x00000000ff00ff00
def w5 : Nat := 0x00000000fff0f0f0
def w6 : Nat := 0x00000000ffff0000
def w7 : Nat := 0x00000000fffff0f0
def w8 : Nat := 0x00000f0000000f00
def w9 : Nat := 0x0000aaaa0000aaaa
def w10 : Nat := 0x0000cccc0000cccc
def w11 : Nat := 0x0000cf000000cf00
def w12 : Nat := 0x0000f0f00000f0f0
def w13 : Nat := 0x0000ff000000cc00
def w14 : Nat := 0x0000ff000000ff00
def w15 : Nat := 0x0000ffff00000c0c
def w16 : Nat := 0x0000ffff0000cc00
def w17 : Nat := 0x0000ffff0000cccc
def w18 : Nat := 0x00aa00aa00aa00aa
def w19 : Nat := 0x00f000f000f000f0
def w20 : Nat := 0x00fc00fc00fc00fc
def w21 : Nat := 0x0c000f000c000f00
def w22 : Nat := 0x0c0c0c0c0c0c0c0c
def w23 : Nat := 0x0f0000000f000000
def w24 : Nat := 0x0f000f000c000c00
def w25 : Nat := 0x0f000f000f000f00
def w26 : Nat := 0x0f0a0f0a0f0a0f0a
def w27 : Nat := 0x0f0f00000f0f0000
def w28 : Nat := 0x0f0f0f0f0c0c0c0c
def w29 : Nat := 0x0f0f0f0f0f0f0000
def w30 : Nat := 0x22aa000032fa30f0
def w31 : Nat := 0x22aa22aa22aa22aa
def w32 : Nat := 0x3030303030303030
def w33 : Nat := 0x3300330033003300
def w34 : Nat := 0x3322332233223322
def w35 : Nat := 0x3330333033303330
def w36 : Nat := 0x3333000033330000
def w37 : Nat := 0x3333303033333030
def w38 : Nat := 0x33ff30f033ff30f0
def w39 : Nat := 0x3f330f003f330f00
def w40 : Nat := 0x4444cccc4444cccc
def w41 : Nat := 0x5050505050505050
def w42 : Nat := 0x5050f0f05050f0f0
def w43 : Nat := 0x5500ff005500ff00
def w44 : Nat := 0x5555ffff04040c0c
def w45 : Nat := 0x5555ffff4444cccc
def w46 : Nat := 0x88880000c8c8c0c0
def w47 : Nat := 0xa0a0a0a0a0a0a0a0
def w48 : Nat := 0xaaaa0000aaaa0000
def w49 : Nat := 0xaaaa0000aaaaa0a0
def w50 : Nat := 0xaaaa0000fafaf0f0
def w51 : Nat := 0xaaaa0000ffaaff00
def w52 : Nat := 0xaaaa00aaaaaa00aa
def w53 : Nat := 0xaaaa2222aaaa2222
def w54 : Nat := 0xaaaa8888aaaa8888
def w55 : Nat := 0xaaaaa0a0aaaaa0a0
def w56 : Nat := 0xaaaaaaaa00aa00aa
def w57 : Nat := 0xaaaaaaaa88888888
def w58 : Nat := 0xaaaaaaaaaaaa0000
def w59 : Nat := 0xaaaaaaaaaaaaaaaa
def w60 : Nat := 0xafaa0f00afaa0f00
def w61 : Nat := 0xc0c0c0c0c0c0c0c0
def w62 : Nat := 0xcc00cc00cc00cc00
def w63 : Nat := 0xcc00cc00fcf0fcf0
def w64 : Nat := 0xcc00cf00cc00cf00
def w65 : Nat := 0xcc00ff00cc00ff00
def w66 : Nat := 0xcccc0000cccc0000
def w67 : Nat := 0xccccc0c0ccccc0c0
def w68 : Nat := 0xcccccccccccccccc
def w69 : Nat := 0xcf00cf00cf00cf00
def w70 : Nat := 0xcfcccfcccfcccfcc
def w71 : Nat := 0xdcdcdcdcdcdcdcdc
def w72 : Nat := 0xeeaacc00eeaacc00
def w73 : Nat := 0xeeeecccceeeecccc
def w74 : Nat := 0xeeeeeeeeeeeeeeee
def w75 : Nat := 0xf000f000f000f000
def w76 : Nat := 0xf000ff00f000ff00
def w77 : Nat := 0xf0f0f0f0f0f0f0f0
def w78 : Nat := 0xf0f0fff0f0f0fcf0
def w79 : Nat := 0xf0f0fff0f0f0fff0
def w80 : Nat := 0xf0ff0000f0ff0000
def w81 : Nat := 0xf0fff0ffc0ccc0cc
def w82 : Nat := 0xf3f3f0f0f3f3f0f0
def w83 : Nat := 0xfa00f000fa00f000
def w84 : Nat := 0xfafaf0f0fafaf0f0
def w85 : Nat := 0xfafafafafafafafa
def w86 : Nat := 0xfc00fc00fc00fc00
def w87 : Nat := 0xfcf0fcf0fcf0fcf0
def w88 : Nat := 0xfcfcf0f0fcfcf0f0
def w89 : Nat := 0xfcfcfcfcfcfcfcfc
def w90 : Nat := 0xff000000ff000000
def w91 : Nat := 0xff000000ff00f000
def w92 : Nat := 0xff000000fff0f0f0
def w93 : Nat := 0xff000f00ff000f00
def w94 : Nat := 0xff00cc00ff00cc00
def w95 : Nat := 0xff00f000ff00f000
def w96 : Nat := 0xff00ff000f000f00
def w97 : Nat := 0xff00ff00cc00cc00
def w98 : Nat := 0xff00ff00f000f000
def w99 : Nat := 0xff00ff00ff000000
def w100 : Nat := 0xff00ff00ff00ff00
def w101 : Nat := 0xff30ff30ff30ff30
def w102 : Nat := 0xffaaffaaffaaffaa
def w103 : Nat := 0xffccffccffccffcc
def w104 : Nat := 0xfff0f0f0fff0f0f0
def w105 : Nat := 0xfff0fff0fcf0fcf0
def w106 : Nat := 0xfff0fff0fff0f0f0
def w107 : Nat := 0xfff0fff0fff0fff0
def w108 : Nat := 0xffff0000cccc0000
def w109 : Nat := 0xffff0000ffff0000
def w110 : Nat := 0xffff0000fffff0f0
def w111 : Nat := 0xffff0000ffffff00
def w112 : Nat := 0xffff0f00cccc0c00
def w113 : Nat := 0xffff0f00ffff0f00
def w114 : Nat := 0xffff3030ffff3030
def w115 : Nat := 0xffffc0c0ffffc0c0
def w116 : Nat := 0xffffcc00ffffcc00
def w117 : Nat := 0xffffccccffffcccc
def w118 : Nat := 0xfffff000fffff000
def w119 : Nat := 0xfffff0f0ccccc0c0
def w120 : Nat := 0xfffff0f0fffff0f0
def w121 : Nat := 0xfffff0ffccccc0cc
def w122 : Nat := 0xffffffff00000000
def w123 : Nat := 0xffffffff0000f0f0
def w124 : Nat := 0xffffffff0c0c0c0c
def w125 : Nat := 0xffffffff0f000f00
def w126 : Nat := 0xffffffffaaaa0000
def w127 : Nat := 0xffffffffc0c0c0c0
def w128 : Nat := 0xffffffffcc00cc00
def w129 : Nat := 0xffffffffcccccccc
def w130 : Nat := 0xfffffffff000f000
def w131 : Nat := 0xfffffffff0f0f0f0
def w132 : Nat := 0xffffffffffff0000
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
noncomputable def s0_G2x0 : List StP := [([w59,w68],[1,4,3,2])]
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
def s2_T : Nat := 0x1e1e1e1e1e1e1e1e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
def s3_T : Nat := 0x6a6a6a6a6a6a6a6a
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_slice : SliceN true s3_R s3_T (0x00000000000000cc,3,[0,2]) := mkSlice (w := 2) s3_B s0_B s0_L rfl
theorem s3_L : LowN true s3_R s3_T 4 := lowProjected (k := 3) s3_B s3_slice (by decide)
def s4_T : Nat := 0x07a807a807a807a8
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := rfl
def s4_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000f0f,4,[3,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_Y : ∀ q ∈ s4_Z, SliceN true s4_R s4_T q := by
  unfold s4_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s4_B s1_B s1_L rfl,mkSlice (w := 1) s4_B s2_B s2_L rfl,mkSlice (w := 0) s4_B s3_B s3_L rfl,by simp⟩
def s4_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s4_t : Tabs := (3,9,s4_C.map (mkCut true s4_Z),(RN (RN (RN (RN (RL (3,1)) (RL (10,12))) (RL (8,0))) (RN (RL (5,4)) (RL (9,11)))) (RN (RN (RL (5,1)) (RL (8,12))) (RN (RL (5,13)) (RL (10,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_W : TabsP true s4_R s4_T s4_t := ⟨cutsGoodT s4_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s4_D4 : BTree StP := BL []
theorem s4_I4 : LevelNT true s4_T 4 s4_D4 := levelEmpty
noncomputable def s4_G5x0 : List StP := [([w59,w68,w77,w100],[3,8,1,6,5,2,4,7,9,10,11,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_G5x0_ok : K true s4_T s4_t 4 s4_D4 s4_G5x0 = true := rfl
noncomputable def s4_D5 : BTree StP := (BL s4_G5x0)
theorem s4_I5 : LevelNT true s4_T 5 s4_D5 := (LL s4_B s4_W s4_I4 s4_G5x0_ok)
theorem s4_L : LowN true s4_R s4_T 6 := lowSearchT s4_B s4_I5 0 rfl
def s5_T : Nat := 0x2828282828282828
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0x00000000000000aa,3,[1,2]) := mkSlice (w := 1) s5_B s0_B s0_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x1aea1aea1aea1aea
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := rfl
def s6_Z : List SliceD := [(0x0000000000003333,4,[0,2,3]),(0x0000000000005555,4,[2,1,3]),(0x000000000000f0f0,4,[0,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  unfold s6_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s6_B s3_B s3_L rfl,mkSlice (w := 0) s6_B s5_B s5_L rfl,mkSlice (w := 4) s6_B s2_B s2_L rfl,by simp⟩
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s6_t : Tabs := (3,8,s6_C.map (mkCut true s6_Z),(RN (RN (RN (RL (1,0)) (RL (6,14))) (RN (RL (6,2)) (RL (9,13)))) (RN (RN (RL (1,2)) (RL (9,8))) (RN (RL (6,4)) (RL (12,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D4 : BTree StP := BL []
theorem s6_I4 : LevelNT true s6_T 4 s6_D4 := levelEmpty
noncomputable def s6_G5x0 : List StP := [([w59,w68,w77,w100],[1,5,3,7,6,4,2,8,11,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G5x0_ok : K true s6_T s6_t 4 s6_D4 s6_G5x0 = true := rfl
noncomputable def s6_D5 : BTree StP := (BL s6_G5x0)
theorem s6_I5 : LevelNT true s6_T 5 s6_D5 := (LL s6_B s6_W s6_I4 s6_G5x0_ok)
theorem s6_L : LowN true s6_R s6_T 6 := lowSearchT s6_B s6_I5 0 rfl
def s7_T : Nat := 0x6e6e6e6e6e6e6e6e
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x00000000000000f0,3,[0,1]) := mkSlice (w := 4) s7_B s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x1aba1aba1aba1aba
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0x0000000000003333,4,[0,2,3]) := mkSlice (w := 0) s8_B s7_B s7_L rfl
theorem s8_L : LowN true s8_R s8_T 5 := lowProjected (k := 4) s8_B s8_slice (by decide)
def s9_T : Nat := 0x2e2e2e2e2e2e2e2e
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := rfl
def s9_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_Y : ∀ q ∈ s9_Z, SliceN true s9_R s9_T q := by
  intro q h; cases h
def s9_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s9_t : Tabs := (0,6,s9_C.map (mkCut true s9_Z),(RN (RN (RN (RL (1,0)) (RL (2,6))) (RL (1,7))) (RN (RN (RL (1,4)) (RL (5,6))) (RL (2,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_W : TabsP true s9_R s9_T s9_t := ⟨cutsGoodT s9_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s9_D1 : BTree StP := BL []
theorem s9_I1 : LevelNT true s9_T 1 s9_D1 := levelEmpty
noncomputable def s9_G2x0 : List StP := [([w59,w68,w77],[1,4,5,6,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_G2x0_ok : K true s9_T s9_t 1 s9_D1 s9_G2x0 = true := rfl
noncomputable def s9_D2 : BTree StP := (BL s9_G2x0)
theorem s9_I2 : LevelNT true s9_T 2 s9_D2 := (LL s9_B s9_W s9_I1 s9_G2x0_ok)
theorem s9_L : LowN true s9_R s9_T 3 := lowSearchT s9_B s9_I2 0 rfl
def s10_T : Nat := 0x2ee02ee02ee02ee0
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := rfl
def s10_Z : List SliceD := [(0x0000000000004444,3,[2,3]),(0x000000000000f0f0,3,[0,1,3]),(0x000000000000ff00,3,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  unfold s10_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s10_B s0_B s0_L rfl,mkSlice (w := 4) s10_B s9_B s9_L rfl,mkSlice (w := 8) s10_B s9_B s9_L rfl,by simp⟩
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s10_t : Tabs := (3,11,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (5,1)) (RL (9,8))) (RL (9,1))) (RN (RN (RL (6,4)) (RL (13,12))) (RL (13,15)))) (RN (RN (RN (RL (5,4)) (RL (10,8))) (RL (10,14))) (RN (RL (6,14)) (RL (6,2))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D3 : BTree StP := BL []
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := levelEmpty
noncomputable def s10_G4x0 : List StP := [([w59,w68,w75,w77,w100],[2,3,7,11,8,1,6,4,5,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G4x0_ok : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := rfl
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_G4x0_ok)
noncomputable def s10_G5x0 : List StP := [([w59,w68,w77,w100],[1,5,2,3,4,7,9,6,10,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G5x0_ok : K true s10_T s10_t 4 s10_D4 s10_G5x0 = true := rfl
noncomputable def s10_D5 : BTree StP := (BL s10_G5x0)
theorem s10_I5 : LevelNT true s10_T 5 s10_D5 := (LL s10_B s10_W s10_I4 s10_G5x0_ok)
theorem s10_L : LowN true s10_R s10_T 6 := lowSearchT s10_B s10_I5 0 rfl
def s11_T : Nat := 0xaef0aef0aef0aef0
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x0000000000005555,4,[1,2,3]) := mkSlice (w := 0) s11_B s1_B s1_L rfl
theorem s11_L : LowN true s11_R s11_T 5 := lowProjected (k := 4) s11_B s11_slice (by decide)
def s12_T : Nat := 0x1a1a1a1a1a1a1a1a
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_slice : SliceN true s12_R s12_T (0x0000000000000033,3,[0,2]) := mkSlice (w := 0) s12_B s0_B s0_L rfl
theorem s12_L : LowN true s12_R s12_T 4 := lowProjected (k := 3) s12_B s12_slice (by decide)
def s13_T : Nat := 0x03dc03dc03dc03dc
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := rfl
def s13_Z : List SliceD := [(0x0000000000003333,4,[3,0,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s12_B s12_L rfl,mkSlice (w := 1) s13_B s12_B s12_L rfl,mkSlice (w := 0) s13_B s0_B s0_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s13_t : Tabs := (3,7,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RL (3,11)) (RL (7,5))) (RN (RL (4,5)) (RL (9,13)))) (RN (RN (RL (4,0)) (RL (8,10))) (RL (4,12)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D4 : BTree StP := BL []
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := levelEmpty
noncomputable def s13_G5x0 : List StP := [([w59,w68,w77,w100],[5,3,4,1,2,7,6,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := rfl
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0xacacacacacacacac
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := rfl
def s14_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  intro q h; cases h
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s14_t : Tabs := (0,5,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (2,0)) (RL (5,1))) (RL (2,6))) (RN (RL (2,1)) (RL (3,0)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0 : List StP := [([w59,w68,w77],[1,3,5,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G2x0_ok : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := rfl
noncomputable def s14_D2 : BTree StP := (BL s14_G2x0)
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_G2x0_ok)
theorem s14_L : LowN true s14_R s14_T 3 := lowSearchT s14_B s14_I2 0 rfl
def s15_T : Nat := 0xbcbcbcbcbcbcbcbc
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_slice : SliceN true s15_R s15_T (0x0000000000000055,3,[1,2]) := mkSlice (w := 0) s15_B s0_B s0_L rfl
theorem s15_L : LowN true s15_R s15_T 4 := lowProjected (k := 3) s15_B s15_slice (by decide)
def s16_T : Nat := 0x03da03da03da03da
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := rfl
def s16_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x0000000000005555,4,[2,1,3]),(0x000000000000aaaa,3,[3,2,1]),(0x0000000000000f0f,3,[0,3,1]),(0x00000000000000ff,4,[1,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s16_B s2_B s2_L rfl,mkSlice (w := 0) s16_B s12_B s12_L rfl,phaseSlice (w := 1) (flip := true) s14_B s14_L rfl,mkSlice (w := 0) s16_B s9_B s9_L rfl,mkSlice (w := 0) s16_B s15_B s15_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (0,[])) (RL (4,[(3,0,1)]))) (RN (RL (4,[])) (RL (4,[(0,0,2)])))) (RN (RN (RL (2,[])) (RL (1,[(3,1,2)]))) (RL (0,[(1,0,1)])))) (RN (RN (RN (RL (1,[])) (RL (1,[(0,1,2)]))) (RL (1,[(1,0,1)]))) (RN (RN (RL (3,[])) (RL (0,[(2,0,1)]))) (RL (4,[(3,0,2)])))))
def s16_t : Tabs := (13,36,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (7,5)) (RL (3,14))) (RL (7,14))) (RN (RL (6,2)) (RL (6,10)))) (RN (RN (RL (4,12)) (RL (4,2))) (RN (RL (3,10)) (RL (7,2))))) (RN (RN (RN (RN (RL (4,5)) (RL (8,5))) (RL (9,13))) (RN (RL (8,0)) (RL (1,11)))) (RN (RN (RL (3,11)) (RL (7,10))) (RN (RL (3,0)) (RL (9,12)))))) (RN (RN (RN (RN (RN (RL (1,0)) (RL (8,2))) (RL (6,14))) (RN (RL (4,0)) (RL (1,10)))) (RN (RN (RL (1,5)) (RL (4,14))) (RN (RL (3,5)) (RL (7,15))))) (RN (RN (RN (RN (RL (8,10)) (RL (9,5))) (RL (1,2))) (RN (RL (8,12)) (RL (6,12)))) (RN (RN (RL (3,2)) (RL (9,11))) (RN (RL (6,0)) (RL (1,13))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0 : List StP := [([w20,w68,w77,w102],[26,13,2,1,3,33,6,8]),([w68,w77,w101,w102],[35,9,2,13,1,26,20,15,3]),([w34,w77,0xff22ff22ff22ff22,w102],[6,10,1,22,43]),([w26,w34,w77,w100],[4,3,13,22,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G3x0_ok : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := rfl
noncomputable def s16_D3 : BTree StP := (BL s16_G3x0)
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_G3x0_ok)
noncomputable def s16_G4x0 : List StP := [([0x0e0e0e0e0e0e0e0e,w59,w68,w77,w100],[3,1,24,8,5,7,6]),([0x00ee00ee00ee00ee,w59,w68,w77,w100],[8,4,1,10,6,5,2,7,11,41,39]),([w59,w68,w85,w89,w100],[7,11,3,9,14,6,2,31,21,4,42]),([w32,w59,w68,w85,w100],[5,7,3,24,4,11,31,6,14,10,2]),([0x3232323232323232,w59,w68,w77,w100],[8,9,7,5,3,6,1]),([0x00fa00fa00fa00fa,w59,w68,w77,w100],[3,4,1,12,6,2,7,11,41,39]),([w59,w71,w77,w100],[2,4,1,21,19,5,7,8,11,40,39,42]),([w59,w68,w71,w77,w100],[2,6,5,9,8,7,11,1]),([w59,w68,w77,w100,0xff50ff50ff50ff50],[2,6,4,1,12,5,3,7,39,41]),([w41,w59,w68,w89,w100],[7,5,14,2,8,3,21,10,4,6,32,37]),([w68,w77,w89,w100,w102],[13,2,8,9,1,14,4,6,23,3,5,43,41,0]),([w32,w68,w77,w100,w102],[13,2,3,4,9,1,6,16,15,23,5,44,0]),([0xcc88cc88cc88cc88,w77,w100,w102],[6,4,1,13,10,17,12,2,3,15,5,43,46,45]),([w34,w77,w100,w102],[10,12,4,1,13,17,15,22,43,39,45,0]),([w34,w68,w77,w100,w102],[10,13,6,1,21,16,8,23,18,43]),([w68,0xf0a0f0a0f0a0f0a0,w77,w100,w102],[4,1,13,17,2,15,6,3,10,11,39]),([w26,w68,w77,w100,w102],[1,4,17,13,3,6,2,10,29,5,0]),([w34,w59,w77,w100],[15,4,1,10,7,22,6,12,45,47,39]),([w34,w59,w68,w77,w100],[8,10,7,6,18,1,21,16,43]),([w26,w59,w68,w77,w100],[3,1,4,5,7,2,6,10,29,41]),([w18,w68,w77,w89,w100],[2,5,8,11,3,1,13,14,9,4,28,6]),([w18,w32,w68,w77,w100],[2,18,3,5,4,9,20,13,1,6,16,11]),([w59,w77,w89,w100,w103],[2,28,1,3,7,4,8,6,14,9,34,5,41]),([w59,w68,w89,w100,w107],[2,5,9,8,25,12,23,3,4,14,1,36,7,41]),([w19,w59,w68,w89,w100],[2,1,3,11,7,14,9,6,5,8,4]),([w59,w68,w77,w100,0xfffcfffcfffcfffc],[2,5,7,8,9,3,14,1,6,11,44]),([w20,w59,w68,w77,w100],[2,4,1,12,9,3,7,11,0]),([w59,w68,w77,w100,w101],[2,4,9,12,3,5,20,22,1,7,44,0]),([w32,w59,w68,w100,w107],[2,25,3,5,9,1,6,20,15,23,16,7,37]),([0x0f0c0f0c0f0c0f0c,w59,w68,w77,w100],[2,1,4,5,7,8,9,6,10]),([w59,0xccc0ccc0ccc0ccc0,w77,w100,w107],[2,4,1,3,5,17,25,12,6,11,44]),([w35,w59,w77,w100],[2,4,1,16,19,27,5,3,44]),([w35,w59,w68,w77,w100],[2,9,12,7,5,3,1,20,15]),([w35,w59,w77,w100,w107],[2,3,4,1,5,17,25,12,16,27,49]),([w59,w68,0xccfcccfcccfcccfc,w77,w100],[2,18,9,12,8,11,3,13,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := rfl
noncomputable def s16_D4 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s16_G4x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I3 s16_G4x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s16_G5x0 : List StP := [([w59,w68,w74,w77,w100],[10,5,7,6,1,8,24,9,12,2,39,38,40,41,0]),([w59,w68,w77,w85,w100],[4,1,5,7,3,6,19,11,2,39,38,37,41,0]),([w41,w59,w68,w77,w100],[1,7,5,4,2,6,8,3,19,40,38,37,41,39,0]),([w68,w77,w100,w102],[6,4,9,2,13,8,1,17,3,5,41,43,39,38,0]),([w59,w68,w77,w100,w102],[4,10,1,7,30,9,12,2,39,38,43,37,40,0]),([w18,w68,w77,w100],[4,1,10,5,2,3,9,11,8,13,18,38,41,48,0]),([w59,w68,w77,w89,w100],[2,5,7,8,9,1,11,3,4,37,42,39,40,41,0]),([w32,w59,w68,w77,w100],[2,7,5,3,4,9,24,1,40,37,44,38,39,0]),([w59,w68,w77,w100,w103],[2,10,4,18,8,9,7,6,24,3,41,37,38,39,40,0]),([w59,w68,w77,w100,w107],[2,4,1,3,5,12,30,8,19,7,41,37,38,39,40,0]),([w19,w59,w68,w77,w100],[2,4,1,3,11,12,7,8,5,19,40,41,38,39,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := rfl
noncomputable def s16_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL s16_G5x0) (BL [])) (BL [])) (BL [])) (BL [])) (BL [])) (BL []))
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LN (LN (LN (LN (LN (LN (LL s16_B s16_W s16_I4 s16_G5x0_ok) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty) levelEmpty)
noncomputable def s16_G6x0 : List StP := [([w59,w68,w77,w100],[2,4,1,10,5,7,6,8,3,9,12,37,38,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x0_ok : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := rfl
noncomputable def s16_D6 : BTree StP := (BL s16_G6x0)
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_G6x0_ok)
theorem s16_L : LowN true s16_R s16_T 7 := lowSearchT s16_B s16_I6 0 rfl
def s17_T : Nat := 0x03dadcd803dadcd8
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := rfl
def s17_Z : List SliceD := [(0x0000000033333333,6,[4,3,0,2]),(0x0000000055555555,6,[2,1,3,4]),(0x00000000aaaaaaaa,5,[1,2,4,3]),(0x000000000f0f0f0f,6,[0,3,1,4]),(0x000000000a0a0a0a,4,[1,4,3]),(0x0000000000ff00ff,5,[1,4,2,0]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x00000000ffff0000,7,[0,1,2,3]),(0x0000000005050505,4,[3,1,4]),(0x00000000aa00aa00,4,[1,2,4]),(0x0000000000330033,4,[4,2,0]),(0x0000000033003300,4,[4,0,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s17_B s4_B s4_L rfl,mkSlice (w := 0) s17_B s6_B s6_L rfl,mkSlice (w := 1) s17_B s8_B s8_L rfl,mkSlice (w := 0) s17_B s10_B s10_L rfl,mkSlice (w := 1) s17_B s7_B s7_L rfl,mkSlice (w := 0) s17_B s11_B s11_L rfl,mkSlice (w := 8) s17_B s13_B s13_L rfl,mkSlice (w := 16) s17_B s16_B s16_L rfl,mkSlice (w := 0) s17_B s5_B s5_L rfl,mkSlice (w := 9) s17_B s12_B s12_L rfl,mkSlice (w := 0) s17_B s1_B s1_L rfl,mkSlice (w := 8) s17_B s12_B s12_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (10,[]))) (RN (RL (0,[(1,2,3)])) (RL (6,[(3,0,2)])))) (RN (RN (RL (4,[])) (RL (1,[(3,1,2)]))) (RL (7,[(1,0,2),(1,1,2)])))) (RN (RN (RN (RL (2,[])) (RL (7,[]))) (RN (RL (2,[(1,0,1)])) (RL (7,[(3,2,3)])))) (RN (RN (RL (6,[])) (RL (7,[(3,1,3)]))) (RL (9,[]))))) (RN (RN (RN (RN (RL (1,[])) (RL (7,[(3,0,3)]))) (RN (RL (1,[(1,0,1)])) (RL (7,[(3,2,3),(1,4,0)])))) (RN (RN (RL (5,[])) (RL (11,[]))) (RL (8,[])))) (RN (RN (RN (RL (3,[])) (RL (7,[(1,1,2)]))) (RL (6,[(1,1,2)]))) (RN (RN (RL (7,[(1,0,1)])) (RL (3,[(1,0,1)]))) (RL (7,[(1,0,2)]))))))
def s17_t : Tabs := (27,30,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RL (10,26)) (RL (24,16))) (RN (RL (6,2)) (RL (12,5)))) (RN (RN (RL (20,28)) (RL (10,0))) (RN (RL (12,13)) (RL (23,31))))) (RN (RN (RN (RL (7,5)) (RL (4,1))) (RN (RL (4,5)) (RL (19,26)))) (RN (RN (RL (17,21)) (RL (11,13))) (RL (3,1))))) (RN (RN (RN (RN (RL (3,2)) (RL (3,5))) (RN (RL (17,1)) (RL (17,16)))) (RN (RN (RL (12,28)) (RL (11,9))) (RN (RL (12,8)) (RL (25,29))))) (RN (RN (RN (RL (10,2)) (RL (4,13))) (RN (RL (10,8)) (RL (23,21)))) (RN (RN (RL (4,0)) (RL (11,27))) (RL (19,27)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D5 : BTree StP := BL []
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := levelEmpty
noncomputable def s17_G6x0 : List StP := [([w59,w68,w85,w89,w100,w109],[4,1,17,10,11,9,18,7,30,2,15,23,41,39,40,43,34,42]),([0xafaaafaaafaaafaa,w68,w77,w100,w109],[6,3,13,2,8,5,27,1,9,10,54,56,55,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x0_ok : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := rfl
noncomputable def s17_D6 : BTree StP := (BL s17_G6x0)
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LL s17_B s17_W s17_I5 s17_G6x0_ok)
noncomputable def s17_G7x0 : List StP := [([w59,w68,w74,w77,w100,w109],[5,6,8,7,4,3,2,12,22,14,10,35,31,38,32,36,37]),([w59,w68,w77,w85,w100,w109],[16,3,6,7,11,19,2,4,1,5,8,44,45,46,0]),([0x5500550055005500,w59,w68,w77,w100,w109],[1,14,12,7,28,13,4,20,47,35,48]),([w59,w68,w77,w89,w100,w109],[11,4,9,26,1,17,5,10,2,3,25,6,50,31,35,42,40,47,34,0]),([w33,w59,w68,w77,w100,w109],[2,9,1,4,13,15,5,6,3,21,52,53,45,36,51]),([w25,w59,w68,w77,w100,w109],[1,3,13,12,8,5,14,7,29,24,47,34,57,32,33,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G7x0_ok : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := rfl
noncomputable def s17_D7 : BTree StP := (BL s17_G7x0)
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LL s17_B s17_W s17_I6 s17_G7x0_ok)
noncomputable def s17_G8x0 : List StP := [([w59,w68,w77,w100,w109],[11,12,8,4,3,2,5,1,16,10,7,9,6,49,37,31,32,34,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G8x0_ok : K true s17_T s17_t 7 s17_D7 s17_G8x0 = true := rfl
noncomputable def s17_D8 : BTree StP := (BL s17_G8x0)
theorem s17_I8 : LevelNT true s17_T 8 s17_D8 := (LL s17_B s17_W s17_I7 s17_G8x0_ok)
theorem s17_L : LowN true s17_R s17_T 9 := lowSearchT s17_B s17_I8 0 rfl
def s18_T : Nat := 0x000a7078000a7078
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11),(4,1,17)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_slice : SliceN true s18_R s18_T (0x0000000000ff00ff,6,[0,1,4,2]) := mkSlice (w := 0) s18_B s4_B s4_L rfl
theorem s18_L : LowN true s18_R s18_T 7 := lowProjected (k := 6) s18_B s18_slice (by decide)
def s19_T : Nat := 0x8bf08bf08bf08bf0
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := rfl
def s19_Z : List SliceD := [(0x000000000000aaaa,4,[1,2,3]),(0x0000000000001111,3,[2,3]),(0x0000000000005555,4,[2,1,3]),(0x000000000000cccc,3,[0,2,3]),(0x000000000000ff00,3,[2,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s19_B s15_B s15_L rfl,mkSlice (w := 0) s19_B s0_B s0_L rfl,mkSlice (w := 0) s19_B s12_B s12_L rfl,mkSlice (w := 2) s19_B s14_B s14_L rfl,phaseSlice (w := 8) (flip := true) s9_B s9_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (3,[]))) (RN (RL (0,[(3,0,2)])) (RL (4,[])))) (RN (RN (RL (1,[])) (RL (2,[(0,1,2)]))) (RL (2,[(3,1,2)]))))
def s19_t : Tabs := (7,17,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RN (RL (8,10)) (RL (15,3))) (RL (4,14))) (RN (RL (15,14)) (RL (5,13)))) (RN (RN (RL (11,10)) (RL (4,13))) (RN (RL (4,12)) (RL (6,14))))) (RN (RN (RN (RL (8,12)) (RL (11,1))) (RN (RL (4,0)) (RL (6,10)))) (RN (RN (RL (15,13)) (RL (5,1))) (RN (RL (8,0)) (RL (9,0)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D3 : BTree StP := BL []
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := levelEmpty
noncomputable def s19_G4x0 : List StP := [([w33,w59,w77,w100],[3,6,2,1,9,4,10,7,5,20,21,22,23]),([w59,w68,w75,w77,w100],[1,3,4,5,8,16,10,2,7,14,6]),([w25,w59,w68,w77,w100],[5,4,1,3,7,2,8,11,9,6,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := rfl
noncomputable def s19_D4 : BTree StP := (BL s19_G4x0)
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_G4x0_ok)
noncomputable def s19_G5x0 : List StP := [([w59,w68,w77,w100],[1,12,13,4,8,3,2,5,15,19,24,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := rfl
noncomputable def s19_D5 : BTree StP := (BL s19_G5x0)
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_G5x0_ok)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 0 rfl
def s20_T : Nat := 0x88b8ff0088b8ff00
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,16,20),(3,0,8),(4,3,19)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0x00000000f0f0f0f0,6,[0,1,3,4]) := mkSlice (w := 4) s20_B s19_B s19_L rfl
theorem s20_L : LowN true s20_R s20_T 7 := lowProjected (k := 6) s20_B s20_slice (by decide)
def s21_T : Nat := 0x000fb38c000fb38c
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,0,16)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0x00000000aaaaaaaa,7,[1,2,3,4]) := mkSlice (w := 1) s21_B s16_B s16_L rfl
theorem s21_L : LowN true s21_R s21_T 8 := lowProjected (k := 7) s21_B s21_slice (by decide)
def s22_T : Nat := 0x03ec03ec03ec03ec
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := rfl
def s22_Z : List SliceD := [(0x0000000000003333,4,[0,3,2]),(0x000000000000aaaa,4,[1,2,3]),(0x0000000000000505,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s22_B s1_B s1_L rfl,mkSlice (w := 1) s22_B s2_B s2_L rfl,mkSlice (w := 0) s22_B s0_B s0_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s22_t : Tabs := (3,7,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RL (2,1)) (RL (6,4))) (RN (RL (5,4)) (RL (8,12)))) (RN (RN (RL (5,1)) (RL (8,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D4 : BTree StP := BL []
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := levelEmpty
noncomputable def s22_G5x0 : List StP := [([w59,w68,w77,w100],[4,3,5,7,2,6,1,10,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := rfl
noncomputable def s22_D5 : BTree StP := (BL s22_G5x0)
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_G5x0_ok)
theorem s22_L : LowN true s22_R s22_T 6 := lowSearchT s22_B s22_I5 0 rfl
def s23_T : Nat := 0x000fb3a0000fb3a0
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,0,16)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_slice : SliceN true s23_R s23_T (0x0000000033333333,6,[0,3,2,4]) := mkSlice (w := 0) s23_B s22_B s22_L rfl
theorem s23_L : LowN true s23_R s23_T 7 := lowProjected (k := 6) s23_B s23_slice (by decide)
def s24_T : Nat := 0x08a8fc0008a8fc00
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,3,19)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_slice : SliceN true s24_R s24_T (0x00000000aaaaaaaa,6,[1,2,3,4]) := mkSlice (w := 1) s24_B s10_B s10_L rfl
theorem s24_L : LowN true s24_R s24_T 7 := lowProjected (k := 6) s24_B s24_slice (by decide)
def s25_T : Nat := 0x02cc02cc02cc02cc
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_slice : SliceN true s25_R s25_T (0x0000000000000f0f,4,[0,1,3]) := mkSlice (w := 0) s25_B s1_B s1_L rfl
theorem s25_L : LowN true s25_R s25_T 5 := lowProjected (k := 4) s25_B s25_slice (by decide)
def s26_T : Nat := 0x0efe0efe0efe0efe
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_slice : SliceN true s26_R s26_T (0x0000000000003333,3,[0,2,3]) := mkSlice (w := 0) s26_B s9_B s9_L rfl
theorem s26_L : LowN true s26_R s26_T 4 := lowProjected (k := 3) s26_B s26_slice (by decide)
def s27_T : Nat := 0x0246024602460246
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_slice : SliceN true s27_R s27_T (0x00000000000000ff,4,[1,2,0]) := mkSlice (w := 0) s27_B s12_B s12_L rfl
theorem s27_L : LowN true s27_R s27_T 5 := lowProjected (k := 4) s27_B s27_slice (by decide)
def s28_T : Nat := 0x08a008a008a008a0
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s28_B : baseOK s28_T s28_R s28_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s28_slice : SliceN true s28_R s28_T (0x000000000000aaaa,4,[1,2,3]) := mkSlice (w := 1) s28_B s1_B s1_L rfl
theorem s28_L : LowN true s28_R s28_T 5 := lowProjected (k := 4) s28_B s28_slice (by decide)
def s29_T : Nat := 0x0aea0aea0aea0aea
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s29_slice : SliceN true s29_R s29_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s29_B s9_B s9_L rfl
theorem s29_L : LowN true s29_R s29_T 4 := lowProjected (k := 3) s29_B s29_slice (by decide)
def s30_T : Nat := 0x03cceccc03cceccc
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,8,24)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := rfl
def s30_Z : List SliceD := [(0x00000000aaaaaaaa,6,[1,2,3,4]),(0x0000000005050505,4,[1,3,4]),(0x00000000ff00ff00,6,[0,1,2,4]),(0x0000000022222222,4,[3,2,4]),(0x0000000033333333,5,[3,0,4,2]),(0x0000000055550000,4,[1,2,3]),(0x00000000f0f0f0f0,4,[1,0,3,4]),(0x0000000005050000,3,[1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_Y : ∀ q ∈ s30_Z, SliceN true s30_R s30_T q := by
  unfold s30_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s30_B s6_B s6_L rfl,mkSlice (w := 0) s30_B s3_B s3_L rfl,mkSlice (w := 8) s30_B s22_B s22_L rfl,mkSlice (w := 1) s30_B s5_B s5_L rfl,mkSlice (w := 0) s30_B s28_B s28_L rfl,mkSlice (w := 16) s30_B s12_B s12_L rfl,mkSlice (w := 4) s30_B s29_B s29_L rfl,mkSlice (w := 16) s30_B s0_B s0_L rfl,by simp⟩
def s30_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (2,[(2,0,3)]))) (RN (RL (2,[(0,0,2)])) (RL (2,[(3,1,3)])))) (RN (RN (RL (4,[(0,1,3)])) (RL (2,[(1,1,2)]))) (RL (6,[])))) (RN (RN (RN (RL (2,[(2,0,1)])) (RL (4,[]))) (RL (2,[(0,0,2),(1,1,2)]))) (RN (RN (RL (2,[(0,0,2),(1,4,1)])) (RL (2,[(3,1,2)]))) (RL (4,[(2,1,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (2,[(1,1,2),(2,0,3)]))) (RL (0,[(1,0,1)]))) (RN (RN (RL (0,[(3,0,1)])) (RL (7,[]))) (RL (2,[])))) (RN (RN (RN (RL (3,[])) (RL (2,[(1,1,2),(0,4,0)]))) (RL (5,[(1,0,1)]))) (RN (RN (RL (5,[])) (RL (0,[(3,0,3)]))) (RL (2,[(2,0,3),(1,4,1)]))))))
def s30_t : Tabs := (25,27,s30_C.map (mkCut true s30_Z),(RN (RN (RN (RN (RN (RL (13,5)) (RL (2,5))) (RN (RL (13,29)) (RL (3,4)))) (RN (RN (RL (24,8)) (RL (13,8))) (RL (6,4)))) (RN (RN (RN (RL (18,26)) (RL (6,5))) (RN (RL (2,4)) (RL (24,9)))) (RN (RN (RL (24,28)) (RL (18,16))) (RL (18,20))))) (RN (RN (RN (RN (RL (10,26)) (RL (3,5))) (RN (RL (2,0)) (RL (22,21)))) (RN (RN (RL (24,16)) (RL (14,30))) (RL (7,5)))) (RN (RN (RN (RL (13,12)) (RL (11,26))) (RL (3,1))) (RN (RN (RL (13,9)) (RL (3,0))) (RL (2,1)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_W : TabsP true s30_R s30_T s30_t := ⟨cutsGoodT s30_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s30_D3 : BTree StP := BL []
theorem s30_I3 : LevelNT true s30_T 3 s30_D3 := levelEmpty
noncomputable def s30_G4x0 : List StP := [([w68,0xfcfc5454fcfc5454,w89,w100,w109],[1,2,5,3,25,17,6,24,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G4x0_ok : K true s30_T s30_t 3 s30_D3 s30_G4x0 = true := rfl
noncomputable def s30_D4 : BTree StP := (BL s30_G4x0)
theorem s30_I4 : LevelNT true s30_T 4 s30_D4 := (LL s30_B s30_W s30_I3 s30_G4x0_ok)
noncomputable def s30_G5x0 : List StP := [([w68,0xecececececececec,w77,w100,w109],[7,1,9,3,4,19,2,6,5,26,29,34,35,32]),([w47,w68,w89,w100,w109],[1,14,2,9,6,5,21,10,39,38,32,40]),([w68,0xcccceeeecccceeee,w77,w100,w109],[8,1,5,22,3,4,16,7,19,6,35,43,29,42]),([w9,w68,w89,w100,w109],[3,1,7,11,4,5,8,2,18,6,15,20,45,29,42,37,0]),([0xa8a8a8a8a8a8a8a8,w68,w89,w100,w109],[1,18,2,9,6,5,3,10,39,47,37,32,40]),([w59,w68,0xfcfc0000fcfc0000,w89,w100,w109],[4,3,1,11,15,8,5,17,27,10,2,6,39,37])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G5x0_ok : K true s30_T s30_t 4 s30_D4 s30_G5x0 = true := rfl
noncomputable def s30_D5 : BTree StP := (BL s30_G5x0)
theorem s30_I5 : LevelNT true s30_T 5 s30_D5 := (LL s30_B s30_W s30_I4 s30_G5x0_ok)
noncomputable def s30_G6x0 : List StP := [([0x2222222222222222,w68,w77,w100,w109],[7,3,1,2,13,8,16,23,31,29,30]),([w47,w68,w77,w100,w109],[14,1,9,4,21,3,2,7,29,35,36,0]),([w9,w68,w77,w100,w109],[12,8,1,4,3,20,11,5,2,35,29,44,0]),([w59,w68,w89,w100,w109],[4,3,2,5,11,7,1,8,6,10,15,37,48,46,40,29,39,0]),([w59,w68,w77,w89,w100,w109],[1,4,2,14,9,6,5,49,48,46,37,0]),([w32,w59,w68,w100,w109],[1,9,12,4,7,8,3,23,11,29,50,46,33]),([w36,w59,w68,w77,w100,w109],[8,1,12,4,6,7,13,2,22,35,52,46,51,29,40])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G6x0_ok : K true s30_T s30_t 5 s30_D5 s30_G6x0 = true := rfl
noncomputable def s30_D6 : BTree StP := (BL s30_G6x0)
theorem s30_I6 : LevelNT true s30_T 6 s30_D6 := (LL s30_B s30_W s30_I5 s30_G6x0_ok)
noncomputable def s30_G7x0 : List StP := [([w59,w68,w77,w100,w109],[10,7,3,2,1,9,4,13,8,28,41,49,46,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s30_G7x0_ok : K true s30_T s30_t 6 s30_D6 s30_G7x0 = true := rfl
noncomputable def s30_D7 : BTree StP := (BL s30_G7x0)
theorem s30_I7 : LevelNT true s30_T 7 s30_D7 := (LL s30_B s30_W s30_I6 s30_G7x0_ok)
theorem s30_L : LowN true s30_R s30_T 8 := lowSearchT s30_B s30_I7 0 rfl
def s31_T : Nat := 0x2acc2acc2acc2acc
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s31_B : baseOK s31_T s31_R s31_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s31_slice : SliceN true s31_R s31_T (0x000000000000aaaa,4,[1,3,2]) := mkSlice (w := 1) s31_B s7_B s7_L rfl
theorem s31_L : LowN true s31_R s31_T 5 := lowProjected (k := 4) s31_B s31_slice (by decide)
def s32_T : Nat := 0x03888b8803888b88
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,11,27)]
theorem s32_B : baseOK s32_T s32_R s32_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s32_slice : SliceN true s32_R s32_T (0x000000000f0f0f0f,5,[0,3,4,1]) := mkSlice (w := 0) s32_B s31_B s31_L rfl
theorem s32_L : LowN true s32_R s32_T 6 := lowProjected (k := 5) s32_B s32_slice (by decide)
def s33_T : Nat := 0xaaecaaecaaecaaec
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s33_B : baseOK s33_T s33_R s33_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s33_slice : SliceN true s33_R s33_T (0x0000000000000f0f,3,[0,1,3]) := mkSlice (w := 0) s33_B s14_B s14_L rfl
theorem s33_L : LowN true s33_R s33_T 4 := lowProjected (k := 3) s33_B s33_slice (by decide)
def s34_T : Nat := 0x88f088f088f088f0
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s34_slice : SliceN true s34_R s34_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s34_B s14_B s14_L rfl
theorem s34_L : LowN true s34_R s34_T 4 := lowProjected (k := 3) s34_B s34_slice (by decide)
def s35_T : Nat := 0x8888f8f08888f8f0
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
theorem s35_B : baseOK s35_T s35_R s35_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s35_slice : SliceN true s35_R s35_T (0x0000000000ff00ff,4,[0,1,2,4]) := mkSlice (w := 0) s35_B s34_B s34_L rfl
theorem s35_L : LowN true s35_R s35_T 5 := lowProjected (k := 4) s35_B s35_slice (by decide)
def s36_T : Nat := 0x00ac00ac00ac00ac
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s36_B : baseOK s36_T s36_R s36_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s36_slice : SliceN true s36_R s36_T (0x00000000000000ff,3,[0,1,2]) := mkSlice (w := 0) s36_B s14_B s14_L rfl
theorem s36_L : LowN true s36_R s36_T 4 := lowProjected (k := 3) s36_B s36_slice (by decide)
def s37_T : Nat := 0x00acaeac00acaeac
def s37_R : List Nat := [0,1,2,3,4]
def s37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,9,25)]
theorem s37_B : baseOK s37_T s37_R s37_E = true := rfl
def s37_Z : List SliceD := [(0x000000000f0f0f0f,4,[1,0,3,4]),(0x000000000000ffff,4,[0,1,3,2]),(0x00000000ffff0000,4,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_Y : ∀ q ∈ s37_Z, SliceN true s37_R s37_T q := by
  unfold s37_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s37_B s29_B s29_L rfl,mkSlice (w := 0) s37_B s33_B s33_L rfl,mkSlice (w := 16) s37_B s36_B s36_L rfl,by simp⟩
def s37_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s37_t : Tabs := (3,14,s37_C.map (mkCut true s37_Z),(RN (RN (RN (RN (RL (2,0)) (RL (10,8))) (RN (RL (5,4)) (RL (18,26)))) (RN (RN (RL (3,1)) (RL (10,26))) (RL (9,1)))) (RN (RN (RN (RL (2,6)) (RL (10,14))) (RN (RL (7,6)) (RL (21,29)))) (RN (RN (RL (5,1)) (RL (13,29))) (RL (9,8))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_W : TabsP true s37_R s37_T s37_t := ⟨cutsGoodT s37_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s37_D4 : BTree StP := BL []
theorem s37_I4 : LevelNT true s37_T 4 s37_D4 := levelEmpty
noncomputable def s37_G5x0 : List StP := [([w59,w68,w77,w100,w109],[1,5,2,13,11,7,12,4,8,3,14,6,9,10,16,15,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s37_G5x0_ok : K true s37_T s37_t 4 s37_D4 s37_G5x0 = true := rfl
noncomputable def s37_D5 : BTree StP := (BL s37_G5x0)
theorem s37_I5 : LevelNT true s37_T 5 s37_D5 := (LL s37_B s37_W s37_I4 s37_G5x0_ok)
theorem s37_L : LowN true s37_R s37_T 6 := lowSearchT s37_B s37_I5 0 rfl
def s38_T : Nat := 0x0388038803880388
def s38_R : List Nat := [0,1,2,3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s38_slice : SliceN true s38_R s38_T (0x0000000000000f0f,4,[0,3,1]) := mkSlice (w := 0) s38_B s1_B s1_L rfl
theorem s38_L : LowN true s38_R s38_T 5 := lowProjected (k := 4) s38_B s38_slice (by decide)
def s39_T : Nat := 0x08a808a808a808a8
def s39_R : List Nat := [0,1,2,3]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s39_slice : SliceN true s39_R s39_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s39_B s9_B s9_L rfl
theorem s39_L : LowN true s39_R s39_T 4 := lowProjected (k := 3) s39_B s39_slice (by decide)
def s40_T : Nat := 0x88a088a088a088a0
def s40_R : List Nat := [0,1,2,3]
def s40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s40_B : baseOK s40_T s40_R s40_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s40_slice : SliceN true s40_R s40_T (0x000000000000aaaa,3,[1,2,3]) := mkSlice (w := 1) s40_B s14_B s14_L rfl
theorem s40_L : LowN true s40_R s40_T 4 := lowProjected (k := 3) s40_B s40_slice (by decide)
def s41_T : Nat := 0x08fa08fa08fa08fa
def s41_R : List Nat := [0,1,2,3]
def s41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s41_slice : SliceN true s41_R s41_T (0x000000000000cccc,3,[0,2,3]) := mkSlice (w := 2) s41_B s9_B s9_L rfl
theorem s41_L : LowN true s41_R s41_T 4 := lowProjected (k := 3) s41_B s41_slice (by decide)
def s42_T : Nat := 0xacfcacfcacfcacfc
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
theorem s42_B : baseOK s42_T s42_R s42_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s42_slice : SliceN true s42_R s42_T (0x0000000000005555,3,[1,2,3]) := mkSlice (w := 0) s42_B s9_B s9_L rfl
theorem s42_L : LowN true s42_R s42_T 4 := lowProjected (k := 3) s42_B s42_slice (by decide)
def s43_T : Nat := 0x88b888b888b888b8
def s43_R : List Nat := [0,1,2,3]
def s43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s43_B : baseOK s43_T s43_R s43_E = true := rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s43_slice : SliceN true s43_R s43_T (0x00000000000000ff,3,[0,2,1]) := mkSlice (w := 0) s43_B s14_B s14_L rfl
theorem s43_L : LowN true s43_R s43_T 4 := lowProjected (k := 3) s43_B s43_slice (by decide)
def stop_T : Nat := 0x22aa0f0030f83cf0
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,0,4),(3,2,10),(4,3,19),(5,4,36)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := rfl
def stop_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,9,[5,4,2,1,3]),(0x5555555555555555,7,[3,1,2,4,5]),(0x3333333333333333,7,[0,4,3,2,5]),(0xff00ff00ff00ff00,8,[0,5,4,2,1]),(0xcccccccccccccccc,7,[0,5,4,2,3]),(0x0000555500005555,6,[3,1,5,2]),(0x0f0f0f0f0f0f0f0f,7,[0,5,1,3,4]),(0x1111111111111111,5,[3,2,4,5]),(0x000000000c0c0c0c,4,[0,3,4]),(0xaaaa0000aaaa0000,4,[2,5,1,3]),(0x00000000cccccccc,6,[0,2,4,3]),(0x3300330033003300,6,[0,4,2,5]),(0x0000550000005500,4,[1,5,2]),(0x4444444444444444,5,[2,3,5,4]),(0x00000000ffffffff,8,[0,2,4,1,3]),(0x0a0a0a0a0a0a0a0a,6,[5,1,3,4]),(0xffffffff00000000,6,[0,4,2,3,1]),(0x000000000f0f0f0f,5,[1,0,3,4]),(0x00ff000000ff0000,4,[0,2,1,5]),(0x0000000055005500,4,[2,4,1]),(0xaa00aa00aa00aa00,7,[5,4,2,1]),(0x00ff00ff00ff00ff,5,[0,4,2,1,5]),(0x0f0f0f0f00000000,5,[0,3,1,4]),(0xffff0000ffff0000,6,[0,2,5,1,3]),(0x0000111100001111,4,[3,2,5]),(0x0000444400004444,4,[3,5,2]),(0xcccccccc00000000,5,[0,4,2,3]),(0x0f0f00000f0f0000,4,[0,5,1,3]),(0x0000000000005555,4,[2,1,3]),(0xff000000ff000000,4,[0,2,5,1]),(0x8888888888888888,6,[5,4,2,3]),(0x0033000000330000,3,[0,2,5]),(0x0033003300330033,4,[0,4,2,5]),(0x00000000ffff0000,4,[2,0,1,3]),(0xaaaaaaaa00000000,5,[4,2,3,1]),(0x2222222222222222,5,[4,3,2,5]),(0x0303030303030303,4,[5,0,3,4]),(0x0f000f000f000f00,4,[5,0,1,4]),(0xff00ff0000000000,4,[1,2,4,0]),(0x3333333300000000,4,[0,4,3,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) stop_B s17_B s17_L rfl,mkSlice (w := 0) stop_B s18_B s18_L rfl,mkSlice (w := 0) stop_B s20_B s20_L rfl,mkSlice (w := 8) stop_B s21_B s21_L rfl,mkSlice (w := 2) stop_B s23_B s23_L rfl,mkSlice (w := 0) stop_B s4_B s4_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 0) stop_B s25_B s25_L rfl,mkSlice (w := 2) stop_B s1_B s1_L rfl,mkSlice (w := 17) stop_B s26_B s26_L rfl,mkSlice (w := 2) stop_B s22_B s22_L rfl,mkSlice (w := 8) stop_B s19_B s19_L rfl,mkSlice (w := 8) stop_B s2_B s2_L rfl,mkSlice (w := 2) stop_B s27_B s27_L rfl,mkSlice (w := 0) stop_B s30_B s30_L rfl,mkSlice (w := 1) stop_B s10_B s10_L rfl,mkSlice (w := 32) stop_B s32_B s32_L rfl,mkSlice (w := 0) stop_B s28_B s28_L rfl,mkSlice (w := 16) stop_B s33_B s33_L rfl,mkSlice (w := 8) stop_B s12_B s12_L rfl,mkSlice (w := 9) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s35_B s35_L rfl,mkSlice (w := 32) stop_B s31_B s31_L rfl,mkSlice (w := 16) stop_B s37_B s37_L rfl,mkSlice (w := 0) stop_B s1_B s1_L rfl,mkSlice (w := 2) stop_B s12_B s12_L rfl,mkSlice (w := 34) stop_B s38_B s38_L rfl,mkSlice (w := 16) stop_B s39_B s39_L rfl,mkSlice (w := 0) stop_B s3_B s3_L rfl,mkSlice (w := 24) stop_B s36_B s36_L rfl,mkSlice (w := 3) stop_B s13_B s13_L rfl,mkSlice (w := 16) stop_B s14_B s14_L rfl,mkSlice (w := 0) stop_B s34_B s34_L rfl,mkSlice (w := 16) stop_B s29_B s29_L rfl,mkSlice (w := 33) stop_B s8_B s8_L rfl,mkSlice (w := 1) stop_B s11_B s11_L rfl,mkSlice (w := 0) stop_B s40_B s40_L rfl,mkSlice (w := 8) stop_B s41_B s41_L rfl,phaseSlice (w := 40) (flip := true) s42_B s42_L rfl,mkSlice (w := 32) stop_B s43_B s43_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (6,[(3,2,3)]))) (RL (0,[(3,2,4),(1,5,0)]))) (RN (RN (RL (0,[(3,2,3)])) (RL (3,[(1,1,2),(0,5,0)]))) (RL (6,[(1,1,4)])))) (RN (RN (RN (RL (0,[(3,0,2),(1,5,1)])) (RL (0,[(3,1,4),(1,0,3),(0,6,4)]))) (RL (3,[]))) (RN (RN (RL (3,[(0,0,2),(1,2,4)])) (RL (0,[(3,0,4),(1,5,1),(3,2,6)]))) (RL (2,[(2,2,3),(3,5,4)]))))) (RN (RN (RN (RN (RL (11,[(0,0,1),(1,1,2)])) (RL (0,[(2,1,3),(1,5,2),(3,6,4)]))) (RL (14,[(0,0,2),(0,1,2)]))) (RN (RN (RL (3,[(0,0,2),(1,1,4),(2,6,2)])) (RL (2,[(0,1,2)]))) (RL (4,[(1,3,4)])))) (RN (RN (RN (RL (0,[(1,2,3)])) (RL (0,[(1,0,2),(1,1,4),(2,6,2)]))) (RL (3,[(0,2,4),(1,5,3)]))) (RN (RL (30,[(1,1,3)])) (RL (26,[(3,2,3)])))))) (RN (RN (RN (RN (RN (RL (4,[(0,0,2),(1,2,3)])) (RL (14,[(3,2,3),(0,2,3)]))) (RL (15,[(3,1,3),(3,4,2)]))) (RN (RN (RL (14,[(0,0,2),(0,3,4),(1,5,6)])) (RL (0,[(3,0,4),(1,1,2)]))) (RL (3,[(3,1,3),(2,0,4),(1,1,4)])))) (RN (RN (RN (RL (0,[(3,1,4)])) (RL (14,[(2,1,4)]))) (RL (3,[(1,3,4),(1,2,3)]))) (RN (RL (1,[(1,2,3),(0,5,0)])) (RL (0,[(0,3,4),(1,0,3),(0,6,1)]))))) (RN (RN (RN (RN (RL (0,[(3,0,2),(1,1,2)])) (RL (14,[(1,1,4)]))) (RL (0,[(3,1,4),(3,0,2),(1,6,1)]))) (RN (RN (RL (23,[(0,3,4)])) (RL (4,[(3,1,3),(1,5,2)]))) (RL (2,[(0,2,4)])))) (RN (RN (RN (RL (0,[(3,1,4),(2,3,4)])) (RL (10,[(3,1,3),(3,4,0)]))) (RL (6,[(1,1,2)]))) (RN (RL (2,[(0,0,1),(2,1,3),(3,6,2)])) (RL (0,[(3,0,2),(0,3,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (17,[(0,0,3)]))) (RL (0,[(3,2,4),(3,1,2)]))) (RN (RN (RL (0,[(3,1,4),(0,3,4)])) (RL (3,[(0,2,3)]))) (RL (0,[(2,2,3),(3,5,4),(2,6,1)])))) (RN (RN (RN (RL (0,[(3,1,2),(3,5,4)])) (RL (3,[(1,1,4),(2,5,2),(3,6,0)]))) (RL (22,[]))) (RN (RL (0,[(2,1,2),(1,0,3),(2,6,1)])) (RL (6,[(0,2,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (3,[(0,0,2)])) (RL (0,[(1,0,3),(0,5,1)]))) (RL (14,[(0,0,2),(0,2,4),(1,6,1)]))) (RN (RN (RL (1,[(2,2,4),(1,2,3),(1,1,4)])) (RL (0,[(0,1,4),(0,5,2)]))) (RL (0,[(1,0,2),(1,1,4),(0,6,3)])))) (RN (RN (RN (RL (5,[(1,1,3)])) (RL (6,[(0,3,4)]))) (RL (3,[(2,2,3)]))) (RN (RL (0,[(1,0,2),(1,1,2),(0,6,4)])) (RL (0,[(0,3,4),(0,0,1),(1,6,2)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (3,[(1,2,4),(0,5,0)]))) (RL (15,[(0,2,3)]))) (RN (RN (RL (0,[(3,1,2),(0,3,4),(1,6,0)])) (RL (14,[(2,1,2),(3,5,0)]))) (RL (2,[(2,3,4)])))) (RN (RN (RN (RL (4,[(0,0,2),(1,5,1)])) (RL (14,[(0,2,4),(2,5,1)]))) (RL (3,[(3,2,3)]))) (RN (RL (5,[(3,2,3),(1,1,2)])) (RL (0,[(3,1,4),(0,3,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (2,[(3,1,2),(0,0,1)])) (RL (0,[(1,0,3),(1,1,2),(0,6,3)]))) (RL (0,[(3,1,4),(1,0,2)]))) (RN (RN (RL (1,[(2,2,4),(1,2,3)])) (RL (0,[(1,0,1),(3,5,4)]))) (RL (0,[(3,2,4),(2,1,3),(0,3,4)])))) (RN (RN (RN (RL (11,[(0,0,1),(3,4,3)])) (RL (14,[(3,1,4),(1,1,2)]))) (RL (26,[]))) (RN (RL (3,[(1,2,3),(0,0,2),(1,1,3)])) (RL (0,[(3,0,2),(2,1,3),(3,6,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (0,[(1,1,3)])) (RL (26,[(1,1,2)]))) (RL (0,[(3,0,4),(1,5,2)]))) (RN (RN (RL (3,[(0,0,2),(2,3,4),(1,6,2)])) (RL (14,[(2,1,2),(0,5,4)]))) (RL (3,[(1,2,4),(3,5,3)])))) (RN (RN (RN (RL (1,[(2,2,4)])) (RL (0,[(1,0,3),(0,5,4),(1,6,1)]))) (RL (14,[(0,1,3),(1,5,2)]))) (RN (RN (RL (27,[])) (RL (3,[(1,1,2),(2,5,3)]))) (RL (37,[]))))) (RN (RN (RN (RN (RL (0,[(1,1,2)])) (RL (6,[(3,2,4),(1,5,3)]))) (RL (0,[(1,1,2),(3,0,4),(1,6,1)]))) (RN (RN (RL (5,[(1,1,2)])) (RL (2,[(3,1,2),(3,5,0)]))) (RL (14,[(0,3,4),(1,5,1)])))) (RN (RN (RN (RL (3,[(0,0,2),(1,3,4),(1,2,3)])) (RL (14,[(3,2,4),(1,5,1)]))) (RL (0,[(1,2,3),(2,5,1)]))) (RN (RL (15,[(3,0,1)])) (RL (0,[(3,0,2),(3,2,4),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (12,[])) (RL (0,[(0,1,3),(3,0,2),(1,6,1)]))) (RL (14,[(0,0,2),(1,1,2),(0,6,4)]))) (RN (RN (RL (0,[(0,3,4),(1,5,0)])) (RL (3,[(1,1,2),(1,5,3)]))) (RL (2,[(1,3,4)])))) (RN (RN (RN (RL (0,[(1,1,2),(3,5,4),(0,5,4)])) (RL (3,[(1,2,3),(3,2,3)]))) (RL (10,[(3,2,3)]))) (RN (RL (0,[(2,1,2),(1,0,3),(0,6,4)])) (RL (3,[(3,1,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(0,5,4)])) (RL (0,[(3,2,4),(1,0,3),(2,6,1)]))) (RL (3,[(0,0,2),(3,1,3),(1,6,2)]))) (RN (RN (RL (24,[(2,0,1)])) (RL (3,[(3,1,3),(3,5,2)]))) (RL (3,[(2,2,4),(1,5,3)])))) (RN (RN (RN (RL (6,[(0,0,4),(1,1,2)])) (RL (2,[(1,1,3),(0,5,0)]))) (RL (11,[(0,1,3)]))) (RN (RL (14,[(0,0,2),(1,1,2),(3,6,4)])) (RL (2,[(2,3,4),(3,5,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[(1,2,3)])) (RL (6,[(0,2,4),(1,1,2)]))) (RL (14,[(3,1,2),(0,0,2)]))) (RN (RN (RL (1,[(0,0,1)])) (RL (39,[]))) (RL (3,[(2,0,4)])))) (RN (RN (RN (RL (4,[(0,0,2),(3,5,3)])) (RL (10,[(0,1,3),(1,4,2)]))) (RL (6,[(3,2,4),(3,5,3)]))) (RN (RL (14,[(0,0,2),(1,1,2),(0,6,3)])) (RL (2,[(2,2,3),(0,1,4)]))))) (RN (RN (RN (RN (RL (4,[(0,0,2),(1,5,3)])) (RL (0,[(3,2,4),(1,0,3),(3,5,6)]))) (RL (0,[(2,1,3),(3,0,2),(1,6,1)]))) (RN (RN (RL (3,[(3,0,2),(1,1,4)])) (RL (10,[(1,1,2),(0,4,0)]))) (RL (22,[(3,2,3)])))) (RN (RN (RN (RL (0,[(1,2,3),(0,5,4)])) (RL (0,[(3,2,4),(1,5,0),(1,0,2)]))) (RL (2,[(0,0,4)]))) (RN (RL (0,[(0,2,4),(1,0,2)])) (RL (3,[(1,1,3)])))))) (RN (RN (RN (RN (RN (RL (15,[(2,1,3)])) (RL (3,[(1,2,4),(2,5,3)]))) (RL (0,[(3,0,4),(3,1,2)]))) (RN (RN (RL (0,[(1,0,3),(0,5,4),(0,3,4),(1,7,0)])) (RL (10,[(3,1,2)]))) (RL (0,[(1,1,2),(0,3,4),(1,6,2)])))) (RN (RN (RN (RL (23,[])) (RL (1,[(3,2,3)]))) (RL (14,[(1,1,3),(0,5,4)]))) (RN (RL (0,[(1,0,3),(2,5,2)])) (RL (0,[(3,2,4),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(3,5,4)])) (RL (6,[(1,1,2),(0,5,3)]))) (RL (0,[(3,0,4)]))) (RN (RN (RL (0,[(0,3,4),(1,1,2),(3,6,4)])) (RL (10,[(1,1,3)]))) (RL (14,[(0,0,3),(0,3,4)])))) (RN (RN (RN (RL (16,[(3,0,1)])) (RL (4,[(1,1,3)]))) (RL (0,[(3,2,3),(1,1,2)]))) (RN (RL (0,[(3,0,2),(3,2,4),(1,6,1)])) (RL (0,[(0,3,4),(1,0,1),(0,6,4)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (2,[(0,0,1)])) (RL (14,[(0,2,3),(1,5,1)]))) (RL (3,[(0,0,2),(3,1,3)]))) (RN (RN (RL (0,[(2,2,3),(3,5,4)])) (RL (14,[(1,2,4),(1,5,1)]))) (RL (3,[(1,1,2)])))) (RN (RN (RN (RL (0,[(1,1,2),(2,5,0)])) (RL (3,[(1,1,3),(1,5,4)]))) (RL (0,[(0,2,3),(1,5,1)]))) (RN (RN (RL (0,[(1,1,3),(1,0,2)])) (RL (0,[(1,2,4),(3,5,1)]))) (RL (14,[(0,3,4),(1,1,4),(3,6,3)]))))) (RN (RN (RN (RN (RL (17,[(0,1,3)])) (RL (0,[(2,1,3),(3,5,4),(2,6,2)]))) (RL (0,[(1,0,2)]))) (RN (RN (RL (1,[(1,1,4)])) (RL (4,[(0,2,4),(1,5,3)]))) (RL (2,[(2,1,3)])))) (RN (RN (RN (RL (3,[(0,0,2),(1,3,4)])) (RL (3,[(3,1,3),(3,2,3)]))) (RL (2,[(0,2,3)]))) (RN (RL (0,[(3,0,3)])) (RL (0,[(3,2,4),(0,3,4),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (4,[(3,2,4),(0,0,2)])) (RL (0,[(3,0,2),(0,1,3)]))) (RL (0,[(2,1,2)]))) (RN (RN (RL (0,[(3,1,2),(0,3,4),(1,6,2)])) (RL (4,[(3,1,4)]))) (RL (4,[(3,1,3),(2,0,4)])))) (RN (RN (RN (RL (15,[])) (RL (2,[(2,1,3),(3,5,2)]))) (RL (0,[(3,1,4),(0,3,4),(1,2,3)]))) (RN (RL (1,[(1,2,3),(1,1,4),(0,6,0)])) (RL (4,[(3,1,3),(1,5,4)]))))) (RN (RN (RN (RN (RL (0,[(0,2,4),(1,5,1)])) (RL (0,[(3,2,4),(1,0,3),(0,6,4)]))) (RL (0,[(3,0,2),(3,5,4)]))) (RN (RN (RL (0,[(0,3,4),(3,1,4),(1,6,2)])) (RL (3,[(1,1,2),(3,5,3)]))) (RL (0,[(0,3,4),(1,5,0),(3,1,6)])))) (RN (RN (RN (RL (0,[(3,1,4),(3,2,3)])) (RL (3,[(2,1,3)]))) (RL (11,[(1,1,2)]))) (RN (RL (32,[(0,0,1)])) (RL (3,[(3,1,3),(1,5,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (9,[])) (RL (14,[(0,2,3)]))) (RL (2,[(2,1,3),(0,0,1)]))) (RN (RN (RL (0,[(2,2,3)])) (RL (0,[(1,1,2),(2,5,3)]))) (RL (0,[(2,2,3),(1,5,1)])))) (RN (RN (RN (RL (0,[(3,1,2),(1,5,0)])) (RL (0,[(3,0,3),(1,1,2)]))) (RL (3,[(1,3,4)]))) (RN (RL (0,[(1,0,3),(2,5,4)])) (RL (14,[(0,3,4),(2,5,1)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(1,0,2)])) (RL (0,[(3,2,4),(1,0,3),(0,5,6)]))) (RL (3,[(3,0,2),(1,1,3)]))) (RN (RN (RL (1,[(2,2,4),(1,1,4)])) (RL (10,[(2,0,1)]))) (RL (4,[(1,1,4)])))) (RN (RN (RN (RL (0,[(1,2,3),(0,1,4),(1,6,2)])) (RL (3,[(2,2,3),(0,2,3)]))) (RL (0,[(3,2,3),(1,5,1)]))) (RN (RL (0,[(0,2,4),(1,5,0)])) (RL (0,[(3,1,2),(0,3,4),(1,5,6)])))))) (RN (RN (RN (RN (RN (RL (14,[(0,0,2),(3,5,3)])) (RL (0,[(3,2,4),(1,1,3)]))) (RL (14,[(1,1,2),(0,0,2),(1,6,4)]))) (RN (RN (RL (2,[(0,0,1),(0,2,4)])) (RL (14,[(3,1,2),(3,5,4)]))) (RL (14,[(1,1,2),(0,3,4),(3,6,0)])))) (RN (RN (RN (RL (0,[(3,1,3),(0,5,2)])) (RL (11,[(3,1,2)]))) (RL (21,[]))) (RN (RL (0,[(3,0,2),(1,0,3)])) (RL (2,[(0,1,4)]))))) (RN (RN (RN (RN (RL (0,[(3,2,4),(1,5,1)])) (RL (0,[(3,0,2),(1,1,2),(1,0,3)]))) (RL (1,[(0,0,3)]))) (RN (RN (RL (3,[(3,0,2)])) (RL (3,[(0,0,1)]))) (RL (2,[(0,0,4),(2,2,3)])))) (RN (RN (RN (RL (6,[(3,0,4),(1,1,2)])) (RL (0,[(3,2,4),(2,0,1),(1,6,2)]))) (RL (3,[(3,3,4),(1,5,1)]))) (RN (RL (14,[(0,0,2),(3,2,4),(1,6,1)])) (RL (24,[(1,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (5,[])) (RL (2,[(0,3,4)]))) (RL (0,[(1,0,2),(3,5,4)]))) (RN (RN (RL (0,[(1,1,4),(2,2,3),(3,6,4)])) (RL (4,[(3,1,2)]))) (RL (3,[(2,3,4)])))) (RN (RN (RN (RL (13,[(2,1,3)])) (RL (0,[(1,0,3),(0,5,4),(2,6,1)]))) (RL (14,[(0,1,3)]))) (RN (RL (0,[(1,0,3),(2,5,1)])) (RL (3,[(0,1,3),(1,1,4)]))))) (RN (RN (RN (RN (RL (5,[(2,0,3)])) (RL (14,[(3,1,4),(0,0,3)]))) (RL (4,[(0,0,2),(0,2,4)]))) (RN (RN (RL (5,[(2,0,3),(0,0,1)])) (RL (14,[(3,2,4),(3,5,0)]))) (RL (3,[(1,2,4)])))) (RN (RN (RN (RL (3,[(3,0,2),(1,3,4)])) (RL (6,[(2,3,4),(3,5,0)]))) (RL (3,[(1,3,4),(2,5,2)]))) (RN (RL (14,[(0,0,2),(0,1,4),(1,6,2)])) (RL (3,[(1,2,3),(2,5,4)])))))) (RN (RN (RN (RN (RN (RL (7,[(2,0,2)])) (RL (11,[(2,2,3),(1,4,1)]))) (RL (0,[(1,0,2),(0,1,4),(1,6,2)]))) (RN (RN (RL (3,[(0,0,2),(1,1,4)])) (RL (3,[(1,2,3),(2,5,1)]))) (RL (6,[(0,2,3),(3,5,0)])))) (RN (RN (RN (RL (15,[(1,0,3)])) (RL (3,[(1,2,3),(3,1,3)]))) (RL (4,[(3,3,4)]))) (RN (RL (0,[(1,1,2),(1,0,3),(0,6,1)])) (RL (0,[(0,3,4),(1,0,3),(2,6,2)]))))) (RN (RN (RN (RN (RL (20,[(1,1,2)])) (RL (3,[(1,1,4),(2,5,2)]))) (RL (0,[(3,0,2)]))) (RN (RN (RL (0,[(3,3,4),(1,1,2)])) (RL (0,[(3,0,2),(3,1,4)]))) (RL (3,[(3,2,3),(1,5,4)])))) (RN (RN (RN (RL (26,[(0,0,1)])) (RL (3,[(1,2,3),(0,5,0)]))) (RL (11,[(3,1,3),(3,4,0)]))) (RN (RL (0,[(1,0,2),(3,2,4),(1,6,1)])) (RL (0,[(0,3,4),(3,0,2),(1,6,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (3,[(1,2,3),(0,0,2),(1,6,4)])) (RL (32,[]))) (RL (0,[(3,2,4),(1,0,2)]))) (RN (RN (RL (1,[(0,0,1),(1,2,3)])) (RL (14,[(1,1,2),(0,5,4)]))) (RL (14,[(0,3,4),(3,5,0)])))) (RN (RN (RN (RL (14,[(0,0,2),(3,5,1)])) (RL (10,[(0,1,3)]))) (RL (2,[(2,2,3)]))) (RN (RL (0,[(3,0,2),(3,1,2),(1,0,3)])) (RL (14,[(3,1,4),(0,3,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(1,0,2),(2,5,0)])) (RL (6,[(1,1,2),(2,5,3)]))) (RL (0,[(2,1,4),(3,0,2),(1,6,1)]))) (RN (RN (RL (14,[(3,2,4),(0,0,2),(0,3,4)])) (RL (0,[(3,0,2),(1,5,1),(0,3,6)]))) (RL (0,[(1,1,2),(0,3,4),(1,6,0)])))) (RN (RN (RN (RL (0,[(0,3,4),(1,5,2)])) (RL (14,[(3,1,4),(3,5,0)]))) (RL (11,[(0,0,3)]))) (RN (RL (0,[(3,2,4),(2,5,1)])) (RL (17,[(0,0,2)])))))) (RN (RN (RN (RN (RN (RL (16,[(0,0,1),(1,1,2)])) (RL (6,[(2,2,4),(3,5,0)]))) (RL (3,[(0,0,2),(3,2,3)]))) (RN (RN (RL (20,[(1,0,3),(1,4,1)])) (RL (3,[(2,2,3),(2,1,2)]))) (RL (16,[(1,1,2)])))) (RN (RN (RN (RL (0,[(0,2,3),(1,5,0)])) (RL (3,[(3,2,3),(1,1,3)]))) (RL (0,[(1,2,3),(1,1,2),(2,6,3)]))) (RN (RL (0,[(1,0,3),(0,5,4)])) (RL (2,[(1,1,3),(3,5,2)]))))) (RN (RN (RN (RN (RL (0,[(1,0,2),(2,5,1)])) (RL (0,[(3,1,4),(1,0,3)]))) (RL (3,[(0,0,2),(1,1,2)]))) (RN (RN (RL (15,[(3,1,2)])) (RL (0,[(3,0,4),(1,5,1)]))) (RL (22,[(0,1,2)])))) (RN (RN (RN (RL (11,[(3,1,3),(0,0,1)])) (RL (4,[(1,1,2)]))) (RL (14,[(1,1,2)]))) (RN (RL (0,[(0,1,4),(2,5,2)])) (RL (10,[(0,2,3)])))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (0,[(0,1,3),(1,5,2)]))) (RL (14,[(0,0,2),(3,1,4)]))) (RN (RN (RL (5,[(2,1,3)])) (RL (6,[(1,1,4),(0,5,0)]))) (RL (2,[(1,1,4)])))) (RN (RN (RN (RL (0,[(1,0,1),(3,5,2)])) (RL (0,[(1,0,3),(0,5,4),(1,2,6)]))) (RL (11,[]))) (RN (RN (RL (14,[(3,2,3),(0,0,2)])) (RL (0,[(2,1,2),(1,5,4)]))) (RL (14,[(0,3,4),(2,3,4),(1,6,1)]))))) (RN (RN (RN (RN (RL (16,[(0,0,1)])) (RL (0,[(3,2,4),(3,5,3)]))) (RL (14,[(0,0,2),(3,1,2),(3,6,4)]))) (RN (RN (RL (14,[(0,0,2),(0,3,4)])) (RL (4,[(0,2,4)]))) (RL (16,[(3,1,2)])))) (RN (RN (RN (RL (0,[(0,3,4),(1,2,3)])) (RL (14,[(1,2,4),(2,5,1)]))) (RL (3,[(1,2,3),(3,5,4)]))) (RN (RL (1,[(1,1,4),(0,5,0),(2,6,3)])) (RL (2,[(2,2,3),(1,3,4)])))))) (RN (RN (RN (RN (RN (RL (10,[(0,0,2),(1,1,2)])) (RL (0,[(3,1,3),(1,0,2)]))) (RL (0,[(1,1,2),(0,5,3)]))) (RN (RN (RL (0,[(0,3,4)])) (RL (2,[(2,2,4)]))) (RL (0,[(3,0,2),(0,3,4),(1,0,3)])))) (RN (RN (RN (RL (3,[(0,0,2),(1,2,3)])) (RL (0,[(3,2,4),(2,5,3)]))) (RL (10,[]))) (RN (RL (29,[])) (RL (0,[(1,0,3),(3,0,2),(0,3,4),(1,6,7)]))))) (RN (RN (RN (RN (RL (13,[(2,0,2)])) (RL (0,[(3,0,2),(3,2,4),(1,0,3)]))) (RL (20,[(3,0,2),(1,4,1)]))) (RN (RN (RL (0,[(0,3,4),(3,2,4),(1,6,1)])) (RL (0,[(0,1,4),(3,0,2),(1,6,1)]))) (RL (20,[(1,0,3)])))) (RN (RN (RN (RL (3,[(0,0,2),(2,2,3)])) (RL (3,[(1,1,3),(0,5,0)]))) (RL (0,[(1,1,2),(3,2,3),(1,6,0)]))) (RN (RL (11,[(2,1,2),(0,0,1)])) (RL (0,[(3,0,2),(0,3,4),(1,5,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (8,[(0,0,2)])) (RL (0,[(0,1,3),(1,5,0)]))) (RL (0,[(1,1,2),(2,0,4),(1,6,2)]))) (RN (RN (RL (3,[(0,0,2),(2,3,4)])) (RL (14,[(0,1,2),(3,5,4)]))) (RL (0,[(3,1,4),(2,2,3),(3,6,4)])))) (RN (RN (RN (RL (20,[(3,1,2)])) (RL (0,[(2,0,1),(1,5,3)]))) (RL (4,[]))) (RN (RL (1,[(1,2,3),(3,5,0)])) (RL (2,[(2,2,3),(2,3,4)]))))) (RN (RN (RN (RN (RL (0,[(3,1,2),(1,0,2)])) (RL (14,[(3,1,4)]))) (RL (14,[(0,0,2),(0,2,4)]))) (RN (RN (RL (0,[(0,3,4),(3,2,3),(1,6,0)])) (RL (0,[(0,1,4),(3,5,2)]))) (RL (17,[])))) (RN (RN (RN (RL (0,[(1,1,2),(1,2,3)])) (RL (20,[(1,1,2),(0,1,2)]))) (RL (6,[(2,3,4)]))) (RN (RL (0,[(1,0,2),(1,1,2),(3,6,4)])) (RL (0,[(3,1,2),(0,3,4)])))))) (RN (RN (RN (RN (RN (RL (0,[(3,1,3)])) (RL (6,[(1,2,4),(0,5,0)]))) (RL (0,[(2,1,2),(3,0,4),(1,6,1)]))) (RN (RN (RL (14,[(0,0,2),(1,1,2),(0,3,4)])) (RL (0,[(1,0,2),(3,1,2),(3,6,4)]))) (RL (3,[(3,1,3),(2,0,4)])))) (RN (RN (RN (RL (0,[(0,2,3)])) (RL (16,[(3,2,3)]))) (RL (2,[(0,1,3)]))) (RN (RL (25,[(3,1,2)])) (RL (14,[(3,2,4),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(1,1,2),(2,5,4)])) (RL (0,[(1,0,3),(1,1,2),(2,6,3)]))) (RL (3,[(3,1,3),(3,0,2)]))) (RN (RN (RL (0,[(0,3,4),(3,5,0)])) (RL (10,[(2,0,3)]))) (RL (3,[(1,1,4),(0,5,0)])))) (RN (RN (RN (RL (0,[(3,1,2),(3,2,3),(1,6,0)])) (RL (4,[(2,2,3)]))) (RL (11,[(3,1,3)]))) (RN (RL (0,[(3,0,2),(1,1,2),(3,6,4)])) (RL (0,[(2,1,3),(3,5,4)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (4,[(0,0,2)])) (RL (6,[(0,2,4)]))) (RL (0,[(1,0,2),(0,5,4)]))) (RN (RN (RL (3,[(3,0,2),(2,3,4)])) (RL (3,[(3,1,2),(1,5,3)]))) (RL (6,[(1,3,4)])))) (RN (RN (RN (RL (14,[(3,2,4),(0,0,2),(1,6,1)])) (RL (3,[(1,1,2),(1,5,4)]))) (RL (16,[]))) (RN (RN (RL (0,[(1,0,3)])) (RL (0,[(1,0,1),(0,5,4),(1,2,6)]))) (RL (0,[(3,2,4),(0,3,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (14,[(0,0,2),(1,5,1)])) (RL (14,[(0,0,3)]))) (RL (2,[(0,0,1),(0,1,2)]))) (RN (RN (RL (1,[(0,0,1),(1,2,3),(3,6,0)])) (RL (4,[(3,2,4),(3,5,0)]))) (RL (0,[(0,3,4),(1,5,1)])))) (RN (RN (RN (RL (24,[])) (RL (11,[(1,1,2),(0,4,0)]))) (RL (6,[(2,2,4)]))) (RN (RL (1,[(0,0,2),(1,5,3)])) (RL (0,[(0,3,4),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (6,[(2,3,4),(0,0,4)])) (RL (3,[(3,1,3),(1,5,2)]))) (RL (15,[(3,0,3)]))) (RN (RN (RL (5,[(0,0,1),(1,4,2)])) (RL (0,[(1,1,2),(2,5,0),(3,6,4)]))) (RL (3,[(2,0,4),(1,1,3)])))) (RN (RN (RN (RL (0,[(1,0,1)])) (RL (3,[(2,2,3),(3,2,3)]))) (RL (0,[(3,2,4),(1,2,3)]))) (RN (RL (15,[(1,0,1),(0,4,3)])) (RL (0,[(3,0,2),(1,0,3),(2,1,3),(3,7,4)]))))) (RN (RN (RN (RN (RL (5,[(0,0,3)])) (RL (14,[(3,2,3),(3,1,4)]))) (RL (0,[(0,1,4),(1,5,2)]))) (RN (RN (RL (0,[(0,3,4),(2,0,4),(1,6,2)])) (RL (0,[(3,0,2),(0,1,4)]))) (RL (3,[(2,2,4)])))) (RN (RN (RN (RL (0,[(3,2,3),(1,5,0)])) (RL (4,[(1,2,3),(0,5,0)]))) (RL (6,[(1,1,2),(0,5,4)]))) (RN (RL (14,[(0,0,2),(0,2,4),(2,6,1)])) (RL (3,[(3,1,3)]))))))) (RN (RN (RN (RN (RN (RN (RL (2,[(0,0,1),(1,1,3)])) (RL (22,[(0,2,3)]))) (RL (0,[(2,1,2),(2,0,4),(1,6,2)]))) (RN (RN (RL (5,[(0,0,1)])) (RL (0,[(1,1,2),(2,5,3),(3,6,4)]))) (RL (3,[(2,0,4),(1,1,4)])))) (RN (RN (RN (RL (20,[])) (RL (3,[(1,2,3),(1,1,3)]))) (RL (0,[(3,2,4),(0,3,4),(1,2,3)]))) (RN (RL (28,[])) (RL (3,[(1,1,4),(0,5,2)]))))) (RN (RN (RN (RN (RL (19,[])) (RL (3,[(1,1,4),(0,5,3)]))) (RL (10,[(0,0,2),(1,4,1)]))) (RN (RN (RL (12,[(1,0,1)])) (RL (3,[(3,1,3),(1,5,2),(0,0,6)]))) (RL (3,[(1,1,4)])))) (RN (RN (RN (RL (0,[(0,2,4)])) (RL (0,[(3,2,4),(2,5,0)]))) (RL (6,[(1,1,2),(0,5,0)]))) (RN (RL (31,[])) (RL (0,[(1,0,2),(2,1,3),(3,6,4)])))))) (RN (RN (RN (RN (RN (RL (14,[(1,1,2),(0,0,2),(3,6,3)])) (RL (14,[(3,2,3),(3,5,0)]))) (RL (33,[]))) (RN (RN (RL (0,[(2,0,4),(1,0,3),(0,6,4)])) (RL (2,[(2,2,4),(1,5,1)]))) (RL (36,[])))) (RN (RN (RN (RL (14,[(0,0,2),(0,1,3),(1,6,2)])) (RL (14,[(3,1,2)]))) (RL (0,[(1,2,3),(1,1,2),(0,6,3)]))) (RN (RL (0,[(1,1,4),(1,0,3),(0,6,4)])) (RL (0,[(3,2,4),(1,5,3),(0,3,4)]))))) (RN (RN (RN (RN (RL (0,[(1,0,1),(1,5,2)])) (RL (0,[(1,1,2),(1,0,3),(0,5,6)]))) (RL (0,[(2,0,1)]))) (RN (RN (RL (5,[(2,0,1)])) (RL (11,[(3,2,3)]))) (RL (14,[(3,1,4),(0,3,4)])))) (RN (RN (RN (RL (7,[(3,2,3)])) (RL (0,[(3,2,4),(1,0,1)]))) (RL (2,[(1,1,3)]))) (RN (RL (0,[(3,0,2),(1,1,2),(0,6,4)])) (RL (2,[(1,1,4),(0,5,2)]))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (3,[(0,0,2),(1,5,4)])) (RL (11,[(1,2,3)]))) (RL (3,[(1,1,3),(0,0,2),(2,5,6)]))) (RN (RN (RL (15,[(1,2,3)])) (RL (14,[(2,1,2),(3,5,4)]))) (RL (11,[(1,1,3)])))) (RN (RN (RN (RL (5,[(3,2,3)])) (RL (0,[(1,0,3),(0,5,4),(3,2,6)]))) (RL (2,[]))) (RN (RN (RL (23,[(1,1,2)])) (RL (14,[(1,2,4)]))) (RL (14,[(0,3,4),(3,1,4),(3,6,3)]))))) (RN (RN (RN (RN (RL (14,[(0,0,2)])) (RL (3,[(2,2,4),(3,5,3)]))) (RL (5,[(2,0,2)]))) (RN (RN (RL (0,[(0,3,4),(1,0,3)])) (RL (14,[(0,2,4)]))) (RL (2,[(3,3,4)])))) (RN (RN (RN (RL (0,[(1,2,3),(2,2,3),(3,6,4)])) (RL (0,[(3,2,4),(3,5,1)]))) (RL (0,[(3,1,4),(1,2,3),(0,6,4)]))) (RN (RL (5,[(2,1,2)])) (RL (3,[(0,1,3)])))))) (RN (RN (RN (RN (RN (RL (11,[(0,0,1)])) (RL (14,[(1,1,2),(0,5,3)]))) (RL (0,[(1,0,2),(0,2,4),(1,6,1)]))) (RN (RN (RL (0,[(3,3,4)])) (RL (0,[(1,0,1),(1,5,2),(0,4,6)]))) (RL (4,[(2,0,4)])))) (RN (RN (RN (RL (19,[(1,0,1)])) (RL (11,[(2,1,2)]))) (RL (4,[(3,2,4)]))) (RN (RL (0,[(3,1,2),(1,0,3),(0,6,4)])) (RL (3,[(1,1,4),(3,1,3),(1,6,4)]))))) (RN (RN (RN (RN (RL (0,[(3,1,2),(0,5,4)])) (RL (14,[(3,1,4),(0,2,3)]))) (RL (1,[(2,2,4),(1,5,3)]))) (RN (RN (RL (2,[(0,0,1),(1,1,3),(3,6,2)])) (RL (14,[(0,2,4),(1,1,2)]))) (RL (14,[(0,3,4)])))) (RN (RN (RN (RL (14,[(3,2,4),(0,0,2)])) (RL (0,[(3,2,4),(1,1,2)]))) (RL (4,[(3,1,3)]))) (RN (RL (3,[(0,0,2),(1,2,3),(3,1,3)])) (RL (0,[(0,3,4),(3,0,2),(3,6,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[(2,0,1)])) (RL (14,[(3,2,3)]))) (RL (4,[(2,2,3),(0,0,2)]))) (RN (RN (RL (5,[(3,1,3)])) (RL (5,[(0,1,3)]))) (RL (0,[(3,1,4),(2,2,3)])))) (RN (RN (RN (RL (0,[(3,1,2)])) (RL (6,[(3,1,2)]))) (RL (6,[(0,2,3)]))) (RN (RL (15,[(1,0,1)])) (RL (4,[(3,1,3),(3,3,4)]))))) (RN (RN (RN (RN (RL (1,[(1,2,4)])) (RL (14,[(3,1,3),(0,5,4)]))) (RL (0,[(1,1,4),(1,0,2)]))) (RN (RN (RL (0,[(3,1,4),(0,3,4),(3,2,3),(1,7,0)])) (RL (14,[(2,0,1)]))) (RL (3,[(2,2,4),(1,1,4)])))) (RN (RN (RN (RL (25,[])) (RL (14,[(3,1,4),(3,5,2)]))) (RL (8,[]))) (RN (RL (3,[(0,0,2),(1,1,3)])) (RL (0,[(0,3,4),(3,1,2),(3,6,4)])))))) (RN (RN (RN (RN (RN (RL (13,[(1,0,3)])) (RL (0,[(1,1,3),(0,5,4),(1,2,6)]))) (RL (3,[(1,2,3),(0,0,2),(3,6,1)]))) (RN (RN (RL (4,[(0,0,2),(1,1,4)])) (RL (0,[(2,1,2),(1,5,0)]))) (RL (0,[(0,3,4),(1,0,2)])))) (RN (RN (RN (RL (6,[(3,0,4)])) (RL (14,[(3,1,4),(1,5,2)]))) (RL (3,[(1,2,3)]))) (RN (RL (0,[(3,1,4),(3,2,3),(1,6,0)])) (RL (14,[(0,3,4),(0,2,3)]))))) (RN (RN (RN (RN (RL (0,[(3,1,4),(1,5,2)])) (RL (0,[(1,1,2),(1,0,3),(0,6,4)]))) (RL (10,[(0,0,2),(1,4,3)]))) (RN (RN (RL (7,[(2,0,2),(1,4,1)])) (RL (14,[(2,0,4)]))) (RL (14,[(3,1,4),(0,0,3),(0,3,4)])))) (RN (RN (RN (RL (5,[(2,1,3),(1,4,2)])) (RL (14,[(3,1,4),(3,1,2)]))) (RL (14,[(1,1,2),(3,5,3)]))) (RN (RL (23,[(2,1,2)])) (RL (0,[(0,3,4),(1,0,1)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (6,[(0,0,4)])) (RL (11,[(2,2,3)]))) (RL (0,[(3,2,4)]))) (RN (RN (RL (6,[(0,0,4),(0,3,4)])) (RL (3,[(3,1,2)]))) (RL (10,[(1,2,3)])))) (RN (RN (RN (RL (3,[(0,0,2),(3,5,3)])) (RL (38,[]))) (RL (14,[]))) (RN (RL (3,[(0,0,2),(1,1,4),(3,5,6)])) (RL (0,[(3,0,2),(3,2,4),(0,3,4),(1,0,3)]))))) (RN (RN (RN (RN (RL (18,[])) (RL (0,[(3,2,4),(1,0,3)]))) (RL (4,[(0,0,2),(0,2,4),(1,6,3)]))) (RN (RN (RL (1,[(1,2,3),(1,1,4)])) (RL (0,[(1,0,2),(2,5,1),(3,6,4)]))) (RL (14,[(0,3,4),(1,5,2)])))) (RN (RN (RN (RL (10,[(3,2,3),(0,0,2)])) (RL (0,[(3,2,4),(1,1,2),(0,6,4)]))) (RL (0,[(3,1,4),(1,2,3)]))) (RN (RL (0,[(1,0,2),(3,1,2),(0,6,4)])) (RL (3,[(1,3,4),(3,5,2)])))))) (RN (RN (RN (RN (RN (RL (10,[(0,0,2)])) (RL (14,[(1,1,2),(0,2,3)]))) (RL (0,[(3,0,2),(3,1,2)]))) (RN (RN (RL (1,[(1,2,3),(0,0,1),(1,6,4)])) (RL (3,[(3,2,3),(3,5,0)]))) (RL (35,[])))) (RN (RN (RN (RL (1,[(1,2,3),(1,2,4)])) (RL (14,[(1,1,2),(3,5,4)]))) (RL (1,[(1,1,2)]))) (RN (RL (0,[(2,1,3),(1,0,3),(3,0,2),(1,7,1)])) (RL (3,[(1,1,4),(2,5,3)]))))) (RN (RN (RN (RN (RL (21,[(0,0,1)])) (RL (0,[(1,1,2),(1,0,3)]))) (RL (5,[(0,2,3)]))) (RN (RN (RL (0,[(2,1,2),(0,3,4)])) (RL (11,[(2,1,3)]))) (RL (2,[(2,2,3),(1,5,1)])))) (RN (RN (RN (RL (0,[(3,2,3),(1,5,0),(3,1,6)])) (RL (14,[(1,1,2),(0,5,0)]))) (RL (2,[(3,1,4)]))) (RN (RL (9,[(1,0,1)])) (RL (2,[(2,3,4),(1,5,1)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[(1,1,2)])) (RL (0,[(0,1,3),(1,0,3),(2,6,1)]))) (RL (0,[(3,0,2),(3,2,4)]))) (RN (RN (RL (0,[(2,1,2),(0,3,4),(1,6,1)])) (RL (14,[(0,2,4),(1,5,1)]))) (RL (6,[(1,1,2),(0,2,3),(3,6,0)])))) (RN (RN (RN (RL (22,[(0,0,3)])) (RL (14,[(0,1,4)]))) (RL (10,[(3,1,3)]))) (RN (RL (4,[(3,1,3),(0,0,2),(1,2,3)])) (RL (16,[(0,3,4)]))))) (RN (RN (RN (RN (RL (5,[(1,2,3)])) (RL (14,[(3,1,4),(3,5,3)]))) (RL (3,[(3,1,3),(0,0,2),(1,5,6)]))) (RN (RN (RL (0,[(0,3,4),(1,2,4)])) (RL (0,[(3,0,2),(1,5,1),(0,4,6)]))) (RL (14,[(1,1,2),(0,3,4)])))) (RN (RN (RN (RL (0,[(1,1,4),(1,2,3),(0,6,4)])) (RL (11,[(1,2,3),(0,4,0)]))) (RL (34,[]))) (RN (RL (1,[(3,2,3),(3,5,0)])) (RL (2,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (14,[(0,0,2),(1,1,2)])) (RL (0,[(3,0,2),(3,1,3)]))) (RL (14,[(0,0,2),(2,1,2)]))) (RN (RN (RL (2,[(3,1,4),(0,0,1)])) (RL (14,[(1,2,4),(3,1,2)]))) (RL (14,[(1,1,2),(0,3,4),(1,6,1)])))) (RN (RN (RN (RL (14,[(0,0,2),(0,1,3)])) (RL (14,[(0,1,2)]))) (RL (10,[(1,1,2)]))) (RN (RL (5,[(1,1,2),(0,4,0)])) (RL (0,[(0,3,4),(3,2,4),(3,6,0)]))))) (RN (RN (RN (RN (RL (0,[(1,0,1),(2,5,2)])) (RL (14,[(3,2,4)]))) (RL (6,[]))) (RN (RN (RL (0,[(2,1,2),(3,3,4)])) (RL (3,[(2,1,2)]))) (RL (0,[(0,3,4),(3,2,4),(1,0,3),(3,6,7)])))) (RN (RN (RN (RL (14,[(0,0,2),(3,1,3),(3,5,6)])) (RL (4,[(1,1,2),(0,5,0)]))) (RL (0,[(3,2,3),(1,0,1)]))) (RN (RL (19,[(3,0,1)])) (RL (4,[(1,2,3)])))))))))))
def stop_t : Tabs := (710,279,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RN (RN (RL (6,14)) (RL (19,34))) (RL (10,0))) (RN (RL (7,14)) (RL (19,37)))) (RN (RN (RL (12,44)) (RL (49,1))) (RN (RL (10,18)) (RL (29,24))))) (RN (RN (RN (RN (RL (53,37)) (RL (41,3))) (RL (4,37))) (RN (RL (19,16)) (RL (11,8)))) (RN (RN (RL (5,37)) (RL (22,26))) (RN (RL (6,0)) (RL (53,45)))))) (RN (RN (RN (RN (RN (RL (10,8)) (RL (22,16))) (RL (4,24))) (RN (RL (49,52)) (RL (57,58)))) (RN (RN (RL (49,32)) (RL (7,39))) (RN (RL (29,25)) (RL (49,59))))) (RN (RN (RN (RL (6,2)) (RL (10,34))) (RN (RL (6,54)) (RL (19,52)))) (RN (RN (RL (20,17)) (RL (57,24))) (RN (RL (19,48)) (RL (10,9))))))) (RN (RN (RN (RN (RN (RN (RL (40,8)) (RL (20,30))) (RL (40,34))) (RN (RL (22,54)) (RL (21,32)))) (RN (RN (RL (4,14)) (RL (57,26))) (RN (RL (23,14)) (RL (49,3))))) (RN (RN (RN (RN (RL (10,27)) (RL (49,63))) (RL (6,37))) (RN (RL (12,32)) (RL (19,36)))) (RN (RN (RL (12,24)) (RL (51,38))) (RN (RL (6,44)) (RL (6,8)))))) (RN (RN (RN (RN (RN (RL (19,27)) (RL (23,54))) (RL (40,36))) (RN (RL (41,33)) (RL (4,33)))) (RN (RN (RL (22,18)) (RL (11,26))) (RN (RL (11,9)) (RL (51,52))))) (RN (RN (RN (RL (42,46)) (RL (20,32))) (RN (RL (22,14)) (RL (21,52)))) (RN (RN (RL (49,36)) (RL (13,14))) (RN (RL (61,31)) (RL (10,45)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (10,26)) (RL (19,62))) (RL (28,56))) (RN (RL (57,45)) (RL (20,0)))) (RN (RN (RL (5,1)) (RL (51,54))) (RN (RL (10,56)) (RL (43,59))))) (RN (RN (RN (RN (RL (57,59)) (RL (49,24))) (RL (5,32))) (RN (RL (49,27)) (RL (12,15)))) (RN (RN (RL (4,17)) (RL (41,32))) (RN (RL (22,52)) (RL (5,3)))))) (RN (RN (RN (RN (RN (RL (40,56)) (RL (23,27))) (RL (10,30))) (RN (RL (40,0)) (RL (4,3)))) (RN (RN (RL (51,59)) (RL (11,14))) (RN (RL (4,30)) (RL (51,37))))) (RN (RN (RN (RL (20,16)) (RL (19,35))) (RN (RL (19,31)) (RL (21,31)))) (RN (RN (RL (55,39)) (RL (6,15))) (RN (RL (40,60)) (RL (10,17))))))) (RN (RN (RN (RN (RN (RN (RL (12,14)) (RL (21,16))) (RL (49,18))) (RN (RL (6,32)) (RL (29,14)))) (RN (RN (RL (20,52)) (RL (4,38))) (RN (RL (19,1)) (RL (49,44))))) (RN (RN (RN (RN (RL (19,3)) (RL (57,9))) (RL (10,3))) (RN (RL (57,44)) (RL (19,44)))) (RN (RN (RL (4,1)) (RL (53,63))) (RN (RL (11,46)) (RL (6,26)))))) (RN (RN (RN (RN (RN (RL (6,38)) (RL (40,3))) (RL (49,16))) (RN (RL (19,26)) (RL (5,33)))) (RN (RN (RL (61,63)) (RL (19,56))) (RN (RL (42,14)) (RL (53,32))))) (RN (RN (RN (RL (4,16)) (RL (41,44))) (RN (RL (28,60)) (RL (28,25)))) (RN (RN (RL (57,25)) (RL (19,32))) (RN (RL (6,52)) (RL (12,25))))))))) (RN (RN (RN (RN (RN (RN (RN (RN (RL (19,17)) (RL (19,58))) (RL (10,58))) (RN (RL (49,37)) (RL (19,39)))) (RN (RN (RL (53,36)) (RL (49,2))) (RN (RL (10,24)) (RL (42,38))))) (RN (RN (RN (RN (RL (49,17)) (RL (42,63))) (RL (5,17))) (RN (RL (41,45)) (RL (11,47)))) (RN (RN (RL (6,18)) (RL (29,30))) (RN (RL (13,15)) (RL (57,32)))))) (RN (RN (RN (RN (RN (RL (4,36)) (RL (22,38))) (RL (7,3))) (RN (RL (19,25)) (RL (61,27)))) (RN (RN (RL (10,46)) (RL (10,15))) (RN (RL (49,56)) (RL (51,36))))) (RN (RN (RN (RL (21,17)) (RL (12,31))) (RN (RL (12,30)) (RL (19,59)))) (RN (RN (RL (12,0)) (RL (5,36))) (RN (RL (40,45)) (RL (10,16))))))) (RN (RN (RN (RN (RN (RN (RL (40,32)) (RL (20,56))) (RL (42,58))) (RN (RL (28,30)) (RL (22,36)))) (RN (RN (RL (4,2)) (RL (61,44))) (RN (RL (55,31)) (RL (49,25))))) (RN (RN (RN (RN (RL (10,2)) (RL (55,38))) (RL (7,37))) (RN (RL (20,18)) (RL (19,38)))) (RN (RN (RL (7,15)) (RL (51,39))) (RN (RL (11,27)) (RL (6,16)))))) (RN (RN (RN (RN (RN (RL (57,56)) (RL (28,16))) (RL (40,48))) (RN (RL (61,60)) (RL (4,34)))) (RN (RN (RL (57,27)) (RL (19,50))) (RN (RL (41,9)) (RL (53,31))))) (RN (RN (RN (RL (19,2)) (RL (29,31))) (RN (RL (23,31)) (RL (28,14)))) (RN (RN (RL (12,36)) (RL (19,0))) (RN (RL (4,48)) (RL (11,3)))))))) (RN (RN (RN (RN (RN (RN (RN (RL (19,18)) (RL (20,25))) (RL (40,26))) (RN (RL (4,52)) (RL (20,24)))) (RN (RN (RL (6,30)) (RL (55,37))) (RN (RL (12,8)) (RL (49,0))))) (RN (RN (RN (RN (RL (49,48)) (RL (49,50))) (RL (6,3))) (RN (RL (4,18)) (RL (12,16)))) (RN (RN (RL (4,8)) (RL (51,31))) (RN (RL (61,59)) (RL (5,14)))))) (RN (RN (RN (RN (RN (RL (40,44)) (RL (23,38))) (RL (10,47))) (RN (RL (40,33)) (RL (4,9)))) (RN (RN (RL (22,30)) (RL (11,15))) (RN (RL (10,44)) (RL (51,50))))) (RN (RN (RN (RL (6,36)) (RL (19,63))) (RN (RL (20,48)) (RL (21,36)))) (RN (RN (RL (51,27)) (RL (12,56))) (RN (RL (42,59)) (RL (10,25))))))) (RN (RN (RN (RN (RN (RN (RL (4,0)) (RL (21,30))) (RL (51,63))) (RN (RL (40,2)) (RL (40,24)))) (RN (RN (RL (28,24)) (RL (6,39))) (RN (RL (23,30)) (RL (49,45))))) (RN (RN (RN (RL (10,14)) (RL (10,32))) (RN (RL (6,34)) (RL (19,45)))) (RN (RN (RL (55,63)) (RL (55,54))) (RN (RL (12,60)) (RL (7,38)))))) (RN (RN (RN (RN (RN (RL (53,52)) (RL (40,58))) (RL (53,48))) (RN (RL (53,17)) (RL (11,2)))) (RN (RN (RL (49,33)) (RL (20,36))) (RN (RL (5,0)) (RL (53,33))))) (RN (RN (RN (RL (4,32)) (RL (42,44))) (RN (RL (4,44)) (RL (28,31)))) (RN (RN (RL (61,45)) (RL (19,33))) (RN (RL (7,36)) (RL (12,63)))))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D2 : BTree StP := BL []
theorem stop_I2 : LevelNT true stop_T 2 stop_D2 := levelEmpty
noncomputable def stop_G3x0 : List StP := [([w14,w30,w77,w129],[36,22,24,51,2,1,129,107])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G3x0_ok : K true stop_T stop_t 2 stop_D2 stop_G3x0 = true := rfl
noncomputable def stop_D3 : BTree StP := (BL stop_G3x0)
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := (LL stop_B stop_W stop_I2 stop_G3x0_ok)
noncomputable def stop_G4x0 : List StP := [([w48,w62,w77,w121,w122],[1,8,30,3,28,129,75,251,51,21,191,83,38]),([w2,w8,w48,w62,w129],[8,30,1,2,5,13,52,51,38,21,3,22,37]),([w48,w63,w100,w120,w129],[31,1,7,2,72,4,5,51,215,21,108,8]),([w30,w77,w100,w109,w129],[24,57,28,22,3,2,9,1,127,0]),([w14,w50,w62,w77,w129],[28,3,42,51,36,2,117,1,75,10,107,0]),([w14,w30,w68,w77,w122],[36,22,2,24,5,51,1,129,75,107,10,12,0]),([w2,w59,w62,w109,w112],[8,37,13,3,42,55,112,31,24,173,21,140,119,103])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := rfl
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w48,w62,w77,w81,w109,w122],[1,8,6,28,2,4,3,129,104,57,21,121,36,238,38,31,75,198]),([w2,w25,w48,w62,w109,w129],[8,42,4,3,1,2,5,52,57,91,31,38,175,22,259,21,36,37,0]),([w48,w63,w77,w100,w109,w129],[28,24,1,7,2,4,3,165,217,175,21,108,22,198,177,36,0]),([w2,w14,w48,w62,w77,w129],[28,42,3,30,36,2,13,5,117,8,21,1,213,107,80,451,0]),([w14,w28,w48,w62,w77,w122],[107,10,2,8,3,34,13,30,21,37,52,130,38,83,80,300,451]),([w2,w48,w67,w100,w120,w129],[22,31,4,9,1,18,50,51,8,135,213,79,162,3,7]),([w59,w62,w77,w109,w112,w122],[37,8,3,6,10,13,2,55,112,173,21,186,145,83,31,24,176,0]),([w2,w59,w68,w100,w109,w112],[8,3,42,7,1,13,55,112,113,31,24,189,211,173,21,140,119,132,9,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := rfl
noncomputable def stop_G5x1 : List StP := [([w68,w72,w100,w120,w122,w131],[61,2,3,79,6,12,4,28,10,84,31,5]),([w2,w68,w72,w100,w120,w122],[4,2,79,6,3,12,31,61,84,51,137,8,10,165,5]),([w30,w68,w77,w100,w109,w122],[9,24,22,4,3,5,57,2,1,30,10,12,75,200,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := rfl
noncomputable def stop_G5x2 : List StP := [([w45,w68,w77,w95,w100,w122],[154,30,25,14,53,228,190,3,28,88,1,11,153,22]),([w45,w68,w77,w79,w100,w122],[154,30,1,15,190,13,24,3,9,100,21,10,256,8,42,11,275]),([w46,w50,w77,w100,w109,w129],[108,22,3,57,1,18,9,46,28,202,7,135,162,36,495])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := rfl
noncomputable def stop_G5x3 : List StP := [([w48,w62,w77,w79,w89,w122],[34,10,37,41,13,5,3,6,30,9,60,38,52]),([w48,w68,w77,w79,w86,w122],[7,30,1,34,10,2,13,52,28,8,42,3,75,62]),([w2,w48,w68,w95,w100,w129],[8,30,87,5,53,25,3,18,72,152,51,108,132,9,1,63]),([w48,w68,w77,w79,w97,w122],[41,1,2,10,13,34,30,52,3,11,24,37,28,8,42,60]),([w48,w68,w77,w78,w97,w122],[41,1,2,10,13,34,30,24,12,3,11,37,28,8,60])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x3_ok : K true stop_T stop_t 4 stop_D4 stop_G5x3 = true := rfl
noncomputable def stop_G5x4 : List StP := [([w48,w62,w77,w79,w122,w129],[34,1,52,3,30,24,28,13,2,83,37,8,42,72,10,300]),([w2,w8,w48,w62,w68,w122],[30,1,2,5,8,3,6,13,41,52,51,38,32,21,37,60,0]),([w2,w8,w48,w68,w100,w129],[8,30,18,5,1,25,132,108,24,51,58,21,22,162,191,79,83,9,0]),([w25,w48,w68,w76,w122,w131],[30,12,13,9,1,32,8,2,7,21,197,51,71,85,3,5]),([w25,w48,w68,w95,w122,w131],[22,14,30,7,3,6,1,9,32,71,85,5]),([w7,w48,w68,w95,w100,w131],[32,4,87,5,9,33,7,53,2,31,1]),([w2,w8,w59,w62,w109,w129],[8,1,2,5,13,23,42,52,55,112,31,38,140,119,22,3,30,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x4_ok : K true stop_T stop_t 4 stop_D4 stop_G5x4 = true := rfl
noncomputable def stop_G5x5 : List StP := [([w14,w50,w62,w68,w77,w122],[3,30,51,29,6,5,41,36,21,2,107,60,0]),([w14,w50,w68,w77,w100,w129],[15,42,51,3,36,18,5,21,132,99,1,162,28,242,83,9,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x5_ok : K true stop_T stop_t 4 stop_D4 stop_G5x5 = true := rfl
noncomputable def stop_G5x6 : List StP := [([w8,w48,w62,w77,w122,w129],[1,28,2,8,30,3,13,21,22,52,130,51,191,83,37,38,10,445,0]),([w2,w48,w62,w100,w120,w129],[31,4,72,5,46,2,3,51,137,8,84,215,21,1,108,9,448,0]),([w8,w48,w62,w68,w122,w131],[1,2,3,6,41,30,13,32,21,37,180,8,71,38,5]),([w48,w63,w68,w100,w120,w122],[31,7,1,5,6,4,12,24,2,51,101,21,214,10,0]),([w48,w68,w77,w100,w121,w122],[9,41,8,1,3,15,5,30,25,51,79,21,7,58,22,0]),([w8,w48,w68,w100,w125,w131],[7,8,30,5,9,1,32,2,21,6,111,101,197,51,85]),([w59,w62,w77,w109,w121,w122],[1,8,23,6,28,2,129,65,187,55,112,30,128,149,250,83,31,38,75,192,0]),([w59,w63,w100,w109,w120,w129],[28,1,4,7,2,24,193,72,149,65,170,31,108,216,3,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x6_ok : K true stop_T stop_t 4 stop_D4 stop_G5x6 = true := rfl
noncomputable def stop_G5x7 : List StP := [([w8,w48,w62,w77,w89,w122],[10,37,30,5,3,6,41,13,21,24,38,234,9,60,8]),([w48,w62,w77,w100,w119,w122],[4,8,3,28,2,5,9,6,252,51,106,121,116,1,46,52,84]),([w5,w48,w68,w100,w104,w131],[30,22,5,9,7,1,53,2,10,32,101,61,12,255,560]),([w2,w59,w62,w109,w113,w129],[8,1,13,5,27,2,42,3,55,112,38,173,21,140,119,37,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x7_ok : K true stop_T stop_t 4 stop_D4 stop_G5x7 = true := rfl
noncomputable def stop_G5x8 : List StP := [([w50,w62,w77,w100,w109,w129],[28,42,57,3,72,2,5,165,117,127,1,99,132,9,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x8_ok : K true stop_T stop_t 4 stop_D4 stop_G5x8 = true := rfl
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2)) (BN (BN (BN (BL stop_G5x3) (BL stop_G5x4)) (BL stop_G5x5)) (BN (BN (BL stop_G5x6) (BL stop_G5x7)) (BL stop_G5x8))))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok)) (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x3_ok) (LL stop_B stop_W stop_I4 stop_G5x4_ok)) (LL stop_B stop_W stop_I4 stop_G5x5_ok)) (LN (LN (LL stop_B stop_W stop_I4 stop_G5x6_ok) (LL stop_B stop_W stop_I4 stop_G5x7_ok)) (LL stop_B stop_W stop_I4 stop_G5x8_ok))))
noncomputable def stop_G6x0 : List StP := [([w48,w67,w77,w89,w100,w120,w122],[1,10,6,4,5,20,7,50,9,181,79,41,84,2,3,28,31,38,98,11]),([w28,w48,w62,w77,w100,w109,w122],[10,16,3,2,8,19,7,6,4,38,106,21,37,52,31,80,96,176,320,421,449,0]),([w48,w68,w95,w100,w120,w122,w131],[9,4,87,10,31,7,33,53,2,30,28,1,3,97,22,32,8,5,475,556,0]),([w38,w59,w77,w89,w100,w109,w122],[7,3,10,22,17,9,24,2,5,86,211,189,171,170,151,208,186,145,27,612]),([w59,w62,w77,w81,w109,w122],[1,4,8,6,3,17,28,2,183,16,129,75,25,35,14,150,27,115,728,731,727,729,730,0]),([0x0f0f0f000f0f0c00,w59,w68,w77,w97,w109,w122],[16,47,1,17,3,4,2,13,10,18,24,60]),([w49,w68,w77,w91,w100,w122],[114,14,53,120,9,18,30,3,22,146,15,34,25,11,6,19,12,1,319,965,415])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := rfl
noncomputable def stop_G6x1 : List StP := [([w14,w48,w62,w77,w89,w122],[29,6,41,10,38,18,43,107,34,21,2,33,9,383,302,382,300,0]),([w14,w48,w68,w77,w86,w122],[7,24,33,78,30,36,2,18,6,26,3,15,43,47,29,21,335,391,392,0]),([w14,w48,w68,w69,w77,w122],[2,36,8,10,29,41,11,9,5,43,30,3,26,15,14,18,19,21,1,301,413,414,286,415,416,392]),([w25,w48,w62,w68,w109,w122,w131],[6,4,3,11,32,8,29,20,1,106,262,104,21,37,180,91,71,206,38,113,5,461,0]),([w2,w14,w48,w62,w68,w77,w122],[3,30,13,2,36,5,12,6,41,8,10,21,61,107,60,29,42,300,456,298,336,0]),([w14,w48,w68,w77,w97,w122],[24,14,47,10,11,2,36,30,26,18,3,43,34,15,12,21,1,335,298,501,299,0]),([w25,w48,w68,w100,w109,w125,w131],[7,8,4,14,3,5,9,1,2,32,6,12,131,21,36,85,126,31,0]),([w59,w68,w77,w100,w109,w112,w122],[7,8,1,3,4,10,19,13,45,69,55,21,186,62,23,832,281,0]),([w2,w55,w68,w95,w100,w109,w122],[9,4,67,8,14,5,40,66,7,2,18,57,32,46,1,12,42,533])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := rfl
noncomputable def stop_G6x2 : List StP := [([w25,w48,w62,w77,w109,w122,w129],[4,3,6,8,19,1,28,2,106,52,72,57,21,121,37,31,38,198,10,446,0]),([w48,w68,w77,w81,w100,w109,w122],[9,8,1,47,5,4,3,14,15,25,57,21,58,31,22,36,266,482,372,286,0]),([w2,w14,w48,w68,w77,w100,w129],[15,42,30,46,18,36,3,13,5,28,8,21,99,1,162,214,12,9,80,453,499,0]),([w2,w14,w59,w62,w77,w109,w129],[4,28,42,72,23,44,2,13,5,117,149,8,127,271,3,119,36,9,193,80,451,749,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := rfl
noncomputable def stop_G6x3 : List StP := [([w14,w48,w62,w68,w77,w122,w131],[36,2,3,41,6,12,30,13,10,21,61,107,43,29,28,32,8,5,298,336,0]),([w14,w28,w48,w68,w77,w100,w122],[7,10,19,36,100,34,3,30,13,33,21,8,1,25,5,80,372,300,499,0]),([w2,w48,w68,w95,w100,w120,w122],[9,4,5,31,87,7,53,63,22,51,8,10,30,2,46,1,3,97,75,531]),([w15,0xaaaa0000aaaaa2a2,w68,w77,w100,w124],[7,8,1,42,6,114,35,54,68,161,21,3,10,654,359,399,398,403]),([w25,w57,w62,w77,w109,w122],[183,150,9,23,5,81,77,138,3,17,14,52,16,446,722,723,721]),([w38,w59,w77,w100,w109,w122,w129],[4,24,22,3,17,9,28,2,27,201,1,46,171,151,128,42,152,10,442,609,607]),([w14,w28,w59,w62,w77,w109,w122],[4,7,10,13,2,8,6,17,16,23,76,52,3,96,38,83,80,300,451,0]),([w55,w68,w95,w100,w109,w122,w131],[9,4,67,14,32,8,12,22,7,2,33,66,71,1,24,52,126,195,5,512])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := rfl
noncomputable def stop_G6x4 : List StP := [([w25,w48,w62,w77,w89,w109,w122],[10,4,3,6,37,5,11,38,20,106,24,74,2,264,237,21,91,9,238,8,84,379,0]),([w48,w68,w77,w97,w109,w128],[2,102,6,8,4,14,10,11,26,18,125,3,24,21,15,96,359,434,435,436,335,437]),([w2,w25,w48,w62,w68,w109,w122],[4,3,1,2,6,136,5,8,29,20,11,52,57,38,31,32,106,42,21,37,0]),([w48,w63,w68,w77,w100,w109,w122],[7,24,1,5,2,4,11,6,12,3,73,104,21,174,10,36,290,281,465,0]),([w48,w68,w77,w97,w105,w109,w122],[2,10,20,11,18,1,16,19,24,81,104,21,12,3,22,36,102,319,503]),([w48,w68,w77,w100,w105,w109,w122],[7,1,10,2,18,24,16,3,4,104,21,28,22,36,62,319,286]),([0xaaaa0000afaa0f00,w68,w77,w100,w109,w122],[7,1,2,3,8,4,79,10,225,14,18,11,6,25,15,33,359,539,280]),([w59,w62,w68,w77,w106,w109,w122],[20,11,10,1,2,18,196,6,29,65,81,260,76,30,37,22,97,153,74,103,28,8,3]),([w59,w68,w77,0xf0ff0f00f0ff0f00,w100,w122],[9,20,8,3,17,1,10,142,19,139,5,4,14,35,16,54,49,7,2,15,123])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := rfl
noncomputable def stop_G6x5 : List StP := [([w2,w48,w62,w77,w100,w109,w129],[28,42,4,3,72,5,46,2,8,117,127,217,175,21,12,1,99,9,80,449,450,0]),([w14,w48,w62,w77,w122,w129],[3,24,26,2,36,28,30,233,6,34,12,21,107,302,298,453,452,300,454,0]),([w45,w68,w77,w100,w120,w122],[6,50,15,1,185,154,20,3,81,11,53,4,19,34,14,21,8,290,309,480,0]),([w2,w25,w48,w68,w100,w109,w129],[8,4,3,1,12,18,14,5,25,42,24,57,58,31,22,21,277,99,132,9,36,0]),([w2,w31,w77,w100,w109,w129],[2,273,7,44,4,3,150,82,17,8,127,165,496,679,682,680]),([w2,w25,w59,w62,w109,w129],[4,3,8,42,156,2,1,5,23,14,35,27,210,52,37,736,739,737,734,735,0]),([w59,w63,w77,w100,w109,w129],[1,7,16,3,2,17,28,46,24,54,14,44,172,693,746,745,747,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := rfl
noncomputable def stop_G6x6 : List StP := [([w48,w68,w73,w77,w95,w100,w122],[26,10,3,22,53,2,30,11,6,15,199,41,257,9,25,5,1,294]),([w40,w48,w68,w100,w120,w122,w131],[13,12,3,10,31,1,15,50,61,2,4,9,154,41,263,219,22,62,5,309]),([w2,w40,w48,w68,w100,w120,w122],[22,5,31,13,2,12,3,50,61,51,137,8,10,4,9,154,41,143,219,46,218,310,311]),([w51,w68,w77,w100,w120,w122],[6,9,31,10,101,20,11,185,3,4,50,15,53,7,2,19,34,14,8,290,562,561,563])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := rfl
noncomputable def stop_G6x7 : List StP := [([w48,w68,w100,w120,w126,w131],[2,1,26,12,9,6,220,3,268,13,197,4,50,363,310,366]),([w68,w72,w77,w100,w120,w122],[5,199,14,53,11,4,15,6,3,201,101,26,50,34,18,8,319,294,422,423,0]),([w48,w67,w77,w100,w120,w122,w129],[1,20,31,15,9,22,4,50,51,79,41,3,28,19,7,8,152,99,98,10,290,319,484,0]),([w48,w67,w68,w100,w120,w122,w131],[1,61,4,6,31,10,15,50,12,79,41,7,22,3,98,9,32,5,484]),([w46,w50,w68,w77,w100,w109,w122],[57,22,3,5,1,9,20,12,6,11,4,7,276,41,143,160,36,348,287,580,313,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := rfl
noncomputable def stop_G6x8 : List StP := [([w48,w68,w77,w100,w119,w120,w122],[9,1,15,6,4,5,19,31,50,20,51,79,8,3,493,494]),([w2,w48,w67,w68,w100,w120,w122],[22,4,5,31,61,1,50,6,12,9,51,8,10,79,41,7,3,98,18,310,311,0]),([w27,w51,w68,w77,w100,w122],[34,2,10,7,4,101,6,18,11,3,79,8,24,15,31,535,571,572]),([0xaa000000fa00f000,w50,w68,w77,w100,w109,w122],[9,57,3,5,12,7,63,22,223,4,2,14,30,46,75,290,582]),([w2,w59,w67,w100,w109,w120,w129],[1,4,15,9,66,22,18,27,194,13,168,8,135,121,108,253,42,7,99,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := rfl
noncomputable def stop_G6x9 : List StP := [([w8,w48,w68,w77,w89,w100,w122],[10,30,1,5,7,41,3,11,25,13,21,24,22,181,38,9,28,8,335,361,0]),([w48,w62,w77,w100,w120,w122,w129],[4,31,6,28,11,19,2,3,51,106,21,121,116,1,9,137,8,84,117,10,447,422,311,361,0]),([w48,w62,w68,w100,w120,w122,w131],[4,12,3,6,61,10,31,2,231,21,9,1,74,28,84,96,212,5,310,314,367,0]),([w48,w68,w100,w118,w122,w131],[9,22,2,4,3,13,87,32,8,26,6,12,33,21,88,25,53,5,359,511,371,510,512,513]),([w25,w48,w68,w100,w120,w122,w131],[7,4,14,3,10,31,9,1,11,22,12,188,53,21,2,28,62,212,5,513,310,545,0]),([w8,w59,w62,w77,w89,w109,w122],[4,10,37,23,5,6,13,2,38,20,48,76,24,133,3,203,9,60,8,84,612,0]),([0x0f000000fff0f0f0,w25,w59,w68,w100,w109,w122],[8,5,4,9,23,2,12,1,40,55,38,32,225,22,65,174,46,156,155,363]),([0x00000f00f0f0fff0,w25,w59,w68,w100,w109,w122],[8,23,18,9,5,2,24,1,55,112,170,171,52,139,65,187,46,535])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := rfl
noncomputable def stop_G6x10 : List StP := [([w48,w68,w77,w89,w95,w100,w122],[30,10,14,25,7,11,6,3,22,5,181,38,9,28,8,226,1,386]),([w25,w48,w68,w76,w77,w122],[30,7,19,1,10,11,166,13,5,8,14,43,94,26,18,25,15,393,519,520,301,0]),([w2,w48,w68,w95,w100,w122],[2,30,26,7,87,5,22,12,25,3,6,32,46,1,63,363,415,531,0]),([w48,w68,w95,w100,w109,w122,w131],[9,4,14,32,8,12,22,7,33,2,30,71,24,52,5,475]),([w48,w68,w76,w77,w100,w122,w131],[9,30,3,13,12,10,41,11,7,43,21,61,242,2,28,1,32,8,5,513,0]),([w5,w59,w68,w100,w104,w109,w131],[22,23,5,9,4,10,12,40,2,7,1,145,32,68,65,159,174,97,66,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := rfl
noncomputable def stop_G6x11 : List StP := [([w14,w45,w68,w77,w100,w122],[24,15,30,3,13,190,228,11,36,224,12,21,1,34,19,43,400,290,0]),([w2,w8,w48,w68,w100,w122],[9,30,13,18,5,2,8,87,1,12,3,26,7,19,25,53,43,24,32,21,22,301,531,523,524,532,0]),([w48,w68,w93,w100,w109,w122,w131],[9,4,14,3,32,8,2,131,40,21,71,38,22,12,1,5,475]),([w48,w68,w100,w104,w122,w131],[9,41,1,3,19,10,53,6,30,12,87,15,22,5,528,327,575,576,415,0]),([w48,w68,w77,w100,w104,w122,w131],[9,30,1,34,7,22,10,3,11,101,2,28,12,188,53,62,5,415]),([w59,w62,w77,w109,w113,w122,w129],[8,4,1,3,6,28,13,2,27,115,55,21,179,128,83,37,38,23,10,446,0]),([w59,w62,w68,w109,w113,w122,w131],[20,1,2,3,6,142,32,8,13,81,21,179,205,112,37,180,29,71,38,23,92,27,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := rfl
noncomputable def stop_G6x12 : List StP := [([w23,w48,w68,w77,w100,w122,w125],[14,9,30,8,5,1,6,12,3,11,2,43,51,38,46,10,523,524]),([w23,w25,w48,w68,w100,w122,w131],[14,30,9,32,8,2,3,11,12,1,7,22,111,71,85,58,5,513,525,0]),([w8,w48,w68,w77,w100,w122,w131],[7,30,1,9,10,13,41,11,3,21,12,22,61,239,2,28,32,8,62,5,301]),([w8,w48,w68,w77,w100,w122,w125],[7,30,8,1,5,9,43,41,21,12,6,3,200,51,2,46,53,10,525,529,0]),([w8,w25,w48,w68,w100,w122,w131],[7,32,8,30,14,9,1,11,3,12,21,13,188,53,2,71,85,58,5,524,0]),([w7,w48,w68,w77,w95,w100,w122],[41,9,31,11,22,4,7,5,14,53,8,3,97,10,51,2,19,1,130,75,533,311,335,0]),([w8,w59,w62,w68,w109,w122,w131],[4,6,48,32,8,1,20,23,29,13,76,3,111,37,180,71,206,38,113,5,715,0]),([w8,w59,w68,w100,w109,w125,w131],[4,9,8,2,5,23,1,32,122,12,7,6,3,111,65,147,55,93,85,157,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := rfl
noncomputable def stop_G6x13 : List StP := [([w8,w48,w68,w77,w100,w122,w129],[41,8,1,11,19,15,25,3,30,21,24,22,51,79,28,9,58,60,10,290,481,335,361,0]),([w8,w59,w62,w77,w109,w122,w129],[4,1,28,2,8,23,6,13,76,52,3,72,55,128,83,37,31,38,192,10,446,609,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := rfl
noncomputable def stop_G6x14 : List StP := [([w15,w48,w68,w77,w100,w124],[7,8,1,42,6,4,21,3,10,51,18,406,359,405,404,398,403]),([w11,w48,w68,w69,w77,w122],[2,8,10,29,41,9,5,36,43,11,30,3,26,15,34,18,19,21,1,335,301,411,412]),([w2,w68,w72,w77,w100,w109,w122],[2,4,79,3,178,5,104,29,11,20,8,10,165,12,1,42,101,258,290,288,421,0]),([w50,w62,w68,w77,w100,w109,w122],[4,57,29,3,5,11,6,20,2,106,21,9,1,74,18,290,313,317,0]),([w14,w50,w68,w77,w100,w122],[9,12,5,36,30,51,43,3,14,2,7,19,11,18,29,21,1,290,301,585,349,0]),([w31,w68,w77,w100,w110,w122],[9,110,12,14,89,3,17,4,146,1,77,50,2,16,7,319,690]),([w39,w59,w62,w77,w109,w122],[233,39,37,4,27,2,103,16,3,10,5,164,446,615,719,668]),([w59,w66,w77,w97,w105,w109,w122],[20,10,2,11,18,37,24,19,48,16,81,244,116,3,177,8,17,129,102])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := rfl
noncomputable def stop_G6x15 : List StP := [([w48,w68,w77,w79,w89,w100,w122],[30,1,10,34,11,3,5,13,7,41,160,24,9,28,25,100,393,0]),([w8,w48,w68,w100,w122,w131],[7,32,8,41,1,12,3,30,2,13,88,26,19,25,21,22,43,5,528,475,527,301,526,0]),([w2,w48,w68,w95,w100,w109,w122],[9,8,5,4,40,14,2,12,18,7,22,57,32,30,46,42,531]),([w59,w62,w77,w79,w89,w109,w122],[4,10,17,18,37,13,48,6,20,24,171,76,9,60,38,52,133,2,0]),([w59,w68,w77,w79,w86,w109,w122],[7,4,1,10,2,17,18,13,23,52,204,76,6,28,8,62,0]),([w59,w68,w77,w79,w97,w109,w122],[20,2,1,10,48,47,13,18,16,17,81,103,8,60,0]),([w59,w68,w77,w78,w97,w109,w122],[20,2,1,10,48,47,13,18,16,17,81,103,8,60,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := rfl
noncomputable def stop_G6x16 : List StP := [([w3,w48,w68,w84,w100,w109,w131],[22,5,9,26,2,13,10,3,221,32,68,20,61,7,12,317,326]),([w13,w48,w68,w77,w97,w122],[2,8,10,41,36,24,11,47,43,3,30,18,26,34,15,12,21,1,335,505,504,440,0]),([w2,w59,w68,w95,w100,w109,w129],[8,4,67,42,22,5,23,25,40,63,12,55,135,121,119,151,72,152,9,1,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := rfl
noncomputable def stop_G6x17 : List StP := [([w14,w48,w68,w77,w83,w122],[2,18,26,13,33,7,6,41,15,78,25,166,30,300,325,335,336]),([w48,w62,w77,w89,w100,w120,w122],[10,4,6,5,7,11,84,20,3,199,234,106,21,9,37,125,31,38,74,2,287,380,0]),([w48,w68,w87,w100,w120,w122],[5,7,14,53,11,2,15,4,1,24,6,26,34,18,50,116,267,21,319,310,426]),([w48,w68,w77,w87,w100,w120,w122],[7,1,10,6,4,34,5,2,11,3,101,21,28,31,24]),([w48,w68,w77,w100,w120,w128],[125,5,102,34,6,4,15,31,11,3,26,21,18,50,8,359,319,431,432]),([w2,w48,w62,w68,w100,w120,w122],[4,5,31,12,6,3,2,61,51,84,137,8,10,231,21,9,1,74,18,310,464,311,0]),([w48,w68,w77,w97,w120,w122],[2,1,10,6,20,31,47,11,4,3,18,26,34,13,50,15,21,8,319,490,433,491,492]),([w48,w64,w68,w77,w120,w122],[6,9,5,13,31,34,15,1,2,26,21,18,84,8,289,319,552]),([w25,w59,w62,w77,w108,w122],[183,49,9,103,5,4,77,35,3,17,14,52,16,446,740,742,741]),([w59,w63,w68,w100,w109,w120,w122],[4,27,7,1,5,18,2,24,12,6,57,65,61,170,31,10,93,247,3,286,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x17_ok : K true stop_T stop_t 5 stop_D5 stop_G6x17 = true := rfl
noncomputable def stop_G6x18 : List StP := [([w48,w68,w77,w100,w120,w124],[1,7,10,18,34,6,46,5,31,26,13,21,8,289,312,401,402,403]),([w25,w45,w68,w77,w100,w109,w122],[4,81,3,15,185,14,19,25,8,1,24,22,21,11,58,31,36,444,290]),([w2,w48,w68,w100,w120,w129],[6,31,61,1,5,18,46,26,13,12,53,87,21,487,396,485,486,402,0]),([w2,w59,w62,w100,w109,w120,w129],[4,28,193,72,42,5,46,2,27,149,117,8,175,140,1,108,9,216,3,496,0]),([w59,w68,w77,w100,w109,w121,w122],[9,8,1,23,4,15,19,5,25,13,55,248,48,31,22,3,482,281,832,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x18_ok : K true stop_T stop_t 5 stop_D5 stop_G6x18 = true := rfl
noncomputable def stop_G6x19 : List StP := [([w16,w48,w68,w77,w100,w128],[8,6,102,2,30,11,24,68,16,125,26,14,18,120,21,10,398,439,359,440,404,438,429]),([w48,w68,w77,w95,w100,w122,w129],[41,8,11,6,19,15,25,30,14,3,22,53,51,28,9,1,10,335,489,488,0]),([w48,w68,w77,w79,w100,w122,w129],[41,1,100,11,19,15,24,13,30,34,3,28,9,8,42,60,10,300,476,0]),([w25,w27,w48,w68,w100,w122,w131],[3,4,9,12,1,32,8,2,11,20,274,7,22,111,21,101,71,85,58,5,513,549,0]),([w59,w62,w77,w79,w109,w122,w129],[4,17,1,52,6,28,13,2,23,204,76,128,24,83,37,8,42,10,300,715,0]),([w2,w8,w59,w68,w100,w109,w129],[4,8,1,23,18,5,25,42,13,12,24,55,31,140,22,3,135,121,83,229,192,9,0]),([w7,w59,w68,w95,w100,w109,w131],[32,5,9,4,67,12,22,2,27,33,7,48,147,126,159,151,57,1,42,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x19_ok : K true stop_T stop_t 5 stop_D5 stop_G6x19 = true := rfl
noncomputable def stop_G6x20 : List StP := [([w43,w48,w68,w77,w95,w122],[19,10,26,94,6,41,11,18,25,2,22,7,14,33,30,34,15,363,361,364]),([w8,w48,w62,w68,w77,w122],[15,30,1,5,34,2,43,25,3,6,26,18,21,52,37,459,456,457,458,445,0]),([w2,w23,w25,w48,w68,w100,w122],[30,9,14,5,8,2,1,11,3,24,51,38,58,32,22,42,12,46,156,363,301]),([w2,w8,w25,w48,w68,w100,w122],[7,30,18,5,9,14,8,1,53,51,58,32,12,21,13,2,46,535,415]),([w48,w68,w95,w100,w122,w131],[2,19,41,26,32,87,12,30,22,6,3,25,88,1,33,5,363,475,415]),([w48,w68,w77,w95,w100,w122,w131],[9,30,14,3,22,7,6,11,10,61,239,28,12,141,32,8,1,5,558,415,0]),([w48,w68,w77,w79,w100,w122,w131],[9,30,1,34,13,10,7,3,11,2,28,111,12,24,62,5,513]),([w2,w8,w59,w62,w68,w109,w122],[4,1,2,23,5,8,6,13,29,20,48,52,55,38,31,32,76,3,42,37,60,0]),([w25,w59,w68,w76,w109,w122,w131],[4,12,13,9,1,23,32,8,2,7,65,147,55,71,3,85,58,157,31,5,0]),([w25,w59,w68,w95,w109,w122,w131],[22,7,1,23,32,8,6,9,151,208,12,97,249,209,65,187,30,147,205,55,112,90,71,93,85,58,157,31,5,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x20_ok : K true stop_T stop_t 5 stop_D5 stop_G6x20 = true := rfl
noncomputable def stop_G6x21 : List StP := [([w48,w62,w68,w77,w79,w122],[30,15,18,1,34,43,2,3,24,6,141,37,8,467,300,468,0]),([w48,w68,w77,w100,w119,w122],[1,9,47,8,4,3,6,14,15,5,50,26,13,11,21,100,359,493,335,296,484,0]),([w25,w48,w68,w77,w95,w122],[30,7,1,10,11,19,14,8,22,5,6,26,9,34,18,25,15,33,94,361,290,415,0]),([w2,w48,w68,w100,w104,w122],[30,9,22,87,3,5,53,94,19,6,12,18,105,2,63,7,8,10,415,523,497,591,558,559]),([w5,w48,w68,w77,w100,w104,w122],[30,9,22,53,34,7,1,5,3,10,101,2,19,75,11,130,347,560,0]),([w59,w62,w77,w89,w109,w113,w122],[20,10,37,38,2,13,3,6,5,86,142,203,81,21,179,145,9,60,8,23,610]),([w59,w62,w77,w100,w109,w119,w122],[8,4,28,17,2,9,6,19,5,55,76,128,116,1,52,195,86,241,74,127,420,744,0]),([w2,w59,w62,w68,w109,w113,w122],[20,8,5,1,2,13,27,3,6,4,142,55,38,32,21,179,37,60,29,23,42,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x21_ok : K true stop_T stop_t 5 stop_D5 stop_G6x21 = true := rfl
noncomputable def stop_G6x22 : List StP := [([w7,w48,w68,w100,w120,w131],[2,13,9,6,4,5,26,87,12,10,29,15,33,32,124,50,310,475,311,557,0]),([w2,w59,w68,w100,w109,w113,w129],[8,1,4,3,42,5,13,25,18,27,12,55,135,121,21,119,83,99,132,9,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x22_ok : K true stop_T stop_t 5 stop_D5 stop_G6x22 = true := rfl
noncomputable def stop_G6x23 : List StP := [([w44,w68,w77,w100,w109,w124],[13,7,27,42,4,143,22,3,381,359,400,398]),([w44,w68,w77,w100,w109,w122],[7,8,1,12,4,3,81,27,13,22,21,359,400,407,399]),([w68,w72,w77,w100,w109,w122,w131],[20,2,3,79,11,178,4,29,10,104,28,12,1,32,8,101,62,5,0]),([w50,w68,w77,w100,w109,w129],[57,20,3,6,1,5,18,46,42,14,99,9,13,497,396,0]),([w50,w68,w77,w90,w100,w122],[9,41,12,5,3,22,51,70,14,18,11,6,30,1,19,223,2,63,29,415,584,497,347]),([w48,w68,w77,w91,w100,w122],[14,7,53,120,19,18,30,3,22,26,34,25,11,6,15,12,1,335,588,589]),([w48,w68,w77,w92,w100,w122],[9,41,53,3,1,120,18,6,19,29,14,30,11,105,34,7,94,588,497,345,589]),([0xaaaa00aafafaf0fa,w68,w77,w100,w109,w122],[9,20,12,22,3,17,5,148,168,2,1,4,6,7,16,14,19,57,13,18,280])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x23_ok : K true stop_T stop_t 5 stop_D5 stop_G6x23 = true := rfl
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G6x0) (BN (BL stop_G6x1) (BL stop_G6x2))) (BN (BL stop_G6x3) (BN (BL stop_G6x4) (BL stop_G6x5)))) (BL stop_G6x6)) (BN (BL stop_G6x7) (BL stop_G6x8))) (BN (BN (BN (BN (BL stop_G6x9) (BL stop_G6x10)) (BN (BL stop_G6x11) (BN (BL stop_G6x12) (BL stop_G6x13)))) (BL stop_G6x14)) (BN (BN (BN (BN (BL stop_G6x15) (BL stop_G6x16)) (BN (BL stop_G6x17) (BL stop_G6x18))) (BN (BN (BL stop_G6x19) (BL stop_G6x20)) (BN (BL stop_G6x21) (BL stop_G6x22)))) (BL stop_G6x23))))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x1_ok) (LL stop_B stop_W stop_I5 stop_G6x2_ok))) (LN (LL stop_B stop_W stop_I5 stop_G6x3_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)))) (LL stop_B stop_W stop_I5 stop_G6x6_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LL stop_B stop_W stop_I5 stop_G6x8_ok))) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x11_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LL stop_B stop_W stop_I5 stop_G6x13_ok)))) (LL stop_B stop_W stop_I5 stop_G6x14_ok)) (LN (LN (LN (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x17_ok) (LL stop_B stop_W stop_I5 stop_G6x18_ok))) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x19_ok) (LL stop_B stop_W stop_I5 stop_G6x20_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x21_ok) (LL stop_B stop_W stop_I5 stop_G6x22_ok)))) (LL stop_B stop_W stop_I5 stop_G6x23_ok))))
noncomputable def stop_G7x0 : List StP := [([w48,w68,w77,w100,w109,w122,0xfffffffffafaf0f0],[9,22,12,10,26,6,11,7,15,2,1,18,29,19,33,124,4,3,8,5,290,327,317,282,285,343,319,320]),([w14,w48,w68,w77,w89,w100,w122],[41,29,10,70,25,11,43,36,18,34,21,7,1,33,38,9,8,383,350,378,382,372,300,384,301,394,0]),([w14,w32,w48,w68,w77,w100,w122],[34,29,10,2,25,14,9,43,36,18,11,33,21,1,7,8,113,383,350,301,300,372,419,413,417,0]),([w2,w48,w68,w77,w90,w100,w122],[19,22,7,30,63,14,6,12,1,3,10,61,29,11,36,347,415,538,577,497,573,0]),([w14,w59,w62,w77,w89,w109,w122],[77,20,29,48,10,243,43,5,7,17,2,3,16,9,381,620,618,300,610,0]),([w14,w59,w68,w77,w86,w109,w122],[7,24,33,78,4,13,6,23,2,35,15,17,5,77,44,49,47,29,3,36,43,319,619,635,628,0]),([w14,w59,w68,w69,w77,w109,w122],[29,9,14,5,13,1,8,3,23,28,36,319,620,673,641,304,0]),([w38,w59,w68,w77,w100,w109,w122],[9,24,5,14,3,17,4,22,15,172,16,49,29,2,319,661,766,281,280,767,609,607,605,0]),([w2,w14,w59,w62,w68,w77,w109,w122],[4,6,23,13,2,18,12,44,20,48,8,10,76,133,3,75,159,9,36,60,29,66,42,300,456,416,619,775,784,0]),([w14,w59,w68,w77,w97,w109,w122],[24,10,14,47,13,23,4,2,35,18,17,1,3,62,16,44,36,60,319,856,753,304,712,852,392,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := rfl
noncomputable def stop_G7x1 : List StP := [([w28,w48,w68,w77,w100,w109,w122],[7,39,16,1,19,26,13,4,3,5,14,21,6,100,80,33,387,359,319,320,372,397,0]),([w48,w67,w68,w77,w100,w120,w122],[15,4,50,1,6,5,34,9,41,3,11,8,312,295,372,359,484,286,546,0]),([w7,w48,w68,w77,w100,w109,w122],[12,6,20,9,1,45,2,7,16,14,4,10,124,130,565,347,313,344]),([w28,w59,w62,w77,w100,w109,w122],[16,17,3,7,10,2,8,19,6,38,37,27,80,39,726,751,750,699,421,0]),([w59,w66,w68,w77,w100,w110,w122],[4,45,69,48,1,110,9,16,13,12,146,11,6,109,3,814,372,797,815,812]),([w2,w14,w59,w68,w77,w100,w109,w129],[4,15,42,46,18,5,44,23,13,168,28,8,89,1,3,135,119,12,229,9,194,80,36,453,329,499,498,688,648,0]),([w2,w59,w67,w68,w100,w109,w120,w122],[4,1,66,6,5,27,20,45,182,12,9,13,18,57,8,10,122,7,29,160,11,931,694,662,0]),([w52,w68,w77,w100,w109,w122,w131],[2,13,7,20,6,3,17,49,12,4,1,16,29,15,5,327,958,515,956,957,894])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := rfl
noncomputable def stop_G7x2 : List StP := [([w48,w68,w77,w100,w109,w122,w127],[8,47,1,9,26,13,2,21,314,299,313,374]),([w48,w68,w77,w100,w109,w122,w128],[56,12,26,6,20,11,2,4,14,21,359,288,303,430,286,372,428]),([w48,w62,w68,w77,w100,w109,w122,w131],[4,11,12,10,6,3,2,20,29,73,106,21,9,1,74,28,32,8,96,5,313,314,323,282,285,319,320,0]),([w14,w48,w62,w68,w77,w122],[3,24,30,15,34,36,43,6,2,8,18,12,21,302,300,456,454,466,0]),([w48,w68,w77,w100,w109,w122,w130],[56,7,16,2,8,6,11,26,4,14,3,21,25,12,10,314,313,514,515]),([w48,w68,w75,w100,w109,w122,w131],[2,11,7,20,22,12,26,32,3,25,4,78,6,13,88,21,29,1,92,325,287,516,475,0]),([w48,w68,w77,w100,w109,w122,w125],[1,7,2,8,4,94,5,3,26,14,12,63,6,11,21,25,10,359,538,286,536,290,537,282,285,372]),([w25,w48,w68,w77,w100,w109,w122,w125],[7,4,3,14,8,1,9,5,56,6,57,21,46,319,538,537,318,0]),([w25,w48,w68,w100,w109,w122,w131],[2,11,26,32,19,4,14,12,3,1,25,136,7,29,21,88,92,325,287,475,550,314,0]),([w25,w48,w68,w77,w100,w109,w122,w131],[7,4,3,14,10,2,1,11,9,12,73,144,21,28,32,8,36,62,5,314,313,327,287,0]),([0x5555ffff5050f0f0,w48,w68,w77,w100,w109,w122],[19,26,18,13,6,29,11,7,2,4,20,21,15,33,314,327,290,282,285,320,319]),([w2,w14,w48,w68,w77,w100,w122],[2,11,7,30,13,12,18,36,5,3,34,10,21,1,29,46,325,301,300,372,298,336,593,531,347,0]),([w31,w68,w77,w100,w109,w122,w131],[2,77,44,20,7,3,17,49,82,22,4,16,28,5,327,678,685,684,686]),([w59,w68,w77,w87,w100,w109,0xfffffcf0fffffcf0,w122],[7,4,1,10,2,6,3,5,16,17,65,28,27,693,698,288,390,696]),([w59,w68,w77,w87,w100,w109,w122,0xfffffffffcf0fcf0],[7,4,1,3,16,2,10,23,6,17,24,65,28,12,42,5,699,700,605,696,610]),([w25,w59,w62,w68,w77,w109,w122,w125],[4,3,1,2,8,23,5,6,76,141,230,65,20,55,37,11,31,10,726,760,759]),([w25,w59,w62,w68,w109,w122,w131],[4,23,3,88,25,6,1,14,136,77,35,37,91,27,5,760,761,615,762,0]),([w25,w59,w68,w100,w109,w125,w131],[4,23,2,8,7,1,3,12,6,131,32,44,92,27,760,732,900,0]),([w59,w68,w77,0xff000000ff000f00,w100,w109,w122],[9,20,8,3,17,10,1,2,40,95,14,6,18,25,15,7,4,16,959,372,923,603,609,960,840,961,833])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := rfl
noncomputable def stop_G7x3 : List StP := [([w48,w68,w77,w100,w109,w122,w124],[7,8,1,26,13,29,21,359,299,303,288,286,372,397,0]),([w48,w62,w77,w100,w109,w122,w129],[26,12,6,4,11,2,19,115,16,47,3,21,9,381,430,285,441,442,0]),([w25,w48,w68,w77,w100,w109,w122,w129],[4,3,47,15,8,1,14,19,11,25,24,22,57,21,28,9,58,31,36,102,10,319,313,318,444,315,320,0]),([w31,w77,w100,w109,w122,w129],[35,23,2,150,12,4,17,16,1,77,3,7,10,444,677,678,683,0]),([w59,w62,w77,w82,w100,w109,w122],[47,16,39,17,5,3,27,2,14,40,643,421,661,716]),([w25,w59,w62,w77,w109,w122,w129],[4,1,23,3,8,2,28,6,19,27,14,52,72,37,38,115,726,733,614,709,725,732,446,0]),([w59,w68,w77,w81,w100,w109,w122],[9,20,8,1,3,17,15,47,5,25,14,27,4,16,44,69,837,836,839,838,728,286,372,0]),([w2,w55,w68,w100,w109,w120,w122],[9,22,4,5,27,14,66,6,114,54,18,12,19,26,2,40,8,10,122,182,67,531,287,497,911,328,286,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := rfl
noncomputable def stop_G7x4 : List StP := [([w3,w48,w68,w77,w100,w109,w122],[2,11,22,26,7,13,29,20,1,3,10,236,16,124,143,6,325,313,347,344,282,285,346]),([w14,w48,w68,w77,w100,w122,w129],[26,15,30,12,11,3,34,36,43,21,19,1,9,350,299,453,372,300,452,444,395,301,0]),([0xaaaaaaaa08080808,w68,w77,w100,w109,w124],[8,7,1,3,10,17,39,20,46,145,72,27,13,646,647,608,288]),([w14,w59,w62,w77,w109,w122,w129],[77,24,4,2,13,27,115,23,16,12,44,3,36,83,9,17,381,619,753,453,752,709,300,0]),([w8,w59,w68,w77,w80,w100,w122],[10,7,27,14,23,48,19,3,4,11,5,25,2,15,67,39,24,22,16,897,626,318,898,0]),([w55,w68,w100,w109,w120,w122,w131],[2,13,6,26,49,19,12,20,4,29,15,45,33,40,14,66,122,32,327,475,287,322,911,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := rfl
noncomputable def stop_G7x5 : List StP := [([w48,w68,w77,w95,w100,w120,w122],[9,14,53,33,19,18,22,26,4,34,7,5,2,30,8,1,517,361,556,560,333,359,372,0]),([w14,w48,w68,w77,w100,w122,w131],[2,11,7,41,36,3,12,10,13,30,33,34,29,15,21,1,5,325,475,300,336,298,301,578,327,0]),([w57,w62,w77,w100,w109,w122],[138,150,23,19,81,17,7,5,16,6,3,37,421,721,724,644,0]),([w25,w57,w68,w77,w100,w109,w122],[19,169,5,23,7,56,4,138,11,14,27,22,16,17,318,721,830,622,645,0]),([w14,w28,w59,w68,w77,w100,w109,w122],[4,70,10,8,44,17,16,23,19,13,33,7,100,1,3,25,5,80,36,372,300,500,304,499,0]),([w14,w52,w68,w77,w100,w109,w122,w131],[2,7,10,12,4,44,23,13,33,20,48,1,3,73,28,32,8,36,5,475,592,300]),([w59,w68,w77,w91,w100,w110,w122],[9,20,31,68,22,23,19,110,12,14,17,6,53,120,50,4,89,967,813,896,372,934,783,968,0]),([w2,w52,w68,w77,w100,w109,w122],[7,1,16,3,17,5,2,18,12,4,13,6,19,14,10,29,894,348,958,538,372,286,329,956,974,531,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := rfl
noncomputable def stop_G7x6 : List StP := [([w48,w62,w77,w89,w100,w109,w122],[20,6,11,29,10,47,86,18,7,16,21,9,381,303,378,287,0]),([w25,w48,w68,w77,w89,w100,w109,w122],[10,4,3,14,5,7,1,25,11,24,22,163,21,38,9,28,8,91,50,36,285,282,384,319,320,0]),([w48,w68,w77,w86,w100,w109,w122],[7,33,78,24,4,18,2,29,21,11,3,47,387,319,378,313,315,0]),([w48,w68,w69,w77,w109,w122],[26,18,13,9,2,29,5,20,14,21,11,387,303,287,0]),([w48,w68,w69,w77,w100,w109,w122],[26,18,29,9,2,5,20,11,14,21,387,287,303,335,372,0]),([w48,w68,w77,w87,w100,w109,w122],[94,18,7,6,33,2,20,11,24,16,3,47,29,4,21,381,378,315,313,0]),([w48,w68,w77,w100,w109,w128],[60,26,18,2,24,20,11,4,10,16,21,125,3,102,381,430,359,0]),([w25,w48,w62,w68,w77,w109,w122],[18,1,2,4,3,26,14,5,56,15,6,74,52,16,21,37,91,11,38,460,319,287,455,441,0]),([w2,w48,w62,w68,w77,w100,w109,w122],[4,3,2,6,12,5,11,29,20,8,10,73,106,21,9,1,74,42,18,319,421,313,282,285,320,348,315,0]),([w48,w68,w77,w97,w109,w122],[26,18,13,2,12,20,47,11,1,4,16,14,21,10,6,3,387,441,359,319,0]),([w48,w68,w77,w97,w100,w109,w122],[12,14,18,47,26,2,4,10,11,16,21,3,387,319,430,287,372,0]),([w0,w48,w68,w77,w100,w109,w122],[7,1,2,3,8,4,94,10,26,14,18,9,11,6,24,22,5,21,25,15,359,515,286,290,542,285,282,0]),([w2,w25,w48,w68,w100,w109,w122],[2,11,26,18,4,9,25,136,12,1,14,3,29,5,32,21,46,325,287,531,551,0]),([w48,w68,w77,w90,w100,w122,w131],[19,1,41,2,6,3,12,95,30,11,7,34,29,22,15,36,5,327,515,577,573,574,415,0]),([w14,w48,w68,w77,w100,w109,w122,w131],[2,7,10,12,44,4,13,33,20,3,73,30,28,32,8,5,475,327,579,313,314]),([w48,w68,w77,w98,w100,w109,w122],[7,33,14,12,11,19,26,22,4,13,21,18,25,3,15,1,314,319,281,290,541,282,285,515]),([w48,w68,w77,w96,w100,w109,w122],[9,12,5,14,11,4,26,1,15,19,94,18,25,3,21,319,287,538,286,290,586,282,285,372]),([w25,w59,w62,w77,w89,w109,w122],[14,11,6,183,17,10,38,37,16,5,86,24,2,91,9,39,615,614,613,611,610,446,0]),([w25,w59,w68,w77,w86,w109,w122],[14,11,7,78,17,5,56,6,8,49,1,35,2,77,28,319,615,601]),([w2,w31,w68,w77,w100,w109,w122],[2,77,44,18,7,4,3,82,17,14,10,347,686,678,688,689,687,0]),([w59,w68,w77,w97,w109,w128],[3,17,8,4,24,2,153,14,15,102,18,608,713,319,712,706,0]),([w25,w59,w62,w70,w77,w109,w122],[48,14,9,5,8,56,16,49,3,2,35,133,74,6,245,37,17,319,615,670,757]),([w2,w25,w59,w62,w68,w109,w122],[14,11,136,6,8,1,23,27,18,5,52,4,2,32,37,615,737,764,611,763,0]),([w14,w59,w62,w68,w77,w109,w122,w131],[4,6,23,2,44,10,12,20,13,48,76,133,3,96,159,9,36,43,29,28,66,32,8,5,774,773,619,775,0]),([w59,w63,w68,w77,w100,w109,w122],[1,3,17,4,24,7,5,18,2,14,12,6,44,10,693,777,700,778,286,372,0]),([w59,w62,w68,w77,w96,w109,w122],[29,5,14,35,3,17,2,1,4,6,15,37,102,74,319,779,611,725,780]),([w59,w68,w77,w100,0xfff0fcf0fff0fcf0,w109,w122],[20,10,2,24,3,48,1,7,6,4,5,172,15,16,49,40,19,29,54,8,17,489,819,766,820,607,605]),([w21,w59,w68,w77,w100,w109,w122],[109,3,17,5,14,15,40,16,7,24,22,1,318,615,626,824,767,716]),([w24,w59,w68,w77,w100,w109,w122],[14,7,100,33,19,23,11,18,4,1,35,16,25,24,22,17,319,835,834,751,825,700,658]),([w25,w59,w68,w77,w97,w109,w122],[14,19,23,10,8,1,11,4,18,35,56,16,52,22,230,47,91,17,319,622,725,842,709,599]),([w59,w67,w77,w100,w109,w120,w122,w129],[20,1,15,27,17,9,22,19,4,45,13,57,209,164,28,7,8,89,10,805,319,288,848,849,811,0]),([w59,w68,w77,w97,w105,w109,w122],[2,4,3,1,17,14,47,10,18,24,56,23,608,696,857,319,503,700,0]),([w24,w59,w68,w77,w97,w109,w122],[14,19,23,10,8,11,25,56,4,47,18,24,22,16,91,17,319,738,859,712,700,751,852]),([w59,w68,w77,w100,w105,w109,w122],[7,20,1,3,10,2,17,24,18,16,23,12,4,56,19,177,858,857,319,696,286,700,852,0]),([w25,0xaaaaaaaaa0aaa0aa,w68,w77,w100,w109,w122],[2,49,5,23,19,4,35,11,54,14,7,25,15,17,22,16,318,626,905,902,903,904]),([0x0f000f0000000f00,w59,w68,w77,w100,w109,w122],[2,49,13,5,23,19,40,4,11,14,25,7,16,24,22,1,15,318,879,626,603,609,892,925]),([w59,w68,w77,0xff00ff00ff00f000,w100,w109,w122],[14,11,7,40,33,19,18,23,35,4,16,25,15,17,12,1,626,940,939,372,603,609]),([w59,w68,w77,0xff00ff0000000f00,w100,w109,w122],[12,9,14,1,10,11,23,4,35,2,5,13,25,16,7,15,49,17,22,565,941,626,892,609,603,942]),([w59,w68,w77,w100,w106,w109,w122],[9,20,10,29,1,105,11,23,18,19,4,22,16,7,15,56,2,8,17,489,989,880,603,609,935,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := rfl
noncomputable def stop_G7x7 : List StP := [([w48,w68,w77,w100,w109,w124],[13,26,18,7,46,10,1,42,16,21,381,299,359,0]),([w2,w48,w68,w77,w100,w109,w129],[16,3,47,1,5,18,69,13,4,28,8,42,14,21,72,99,9,80,497,396,430,397,0]),([w2,w59,w62,w77,w100,w109,w129],[16,17,3,28,2,5,42,72,47,115,8,9,80,736,681,651,688,748,496,0]),([w29,w59,w62,w68,w77,w100,w109,w122],[16,17,10,134,8,4,6,2,18,24,27,76,9,1,74,28,96,485,608,603,609,626,600,343]),([w2,w25,w59,w68,w100,w109,w129],[4,23,25,18,42,5,3,27,24,46,156,1,14,9,799,739,841,648,734,0]),([w59,w67,w68,w100,w109,w120,w122,w131],[20,1,66,10,27,6,4,12,182,15,45,13,122,7,29,160,9,11,126,31,32,5,811,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := rfl
noncomputable def stop_G7x8 : List StP := [([w48,w68,w77,w100,w120,w122,w126],[2,1,26,9,6,20,18,50,11,3,236,13,124,4,363,359,286,366,0]),([w27,w59,w68,w77,w100,w111,w122],[2,13,35,18,17,24,16,15,4,7,6,3,59,93,19,12,120,23,14,571,372,949,950,951,599])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := rfl
noncomputable def stop_G7x9 : List StP := [([w48,w68,w73,w77,w100,w120,w122],[6,15,1,278,5,26,53,20,21,11,297,295,290,286,0]),([w40,w48,w68,w77,w100,w120,w122],[15,6,5,1,20,26,11,3,4,2,34,41,18,312,307,286,308,309,0]),([w48,w68,w77,w100,w115,w122],[50,15,9,2,16,4,6,13,10,18,12,26,21,3,299,287,372,359,373,370]),([w17,w59,w66,w77,w100,w122],[4,45,28,12,13,1,9,7,19,90,16,161,657,807,808,372]),([w17,0xaaaa0000aaaa2222,w68,w77,w100,w122],[35,161,13,90,103,12,11,120,1,20,21,16,14,387,821,372,359,864,319]),([w55,w68,w77,w100,w109,w120,w122,w131],[9,1,4,10,17,7,22,20,2,13,73,144,12,5,359,911,322,287,286,372]),([w59,w68,w95,w100,w109,w120,w122,w131],[9,4,10,27,66,14,7,22,67,33,40,2,28,12,23,31,32,8,5,475,512,934,0]),([w59,0xcccc0000ccccc0c0,w68,w77,w100,w110,w122],[4,50,89,48,1,110,6,9,16,12,11,146,3,814,372,966,797,811])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := rfl
noncomputable def stop_G7x10 : List StP := [([w48,w68,w77,w83,w84,w100,w109,w122],[9,10,3,26,2,16,22,5,78,7,105,33,4,34,28,290,333,337,319]),([w59,w67,w77,w89,w100,w109,w120,w122],[4,1,10,6,17,5,7,9,45,13,86,2,222,28,27,50,38,11,68,629,372,288,630,0]),([w59,w68,w77,w100,w109,w119,w120,w122],[9,4,1,15,6,19,27,17,5,45,13,89,387,853,653,0]),([w23,w59,w68,w77,w100,w113,w122],[14,19,63,7,15,8,1,23,142,4,3,35,17,11,16,25,123,40,13,319,318,876,0]),([w27,w59,w68,w77,w100,w113,w122],[16,9,1,10,43,18,8,17,4,3,2,139,7,11,15,118,35,19,123,23,59,372,877,460,641,884,885]),([w55,w68,w77,w95,w100,w109,w122],[114,33,14,40,17,19,4,22,5,16,25,6,15,64,1,319,333,910,332,908,909,359,911,0]),([w2,w59,w68,w95,w100,w109,w120,w122],[4,7,5,2,66,27,63,22,40,14,67,9,57,8,10,46,1,12,141,75,23,333,533,531,0]),([w49,w68,w77,w100,w110,w122],[9,31,1,68,2,16,6,11,5,12,14,89,19,114,4,21,287,964,290,372,587,319,965,344,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := rfl
noncomputable def stop_G7x11 : List StP := [([0x05000f0005000f00,w48,w68,w77,w100,w109,w122],[5,9,78,3,4,7,15,8,25,14,22,13,30,325,319,318,285,282,340]),([w48,w68,w77,w100,w120,w122,w129],[26,13,19,6,15,4,11,14,53,21,8,10,359,307,311,319,361,483,292,444,372,0]),([w23,w25,w48,w68,w77,w100,w122],[14,63,9,15,25,2,1,3,26,30,11,34,56,19,7,22,522,393,318,361,525,0]),([w8,w25,w48,w68,w77,w100,w122],[5,7,14,19,8,1,10,30,26,11,3,34,18,56,21,13,2,522,361,393,318,338,290,524,0]),([w59,w62,w77,w100,w109,w120,w122,w129],[4,6,28,27,17,19,2,57,76,128,116,1,9,196,31,8,86,241,117,3,127,10,444,288,421,743,443,662,709,627,715,0]),([w8,w59,w62,w68,w77,w109,w122],[4,15,25,1,16,43,5,23,6,2,17,133,52,3,37,758,456,468,609,458,715,0]),([w2,w23,w25,w59,w68,w100,w109,w122],[4,9,5,23,14,8,2,1,19,63,12,24,55,38,58,31,32,3,22,123,42,93,156,641,0]),([w2,w8,w25,w59,w68,w100,w109,w122],[4,7,18,5,23,9,1,14,8,2,40,55,58,31,32,12,3,13,67,46,93,551,325,896,531,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := rfl
noncomputable def stop_G7x12 : List StP := [([w48,w68,w84,w100,w109,w122,w131],[2,11,1,26,10,9,12,13,3,6,19,73,29,163,61,15,325,327,287,322,324,317,314,0]),([w48,w68,w77,w84,w100,w109,w122,w131],[9,13,3,10,1,2,16,7,11,22,34,28,26,62,5,314,327,287,322,313]),([w48,w68,w100,w120,w122,w131],[6,19,13,9,61,12,31,4,10,2,87,26,15,33,311,363,297,362,310,314,475,286,0]),([w48,w68,w77,w100,w120,w122,w131],[6,9,34,11,13,19,10,1,14,7,2,21,12,126,31,5,289,359,327,287,322,321,371,528,0]),([w48,w68,w100,w109,w120,w122,w131],[2,13,6,26,19,92,12,20,4,29,15,45,33,40,14,61,32,327,475,287,321,311,0]),([w48,w68,w77,w100,w109,w120,w122,w131],[9,1,10,13,2,4,7,20,22,73,34,28,27,62,176,68,327,287,372,321,315,313]),([w16,w59,w68,w77,w100,w109,w128],[24,60,6,95,23,4,2,8,10,319,608,714,655,288,715,0]),([w59,w62,w68,w100,w109,w120,w122,w131],[4,12,66,10,27,6,2,20,29,76,122,9,1,74,235,28,86,232,96,270,3,126,31,32,5,327,694,705,322,475,768,0]),([w17,w25,w59,w68,w77,w100,w122],[14,19,279,23,15,90,11,25,44,35,4,16,17,22,319,846,845,844,622]),([w59,w68,w100,w109,w118,w122,w131],[20,6,19,13,67,12,9,32,8,88,5,705,475,869,555,868,0]),([w25,w59,w68,w100,w109,w120,w122,w131],[4,7,66,14,10,27,1,9,12,2,22,67,131,40,28,93,62,91,3,126,31,8,5,325,475,694,545,550,881,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := rfl
noncomputable def stop_G7x13 : List StP := [([w48,w68,w77,w95,w100,w122],[2,10,41,8,7,18,11,30,22,26,3,15,34,25,6,19,33,1,361,363,522,560,332,534,372,489,0]),([w48,w68,w77,w79,w100,w122],[2,18,41,1,15,43,24,12,34,30,3,7,11,19,8,300,301,521,530,340,0]),([w59,w62,w68,w77,w79,w109,w122],[4,23,15,18,1,43,2,16,17,24,6,141,8,786,300,468,715,0]),([w59,w68,w77,w88,w100,w109,w122,0xfffffffffcfcf0f0],[9,4,1,11,6,7,10,17,20,45,22,163,65,98,28,12,68,5,286,796,699,793,794,800]),([w25,w59,w68,w77,w95,w109,w122],[14,7,5,19,1,8,23,49,22,4,64,35,56,6,15,254,52,97,25,319,896,895,614,0]),([w25,w59,w68,w80,w100,w109,w122,w131],[4,9,14,3,32,8,2,1,12,44,92,27,7,22,67,111,21,71,23,85,58,5,526,899]),([w59,w68,w95,w100,w109,w122,w131],[9,20,23,67,19,22,12,32,8,6,4,40,14,33,29,2,88,25,5,512,475,934,871,872,896,0]),([w59,w68,w77,w95,w100,w109,w122,w131],[9,4,23,64,14,22,7,10,6,12,33,73,144,28,141,8,1,896,935,871,880,872,0]),([w59,w68,w77,w79,w100,w109,w122,w131],[9,4,1,17,16,23,13,10,7,2,12,28,111,24,62,5,607,605,513,0]),([w2,w59,w68,w100,w104,w109,w122],[2,54,6,63,7,23,4,105,82,67,14,18,19,29,8,10,347,896,935,878,497,591,0]),([w5,w59,w68,w77,w100,w104,w109,w122],[4,9,22,23,40,16,17,7,1,5,10,65,2,19,12,97,75,286,935,589,896,605,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := rfl
noncomputable def stop_G7x14 : List StP := [([w12,w48,w68,w100,w109,w122,w131],[9,22,92,19,6,20,4,12,27,15,29,2,14,45,33,40,1,8,21,5,327,475,322,287,568,0]),([w27,w48,w68,w77,w100,w122,w131],[19,34,1,11,6,12,10,2,13,29,3,4,14,32,8,5,314,327,359,322,0]),([w59,w68,w88,w100,w109,w122,w131],[13,116,4,9,6,11,45,39,82,20,48,32,5,796,327,795,631]),([w59,w68,w77,w95,w100,w109,w122,w129],[20,8,48,6,19,15,40,14,25,64,4,22,23,55,28,9,1,10,489,626,333,332,603,609,605,607,0]),([w59,w68,w77,w79,w100,w109,w122,w129],[20,1,48,24,19,15,13,16,100,17,4,47,23,28,9,8,42,60,10,300,476,339,607,605,0]),([w25,w27,w59,w68,w100,w109,w122,w131],[4,9,12,1,240,32,8,2,122,7,22,123,111,144,73,136,3,92,27,65,147,55,71,93,85,58,68,195,5,888,513,549,881,914,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := rfl
noncomputable def stop_G7x15 : List StP := [([w14,w48,w68,w77,w84,w100,w122],[2,18,26,15,36,7,9,166,11,1,30,13,5,300,290,325,350,302,334,0]),([w59,w68,w77,w79,w89,w100,w109,w122],[4,1,23,10,18,7,13,16,17,20,48,24,160,9,28,25,100,62,603,609,640,0]),([w59,w68,w100,w109,w113,w122,w131],[1,7,20,32,8,4,2,3,12,13,11,88,118,82,207,35,19,25,29,43,23,5,475,886,883,887,669,0]),([w59,w68,w77,w100,w109,w113,w122,w131],[9,4,1,3,13,10,7,20,11,73,144,21,2,28,123,8,62,23,475,669,888,323,887,889]),([w25,w59,w68,w100,w109,w113,w122,w131],[4,7,32,8,2,3,1,44,14,13,123,12,21,71,23,92,27,732,475,325,550])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := rfl
noncomputable def stop_G7x16 : List StP := [([w42,w48,w68,w100,w109,w122,w131],[2,11,7,22,10,26,12,3,20,1,4,13,6,15,73,29,21,325,287,327,356,322]),([w12,w59,w68,w87,w100,w109,w122],[7,10,14,40,177,3,4,24,2,6,11,15,5,45,116,8,1,17,29,16,319,426,625,697]),([w59,w68,w77,w100,w109,w113,w122,w129],[20,8,1,3,19,15,13,25,27,69,4,55,21,11,28,9,60,23,10,319,318,609,442,477,338,603,624,0]),([w13,w59,w68,w77,w97,w109,w122],[24,10,14,47,23,4,2,44,35,18,17,43,12,1,16,15,36,319,862,703,712,304,852,846,0]),([w55,w68,w77,w100,w109,w122,w131],[17,2,114,20,3,1,13,4,12,10,16,29,6,15,5,325,327,908,909,287]),([w59,w68,w93,w100,w109,w122,w131],[20,11,12,23,9,14,1,32,8,2,131,40,19,5,643,945,475,0]),([0x0f0f00000f0f0f00,w59,w68,w77,w100,w109,w122],[16,7,1,17,3,10,2,4,13,18,8,6,12,15,25,14,33,372,984,889,603,609,833,985,986,871])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := rfl
noncomputable def stop_G7x17 : List StP := [([w59,w62,w68,w77,w93,w109,w122],[17,40,14,3,5,15,1,25,6,37,643,319,771,608]),([w8,w59,w68,w100,w109,w122,w131],[9,1,4,14,32,8,19,12,23,13,67,2,82,35,25,33,40,29,22,3,207,88,5,475,879,869,513,641,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := rfl
noncomputable def stop_G7x18 : List StP := [([w2,w40,w48,w68,w77,w100,w109,w122],[22,3,2,20,12,5,158,13,11,1,29,8,10,4,9,81,73,41,143,46,42,218,290,304,286,313,315,0]),([w48,w68,w77,w100,w109,w122,0xffffffff5050f0f0],[2,11,1,7,20,12,13,10,3,4,26,6,15,21,29,325,287,327,282,285]),([w10,w48,w68,w77,w100,w109,w122,w131],[13,12,10,1,70,2,11,4,15,20,29,9,3,73,41,90,32,8,62,5,475,474,313,314,286]),([w59,w68,w77,w100,0xffff00000c0c0000,w124],[13,4,15,35,3,42,17,7,16,1,49,46,5,68,381,652,605]),([w59,w68,w69,w77,w109,0xffffcf00ffffcf00,w122],[14,8,10,9,43,3,44,35,118,19,49,97,1,23,319,671,669,304,410,670]),([w36,w59,w77,w100,w109,w128],[27,39,4,16,164,2,24,9,125,99,3,102,103,429,707,708,706]),([w25,w36,w59,w62,w77,w109,w122],[5,164,3,2,14,8,56,39,37,52,261,27,11,643,319,720,0]),([w59,w68,w77,w90,w100,w110,w122],[9,20,31,68,1,23,19,110,6,14,12,17,40,95,50,4,2,89,3,969,896,372,971,783,968,970,594])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := rfl
noncomputable def stop_G7x19 : List StP := [([w48,w68,w77,w100,w114,w122],[26,18,13,9,2,29,33,20,14,21,11,387,303,287,372]),([w48,w68,w77,w100,w110,w122],[9,31,1,68,2,16,6,11,5,12,14,89,19,4,21,84,287,297,290,372,587,319,588,345,0]),([w59,w62,w68,w77,w100,w110,w122],[29,110,14,146,3,17,89,2,4,6,9,1,74,319,782,611,711,783,605,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := rfl
noncomputable def stop_G7x20 : List StP := [([w25,w48,w68,w73,w77,w100,w109,w122],[10,3,2,4,26,1,5,15,25,19,24,22,178,20,104,21,174,9,11,58,36,291,290,286]),([w68,w72,w77,w100,w109,w122],[79,24,18,2,11,4,15,3,16,104,12,178,6,201,31,381,283,424,0]),([w15,w59,w68,w77,w100,w124],[4,7,8,17,42,1,3,6,10,68,657,608,399,656,381,0]),([w15,w59,w68,w77,w100,w122],[4,6,1,12,89,7,103,3,17,16,161,657,659,399,372]),([w59,0xcc00fcf0cc00fcf0,w68,w77,w100,w109,w122],[7,24,10,14,1,3,4,6,2,23,15,11,27,29,319,611,770,726,281,718,607]),([w53,w68,w77,w100,w109,w122,w131],[2,20,13,3,17,7,1,4,82,15,16,5,795,327,821,822]),([w59,w68,w77,w91,w100,w109,w122],[9,20,8,23,10,22,19,40,95,17,6,14,25,4,15,967,813,896,934,372,603,609,0]),([w59,w68,w77,w92,w100,w109,w122],[2,105,54,6,95,20,7,23,14,29,17,4,16,46,347,813,935,497,603,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := rfl
noncomputable def stop_G7x21 : List StP := [([w48,w68,w77,w83,w100,w109,w122],[19,33,78,7,11,4,8,18,25,30,15,1,325,319,333,330,282,285,0]),([w3,w48,w68,w77,w84,w100,w109,w122],[9,22,3,26,2,13,5,16,7,1,10,20,34,19,75,200,347,317,287,346,313,0]),([w48,w68,w77,w95,w100,w109,w122],[7,33,14,40,19,18,22,4,16,25,6,15,30,319,333,372,361,282,285,313,315,0]),([w48,w68,w76,w77,w100,w122],[2,26,18,41,15,166,3,13,25,30,7,19,12,11,43,300,381,387,569,340,301,0]),([w59,w68,w77,w89,w95,w100,w109,w122],[20,23,10,6,64,7,25,4,22,14,5,48,33,148,38,9,28,8,24,226,1,609,603,386,632,633,0]),([w59,0xcccc0000fcfcf0f0,w68,w77,w100,w109,w122],[45,69,4,70,16,48,1,6,9,11,17,347,799,794,797]),([w25,w59,w68,w76,w77,w109,w122],[2,49,13,56,5,23,35,64,4,7,19,78,25,15,1,43,318,626,640,874,614,641,0]),([w7,w55,w68,w77,w100,w109,w122],[114,54,12,16,2,45,6,4,10,14,17,130,359,347,565,911]),([w2,w59,w68,w95,w100,w109,w122],[4,9,23,8,5,12,22,14,67,19,40,63,6,25,29,2,18,32,896,533,531,934,0]),([w59,w68,w76,w77,w100,w109,w122,w131],[9,4,23,78,64,13,10,12,2,7,33,43,28,1,32,8,5,871,879,892,872,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := rfl
noncomputable def stop_G7x22 : List StP := [([w14,w42,w48,w68,w77,w100,w122],[2,18,26,15,36,7,13,3,21,11,1,34,41,30,300,301,325,350,302,340]),([w43,w48,w68,w77,w100,w120,w122],[2,10,26,5,20,50,9,4,13,7,15,14,3,34,30,11,363,319,286,361,331,0]),([w25,w27,w48,w68,w77,w100,w122],[2,18,19,4,8,34,15,5,7,3,14,1,25,11,31,318,393,359,460,518,547,287,548,0]),([w4,w27,w48,w68,w77,w100,w122],[7,2,8,43,18,24,34,3,15,11,4,1,31,6,359,571,393,547,546,0]),([w2,w59,w68,w88,w100,w109,w122],[4,45,48,6,18,1,20,9,8,11,10,202,42,796,347,799,793,798,631])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := rfl
noncomputable def stop_G7x23 : List StP := [([w25,w48,w68,w77,w84,w100,w109,w122],[7,10,3,5,16,9,1,2,26,18,105,22,4,104,34,28,91,36,318,290,319,320]),([w2,w48,w68,w84,w100,w109,w122],[2,11,22,26,5,9,13,18,12,3,29,73,7,10,163,61,6,46,325,287,286,328,329]),([w48,w68,w77,w89,w100,w120,w122],[6,20,10,1,7,5,50,11,14,181,21,31,25,297,307,287,380,319,371,384,286,0]),([w22,w48,w68,w77,w100,w120,w122],[6,15,31,13,18,26,5,9,50,7,21,246,8,289,312,295,311,371,409,0]),([w48,w62,w68,w77,w100,w120,w122],[5,14,3,15,4,6,50,2,34,21,1,11,8,295,319,361,287,311,292,359,463,0]),([w33,w48,w68,w77,w100,w120,w122],[15,34,31,1,5,4,22,26,9,6,2,13,21,18,37,8,312,297,470,469]),([w48,w68,w77,0xfaaaf000faaaf000,w100,w109,w122],[22,10,9,8,11,25,6,15,166,3,325,290,287,282,285,330]),([w48,w68,w77,w100,w118,w122],[2,10,8,20,18,9,4,22,15,26,25,3,21,6,11,361,287,372,359,290,509,510,331,0]),([w25,w48,w68,w77,w100,w120,w122],[9,5,14,31,1,4,15,3,19,26,18,50,11,56,53,21,8,319,287,361,286,290,293,296,311,359,544,0]),([w2,w48,w68,w100,w120,w122],[9,22,4,5,2,18,26,13,87,6,12,50,19,137,8,10,363,362,297,311,531,485,0]),([w4,w48,w68,w77,w100,w120,w122],[7,53,3,4,14,6,43,10,2,11,26,18,1,33,21,50,15,8,96,359,319,292,290,296,293,564,0]),([w2,w48,w68,w100,w109,w120,w122],[9,22,18,2,26,13,6,4,14,5,19,45,40,12,8,10,61,29,347,531,287,311,559,497,0]),([w59,w62,w77,w89,w100,w109,w120,w122],[4,10,6,7,17,5,2,86,20,189,237,9,37,222,125,27,84,38,3,68,616,288,421,377,599,0]),([w8,w59,w68,w77,w89,w100,w109,w122],[4,10,1,23,7,5,25,20,48,13,24,22,3,148,38,9,28,8,50,609,603,376,623,626,627,0]),([w59,w68,w87,w100,w109,w120,w122],[5,7,14,40,24,17,4,1,15,2,6,16,116,31,93,3,29,319,692,661,694,693,695,0]),([w59,w68,w77,w87,w100,w109,w120,w122],[7,4,1,10,2,6,17,5,16,65,28,27,24,93,3,68,288,611,286,372,390,696,0]),([w59,w68,w77,w100,w109,w120,w128],[102,5,6,27,17,15,20,4,45,59,8,319,608,710,288,706,0]),([w59,w62,w77,w100,w108,w122],[35,49,103,109,4,3,7,17,5,16,6,37,421,741,754,755,0]),([w2,w59,w62,w68,w100,w109,w120,w122],[4,66,5,27,12,2,6,18,29,57,86,196,8,10,20,76,122,9,1,74,235,232,3,347,694,421,328,531,662,0]),([w25,w59,w68,w77,w100,w108,w122],[19,49,5,7,23,56,4,35,11,14,45,22,16,17,318,741,843,622,653,0]),([w59,w68,w77,w97,w109,w120,w122],[14,10,47,1,27,17,6,2,4,18,45,59,16,31,8,13,3,319,851,711,304,712,852,492,605,0]),([w59,w68,w77,w97,w109,0xffffff00ffffcc00,w122],[8,10,14,47,44,3,2,4,64,18,43,25,12,16,15,97,1,23,319,860,304,709,861,852,703,0]),([w59,w64,w68,w77,w109,w120,w122],[9,5,1,27,17,6,15,13,86,8,643,319,933,304,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := rfl
noncomputable def stop_G7x24 : List StP := [([w45,w68,w77,w100,w109,w122],[143,27,13,81,20,3,12,224,1,185,16,14,21,15,11,387,306,359,479,0]),([w1,w48,w68,w77,w100,w120,w122],[6,20,10,31,5,1,26,34,9,15,19,13,21,18,167,8,297,312,508,507]),([w59,w68,w77,w100,w109,w120,w124],[54,16,15,17,5,6,7,49,46,39,381,643,650,649,0]),([w2,w59,w68,w100,w109,w120,w129],[4,13,27,46,5,18,6,194,210,40,14,67,168,8,108,9,497,648,850,485,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := rfl
noncomputable def stop_G7x25 : List StP := [([w17,w48,w68,w77,w100,w122],[26,18,13,90,12,120,2,3,1,4,21,11,16,14,387,359,372,440,319]),([w37,w48,w68,w77,w100,w120,w122],[50,15,6,13,18,26,7,1,11,9,21,272,25,5,289,517,361,307,0]),([w7,w48,w68,w77,w100,w120,w122],[7,1,34,2,6,31,13,11,4,14,5,134,3,10,26,124,50,53,12,130,359,565,311,286,557,0]),([w7,w59,w68,w100,w109,w120,w131],[9,22,5,20,10,2,12,33,66,6,45,4,15,32,14,182,29,67,11,475,694,326,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x25_ok : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := rfl
noncomputable def stop_G7x26 : List StP := [([w48,w60,w68,w77,w100,w109,w122],[1,10,7,8,2,3,18,25,15,43,4,21,11,325,290,340,291,285,318]),([w25,w48,w60,w68,w77,w100,w109,w122],[7,10,3,2,5,14,26,1,8,94,9,18,105,13,21,28,58,319,318,290]),([w8,w48,w68,w77,w100,w122],[7,10,41,8,19,5,30,1,11,3,34,25,15,43,21,24,22,2,361,372,290,481,301,312,524,338,339,0]),([w25,0xaaaa0a00aaaa0a00,w68,w77,w100,w109,w122],[5,109,14,118,7,15,8,4,16,25,22,94,325,319,318,732,372]),([w2,w8,w59,w68,w100,w109,w122],[4,9,1,5,8,14,43,23,2,12,18,19,67,35,25,82,24,40,32,29,22,3,531,641,879,878,529,0]),([w25,0xaaaaa0aaaaaaa0aa,w68,w77,w100,w109,w122],[17,2,3,10,4,35,14,9,5,7,25,15,22,16,325,318,626,893,304]),([w59,w68,w100,w104,w109,w122,w131],[2,54,19,23,105,6,20,67,82,49,4,22,14,29,15,5,327,935,869,954,896,0]),([w59,w68,w77,w100,w104,w109,w122,w131],[9,4,1,23,16,17,7,22,10,65,2,28,12,131,40,97,62,5,607,605,896,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x26_ok : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := rfl
noncomputable def stop_G7x27 : List StP := [([w48,w68,w77,w100,w104,w122],[2,10,41,18,7,1,6,105,3,11,19,30,34,361,286,387,312,576,415,489,0]),([w59,w68,w77,w89,w100,w109,w113,w122],[20,1,10,3,7,25,5,13,4,11,45,70,148,21,38,9,28,8,23,319,623,376,624,625,610,0]),([w59,w62,w68,w77,w109,w113,w122],[4,1,15,16,43,25,5,2,3,77,118,37,142,23,460,456,609,715,0]),([w59,w68,w77,w100,w109,w119,w122],[13,169,5,9,17,20,35,6,47,1,100,45,64,3,387,811,853,653,626,600,0]),([w23,w59,w68,w77,w100,w109,w122,w125],[4,9,5,8,14,23,1,6,19,63,12,2,48,43,3,55,38,31,93,10,878,879,0]),([w23,w25,w59,w68,w100,w109,w122,w131],[4,9,14,32,8,23,19,12,1,2,3,22,123,111,93,85,58,157,31,5,881,833,513,880,0]),([w2,w59,w68,w100,w109,w113,w122],[7,1,8,4,5,14,2,43,12,3,18,35,19,118,82,11,25,40,32,29,23,531,669,883,890,0]),([w8,w59,w68,w77,w100,w109,w122,w131],[4,7,1,23,10,2,13,20,48,9,12,22,3,73,144,28,66,240,32,8,62,5,605,607,570,323,641,0]),([w8,w59,w68,w77,w100,w109,w122,w125],[4,7,63,8,1,23,43,9,5,20,48,12,6,3,55,2,46,31,40,10,536,325,880,529,0]),([w8,w25,w59,w68,w100,w109,w122,w131],[4,7,32,8,14,23,9,1,2,12,3,13,67,131,40,71,93,85,58,157,31,5,325,881,550,475,879,0]),([w7,w59,w68,w77,w95,w100,w109,w122],[20,9,27,48,22,5,7,4,64,14,40,2,8,10,57,19,1,75,934,627,626,605,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x27_ok : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := rfl
noncomputable def stop_G7x28 : List StP := [([w48,0xaf000f00af000f00,w68,w77,w100,w109,w122],[2,11,10,26,4,9,14,5,25,1,3,15,44,18,325,287,353,291,340,285,335]),([w48,w68,w77,w93,w100,w109,w122],[9,14,40,95,4,15,1,25,11,19,57,21,319,318,287,566,372,282,285,313,315,0]),([w8,w59,w68,w77,w100,w109,w122,w129],[4,8,1,48,19,15,25,13,20,23,24,22,3,55,28,9,31,60,10,609,372,318,477,442,603,605,607,340,626,627,0]),([w25,w55,w68,w77,w100,w109,w122],[17,2,3,10,4,26,14,9,5,25,7,15,1,325,318,287,291,909])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x28_ok : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := rfl
noncomputable def stop_G7x29 : List StP := [([w40,w48,w68,w77,w100,w109,w122,w131],[13,11,12,10,1,3,2,20,158,15,29,4,9,81,73,41,32,8,62,5,290,313,314,306,281,0]),([w50,w68,w77,w100,w109,w122],[6,11,19,12,16,13,9,57,5,18,14,2,7,21,317,287,581,290,347,583,344,0]),([w48,w50,w68,w77,w100,w109,w122],[9,12,5,22,26,6,19,2,18,29,290,347,287,329,344,282,319,320]),([w51,w68,w77,w100,w109,w122],[8,11,6,104,19,20,7,10,18,27,4,16,15,325,595,400,571,319,0]),([w59,w62,w68,w77,w99,w109,w122],[12,14,11,1,6,2,10,22,16,37,97,153,28,17,18,319,790,788,789,0]),([w25,w59,w68,w77,w94,w109,w122],[14,48,19,3,5,8,56,70,35,49,6,16,77,52,1,91,17,319,615,702,599]),([w25,w58,w68,w77,w100,w109,w122],[2,18,26,94,19,4,48,5,3,14,15,7,25,22,16,17,318,920,537,291,919,921])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x29_ok : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := rfl
noncomputable def stop_G7x30 : List StP := [([w14,w48,w68,w73,w77,w100,w122],[26,18,2,13,15,158,12,21,3,1,41,36,19,43,300,302,290]),([w48,w68,w77,w100,w109,w122,w123],[19,26,13,6,20,2,45,11,40,4,14,21,3,39,314,327,313,372]),([w15,w59,w68,w77,w100,w109,w124],[13,7,35,4,42,22,18,46,31,381,608,657,399,656,0]),([w59,w68,w77,w100,w109,w116,w122,w131],[70,4,44,3,6,12,10,2,20,13,39,29,134,159,21,98,9,28,32,8,23,5,475,704,323,705,605]),([w2,w59,w66,w77,w100,w109,w129],[13,18,7,16,69,17,4,149,8,1,99,202,2,496,804,799,651]),([w59,w66,w77,w97,w109,w122],[13,45,69,20,12,2,11,17,16,37,47,4,14,3,18,152,503,755,805,806,712,0]),([w25,w54,w68,w77,w100,w109,w122],[14,2,11,10,59,5,16,19,7,22,8,318,615,816,817]),([w2,w53,w68,w77,w100,w109,w122],[4,3,17,7,1,16,18,12,5,19,13,6,10,82,799,822,286,821,687,372,590,531])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x30_ok : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := rfl
noncomputable def stop_G7x31 : List StP := [([w48,w68,w77,w100,w109,w126,w131],[2,1,18,12,7,13,3,221,11,269,220,4,29,6,325,359,327,368,0]),([w11,w59,w68,w69,w77,w109,w122],[29,9,14,5,1,8,3,44,23,28,36,319,620,672,641,304,0]),([w59,w68,w77,w87,w100,w109,w122,w132],[7,4,1,2,24,39,11,6,17,16,29,18,65,115,8,155,3,10,693,288,390,372,485]),([w21,w59,w65,w68,w77,w109,w122],[109,3,17,5,54,20,15,7,16,22,24,58,318,615,626,826,612,696]),([w25,w59,w65,w68,w77,w109,w122],[14,9,3,5,17,54,15,7,16,22,24,58,318,615,626,599,717]),([w39,w59,w68,w77,w100,w109,w122],[20,40,39,11,7,59,19,5,35,4,10,22,16,318,615,827,828,0]),([0x0f000f00ffff0f00,w59,w68,w77,w100,w109,w122],[2,63,13,15,40,7,20,48,3,4,25,16,1,14,17,318,883,460,609,922,924])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x31_ok : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := rfl
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G7x0) (BL stop_G7x1)) (BN (BL stop_G7x2) (BL stop_G7x3))) (BN (BN (BL stop_G7x4) (BL stop_G7x5)) (BN (BL stop_G7x6) (BL stop_G7x7)))) (BL stop_G7x8)) (BN (BL stop_G7x9) (BL stop_G7x10))) (BN (BN (BN (BN (BN (BL stop_G7x11) (BL stop_G7x12)) (BN (BL stop_G7x13) (BL stop_G7x14))) (BN (BN (BL stop_G7x15) (BL stop_G7x16)) (BL stop_G7x17))) (BN (BL stop_G7x18) (BN (BL stop_G7x19) (BL stop_G7x20)))) (BN (BN (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BN (BL stop_G7x23) (BL stop_G7x24))) (BN (BN (BL stop_G7x25) (BL stop_G7x26)) (BN (BL stop_G7x27) (BL stop_G7x28)))) (BN (BN (BL stop_G7x29) (BL stop_G7x30)) (BL stop_G7x31)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) (LL stop_B stop_W stop_I6 stop_G7x8_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok))) (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x11_ok) (LL stop_B stop_W stop_I6 stop_G7x12_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok)) (LL stop_B stop_W stop_I6 stop_G7x17_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok)))) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x23_ok) (LL stop_B stop_W stop_I6 stop_G7x24_ok))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x25_ok) (LL stop_B stop_W stop_I6 stop_G7x26_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x27_ok) (LL stop_B stop_W stop_I6 stop_G7x28_ok)))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x29_ok) (LL stop_B stop_W stop_I6 stop_G7x30_ok)) (LL stop_B stop_W stop_I6 stop_G7x31_ok)))))
noncomputable def stop_G8x0 : List StP := [([w48,w68,w77,w90,w100,w122],[19,26,18,7,41,3,15,1,6,11,30,25,12,34,53,36,286,320,299,387,577,0]),([w14,w48,w68,w77,w100,w109,w122],[2,26,18,44,15,20,24,43,4,7,19,12,16,300,372,381,357,387,395,476,286,0]),([0x0000fcfc0000fcfc,w59,w68,w77,w100,w109,w122],[27,13,39,4,2,7,5,1,16,11,48,24,14,387,617,372,637,636,281,638,319]),([w14,w59,w62,w68,w77,w109,w122],[4,24,23,15,77,13,2,5,16,17,8,44,43,12,133,3,36,381,300,753,456,416,785,600,0]),([0x0f0f0c0c0f0f0c0c,w59,w68,w77,w100,w109,w122],[16,17,18,7,19,33,3,54,25,8,14,100,643,381]),([w28,w59,w68,w77,w100,w109,w122],[7,1,16,17,3,10,8,13,19,5,6,27,80,39,608,500,609,751,387,372,397,0]),([w7,w59,w68,w77,w100,w109,w122],[7,1,27,11,4,17,2,12,13,10,608,346,656,662,942,347,372,0]),([w2,w14,w59,w68,w77,w100,w109,w122],[7,44,5,16,23,12,17,4,10,2,1,18,29,46,476,974,781,855,300,372,599,619,775,651,688,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := rfl
noncomputable def stop_G8x1 : List StP := [([w48,w68,w77,w100,w109,w122,w131],[9,1,16,11,12,10,19,13,6,4,7,2,14,29,3,21,15,33,39,5,289,325,315,327,313,303,287,570,282,372,0]),([w14,w48,w68,w77,w100,w122],[2,8,10,41,7,11,18,3,30,36,24,26,15,43,34,19,12,1,357,300,325,372,299,286,0]),([w59,w68,w77,w100,w109,w122,w127],[4,8,3,9,17,13,47,6,15,27,69,601,605,374,599,286,372,0]),([w14,w59,w68,w77,w89,w100,w109,w122],[49,5,4,45,70,29,23,13,14,48,7,16,44,38,8,17,387,610,620,641,639,372,300,394,0]),([w14,w32,w59,w68,w77,w100,w109,w122],[16,33,17,25,15,24,2,9,1,7,8,23,113,476,620,670,675,300,372,304,0]),([w59,w68,w77,w100,w109,w122,w128],[16,17,12,27,2,23,4,6,3,56,10,608,617,428,709,603,286,372,0]),([w59,w62,w68,w77,w100,w109,w122,w131],[16,17,6,3,12,10,77,2,14,9,29,28,32,8,5,643,684,656,691,772,327,609,0]),([w59,w68,w77,w100,w109,w122,w130],[9,4,8,22,3,17,2,33,25,6,56,27,95,605,514,772,599,795,870,871,286,372,0]),([w59,w68,w75,w100,w109,w122,w131],[78,64,7,6,32,3,13,19,12,8,88,1,33,24,92,27,5,705,516,772,870,795,0]),([w59,w68,w77,w100,w109,w122,w125],[1,7,4,23,8,2,11,5,27,6,12,44,63,10,608,781,536,615,799,833,286,372,0]),([w25,w59,w68,w77,w100,w109,w122,w125],[4,7,23,8,1,2,11,27,25,44,10,732,608,536,833,799,615,318,319,0]),([w25,w59,w68,w100,w109,w122,w131],[14,11,19,23,4,2,12,8,32,7,27,1,88,44,92,5,833,772,550,615,795,705,881,599,0]),([w25,w59,w68,w77,w100,w109,w122,w131],[16,17,7,3,56,2,14,1,9,12,10,32,8,5,643,608,550,772,327,599,0]),([w2,w59,w68,w77,w90,w100,w109,w122],[19,54,63,16,7,6,17,12,14,4,23,10,29,13,347,896,781,955,497,973,952,651,688,0]),([w14,w52,w68,w77,w100,w109,w122],[2,35,49,23,20,44,17,7,19,5,43,4,12,16,36,300,387,299,372,360,958,381,476,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := rfl
noncomputable def stop_G8x2 : List StP := [([w48,w68,w77,w100,w109,w122,w129],[26,13,19,20,11,12,15,1,6,4,16,21,47,3,10,387,315,430,286,359,287,320,0]),([w59,w68,w77,w100,w109,w122,w124],[4,8,7,1,3,29,17,19,6,27,13,608,601,397,286,617,372,0]),([w59,w62,w77,w100,w109,w122,w129],[4,8,3,17,28,2,19,6,47,27,16,9,12,115,709,443,603,609,715,381,444,726,0]),([w59,w68,w77,w82,w100,w109,w122],[47,49,17,54,5,9,16,3,27,14,6,40,643,286,716,0]),([w25,w59,w68,w77,w100,w109,w122,w129],[4,23,25,3,15,47,27,14,19,1,44,608,601,831,833,444,319,622,732,318,0]),([w59,w68,w77,0xf0f0f0f0fffff0f0,w100,w109,w122],[54,2,26,4,39,17,7,5,11,14,6,15,40,608,286,631,381,600,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := rfl
noncomputable def stop_G8x3 : List StP := [([w43,w48,w68,w77,w100,w109,w122],[2,26,10,13,18,24,33,3,20,7,15,4,16,30,94,325,286,299,304,320,287,288,0]),([w57,w68,w77,w100,w109,w122],[19,13,138,12,11,17,169,5,20,1,16,14,7,6,286,829,609,608,721,0]),([w59,w68,w77,w100,w109,w122,0xfffffffffffff0f0],[9,1,12,10,27,11,2,22,20,14,17,8,33,3,5,608,341,372,656,281,600,0]),([w59,w68,w77,w100,w109,w122,0xffffffff0f0f0000],[4,17,35,109,11,54,2,14,18,24,3,485,608,656,286,947]),([w59,w68,w77,w90,w100,w109,w122,w131],[19,54,20,95,2,82,23,6,17,4,7,14,29,22,16,15,13,327,772,955,896,705,952,953,605,916,684,0]),([w52,w68,w77,w100,w109,w122],[2,13,35,49,23,17,20,25,15,5,4,7,6,19,12,16,1,286,320,299,304,958,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := rfl
noncomputable def stop_G8x4 : List StP := [([w48,w61,w68,w77,w100,w109,w122],[15,184,1,18,3,8,9,26,13,11,19,21,7,25,38,6,12,299,287,288,375,286,359,369,372,0]),([w48,w68,w77,w89,w100,w109,w122],[18,6,20,11,1,7,45,29,16,13,33,14,21,38,8,387,303,287,378,282,0]),([w22,w48,w68,w77,w100,w109,w122],[13,26,18,4,3,15,7,16,12,25,1,11,21,113,6,47,381,299,287,315,289,376,0]),([w32,w48,w68,w77,w100,w109,w122],[18,16,33,11,45,9,2,13,24,7,8,14,21,113,387,303,287,320,286,0]),([w48,w62,w68,w77,w100,w109,w122],[26,18,2,4,11,3,15,16,24,6,12,21,1,381,320,441,281,287,315,0]),([w33,w48,w68,w77,w100,w109,w122],[26,18,4,3,10,13,9,6,2,16,1,21,37,387,299,303,0]),([w48,w68,w75,w77,w100,w109,w122],[7,33,19,18,78,6,8,13,11,26,15,25,1,287,320,289,299,389,359,286,285,372,315,0]),([w25,w48,w68,w77,w100,w109,w122],[7,10,19,4,3,8,14,5,1,11,26,56,16,18,25,15,2,21,320,517,325,287,318,282,285,372,543,286,0]),([w2,w48,w68,w77,w100,w109,w122],[7,1,2,16,13,5,12,18,14,6,11,10,46,287,315,325,303,590,286,347,476,282,372,0]),([w4,w48,w68,w77,w100,w109,w122],[2,26,11,4,10,24,6,7,56,18,15,16,21,96,325,303,299,571,319,281,287,372,596,0]),([w59,w62,w77,w89,w100,w109,w122],[20,11,29,6,86,10,7,47,17,5,16,2,9,39,617,377,603,610,611,381,0]),([w25,w59,w68,w77,w89,w100,w109,w122],[14,11,17,15,16,5,25,45,7,1,44,39,615,601,621,599,384,318,319,0]),([w59,w68,w77,w86,w100,w109,w122],[20,11,8,10,17,3,2,78,7,6,5,33,28,617,610,388,319,387,372,634,0]),([w59,w68,w69,w77,w109,w122],[20,6,11,8,10,17,9,2,24,13,14,28,5,27,39,617,410,599,387,0]),([w59,w68,w69,w77,w100,w109,w122],[20,11,17,8,10,2,14,5,9,28,617,670,410,599,319,387,372,0]),([w31,w68,w77,w100,w109,w122],[2,35,49,23,20,17,5,1,77,7,12,4,16,3,28,286,676,603,678,0]),([w59,w68,w77,w87,w100,w109,w122],[20,10,17,2,24,5,7,11,6,16,15,44,39,47,29,610,390,643,381,372,693,605,0]),([w59,w68,w77,w100,w109,w128],[20,8,17,2,15,23,24,4,102,27,5,39,16,153,3,125,709,428,603,608,381,0]),([w25,w59,w62,w68,w77,w109,w122],[3,15,17,25,1,6,5,2,56,14,4,74,16,91,614,756,319,643,600,599,460,0]),([w2,w59,w62,w68,w77,w100,w109,w122],[20,11,12,6,17,3,2,10,5,29,18,617,611,688,776,781,381,319,476,347,605,0]),([w59,w68,w77,w97,w109,w122],[20,11,12,6,47,17,27,10,1,18,13,16,14,715,502,609,608,387,0]),([w59,w68,w77,w97,w100,w109,w122],[4,25,3,17,15,2,12,47,18,14,16,601,502,608,319,387,372,609,863,715,0]),([w25,w59,w68,w70,w77,w100,w109,w122],[17,15,16,3,22,8,35,49,7,517,732,615,601,599,0]),([0x0300030003000300,w25,w59,w68,w77,w100,w109,w122],[14,11,5,17,16,15,9,7,22,319,615,601,873,0]),([w0,w59,w68,w77,w100,w109,w122],[7,3,1,17,8,4,2,18,9,15,24,22,5,6,27,44,608,901,772,615,795,286,372,0]),([w0,w25,w59,w68,w77,w100,w109,w122],[9,14,33,23,8,3,7,1,25,15,17,18,4,5,6,16,319,901,833,772,906,615,795,705,605,0]),([w2,w25,w59,w68,w100,w109,w122],[4,9,3,18,2,8,12,23,14,11,27,24,38,136,1,32,5,46,551,781,833,599,615,799,732,763,0]),([w14,w59,w68,w77,w100,w109,w122,w131],[4,2,7,10,12,44,23,16,17,13,33,29,15,5,855,772,592,475,705,327,605,684,916,300,775,619,641,0]),([w59,w68,w77,w98,w100,w109,w122],[16,11,8,2,17,18,7,15,14,22,27,1,13,643,772,541,372,286,0]),([0xaaaaaaaa0a0a0a0a,w68,w77,w100,w109,w122],[2,13,82,110,11,25,7,15,17,20,6,14,286,963,599,962,288]),([w59,w68,w77,w96,w100,w109,w122],[20,2,17,3,8,10,9,14,15,1,38,44,781,586,833,599,319,615,799,286,372,0]),([w56,w68,w77,w100,w109,w122],[2,35,39,4,23,25,17,16,1,77,7,15,5,3,286,978,979,646,977]),([w4,w56,w68,w77,w100,w109,w122],[17,2,35,4,7,6,56,23,10,27,18,96,325,608,977,646,596,647]),([w59,w68,w77,0xf0f0f0f0fff0fff0,w100,w109,w122],[1,17,16,7,2,10,18,24,3,40,4,65,6,8,44,325,608,980,981,540])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := rfl
noncomputable def stop_G8x5 : List StP := [([w1,w48,w68,w77,w100,w109,w122],[26,18,13,10,20,9,1,11,15,19,16,21,167,381,303,299,0]),([w59,w68,w77,w100,w109,w124],[4,15,8,3,7,1,46,17,42,39,27,5,16,72,13,601,397,608,381,0]),([w2,w59,w68,w77,w100,w109,w129],[1,11,5,12,15,17,18,46,20,69,13,28,8,72,9,80,648,651,498,748,603,497,0]),([w14,w59,w68,w77,w100,w109,w122,w129],[35,4,69,23,12,16,17,19,44,13,387,601,855,300,854,372,648,605,453,641,0]),([0x0000ffff0000f0f0,w59,w68,w77,w100,w109,w122],[16,6,12,7,10,45,3,11,14,2,28,23,33,643,372,342,281,600,0]),([w29,w59,w68,w77,w100,w109,w122],[16,17,2,7,10,18,1,134,8,14,6,24,4,27,485,608,988,948,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := rfl
noncomputable def stop_G8x6 : List StP := [([w59,w68,w77,w100,w109,w115,w122],[8,10,9,6,1,19,20,4,59,38,12,601,372,602,599,604,281,605,0]),([w59,w68,w77,w100,w109,w122,0xffffffffcccc0000],[35,109,4,12,1,17,11,6,608,286,601,617,801]),([w59,w68,w77,w100,w109,w122,0xffffffff0000cccc],[70,4,35,13,227,12,2,11,31,89,3,387,608,601,803]),([w55,w68,w77,w100,w109,w120,w122],[2,13,49,26,6,5,114,20,1,19,9,4,286,372,387,910,381,316,287,319,911,0]),([w59,w67,w68,w77,w100,w109,w120,w122],[4,15,45,22,59,16,9,5,54,6,31,8,11,650,372,553,811,608,288,286,930,797,698,932,0]),([w59,w68,w77,w95,w100,w109,w120,w122],[9,5,14,17,40,19,22,49,64,7,6,33,16,31,8,1,23,517,332,627,934,372,896,333,608,0]),([w58,w68,w77,w100,w109,w122,w132],[4,26,2,13,9,11,24,17,14,39,155,3,10,485,608,656,365])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := rfl
noncomputable def stop_G8x7 : List StP := [([w42,w48,w68,w77,w100,w109,w122],[7,1,10,2,3,20,26,6,4,11,15,13,19,16,21,286,287,351,304,288,358,316,359,0]),([w59,w68,w77,w100,w109,w120,w122,w129],[54,47,4,26,6,69,17,14,64,59,40,10,387,608,662,847,372,286,709,627,603,319,0]),([w17,w59,w68,w77,w100,w109,w122],[18,13,35,2,4,12,95,70,1,9,90,387,608,372,478,846,319,281,865,0]),([w8,w59,w68,w77,w100,w109,w122],[9,5,8,1,15,4,7,16,23,17,25,19,43,24,22,3,2,372,340,627,650,879,641,281,609,339,605,0]),([w59,w68,w100,w109,w120,w122,w131],[20,6,19,13,9,12,66,27,10,2,15,31,5,662,322,631,869,705,327,475,694,599,0]),([w59,w68,w77,w100,w109,w120,w122,w131],[16,6,17,9,13,19,1,7,64,10,2,12,92,27,5,643,608,322,869,327,599,0]),([w12,w59,w68,w100,w109,w122,w131],[20,6,11,9,12,19,92,23,33,27,13,7,1,66,8,2,5,643,321,886,327,322,475,0]),([w59,w68,w77,w100,w104,w109,w122],[2,49,23,20,7,5,1,6,105,16,48,19,4,286,627,387,650,935,605,896,489,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := rfl
noncomputable def stop_G8x8 : List StP := [([w12,w48,w68,w77,w100,w109,w122],[7,1,39,2,16,6,15,27,11,4,13,3,19,21,45,286,287,566,319,567,316,359,285,282,372,0]),([w25,w27,w59,w68,w77,w100,w109,w122],[2,18,4,19,56,35,17,5,14,15,16,25,27,59,318,599,640,915,608,460,518,913,732,614,622,0]),([0x0f00ff000f00ff00,w59,w68,w77,w100,w109,w122],[2,49,35,4,19,17,14,3,33,24,44,15,12,286,928,599,806,608,929,381,609]),([w59,w68,w76,w77,w100,w109,w122],[2,35,49,23,64,20,78,7,19,5,4,13,12,43,300,387,381,946,641,340,605,0]),([w4,w27,w59,w68,w77,w100,w109,w122],[2,43,35,4,24,18,9,17,16,15,1,27,6,59,571,608,640,325,554,698,913,938,937,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := rfl
noncomputable def stop_G8x9 : List StP := [([w48,w68,w77,w100,w109,w122,w126],[2,26,13,18,1,25,11,20,7,6,16,124,46,12,325,286,303,288,304,287,0]),([w48,w68,w77,w100,w109,w117,w122],[26,18,13,20,15,1,16,21,6,98,9,11,381,303,472,372,319,305]),([w59,w68,w77,w100,w109,w116,w122],[13,70,27,20,39,19,3,5,4,16,12,44,118,6,98,9,23,381,702,372,703,701,281,476,0]),([w25,w59,w68,w77,w100,w109,w117,w122],[5,8,14,23,3,19,70,24,10,1,98,9,11,643,319,818,381,702,0]),([w59,w68,w77,w94,w100,w109,w122],[20,48,15,35,14,24,17,5,16,6,3,95,381,617,702,599,0]),([w10,w59,w68,w77,w100,w109,w122,w131],[16,17,6,29,15,1,9,70,2,11,32,8,5,643,795,809,475,605,286,0]),([w59,w68,w77,w99,w100,w109,w122],[19,20,23,10,35,1,25,40,18,14,11,7,16,2,15,22,17,13,485,666,790,667,599,0]),([w59,w68,w77,0xff00ff000000ff00,w100,w109,w122],[2,35,49,11,23,20,14,25,44,7,15,17,5,16,13,300,855,381,620,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := rfl
noncomputable def stop_G8x10 : List StP := [([w40,w48,w68,w77,w100,w109,w122],[25,13,15,18,3,2,1,20,26,158,12,4,11,16,41,6,299,286,304,306,0]),([w2,w59,w66,w68,w77,w100,w109,w122],[4,13,7,17,1,82,6,11,10,20,2,3,98,799,347,797,802,810,605,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := rfl
noncomputable def stop_G8x11 : List StP := [([w59,w68,w77,w100,w109,w114,w122],[49,27,13,9,20,17,2,24,5,148,14,64,387,617,599,372,674,281,0]),([w6,w25,w59,w68,w77,w100,w109,w122],[2,4,44,9,27,14,48,10,134,5,25,3,39,55,15,68,318,608,927,460,926,732,626,622,614,0]),([w59,w68,w77,w100,w110,w122],[20,6,19,54,12,17,3,50,9,68,110,2,89,662,344,599,813,631,372,0]),([w59,w68,w77,w100,w109,w110,w122],[9,110,6,12,69,20,45,2,19,372,344,631,599,813,662,281,319,603,0]),([w59,w68,w77,w100,0xffff00000f0f0000,w122],[2,13,18,35,7,17,24,3,6,15,20,4,286,885,599,972,381,948]),([w59,w68,w77,w100,w109,w111,w122],[8,10,6,9,44,3,25,20,7,15,18,16,23,372,982,983,987,657,671,281,603,609,599,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := rfl
noncomputable def stop_G8x12 : List StP := [([w48,w68,w73,w77,w100,w109,w122],[26,18,6,12,2,13,33,11,4,1,158,20,184,21,15,303,286,283,288,289,0]),([w59,w66,w77,w100,w109,w122,w129],[13,45,4,69,35,11,16,109,17,19,1,47,2,12,7,444,601,802,609,0]),([w59,w65,w68,w77,w100,w109,w122],[20,48,35,10,3,2,14,17,5,16,7,28,300,617,643,785,281,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := rfl
noncomputable def stop_G8x13 : List StP := [([w27,w48,w68,w77,w100,w122],[2,13,18,8,34,4,7,15,6,24,3,11,1,19,12,31,286,393,287,387,381,548,316,0]),([w59,w68,w77,w88,w100,w109,w122],[49,59,109,5,20,45,1,6,47,16,11,39,286,601,643,605,693,0]),([w59,w68,w77,0xf0f0fcfcf0f0fcfc,w100,w109,w122],[4,59,138,49,11,6,5,16,29,7,1,2,39,387,601,643,605]),([w25,w59,w68,w77,w80,w100,w109,w122],[7,10,16,4,8,19,3,1,44,118,49,11,15,24,22,35,25,58,23,732,319,338,286,0]),([w59,w68,w77,w95,w100,w109,w122],[20,10,2,8,23,7,17,22,15,5,25,6,19,33,4,16,14,627,332,489,806,934,333,372,896,650,609,605,0]),([w27,w59,w68,w77,w100,w109,w122,w131],[19,16,13,6,17,12,4,2,29,1,10,14,59,32,8,64,5,327,705,608,684,916,322,772,0]),([w59,w68,w77,w79,w100,w109,w122],[2,18,20,1,23,172,64,15,43,12,16,4,7,19,8,300,875,892,641,609,340,605,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := rfl
noncomputable def stop_G8x14 : List StP := [([w48,w68,w77,w84,w100,w109,w122],[2,13,18,26,6,15,5,11,9,16,1,7,19,184,78,286,325,304,288,287,316,290,317,0]),([w48,w68,w77,w100,w120,w122],[9,1,10,6,20,31,19,5,11,4,3,26,13,50,2,34,18,7,15,361,362,286,311,372,316,0]),([w48,w68,w77,w100,w109,w120,w122],[2,13,18,26,6,15,7,20,5,1,9,4,19,16,34,286,372,361,387,381,287,319,311,355,0]),([w59,w68,w77,w89,w100,w109,w120,w122],[49,6,20,5,54,7,17,64,45,163,27,387,631,599,616,603,385,319,286,372,0]),([w22,w59,w68,w77,w100,w109,w120,w122],[16,17,15,54,5,22,9,45,7,265,643,381,650,660,662,0]),([w59,w62,w68,w77,w100,w109,w120,w122],[5,14,40,17,2,6,15,4,16,1,86,59,31,8,3,319,765,661,627,711,286,599,372,288,608,662,609,611,463,656,0]),([w33,w59,w68,w77,w100,w109,w120,w122],[17,14,15,16,5,9,6,1,37,22,31,8,3,319,650,631,462,304,792,471,0]),([w59,w68,w77,w100,w108,w122],[19,13,35,11,49,17,5,1,20,24,16,14,7,6,286,802,609,608,741,0]),([w59,w68,w77,w100,w109,w118,w122],[9,8,22,10,6,15,20,64,25,19,372,330,627,599,643,281,603,605,0]),([w23,w25,w59,w68,w77,w100,w109,w122],[63,19,14,7,27,44,10,23,16,17,4,3,22,2,806,318,640,627,608,833,880,0]),([w8,w25,w59,w68,w77,w100,w109,w122],[9,5,14,8,23,15,1,64,7,4,3,13,16,19,319,518,806,627,640,608,833,372,879,0]),([w25,w59,w68,w77,w100,w109,w120,w122],[9,5,14,17,27,1,15,4,45,19,59,8,319,907,599,627,912,286,608,661,791,372,614,622,0]),([w2,w59,w68,w100,w109,w120,w122],[4,9,22,66,2,12,5,13,27,18,6,7,1,10,20,46,328,662,599,631,878,485,531,286,0]),([w4,w59,w68,w77,w100,w109,w120,w122],[9,40,6,56,10,17,45,4,1,33,20,59,15,8,18,96,319,608,936,325,286,791,661,372,937,938,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := rfl
noncomputable def stop_G8x15 : List StP := [([w1,w59,w68,w77,w100,w109,w120,w122],[20,13,39,5,26,6,9,1,15,19,167,3,381,631,650,866,867,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x15_ok : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := rfl
noncomputable def stop_G8x16 : List StP := [([w12,w59,w62,w68,w77,w100,w109,w122],[10,11,40,6,2,3,8,17,20,9,23,86,28,139,5,643,319,769,288,609,600,286,608,0]),([w17,w59,w68,w77,w100,w122],[20,6,12,11,90,8,13,68,103,17,1,4,16,161,803,478,387,846,655,372,608,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x16_ok : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := rfl
noncomputable def stop_G8x17 : List StP := [([w59,w68,w77,w100,w109,0xffff0c0cffff0c0c,w122],[45,15,16,6,12,39,13,7,3,2,643,601,642,372,281]),([w59,w68,w77,w100,w109,w113,w122],[8,1,10,7,19,3,20,5,4,25,11,15,43,16,2,23,372,338,624,669,882,883,281,609,605,0]),([w25,w59,w68,w77,w100,w109,w113,w122],[10,7,16,4,8,19,3,1,44,11,15,40,13,25,58,23,732,319,338,882,372,891,622,833,608,0]),([w55,w68,w77,w100,w109,w122],[26,2,13,49,3,17,114,5,24,20,6,15,4,1,19,12,16,14,286,325,287,304,288,0]),([w37,w59,w68,w77,w100,w109,w120,w122],[17,45,6,15,54,5,7,9,25,13,517,643,930,627,553,372,304,0]),([w7,w59,w68,w77,w100,w109,w120,w122],[9,22,16,2,27,17,54,5,45,6,4,10,59,12,565,608,346,662,942,286,932,631,0]),([0xaaaa0a0aaaaa0a0a,w68,w77,w100,w109,w122],[26,2,13,110,15,3,6,20,19,24,11,4,23,12,286,599,943,288,304,944,608]),([w59,w68,w77,w93,w100,w109,w122],[20,10,2,8,17,9,3,5,1,15,4,14,25,624,352,599,806,608,372,923,603,609,318,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x17_ok : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := rfl
noncomputable def stop_G8x18 : List StP := [([w59,w66,w68,w77,w100,w109,w122,w131],[16,69,17,9,4,1,13,7,12,11,2,6,32,8,5,643,327,795,605,0]),([w58,w68,w77,w100,w109,w122],[2,26,13,18,7,15,4,24,3,17,6,16,1,12,33,14,286,608,303,288,920,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x18_ok : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := rfl
noncomputable def stop_G8x19 : List StP := [([w54,w68,w77,w100,w109,w122],[20,6,11,12,59,9,138,54,10,5,2,16,14,169,7,286,617,643,816,0]),([w53,w68,w77,w100,w109,w122],[2,35,48,49,20,7,3,5,1,6,19,17,12,4,16,601,286,821,0]),([w59,w68,w77,w100,w109,w122,0xfffffffff0f00000],[35,19,17,3,54,2,20,14,24,656,286,705]),([w59,w68,w77,w100,w109,w122,w123],[16,17,27,6,19,3,13,12,9,14,2,39,656,705,354,327,372,0]),([w59,w68,w77,w100,w109,w122,0xffffffffff000000],[54,2,35,23,4,12,11,25,20,95,6,31,608,286,666,667,790,955]),([w59,w68,w77,w100,w109,w122,0xffffffff0000ff00],[44,2,4,35,23,11,14,33,25,6,31,5,10,300,608,975,620,855]),([0x000000000000ff00,w59,w68,w77,w100,w109,w122],[7,44,24,10,6,11,12,4,1,3,33,20,23,15,608,976,372,666,281,609,603])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x19_ok : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := rfl
noncomputable def stop_G8x20 : List StP := [([w48,w68,w77,w100,w109,w122,w132],[19,26,13,39,24,20,6,11,18,2,1,7,16,124,69,176,485,372,303,381,598,319,597]),([w22,w59,w68,w77,w100,w109,w122,w132],[54,17,134,4,35,7,12,14,22,25,39,3,381,608,667,485,663]),([w59,w62,w68,w77,w100,w109,w122,w132],[24,6,14,11,2,39,227,18,17,16,9,115,10,319,617,787,665,605,485,666,288,664,611,0]),([w59,w65,w68,w77,w109,w122],[20,6,48,12,54,9,35,3,10,17,5,16,2,7,28,286,617,643,785,300,0]),([w25,w59,w68,w77,w100,w109,w122,w132],[7,1,8,11,48,39,14,9,63,4,24,25,134,69,155,3,10,319,608,917,485,665,918,666,614,622,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x20_ok : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := rfl
noncomputable def stop_G8x21 : List StP := [([w10,w48,w68,w77,w100,w109,w122],[26,18,13,4,10,6,16,11,12,9,1,3,70,41,90,387,299,473,284,372,476,0]),([w36,w59,w62,w77,w100,w109,w122],[27,20,39,24,3,164,2,109,16,5,70,6,7,421,617,717,603,0]),([w2,w10,w59,w68,w77,w100,w109,w122],[1,29,11,70,6,10,9,3,5,90,46,66,476,799,823,803,387,372,605,0]),([w25,w36,w59,w68,w77,w100,w109,w122],[39,16,7,5,59,3,14,9,27,2,11,90,28,643,318,717,732,626,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x21_ok : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := rfl
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BL stop_G8x0) (BN (BL stop_G8x1) (BL stop_G8x2))) (BN (BL stop_G8x3) (BN (BL stop_G8x4) (BL stop_G8x5)))) (BL [])) (BL stop_G8x6)) (BN (BN (BN (BL stop_G8x7) (BL stop_G8x8)) (BN (BN (BL stop_G8x9) (BL stop_G8x10)) (BN (BL stop_G8x11) (BL stop_G8x12)))) (BN (BN (BN (BL stop_G8x13) (BN (BL stop_G8x14) (BL stop_G8x15))) (BN (BL stop_G8x16) (BL stop_G8x17))) (BN (BN (BL stop_G8x18) (BL stop_G8x19)) (BN (BL stop_G8x20) (BL stop_G8x21))))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x1_ok) (LL stop_B stop_W stop_I7 stop_G8x2_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)))) levelEmpty) (LL stop_B stop_W stop_I7 stop_G8x6_ok)) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LL stop_B stop_W stop_I7 stop_G8x8_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x11_ok) (LL stop_B stop_W stop_I7 stop_G8x12_ok)))) (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x13_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x14_ok) (LL stop_B stop_W stop_I7 stop_G8x15_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x16_ok) (LL stop_B stop_W stop_I7 stop_G8x17_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x18_ok) (LL stop_B stop_W stop_I7 stop_G8x19_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x20_ok) (LL stop_B stop_W stop_I7 stop_G8x21_ok))))))
noncomputable def stop_G9x0 : List StP := [([w59,w68,w77,w100,w109,w122,w129],[8,6,11,17,20,12,19,15,1,27,13,16,47,69,10,609,477,607,709,608,387,599,600,286,0]),([w59,w68,w77,w100,w109,w122,w131],[9,1,3,17,12,10,19,16,6,13,7,29,2,4,15,39,5,570,643,607,772,605,599,617,603,286,0]),([w59,w68,w77,w90,w100,w109,w122],[19,40,95,20,1,7,6,23,4,17,5,16,14,12,13,286,600,387,601,955,609,599,0]),([w14,w59,w68,w77,w100,w109,w122],[4,2,8,10,44,23,17,7,5,24,16,15,19,12,43,1,300,360,600,372,601,855,609,599,286,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := rfl
noncomputable def stop_G9x1 : List StP := [([w48,w68,w77,w100,w109,w122],[9,8,1,10,20,11,2,13,18,26,6,24,4,3,15,16,7,19,12,21,286,320,315,280,0]),([w59,w61,w68,w77,w100,w109,w122],[184,59,15,1,3,9,8,2,39,7,25,38,27,12,13,601,599,369,606,608,286,0]),([w59,w68,w77,w89,w100,w109,w122],[20,6,11,29,10,17,7,45,5,1,47,13,16,38,8,39,617,376,599,610,387,603,286,0]),([w22,w59,w68,w77,w100,w109,w122],[4,3,15,17,8,1,7,13,5,16,6,47,27,12,39,9,25,113,601,408,643,607,381,599,376,286,0]),([w32,w59,w68,w77,w100,w109,w122],[16,17,6,10,3,9,25,2,24,13,7,8,15,113,45,39,617,599,418,670,600,286,387,0]),([w59,w62,w68,w77,w100,w109,w122],[3,24,15,17,4,2,6,27,5,16,12,39,1,603,425,600,715,381,599,286,607,0]),([w33,w59,w68,w77,w100,w109,w122],[16,17,15,8,3,1,27,5,13,4,9,6,2,37,39,601,617,427,643,387,0]),([w59,w68,w75,w77,w100,w109,w122],[78,7,64,33,22,23,19,8,6,15,39,3,25,1,27,13,599,389,600,643,601,608,609,286,607,0]),([w25,w59,w68,w77,w100,w109,w122],[4,7,23,10,19,8,11,5,14,1,17,25,15,27,56,39,16,2,600,543,601,833,599,609,286,0]),([w2,w59,w68,w77,w100,w109,w122],[7,1,3,17,5,12,2,4,6,14,13,18,10,46,599,590,607,617,781,603,286,0]),([w4,w59,w68,w77,w100,w109,w122],[4,2,8,23,6,10,56,16,17,7,18,24,3,15,27,12,325,608,596,600,617,601,599,286,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := rfl
noncomputable def stop_G9x2 : List StP := [([w1,w59,w68,w77,w100,w109,w122],[20,17,6,12,11,27,10,9,1,15,19,16,167,5,13,39,617,601,506,608,381,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := rfl
noncomputable def stop_G9x3 : List StP := [([w59,w66,w68,w77,w100,w109,w122],[45,69,4,13,16,9,11,5,6,17,12,1,2,3,7,98,286,601,802,599,0]),([w59,w68,w77,w100,w109,w117,w122],[6,12,20,59,3,10,70,27,15,2,1,13,16,98,5,11,617,284,702,286,372,643,599,305,0]),([w59,w68,0xf0f00000f0f00000,w77,w100,w109,w122],[70,44,39,16,6,4,3,8,15,2,11,19,23,65,25,27,17,31,12,286,599,928,643,609,603,381,607,608,0]),([w12,w59,w68,w77,w100,w109,w122],[7,1,10,3,27,2,6,11,20,15,23,19,17,45,139,599,355,643,624,372,286,609,603,316,607,608,0]),([w27,w59,w68,w77,w100,w109,w122],[2,13,18,35,16,17,7,15,4,6,24,1,19,12,27,59,139,286,640,599,885,387,381,603,609,316,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x3_ok : K true stop_T stop_t 8 stop_D8 stop_G9x3 = true := rfl
noncomputable def stop_G9x4 : List StP := [([w10,w59,w68,w77,w100,w109,w122],[25,15,4,48,13,70,1,17,5,39,2,16,27,12,3,11,6,90,19,601,305,803,286,372,599,284,0]),([w36,w59,w68,w77,w100,w109,w122],[20,27,39,6,54,3,59,9,5,16,24,2,11,7,90,28,617,286,717,599,600,643,0]),([w59,w68,w77,w100,w109,w120,w122],[9,1,10,6,27,17,19,5,20,7,45,2,59,15,4,16,31,13,39,316,372,627,286,662,599,603,609,0]),([w59,w68,w77,w100,w109,w122,w132],[9,8,1,6,11,39,19,17,20,12,7,18,2,69,16,155,365,656,485,666,617,372,286,608,603,599,0]),([w6,w59,w68,w77,w100,w109,w122],[2,13,27,49,20,11,7,5,12,6,15,17,4,1,16,39,68,286,617,608,927,381,603,599,365,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x4_ok : K true stop_T stop_t 8 stop_D8 stop_G9x4 = true := rfl
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BN (BL []) (BN (BL stop_G9x1) (BL stop_G9x2)))) (BL [])) (BL [])) (BN (BL stop_G9x3) (BL stop_G9x4)))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LN levelEmpty (LN (LL stop_B stop_W stop_I8 stop_G9x1_ok) (LL stop_B stop_W stop_I8 stop_G9x2_ok)))) levelEmpty) levelEmpty) (LN (LL stop_B stop_W stop_I8 stop_G9x3_ok) (LL stop_B stop_W stop_I8 stop_G9x4_ok)))
noncomputable def stop_G10x0 : List StP := [([w59,w68,w77,w100,w109,w122],[9,8,1,3,10,17,6,20,19,24,5,7,2,15,27,12,13,39,4,16,280,600,607,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := rfl
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (15948918636883198735 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xdd55f0ffcf07c30f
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
    let r0 : Row := ⟨0, by decide⟩
    let r1 : Row := ⟨4, by decide⟩
    let r2 : Row := ⟨36, by decide⟩
    let r3 : Row := ⟨53, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [1,5]⟩,⟨.or, [2,4]⟩,⟨.and, [1,3]⟩,⟨.and, [0,4]⟩,⟨.not, [9]⟩,⟨.and, [10,5]⟩,⟨.or, [11,8]⟩,⟨.and, [12,7]⟩,⟨.or, [9,3]⟩,⟨.and, [14,6]⟩,⟨.or, [2,15]⟩,⟨.not, [16]⟩,⟨.or, [13,17]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_127881__k13

theorem PEqualNP.Outside.V_meta_127881__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948918636883198735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948918636883198735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127881__k13.LB.upper, PEqualNP.Outside.V_meta_127881__k13.LB.lower⟩
