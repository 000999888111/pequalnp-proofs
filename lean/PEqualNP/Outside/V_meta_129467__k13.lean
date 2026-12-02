import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull requests #142272
   (grayboywilliams, V_meta_128109__k13.lean) and #141867 (b-chase, V_meta_127691__k13.lean). Namespace and row payload changed. -/

namespace PEqualNP.Outside.V_meta_129467__k13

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

theorem levelAppend {u T k} {l r : List StP}
    (hl : LevelNT u T k (.leaf l)) (hr : LevelNT u T k (.leaf r)) :
    LevelNT u T k (.leaf (l ++ r)) := by
  intro b p hp
  change p ∈ l ++ r at hp
  rcases List.mem_append.mp hp with h | h
  · exact hl b p h
  · exact hr b p h
abbrev LA {u T k l r} := @levelAppend u T k l r

def w0 : Nat := 0xff00ff00ff00ff00
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xaaaaaaaaaaaaaaaa
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xf0f0f0f000000000
def w7 : Nat := 0xf000f000f000f000
def w8 : Nat := 0xaaaa0000aaaa
def w9 : Nat := 0xf000f000f000f0
def w10 : Nat := 0xff00ff0000000000
def w11 : Nat := 0xf000f00ff00ff00
def w12 : Nat := 0x3030303030303030
def w13 : Nat := 0xcc00cc00cc00cc
def w14 : Nat := 0xccc0ccc0ccc0ccc
def w15 : Nat := 0xfff0fff0ff00ff00
def w16 : Nat := 0xff00ff00000000
def w17 : Nat := 0xf000f0f0f0f0f0
def w18 : Nat := 0xff000000ff000000
def w19 : Nat := 0xf000f00000000000
def w20 : Nat := 0xff000000ff0000
def w21 : Nat := 0xcc00cc00cc00cc00
def w22 : Nat := 0xff000000ff00
def w23 : Nat := 0xffffff00ffffff00
def w24 : Nat := 0xcccc0000cccc0000
def w25 : Nat := 0xffffaaaaffffaaaa
def w26 : Nat := 0xfcccfcccfcccfccc
def w27 : Nat := 0xc0c0c0c0c0c0c0c0
def w28 : Nat := 0xffff00000000
def w29 : Nat := 0xf000f000000000
def w30 : Nat := 0xf000f000f0f0f0f0
def w31 : Nat := 0xfff0fff00000000
def w32 : Nat := 0xf030f030f030f030
def w33 : Nat := 0xfcfcfcfcfcfcfcfc
def w34 : Nat := 0xc0c0c0c0c0c0c0c
def w35 : Nat := 0xaaa0aaa0aa00aa00
def w36 : Nat := 0x3030f0f03030f0f0
def w37 : Nat := 0xffccff00ffccff00
def w38 : Nat := 0x3300330033003300
def w39 : Nat := 0xf0f00000f0f00000
def w40 : Nat := 0xf0f00000f0f0000
def w41 : Nat := 0xf0f0f000f0f0f000
def w42 : Nat := 0xff0fff0f00000000
def w43 : Nat := 0xfff00000fff0000
def w44 : Nat := 0xcccccc00cccccc00
def w45 : Nat := 0xaaa0aaaaaaaaaaa
def w46 : Nat := 0xfffff000ffff0000
def w47 : Nat := 0xfffff000fffff000
def w48 : Nat := 0xfff0ff00fff0ff00
def w49 : Nat := 0xffccffccffccffcc
def w50 : Nat := 0xf0f0f0f0
def w51 : Nat := 0xf000f000f000f00
def w52 : Nat := 0x5500550055005500
def w53 : Nat := 0xfffff0f0ffff0000
def w54 : Nat := 0xff00ffffff00ff00
def w55 : Nat := 0xcccc0000cccc
def w56 : Nat := 0xf0f0f000f0f0f0
def w57 : Nat := 0xfff0f0f0fff0f0f0
def w58 : Nat := 0xccc0ccc0cc00cc00
def w59 : Nat := 0x2222aaaa2222aaaa
def w60 : Nat := 0xaa00aaaaaa00aaaa
def w61 : Nat := 0xf000f0f0f000f0f0
def w62 : Nat := 0xcccccccc00000000
def w63 : Nat := 0xff00ffff00000000
def w64 : Nat := 0xa0a0a0a0a0a0a0a
def w65 : Nat := 0x2222222222222222
def w66 : Nat := 0xaaa0aaa0aaa0aaa
def w67 : Nat := 0xfff0aaa0ff00aa00
def w68 : Nat := 0xf000f0f0f000f000
def w69 : Nat := 0x33cc33cc33cc33cc
def w70 : Nat := 0xffccff00cccc0000
def w71 : Nat := 0xf333f33300000000
def w72 : Nat := 0xccc0cc00ccc0cc00
def w73 : Nat := 0xff33ff3300000000
def w74 : Nat := 0xf0000000f0000000
def w75 : Nat := 0xaaaaaa00aaaaaa
def w76 : Nat := 0x5050505050505050
def w77 : Nat := 0xa0a0a0a0a0a0a0a0
def w78 : Nat := 0xfafafafafafafafa
def w79 : Nat := 0xfcf0fcf0fcf0fcf0
def w80 : Nat := 0xf000ff00f000ff00
def w81 : Nat := 0xaa00aa00aa00aa00
def w82 : Nat := 0xfaaafaaafaaafaaa
def w83 : Nat := 0xff00ff0ff00ff00
def w84 : Nat := 0xff00f000ff0000
def w85 : Nat := 0xccc0c0c0ccc0c0c
def w86 : Nat := 0xf0f000000000
def w87 : Nat := 0xf0f03030f0f03030
def w88 : Nat := 0xf0f0000ffff0000
def w89 : Nat := 0xcc00cccccccccc
def w90 : Nat := 0xcc00cc00cccccccc
def w91 : Nat := 0xc000c000c000c0
def w92 : Nat := 0xc0c0c0ccccccccc
def w93 : Nat := 0x30f030f030f030f0
def w94 : Nat := 0xf0f00000f0f0
def w95 : Nat := 0x3300ff003300ff00
def w96 : Nat := 0xf0000000f000
def w97 : Nat := 0xaaaaaaaaaaaa
def w98 : Nat := 0xf0000000f00000
def w99 : Nat := 0xcccc0c0ccccc0c0c
def w100 : Nat := 0x3333000033330000
def w101 : Nat := 0xffff000000000000
def w102 : Nat := 0xf00ff000f00ff00
def w103 : Nat := 0xfc00fc00fc00fc00
def w104 : Nat := 0xf0000000f000000
def w105 : Nat := 0xfcccf000cccc0000
def w106 : Nat := 0xcfcc0f00ffccff00
def w107 : Nat := 0xfff00000ff000000
def w108 : Nat := 0xfcf0fcf0cc00cc00
def w109 : Nat := 0xf300f30033003300
def w110 : Nat := 0xff00fff0ff00ff00
def w111 : Nat := 0xf000fffff000f000
def w112 : Nat := 0xfff0ff0000000000
def w113 : Nat := 0xfff0ff00f0f00000
def w114 : Nat := 0xc000c0c0c0c0c0
def w115 : Nat := 0x33ff33ff00000000
def w116 : Nat := 0xff33ff00ff33ff00
def w117 : Nat := 0x3333ffff00000000
def w118 : Nat := 0xccc0ccccccccccc
def w119 : Nat := 0xf0000000f0
def w120 : Nat := 0xf0fff0f000ff0000
def w121 : Nat := 0xf0f00000f0f0f0f0
def w122 : Nat := 0xffc0ffc0ffc0ffc0
def w123 : Nat := 0xf300f300f300f300
def s0_T : Nat := 0x6666666666666666
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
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
noncomputable def s0_G2x0 : List StP := [([w4,w3],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := by decide +kernel
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0xacacacacacacacac
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  intro q h; cases h
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,4,s1_C.map (mkCut true s1_Z),(RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (2,6)) (RL (5,1)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D1 : BTree StP := BL []
theorem s1_I1 : LevelNT true s1_T 1 s1_D1 := levelEmpty
noncomputable def s1_G2x0 : List StP := [([w4,w3,w2],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G2x0_ok : K true s1_T s1_t 1 s1_D1 s1_G2x0 = true := by decide +kernel
noncomputable def s1_D2 : BTree StP := (BL s1_G2x0)
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := (LL s1_B s1_W s1_I1 s1_G2x0_ok)
theorem s1_L : LowN true s1_R s1_T 3 := lowSearchT s1_B s1_I2 0 rfl
def s2_T : Nat := 0x2e2e2e2e2e2e2e2e
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_Y : ∀ q ∈ s2_Z, SliceN true s2_R s2_T q := by
  intro q h; cases h
def s2_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s2_t : Tabs := (0,4,s2_C.map (mkCut true s2_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_W : TabsP true s2_R s2_T s2_t := ⟨cutsGoodT s2_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s2_D1 : BTree StP := BL []
theorem s2_I1 : LevelNT true s2_T 1 s2_D1 := levelEmpty
noncomputable def s2_G2x0 : List StP := [([w4,w3,w2],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_G2x0_ok : K true s2_T s2_t 1 s2_D1 s2_G2x0 = true := by decide +kernel
noncomputable def s2_D2 : BTree StP := (BL s2_G2x0)
theorem s2_I2 : LevelNT true s2_T 2 s2_D2 := (LL s2_B s2_W s2_I1 s2_G2x0_ok)
theorem s2_L : LowN true s2_R s2_T 3 := lowSearchT s2_B s2_I2 0 rfl
def s3_T : Nat := 0xa8eca8eca8eca8ec
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_Y : ∀ q ∈ s3_Z, SliceN true s3_R s3_T q := by
  intro q h; cases h
def s3_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s3_t : Tabs := (0,6,s3_C.map (mkCut true s3_Z),(RN (RN (RN (RL (2,10)) (RL (11,9))) (RL (6,4))) (RN (RN (RL (5,4)) (RL (11,10))) (RL (6,14)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_W : TabsP true s3_R s3_T s3_t := ⟨cutsGoodT s3_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s3_D2 : BTree StP := BL []
theorem s3_I2 : LevelNT true s3_T 2 s3_D2 := levelEmpty
noncomputable def s3_G3x0 : List StP := [([w4,w3,w2,w0],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G3x0_ok : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_G3x0_ok)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 0 rfl
def s4_T : Nat := 0x2e002e002e002e
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0xff00ff00ff00ff,3,[0,1,2]) := mkSlice (w := 0) s4_B s2_B s2_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0x8a808a808a808a8
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_slice : SliceN true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := mkSlice (w := 1) s5_B s2_B s2_L rfl
theorem s5_L : LowN true s5_R s5_T 4 := lowProjected (k := 3) s5_B s5_slice (by decide)
def s6_T : Nat := 0x2828282828282828
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_slice : SliceN true s6_R s6_T (0xaaaaaaaaaaaaaaaa,3,[1,2]) := mkSlice (w := 1) s6_B s0_B s0_L rfl
theorem s6_L : LowN true s6_R s6_T 4 := lowProjected (k := 3) s6_B s6_slice (by decide)
def s7_T : Nat := 0x1a1a1a1a1a1a1a1a
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_slice : SliceN true s7_R s7_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s7_B s0_B s0_L rfl
theorem s7_L : LowN true s7_R s7_T 4 := lowProjected (k := 3) s7_B s7_slice (by decide)
def s8_T : Nat := 0x6a6a6a6a6a6a6a6a
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0xf0f0f0f0f0f0f0f0,3,[0,1]) := mkSlice (w := 4) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x2c2c2c2c2c2c2c2c
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0xaaaaaaaaaaaaaaaa,3,[1,2]) := mkSlice (w := 1) s9_B s0_B s0_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x1818181818181818
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_Y : ∀ q ∈ s10_Z, SliceN true s10_R s10_T q := by
  intro q h; cases h
def s10_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s10_t : Tabs := (0,9,s10_C.map (mkCut true s10_Z),(RN (RN (RN (RN (RL (3,1)) (RL (3,5))) (RL (4,6))) (RN (RL (3,7)) (RL (4,1)))) (RN (RN (RL (3,2)) (RL (4,5))) (RN (RL (4,0)) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_W : TabsP true s10_R s10_T s10_t := ⟨cutsGoodT s10_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s10_D1 : BTree StP := BL []
theorem s10_I1 : LevelNT true s10_T 1 s10_D1 := levelEmpty
noncomputable def s10_G2x0 : List StP := [([0x8888888888888888,0xeeeeeeeeeeeeeeee,w2],[3,4,8]),([w4,w3,0xf2f2f2f2f2f2f2f2],[2,3,4,7]),([w4,w3,0xd0d0d0d0d0d0d0d0],[1,3,4,5]),([w4,w3,0xf4f4f4f4f4f4f4f4],[1,3,4,5]),([w4,0xb0b0b0b0b0b0b0b0,w3],[2,3,4,6]),([w4,0xecececececececec,w2],[1,3,4,5]),([0x4c4c4c4c4c4c4c4c,w4,w2],[1,2,5,6]),([w4,0xc8c8c8c8c8c8c8c8,w2],[1,3,4,5]),([0x3232323232323232,w4,w2],[1,2,5,6]),([w64,w76,w3],[1,5,7]),([w3,0xeaeaeaeaeaeaeaea,w2],[2,3,4,6]),([0x2a2a2a2a2a2a2a2a,w3,w2],[1,2,5,6]),([0xa8a8a8a8a8a8a8a8,w3,w2],[2,3,4,6]),([0x5454545454545454,w3,w2],[1,2,5,6]),([w34,w12,w4],[2,6,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G2x0_ok : K true s10_T s10_t 1 s10_D1 s10_G2x0 = true := by decide +kernel
noncomputable def s10_D2 : BTree StP := (BL s10_G2x0)
theorem s10_I2 : LevelNT true s10_T 2 s10_D2 := (LL s10_B s10_W s10_I1 s10_G2x0_ok)
noncomputable def s10_G3x0 : List StP := [([0x8888888888888888,w4,w3,w2],[1,2,3,4,5,6,0]),([w4,w3,0xeeeeeeeeeeeeeeee,w2],[1,2,3,4,5,6,0]),([w65,w4,w3,w2],[1,2,3,4,5,6,8,0]),([0x4444444444444444,w4,w3,w2],[1,2,3,4,5,6,8,0]),([w77,w4,w3,w2],[1,2,3,4,5,6,7,0]),([w4,w3,w2,w78],[1,2,3,4,5,6,7,0]),([w64,w4,w3,w2],[1,2,3,4,5,6,0]),([w76,w4,w3,w2],[1,2,3,4,5,6,0]),([w4,w27,w3,w2],[1,2,3,4,5,6,9,0]),([w4,w3,w2,w33],[1,2,3,4,5,6,9,0]),([w34,w4,w3,w2],[1,2,3,4,5,6,0]),([w12,w4,w3,w2],[1,2,3,4,5,6,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G3x0_ok : K true s10_T s10_t 2 s10_D2 s10_G3x0 = true := by decide +kernel
noncomputable def s10_D3 : BTree StP := (BL s10_G3x0)
theorem s10_I3 : LevelNT true s10_T 3 s10_D3 := (LL s10_B s10_W s10_I2 s10_G3x0_ok)
noncomputable def s10_G4x0 : List StP := [([w4,w3,w2],[1,2,3,4,5,6,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_G4x0_ok : K true s10_T s10_t 3 s10_D3 s10_G4x0 = true := by decide +kernel
noncomputable def s10_D4 : BTree StP := (BL s10_G4x0)
theorem s10_I4 : LevelNT true s10_T 4 s10_D4 := (LL s10_B s10_W s10_I3 s10_G4x0_ok)
theorem s10_L : LowN true s10_R s10_T 5 := lowSearchT s10_B s10_I4 0 rfl
def s11_T : Nat := 0xa8a8ec00a8a8ec00
def s11_R : List Nat := [0,1,2,3,4]
def s11_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,9,13),(3,2,10),(4,3,19)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := [(0xc0c0c0c0c0c0c0c,3,[0,3,4]),(0xc0c0c0c0c0c0c0c0,3,[0,3,4]),(0xff00ff00ff00ff00,4,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_Y : ∀ q ∈ s11_Z, SliceN true s11_R s11_T q := by
  unfold s11_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s11_B s1_B s1_L rfl,mkSlice (w := 6) s11_B s1_B s1_L rfl,mkSlice (w := 8) s11_B s3_B s3_L rfl,by simp⟩
def s11_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RL (1,[])))
def s11_t : Tabs := (3,11,s11_C.map (mkCut true s11_Z),(RN (RN (RN (RN (RL (13,9)) (RL (10,26))) (RL (19,18))) (RN (RN (RL (14,12)) (RL (21,5))) (RL (10,2)))) (RN (RN (RN (RL (13,12)) (RL (13,5))) (RL (21,17))) (RN (RL (19,17)) (RL (10,18))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_W : TabsP true s11_R s11_T s11_t := ⟨cutsGoodT s11_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s11_D3 : BTree StP := BL []
theorem s11_I3 : LevelNT true s11_T 3 s11_D3 := levelEmpty
noncomputable def s11_G4x0 : List StP := [([w22,w4,w3,w2,w1],[1,2,3,4,5,6,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G4x0_ok : K true s11_T s11_t 3 s11_D3 s11_G4x0 = true := by decide +kernel
noncomputable def s11_D4 : BTree StP := (BL s11_G4x0)
theorem s11_I4 : LevelNT true s11_T 4 s11_D4 := (LL s11_B s11_W s11_I3 s11_G4x0_ok)
noncomputable def s11_G5x0 : List StP := [([w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,9,10,11,12,13,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_G5x0_ok : K true s11_T s11_t 4 s11_D4 s11_G5x0 = true := by decide +kernel
noncomputable def s11_D5 : BTree StP := (BL s11_G5x0)
theorem s11_I5 : LevelNT true s11_T 5 s11_D5 := (LL s11_B s11_W s11_I4 s11_G5x0_ok)
theorem s11_L : LowN true s11_R s11_T 6 := lowSearchT s11_B s11_I5 0 rfl
def s12_T : Nat := 0x2c802c802c802c8
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3]),(0xaaaaaaaaaaaaaaaa,4,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s12_B s6_B s6_L rfl,mkSlice (w := 1) s12_B s7_B s7_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s12_t : Tabs := (2,9,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (3,2)) (RL (6,12))) (RL (6,4))) (RN (RL (9,8)) (RL (9,1)))) (RN (RN (RL (6,2)) (RL (6,14))) (RN (RL (9,13)) (RL (9,11))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([0x22aa22aa22aa22aa,w3,w2,w0],[1,2,3,4,6,7]),([w4,w3,w79,w0],[1,2,3,4,6,7]),([0xaa88aa88aa88aa88,w3,w2,w0],[1,2,3,4,5,8]),([0xf0c0f0c0f0c0f0c,w4,w3,w0],[1,2,3,4,5,8]),([w13,w38,w4,w2],[1,2,3,4,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w4,w21,w3,w2,w0],[1,2,3,4,5,6,7,8,9,10,11,0]),([w4,w3,w2,w0,w49],[1,2,3,4,5,6,7,8,9,10,11,0]),([w13,w4,w3,w2,w0],[1,2,3,4,5,6,7,8,0]),([w38,w4,w3,w2,w0],[1,2,3,4,5,6,7,8,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
noncomputable def s12_G5x0 : List StP := [([w4,w3,w2,w0],[1,2,3,4,5,6,7,8,10,11,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G5x0_ok : K true s12_T s12_t 4 s12_D4 s12_G5x0 = true := by decide +kernel
noncomputable def s12_D5 : BTree StP := (BL s12_G5x0)
theorem s12_I5 : LevelNT true s12_T 5 s12_D5 := (LL s12_B s12_W s12_I4 s12_G5x0_ok)
theorem s12_L : LowN true s12_R s12_T 6 := lowSearchT s12_B s12_I5 0 rfl
def s13_T : Nat := 0x7f207f207f207f2
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := [(0x1111111111111111,3,[2,3]),(0xf0f0f0f0f0f0f0f,3,[3,0,1]),(0xaaaaaaaaaaaaaaaa,3,[3,1,2]),(0xcccccccccccccccc,4,[2,0,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s0_B s0_L rfl,mkSlice (w := 0) s13_B s2_B s2_L rfl,phaseSlice (w := 1) (flip := true) s1_B s1_L rfl,mkSlice (w := 2) s13_B s7_B s7_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s13_t : Tabs := (4,17,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (1,0)) (RL (10,14))) (RL (1,13))) (RN (RL (4,0)) (RL (7,3)))) (RN (RN (RL (9,11)) (RL (6,2))) (RN (RL (8,0)) (RL (9,12))))) (RN (RN (RN (RL (1,3)) (RL (5,13))) (RN (RL (6,14)) (RL (7,11)))) (RN (RN (RL (10,11)) (RL (6,3))) (RN (RL (9,13)) (RL (10,2)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D3 : BTree StP := BL []
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := levelEmpty
noncomputable def s13_G4x0 : List StP := [([w3,w2,w78,w0],[1,2,3,4,5,6,7,12,15,18,19,20]),([w4,w3,w2,w0,0xfff0fff0fff0fff0],[1,2,3,4,5,6,7,8,14,17]),([w51,w4,w3,w2,w0],[1,2,3,4,5,6,7,8,9,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w4,w3,w2,w0],[1,2,3,4,8,10,11,16,18,19,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0x2ce02ce02ce02ce0
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := [(0x4444444444444444,3,[2,3]),(0xf0f0f0f0f0f0f0f0,3,[0,1,3]),(0xff00ff00ff00ff00,4,[0,1,2]),(0xaaaaaaaaaaaaaaaa,4,[2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s14_B s0_B s0_L rfl,mkSlice (w := 4) s14_B s2_B s2_L rfl,mkSlice (w := 8) s14_B s9_B s9_L rfl,mkSlice (w := 1) s14_B s8_B s8_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s14_t : Tabs := (4,8,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RL (5,4)) (RL (11,3))) (RN (RL (6,4)) (RL (13,9)))) (RN (RN (RL (6,2)) (RL (11,9))) (RN (RL (6,14)) (RL (13,12))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D4 : BTree StP := BL []
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := levelEmpty
noncomputable def s14_G5x0 : List StP := [([w4,w3,w2,w0],[1,2,3,4,5,6,7,8,9,10,11,12])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0x2ee000002ee000
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,9,13),(3,5,13),(4,1,17)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := [(0xffff0000ffff0000,4,[0,1,2,3]),(0xff00ff00ff00ff,4,[4,0,1,2]),(0xff000000ff0000,3,[0,1,2]),(0x3030303030303030,4,[0,3,4]),(0xa0a0a0a0a0a0a0a0,4,[3,1,4]),(0x2222222222222222,4,[2,4,3]),(0x8888888888888888,5,[2,3,4]),(0x4444444444444444,5,[2,3,4]),(0xf0f0f0f0f0f0f0f0,6,[0,3,1,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 16) s15_B s4_B s4_L rfl,mkSlice (w := 0) s15_B s5_B s5_L rfl,mkSlice (w := 16) s15_B s2_B s2_L rfl,mkSlice (w := 4) s15_B s6_B s6_L rfl,mkSlice (w := 5) s15_B s7_B s7_L rfl,mkSlice (w := 1) s15_B s9_B s9_L rfl,mkSlice (w := 3) s15_B s10_B s10_L rfl,mkSlice (w := 2) s15_B s10_B s10_L rfl,mkSlice (w := 4) s15_B s12_B s12_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (8,[(0,1,3)]))) (RL (6,[(0,1,2)]))) (RN (RN (RL (6,[])) (RL (8,[(3,1,3)]))) (RL (6,[(2,1,2)])))) (RN (RN (RN (RL (3,[])) (RL (8,[(2,1,3)]))) (RL (6,[(1,1,2)]))) (RN (RL (7,[])) (RL (6,[(3,1,2)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (8,[(1,1,3)]))) (RL (6,[(0,1,2),(2,0,3)]))) (RN (RL (2,[])) (RL (6,[(2,1,2),(3,1,2)])))) (RN (RN (RN (RL (4,[])) (RL (8,[(3,1,3),(2,1,3)]))) (RL (6,[(1,1,2),(0,0,3)]))) (RN (RL (5,[])) (RL (8,[]))))))
def s15_t : Tabs := (21,16,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (13,9)) (RL (13,5))) (RN (RL (18,2)) (RL (14,6)))) (RN (RN (RL (14,12)) (RL (13,29))) (RN (RL (18,22)) (RL (21,29))))) (RN (RN (RN (RL (13,12)) (RL (18,26))) (RN (RL (18,16)) (RL (14,22)))) (RN (RN (RL (17,16)) (RL (21,5))) (RN (RL (21,23)) (RL (14,30)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D4 : BTree StP := BL []
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := levelEmpty
noncomputable def s15_G5x0 : List StP := [([w56,w4,w3,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,18,26]),([w4,w3,w41,w0,w1],[1,2,3,4,5,6,7,8,10,11,15,17,28]),([w22,w20,w4,w3,w2],[1,2,3,4,5,6,7,8,9,12,13,14,17,22,30,36])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
noncomputable def s15_G6x0 : List StP := [([w4,w3,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,18,19,20,21,22,23,25,33,0]),([w4,w3,w2,w0,w1,w23],[1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,18,19,20,21,22,23,27,34,0]),([w22,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,15,17,18,19,20,21,23,29,35,0]),([w20,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,13,16,17,18,19,20,21,22,23,31,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G6x0_ok : K true s15_T s15_t 5 s15_D5 s15_G6x0 = true := by decide +kernel
noncomputable def s15_D6 : BTree StP := (BL s15_G6x0)
theorem s15_I6 : LevelNT true s15_T 6 s15_D6 := (LL s15_B s15_W s15_I5 s15_G6x0_ok)
noncomputable def s15_G7x0 : List StP := [([w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,19,20,21,24,32,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G7x0_ok : K true s15_T s15_t 6 s15_D6 s15_G7x0 = true := by decide +kernel
noncomputable def s15_D7 : BTree StP := (BL s15_G7x0)
theorem s15_I7 : LevelNT true s15_T 7 s15_D7 := (LL s15_B s15_W s15_I6 s15_G7x0_ok)
theorem s15_L : LowN true s15_R s15_T 8 := lowSearchT s15_B s15_I7 0 rfl
def s16_T : Nat := 0x2eee0c002eee0c
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := [(0xff000000ff0000,3,[0,1,2]),(0x202020202020202,3,[3,4]),(0xaa00aa00aa00aa,3,[4,1,2]),(0x8888888888888888,3,[4,2,3]),(0xffff0000ffff,4,[3,1,0,2]),(0x4444444444444444,3,[4,2,3]),(0xa0a0a0a0a0a0a0a0,4,[3,1,4]),(0x3030303030303030,4,[0,3,4]),(0xf0f0f0f0f0f0f0f0,6,[0,3,1,4]),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 16) s16_B s2_B s2_L rfl,mkSlice (w := 1) s16_B s0_B s0_L rfl,mkSlice (w := 1) s16_B s2_B s2_L rfl,phaseSlice (w := 3) (flip := true) s1_B s1_L rfl,mkSlice (w := 0) s16_B s3_B s3_L rfl,phaseSlice (w := 2) (flip := true) s1_B s1_L rfl,mkSlice (w := 5) s16_B s7_B s7_L rfl,mkSlice (w := 4) s16_B s6_B s6_L rfl,mkSlice (w := 4) s16_B s12_B s12_L rfl,mkSlice (w := 1) s16_B s13_B s13_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (9,[(3,2,3)]))) (RL (8,[]))) (RN (RL (5,[])) (RL (8,[(3,1,3)])))) (RN (RN (RL (3,[])) (RL (8,[(1,1,3)]))) (RN (RL (2,[])) (RL (9,[(1,0,2)]))))) (RN (RN (RN (RL (0,[])) (RL (8,[(0,1,3)]))) (RN (RL (4,[])) (RL (9,[])))) (RN (RN (RL (6,[])) (RL (8,[(2,1,3)]))) (RN (RL (7,[])) (RL (9,[(1,2,3)]))))))
def s16_t : Tabs := (17,35,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RN (RL (2,6)) (RL (10,22))) (RL (18,26))) (RN (RL (18,16)) (RL (10,30)))) (RN (RN (RL (21,20)) (RL (21,23))) (RN (RL (14,30)) (RL (2,8))))) (RN (RN (RN (RN (RL (3,1)) (RL (14,26))) (RL (10,6))) (RN (RL (9,25)) (RL (17,16)))) (RN (RN (RL (19,23)) (RL (15,31))) (RN (RL (10,8)) (RL (9,27)))))) (RN (RN (RN (RN (RN (RL (9,8)) (RL (14,8))) (RL (21,29))) (RN (RL (17,25)) (RL (11,7)))) (RN (RN (RL (9,1)) (RL (10,26))) (RN (RL (2,26)) (RL (2,16))))) (RN (RN (RN (RL (17,1)) (RL (21,5))) (RN (RL (14,6)) (RL (19,27)))) (RN (RN (RL (14,12)) (RL (2,0))) (RN (RL (14,22)) (RL (10,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D3 : BTree StP := BL []
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := levelEmpty
noncomputable def s16_G4x0 : List StP := [([w4,w3,w122,w1,w23],[1,3,4,9,10,11,19,26,33]),([w22,w4,w3,w122,w1],[1,2,3,6,9,10,11,15,27]),([w4,w3,w0,0xffc0c0c0ffc0c0c0,w1],[1,3,4,6,7,9,12,34,35]),([w4,0xc0c0ffc0c0c0ffc0,w3,w0,w1],[1,2,3,4,6,15,19,25,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := by decide +kernel
noncomputable def s16_D4 : BTree StP := (BL s16_G4x0)
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_G4x0_ok)
noncomputable def s16_G5x0 : List StP := [([w65,w3,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,16,19,36,38,39]),([w65,w3,w2,w0,w1,w23],[1,2,3,4,5,6,7,8,9,10,11,16,18,24,36,38]),([w22,w65,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,14,15,18,36,39]),([w20,w65,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,14,19]),([w4,w3,w0,w122,w1],[1,2,3,4,5,6,7,8,9,19,25,26,36,0]),([w4,w27,w3,w18,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,16,36,38,40,0]),([w4,w27,w3,w0,w1,w23],[1,2,3,4,5,6,7,8,9,10,11,16,17,36,40,0]),([w22,w4,w27,w3,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,14,15,36,0]),([w20,w4,w27,w3,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,14]),([w4,w3,w2,w0,w116,w1],[1,2,3,4,5,6,8,10,11,13,18,36,39,40,41]),([w22,w100,w4,w3,w2,w0],[2,3,4,5,6,8,9,10,11,14,18,20,22,23]),([w75,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,12,13,17,37,38,40,42]),([w4,w2,w0,0xffccccccffcccccc,w1],[1,2,3,4,5,6,7,8,9,12,13,17,37,38,42]),([0xaaaaaa00aaaaaa00,w3,w2,w0,w1],[1,2,5,7,10,11,12,13,15,21,37,38,40])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := by decide +kernel
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
noncomputable def s16_G6x0 : List StP := [([w65,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,36,43,0]),([w4,w27,w3,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,15,36,0]),([w4,w3,w2,w0,w49,w1],[1,2,3,4,5,6,7,8,12,13,15,28,29,36,37,38,39,41,43,50]),([w38,w4,w3,w2,w0,w1],[1,2,4,5,6,7,8,11,12,13,21,24,28,32,36,37,39]),([w4,w3,w2,w0,w1,0xffffccccffffcccc],[1,2,3,4,5,6,7,9,10,12,21,22,23,30,36,37,39]),([w100,w4,w3,w2,w0,w1],[1,2,3,4,5,7,8,9,10,12,22,23,31,36,37,38,39,41,43,0]),([w9,w4,w3,w0,w1],[1,2,5,6,7,8,12,13,17,20,21,36,37,39]),([w4,w3,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,16,20,36,37,38,39,41,42,45,0]),([w4,w3,w2,w0,w1,w23],[1,2,3,4,5,6,7,8,9,11,13,16,17,18,36,37,38,39,40,46,51,0]),([w22,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,14,17,18,20,36,37,38,39,42,47,0]),([w20,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,36,37,38,41,48,52,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G6x0_ok : K true s16_T s16_t 5 s16_D5 s16_G6x0 = true := by decide +kernel
noncomputable def s16_D6 : BTree StP := (BL s16_G6x0)
theorem s16_I6 : LevelNT true s16_T 6 s16_D6 := (LL s16_B s16_W s16_I5 s16_G6x0_ok)
noncomputable def s16_G7x0 : List StP := [([w4,w3,w2,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,36,39,44,49,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G7x0_ok : K true s16_T s16_t 6 s16_D6 s16_G7x0 = true := by decide +kernel
noncomputable def s16_D7 : BTree StP := (BL s16_G7x0)
theorem s16_I7 : LevelNT true s16_T 7 s16_D7 := (LL s16_B s16_W s16_I6 s16_G7x0_ok)
theorem s16_L : LowN true s16_R s16_T 8 := lowSearchT s16_B s16_I7 0 rfl
def s17_T : Nat := 0x7a0f4a007a0f4a0
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,8,24)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
def s17_Z : List SliceD := [(0xcccc0000cccc,3,[2,3,0]),(0xf000f000f000f00,3,[4,1,0]),(0x1100110011001100,3,[2,4]),(0x3030303030303030,3,[0,3,4]),(0xcc00cc00cc00cc00,3,[4,0,2]),(0xc0c0c0c0c0c0c0c0,3,[0,3,4]),(0x2222222222222222,4,[2,3,4]),(0xaaaa0000aaaa0000,4,[2,1,3]),(0xaa00aa00aa00aa00,4,[2,1,4]),(0x3333000033330000,4,[0,3,2]),(0xcccc0000cccc0000,5,[0,2,3]),(0xff00ff00ff00ff00,6,[1,0,2,4]),(0x3333333333333333,6,[0,3,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_Y : ∀ q ∈ s17_Z, SliceN true s17_R s17_T q := by
  unfold s17_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s17_B s1_B s1_L rfl,mkSlice (w := 8) s17_B s2_B s2_L rfl,mkSlice (w := 8) s17_B s0_B s0_L rfl,mkSlice (w := 4) s17_B s2_B s2_L rfl,phaseSlice (w := 10) (flip := true) s1_B s1_L rfl,mkSlice (w := 6) s17_B s2_B s2_L rfl,mkSlice (w := 1) s17_B s8_B s8_L rfl,mkSlice (w := 17) s17_B s7_B s7_L rfl,mkSlice (w := 9) s17_B s7_B s7_L rfl,mkSlice (w := 16) s17_B s9_B s9_L rfl,mkSlice (w := 18) s17_B s10_B s10_L rfl,mkSlice (w := 8) s17_B s13_B s13_L rfl,mkSlice (w := 0) s17_B s14_B s14_L rfl,by simp⟩
def s17_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (2,[])) (RL (10,[(0,1,2)]))) (RN (RL (8,[])) (RL (10,[(0,0,1)])))) (RN (RN (RL (10,[])) (RL (10,[(0,1,2),(2,0,3)]))) (RN (RL (8,[(1,0,1)])) (RL (9,[(0,0,2)]))))) (RN (RN (RN (RL (0,[])) (RL (11,[(1,2,3)]))) (RN (RL (11,[])) (RL (10,[(0,1,2),(1,0,3)])))) (RN (RN (RL (7,[])) (RL (10,[(1,1,2)]))) (RN (RL (11,[(3,2,3)])) (RL (10,[(0,0,2)])))))) (RN (RN (RN (RN (RL (1,[])) (RL (10,[(2,1,2)]))) (RN (RL (12,[])) (RL (10,[(3,0,2)])))) (RN (RN (RL (3,[])) (RL (10,[(3,1,2)]))) (RN (RL (11,[(1,0,2)])) (RL (10,[(3,0,1)]))))) (RN (RN (RN (RL (6,[])) (RL (10,[(2,0,1)]))) (RN (RL (4,[])) (RL (6,[(0,1,2)])))) (RN (RN (RL (9,[])) (RL (7,[(1,0,1)]))) (RL (5,[]))))))
def s17_t : Tabs := (31,63,s17_C.map (mkCut true s17_Z),(RN (RN (RN (RN (RN (RN (RL (25,27)) (RL (24,28))) (RN (RL (25,9)) (RL (5,20)))) (RN (RN (RL (10,2)) (RL (15,27))) (RN (RL (21,19)) (RL (15,29))))) (RN (RN (RN (RL (24,8)) (RL (21,20))) (RN (RL (26,30)) (RL (12,2)))) (RN (RN (RL (21,29)) (RL (7,27))) (RN (RL (5,9)) (RL (25,28)))))) (RN (RN (RN (RN (RL (5,4)) (RL (14,11))) (RN (RL (23,19)) (RL (10,0)))) (RN (RN (RL (12,28)) (RL (24,16))) (RN (RL (7,3)) (RL (24,0))))) (RN (RN (RN (RL (5,1)) (RL (12,0))) (RN (RL (23,22)) (RL (12,9)))) (RN (RN (RL (13,29)) (RL (13,27))) (RN (RL (5,17)) (RL (26,31))))))) (RN (RN (RN (RN (RN (RL (10,8)) (RL (10,18))) (RN (RL (10,11)) (RL (7,31)))) (RN (RN (RL (12,8)) (RL (21,1))) (RN (RL (21,17)) (RL (23,28))))) (RN (RN (RN (RL (12,4)) (RL (10,3))) (RN (RL (26,18)) (RL (12,6)))) (RN (RN (RL (25,29)) (RL (13,4))) (RN (RL (14,6)) (RL (26,2)))))) (RN (RN (RN (RN (RL (26,27)) (RL (14,30))) (RN (RL (26,28)) (RL (10,27)))) (RN (RN (RL (15,11)) (RL (5,0))) (RN (RL (5,3)) (RL (25,11))))) (RN (RN (RN (RL (25,17)) (RL (23,18))) (RN (RL (10,30)) (RL (12,20)))) (RN (RN (RL (15,31)) (RL (5,11))) (RL (23,31))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_W : TabsP true s17_R s17_T s17_t := ⟨cutsGoodT s17_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s17_D3 : BTree StP := BL []
theorem s17_I3 : LevelNT true s17_T 3 s17_D3 := levelEmpty
noncomputable def s17_G4x0 : List StP := [([w4,w2,w103,w18,w57],[1,3,4,6,7,11,18,20,47,51,59]),([w34,w4,w80,w2,w18],[3,6,9,15,18,28,62]),([0x5450545054505450,w2,0xfcf00000fcf00000,w0,w1],[3,4,6,7,11,13,20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G4x0_ok : K true s17_T s17_t 3 s17_D3 s17_G4x0 = true := by decide +kernel
noncomputable def s17_D4 : BTree StP := (BL s17_G4x0)
theorem s17_I4 : LevelNT true s17_T 4 s17_D4 := (LL s17_B s17_W s17_I3 s17_G4x0_ok)
noncomputable def s17_G5x0 : List StP := [([0x5a5a5a5a5a5a5a5a,w3,w2,w0,w1],[1,2,3,4,5,6,22,36,40,55,65]),([w52,w4,w2,w33,w18],[1,2,3,4,5,6,7,9,13,20,28,64,65,71,91]),([w2,w82,w33,w0,w1],[1,2,3,4,5,7,8,9,11,12,13,25,64,65,90]),([w66,w2,w33,w0,w1],[1,2,3,4,6,7,8,11,17,20,28,64,65,84]),([w51,w4,w2,w103,w1],[1,3,4,5,6,7,8,12,15,25,43,64,65,66,69]),([w4,w2,w103,w18],[1,3,4,6,7,11,17,20,64,65,66,68,75,76,0]),([w51,w4,w2,w123,w1],[1,3,4,5,6,7,9,14,15,22,25,64,65]),([0xa8a0a8a0a8a0a8a0,w2,w79,w0,w1],[1,2,3,4,5,6,8,10,12,13,15,20,64,69,92]),([0x5450545054505450,w2,w79,w0,w1],[1,2,3,4,5,6,7,8,11,12,20,64,69,75,0]),([w4,w2,0xfcf00000fcf00000,w79,w0,w1],[1,2,3,4,5,6,7,8,11,12,13,20,60,0]),([w2,w82,w26,w0,w1],[1,2,3,4,5,7,8,9,11,12,19,58,64,65]),([w66,w2,w26,w0,w1],[1,2,3,4,7,8,11,17,20,54,65])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x0_ok : K true s17_T s17_t 4 s17_D4 s17_G5x0 = true := by decide +kernel
noncomputable def s17_G5x1 : List StP := [([w102,w81,w4,w3,w2,w1],[1,2,3,4,5,6,10,12,13,17,22,31,38,66]),([w52,w4,w3,w74,w2,w18],[1,2,3,4,5,6,10,12,13,17,33,45,64,70,89]),([w52,w4,w3,w2,w18,w57],[1,2,3,4,5,6,7,9,11,13,14,21,45,64,70]),([w56,w52,w4,w3,w2,w18],[1,2,3,4,5,6,7,9,13,14,17,21,24,64,65,89]),([w104,w52,w4,w3,w2,w18],[1,2,3,4,5,6,10,11,12,13,14,24,64,70]),([w4,w2,w33,w18,w0,w57],[1,2,3,4,5,6,9,11,12,13,14,18,20,47,0]),([w40,w4,w2,w123,w0,w1],[1,2,3,4,5,6,7,9,10,11,14,22,42]),([w34,w43,w4,w2,w0,w1],[1,2,3,4,5,6,7,12,22,26]),([w34,w4,w80,w2,w0,w1],[1,2,4,5,6,8,10,11,12,18,22,26,65,0]),([w34,w40,w4,w2,w18,w0],[1,2,3,4,5,6,7,9,11,12,13,14,34,65,0]),([w34,w4,w2,w18,w0,w57],[1,2,3,4,5,6,7,9,11,13,14,18,20,65]),([w34,w104,w4,w2,w18,w0],[1,2,3,4,5,6,7,9,11,12,13,14,65,0]),([w4,w2,0xfcf0cc00fcf0cc00,w0,w1],[1,2,3,4,5,6,7,8,13,20,57,65,66]),([w43,w3,w2,w82,w0,w1],[1,2,3,4,5,8,9,12,26]),([w66,w43,w3,w2,w0,w1],[1,2,3,4,5,8,9,10,26,28]),([w66,w40,w3,w2,w0,w1],[1,2,3,4,5,7,8,11,24,26,27,30]),([w14,w43,w4,w2,w0,w1],[1,2,3,4,5,6,8,9,26,27]),([w102,w4,w3,w2,w18],[1,2,3,4,5,6,9,10,27,50,65,66,70]),([w4,w3,w80,w2,w18],[1,2,3,4,6,8,9,10,11,18,22,27,66,70,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G5x1_ok : K true s17_T s17_t 4 s17_D4 s17_G5x1 = true := by decide +kernel
noncomputable def s17_D5 : BTree StP := (BN (BL s17_G5x0) (BL s17_G5x1))
theorem s17_I5 : LevelNT true s17_T 5 s17_D5 := (LN (LL s17_B s17_W s17_I4 s17_G5x0_ok) (LL s17_B s17_W s17_I4 s17_G5x1_ok))
noncomputable def s17_G6x0 : List StP := [([w77,w3,w2,w78,w0,w1],[1,2,3,4,5,7,9,10,13,16,18,23,35,61,64,65,69,0]),([w77,w4,w2,w33,w0,w1],[1,2,3,4,5,6,8,10,12,13,15,18,20,35,64,65,66,67,71,88]),([w4,w2,w78,w33,w0,w1],[1,2,3,4,5,6,7,8,9,12,15,20,23,25,35,64,65,66,69,71,76,87]),([w64,w76,w3,w2,w0,w1],[1,2,3,4,7,8,10,17,18,23,30,36,44,63,64,65,0]),([w64,w4,w2,w33,w0,w1],[1,2,3,4,6,8,10,11,12,17,20,23,40,64,65,66,69,71,83]),([w76,w4,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,11,12,17,18,20,25,40,64,65,66,67,69,71,93]),([w81,w4,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,12,15,20,23,25,38,43,64,65,66,69,71,76]),([w52,w4,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,13,15,20,23,28,46,64,65,66,67,69,87,0]),([w4,w7,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,9,12,15,25,28,48,64,65,66,67,71,80,0]),([w51,w4,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,12,13,15,25,28,53,64,65,66,68,69,0]),([w4,w2,w103,w0,w1],[1,2,3,4,5,6,7,8,15,20,43,64,65,68,73,75,76,77,0]),([w4,w2,w123,w0,w1],[1,2,3,4,5,6,9,10,15,22,25,64,65,68,71,0]),([w34,w4,w7,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,15,25,26,29,64,65,67,71,77,0]),([w34,w51,w4,w2,w0,w1],[1,2,3,4,5,6,7,8,10,13,15,25,26,39,64,65,68,69,0]),([w4,w2,w79,w0,w1],[1,2,3,4,5,6,7,8,12,15,20,64,65,67,68,69,71,75,77,0]),([w4,w2,0xf3f0f3f0f3f0f3f0,w0,w1],[1,2,3,4,5,7,9,10,13,14,15,64,65,68,69]),([w3,w7,w2,w82,w0,w1],[1,2,3,4,5,7,8,9,12,13,16,19,29,64,65,67,70,90,0]),([w3,w2,w82,w0,w1],[1,2,3,4,5,9,12,13,16,26,64,65,67,70,72,0]),([w66,w3,w7,w2,w0,w1],[1,2,3,4,6,7,8,9,10,16,17,19,29,64,65,67,84,0]),([w66,w3,w2,w0,w1],[1,2,3,4,7,8,16,17,21,30,64,65,84,0]),([w4,w7,w2,w26,w0,w1],[1,2,3,4,5,7,8,9,12,15,19,29,30,64,65,66,68,76,0]),([w14,w4,w7,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,15,19,29,64,65,67,68,71,0]),([w51,w4,w3,w7,w2,w1],[1,2,3,4,5,6,7,8,9,16,19,29,32,39,64,65]),([0xc000c000c000c00,w51,w4,w2,w0,w1],[1,2,3,4,5,6,7,8,10,13,15,25,39,64,65,68,69,77,0]),([0x300030003000300,w51,w4,w2,w0,w1],[1,2,3,4,5,6,7,9,12,13,15,25,39,64,65,66,69,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x0_ok : K true s17_T s17_t 5 s17_D5 s17_G6x0 = true := by decide +kernel
noncomputable def s17_G6x1 : List StP := [([w52,w4,w3,w2,w18],[1,2,3,4,5,6,9,10,12,14,16,23,64,70,0]),([w4,w3,w2,0xf5f5f0f0f5f5f0f0,w0,w1],[1,2,7,8,17,18,21,30,33,36,37,64,65,66,67,68,69,70,72,79]),([0xa0a0f0f0a0a0f0f0,w4,w3,w2,w0,w1],[1,2,3,4,5,7,9,13,16,21,33,64,65,66,67,68,69]),([w4,w2,w33,w18,w0],[1,2,3,4,5,6,7,8,9,15,20,25,64,65,66,68,75,76,77,0]),([w34,w4,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,12,33,34,64,65,66,69,71,0]),([w34,w4,w2,w18,w0],[1,2,3,4,5,6,7,8,9,10,12,14,15,64,65,68,71,0]),([w22,w34,w4,w2,w0],[1,2,3,5,6,7,10,12,13,15,18,22,64,65,68,71])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x1_ok : K true s17_T s17_t 5 s17_D5 s17_G6x1 = true := by decide +kernel
noncomputable def s17_G6x2 : List StP := [([0xa0aaaaa0a0aaaaa,w4,w3,w39,w2,w0,w1],[1,2,3,5,6,8,10,11,12,17,21,23,31,32,64,66,67,83]),([w40,w4,w3,w39,w2,w0],[1,2,4,5,10,11,13,16,17,22,24,27,31,37,64,65,66]),([w40,0xa0a0aaaaa0a0aaaa,w4,w3,w2,w0,w1],[1,2,3,4,5,6,10,11,12,13,15,21,22,24,66,67,69]),([w40,w4,w3,w80,w2,w0,w1],[1,2,4,6,7,8,10,11,12,18,19,22,24,65,66,70])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x2_ok : K true s17_T s17_t 5 s17_D5 s17_G6x2 = true := by decide +kernel
noncomputable def s17_G6x3 : List StP := [([w40,w77,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,10,11,13,15,18,21,22,24,35,66,69,70,88]),([w4,w3,w2,0xf5f50000f5f50000,w0,w1],[1,2,5,6,7,9,17,18,21,32,37,64,65,66,68,69]),([w40,w81,w4,w3,w2,w0,w1],[1,2,3,4,5,6,8,10,11,12,14,15,22,24,38,64,66,67,72]),([w34,w40,w4,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,42,64,65,66,67,69,71,0]),([w43,w4,w3,w7,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,19,29,65,66,70,0]),([w40,w4,w3,w7,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,26,28,29,42,65,66,69,70,81,0]),([w4,w3,w2,0xf0ff0000f0ff0000,w0,w1],[1,2,3,4,5,9,10,11,13,17,19,23,64,65,66,67,68]),([0xc0ccccc0c0ccccc,w4,w39,w2,w0,w1],[1,2,3,4,5,6,10,11,13,14,17,22,23,27,31,64,65,66,67,68]),([w56,w4,w3,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,14,21,34,64,65,66,69,70,81]),([w4,w3,w2,w18,w0,w57],[1,2,3,4,5,6,7,9,11,13,14,16,18,21,41,64,65,66,68,70,82,86,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x3_ok : K true s17_T s17_t 5 s17_D5 s17_G6x3 = true := by decide +kernel
noncomputable def s17_G6x4 : List StP := [([0x5f5f00005f5f0000,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,15,16,21,64,65,66,69]),([w64,w4,w3,w39,w2,w0,w1],[1,2,3,4,5,6,7,8,10,11,17,21,23,32,44,64,69,70,79,83]),([w81,w4,w3,w39,w2,w0,w1],[1,2,3,4,5,6,8,10,11,12,14,17,22,23,31,38,64,66,72,94,0]),([w34,w4,w39,w2,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,14,17,23,31,64,65,66,67,68,69,71]),([w4,w21,w39,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,17,23,31,64,65,66,67,69,71,75,0]),([w40,w4,w21,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,14,16,24,64,65,66,67,69,71,78]),([w4,w3,w74,w2,w0,w1],[1,2,3,4,5,8,10,11,13,14,17,19,30,64,65,66,67,68]),([w43,w4,w3,w2,w0,w1],[1,2,3,4,5,8,10,11,16,19,30,64,65,66,67,69,78,80,0]),([w104,w4,w3,w2,w0,w1],[1,2,3,4,5,8,9,10,11,13,14,16,19,64,65,66,67,69,80,85]),([w102,w4,w3,w2,w0,w1],[1,2,3,4,5,6,10,11,13,17,19,32,64,65,66,67,68,85,0]),([w4,w3,w39,w2,w18,w0],[1,2,4,5,6,8,9,10,11,14,17,27,37,41,56,64,65,66,68,70,0]),([w4,w3,w80,w2,w0,w1],[1,2,5,6,8,10,11,16,18,19,22,37,64,65,66,67,69,78,80,0]),([w40,w4,w3,w2,w18,w0],[1,2,3,4,5,6,8,9,10,11,14,16,24,27,34,64,65,66,70,78,0]),([w4,w3,w2,w18,w0,w57,w1],[1,2,3,4,6,7,9,11,13,14,18,21,34,65,66,70,86]),([w4,w3,w2,w0,w57,w1],[1,2,5,7,9,11,13,14,16,18,21,37,41,64,65,66,67,69,70,79,82,86]),([w56,w4,w3,w2,w0,w1],[1,2,3,4,5,7,8,11,14,17,21,24,30,64,65,66,67,68,69,81]),([w4,w3,w74,w2,w18,w0],[1,2,3,4,5,6,8,9,10,11,14,17,19,41,64,65,66,68,70,72,0]),([w56,w4,w3,w2,w18,w0],[1,2,3,4,5,6,7,8,9,11,14,17,21,24,64,65,66,68,70,81,82,0]),([w104,w4,w3,w2,w18,w0],[1,2,3,4,5,6,9,10,11,13,14,16,19,24,64,65,66,70,78,82,85,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G6x4_ok : K true s17_T s17_t 5 s17_D5 s17_G6x4 = true := by decide +kernel
noncomputable def s17_D6 : BTree StP := (BN (BN (BN (BN (BL s17_G6x0) (BL s17_G6x1)) (BL [])) (BL s17_G6x2)) (BN (BL s17_G6x3) (BL s17_G6x4)))
theorem s17_I6 : LevelNT true s17_T 6 s17_D6 := (LN (LN (LN (LN (LL s17_B s17_W s17_I5 s17_G6x0_ok) (LL s17_B s17_W s17_I5 s17_G6x1_ok)) levelEmpty) (LL s17_B s17_W s17_I5 s17_G6x2_ok)) (LN (LL s17_B s17_W s17_I5 s17_G6x3_ok) (LL s17_B s17_W s17_I5 s17_G6x4_ok)))
noncomputable def s17_G7x0 : List StP := [([w77,w4,w3,w2,w0,w1],[1,2,3,4,5,7,9,10,13,15,18,21,35,36,64,65,67,68,70,73,0]),([w4,w3,w2,w78,w0,w1],[1,2,3,4,5,6,8,9,10,12,16,23,26,35,64,67,69,70,72,79,0]),([w64,w4,w3,w2,w0,w1],[1,2,3,4,7,8,10,17,21,23,30,36,40,64,67,69,70,0]),([w76,w4,w3,w2,w0,w1],[1,2,3,4,5,6,8,9,10,11,12,16,18,26,40,64,65,67,68,70,72,73,0]),([w81,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,12,16,22,23,33,38,64,70,72,0]),([w52,w4,w3,w2,w0,w1],[1,2,3,4,5,6,8,10,16,19,23,32,46,64,67,70,0]),([0xaaaa0000aaaa0000,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,9,14,15,18,21,36,49,64,66,67,68,70]),([0x5555000055550000,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,16,17,18,21,22,52,64,66,67,68,70,72,73,0]),([w4,w2,w33,w0,w1],[1,2,3,4,5,6,7,8,15,20,28,68,73,77,0]),([w34,w4,w2,w0,w1],[1,2,3,4,5,7,9,12,13,15,33,64,67,68,71,73,0]),([w4,w21,w2,w0,w1],[1,2,3,4,5,6,7,8,9,12,16,33,64,67,68,71,73,74,0]),([w38,w4,w2,w0,w1],[1,2,3,4,5,6,9,10,16,19,32,64,68,72,74,0]),([w4,w3,w7,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,16,19,29,64,65,67,68,70,72,73,74,80,0]),([w51,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,8,10,16,19,32,39,64,65,67,68,69,70,72,73,74,79,0]),([w4,w3,w39,w2,w0,w1],[1,2,3,4,5,9,10,11,13,14,17,23,27,31,64,65,66,67,68,70,71,73,0]),([w40,w4,w3,w2,w0,w1],[1,2,3,4,5,6,8,9,10,11,14,16,24,27,64,66,67,68,69,70,78,0]),([w4,w3,w2,w18,w0,w1],[1,2,3,4,5,6,7,8,9,10,21,34,64,66,67,68,70,72,74,0]),([w4,w3,w2,w18,w0],[1,2,3,4,5,6,8,9,10,14,16,19,64,68,72,74,0]),([w22,w4,w3,w2,w0],[1,2,3,5,6,10,13,16,18,19,22,64,68,70,71,74,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G7x0_ok : K true s17_T s17_t 6 s17_D6 s17_G7x0 = true := by decide +kernel
noncomputable def s17_D7 : BTree StP := (BL s17_G7x0)
theorem s17_I7 : LevelNT true s17_T 7 s17_D7 := (LL s17_B s17_W s17_I6 s17_G7x0_ok)
noncomputable def s17_G8x0 : List StP := [([w4,w3,w2,w0,w1],[1,2,3,4,5,6,8,9,10,16,19,68,73,74,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_G8x0_ok : K true s17_T s17_t 7 s17_D7 s17_G8x0 = true := by decide +kernel
noncomputable def s17_D8 : BTree StP := (BL s17_G8x0)
theorem s17_I8 : LevelNT true s17_T 8 s17_D8 := (LL s17_B s17_W s17_I7 s17_G8x0_ok)
theorem s17_L : LowN true s17_R s17_T 9 := lowSearchT s17_B s17_I8 0 rfl
def stop_T : Nat := 0xc3008a0fc30a800
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,4,20),(5,5,37)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List SliceD := [(0x202000002020,3,[3,5]),(0x55550000,3,[3,2,1]),(0x5050000050500000,3,[5,1,3]),(0xaa000000aa00,3,[1,2,5]),(0xaaaa0000,3,[3,2,1]),(0xf0f0f0f0,4,[3,4,0,1]),(0xf0f0f0f000000000,4,[0,4,1,3]),(0xf000f000000000,3,[0,4,1]),(0xaa00aa00aa00aa,4,[2,5,4,1]),(0x5500550055005500,4,[4,1,2,5]),(0xa000a000a000a0,3,[5,4,1]),(0x5500000055000000,3,[1,2,5]),(0xcccc00000000,4,[0,2,3]),(0xc0c00000c0c0,4,[0,3,5]),(0x8888888800000000,4,[3,4,2]),(0x8080808080808080,4,[3,4,5]),(0x888800008888,4,[3,2,5]),(0xaaaa00000000,4,[1,2,3]),(0x5555000000000000,5,[1,3,2]),(0xaaaa000000000000,5,[1,3,2]),(0xffffffff,6,[3,4,0,2,1]),(0xcccccccc00000000,6,[0,3,4,2]),(0xc0c0c0c0c0c0c0c0,6,[0,3,4,5]),(0xa0a0a0a0a0a0a0a0,6,[4,1,3,5]),(0xaaaa0000aaaa,6,[1,2,3,5]),(0xffffffff00000000,8,[0,4,1,3,2]),(0xf0f0f0f0f0f0f0f0,8,[0,4,1,3,5]),(0xaaaaaaaaaaaaaaaa,9,[1,4,3,2,5])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 5) stop_B s0_B s0_L rfl,mkSlice (w := 16) stop_B s1_B s1_L rfl,phaseSlice (w := 20) (flip := true) s1_B s1_L rfl,mkSlice (w := 9) stop_B s2_B s2_L rfl,mkSlice (w := 17) stop_B s1_B s1_L rfl,mkSlice (w := 4) stop_B s3_B s3_L rfl,mkSlice (w := 36) stop_B s4_B s4_L rfl,mkSlice (w := 36) stop_B s2_B s2_L rfl,mkSlice (w := 1) stop_B s5_B s5_L rfl,mkSlice (w := 8) stop_B s5_B s5_L rfl,mkSlice (w := 5) stop_B s2_B s2_L rfl,mkSlice (w := 24) stop_B s2_B s2_L rfl,mkSlice (w := 34) stop_B s6_B s6_L rfl,mkSlice (w := 6) stop_B s6_B s6_L rfl,mkSlice (w := 35) stop_B s7_B s7_L rfl,mkSlice (w := 7) stop_B s7_B s7_L rfl,mkSlice (w := 3) stop_B s8_B s8_L rfl,mkSlice (w := 33) stop_B s9_B s9_L rfl,mkSlice (w := 48) stop_B s10_B s10_L rfl,mkSlice (w := 49) stop_B s10_B s10_L rfl,mkSlice (w := 0) stop_B s11_B s11_L rfl,mkSlice (w := 34) stop_B s12_B s12_L rfl,mkSlice (w := 6) stop_B s12_B s12_L rfl,mkSlice (w := 5) stop_B s13_B s13_L rfl,mkSlice (w := 1) stop_B s14_B s14_L rfl,mkSlice (w := 32) stop_B s15_B s15_L rfl,mkSlice (w := 4) stop_B s16_B s16_L rfl,mkSlice (w := 1) stop_B s17_B s17_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (0,[])) (RL (27,[(3,0,4),(1,2,5)]))) (RL (26,[(2,0,1),(0,3,4)]))) (RN (RN (RL (25,[(0,3,4)])) (RL (27,[(2,3,4),(2,1,2)]))) (RL (23,[(1,0,2)])))) (RN (RN (RN (RL (24,[])) (RL (27,[(3,2,3),(0,4,5)]))) (RL (26,[(1,3,4),(0,0,5)]))) (RN (RL (15,[])) (RL (27,[(0,3,4),(2,2,5),(3,0,3)]))))) (RN (RN (RN (RN (RL (6,[])) (RL (27,[(0,2,3),(1,1,5)]))) (RL (26,[(0,1,2),(0,3,4)]))) (RN (RN (RL (27,[])) (RL (27,[(2,1,2),(3,2,4)]))) (RL (26,[(1,1,4)])))) (RN (RN (RN (RL (18,[(3,0,2)])) (RL (27,[(3,1,3),(1,2,5)]))) (RL (27,[(2,1,2),(0,3,4)]))) (RN (RL (18,[(0,0,2)])) (RL (27,[(1,0,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (3,[])) (RL (27,[(0,2,3),(1,0,5),(1,1,2)]))) (RL (21,[(0,1,3),(2,0,4)]))) (RN (RN (RL (26,[(2,2,3)])) (RL (27,[(3,2,4),(2,1,2),(2,3,6)]))) (RL (26,[(0,1,2),(1,3,4)])))) (RN (RN (RN (RL (23,[])) (RL (27,[(0,1,3)]))) (RL (27,[(3,2,3),(2,1,2),(2,3,6)]))) (RN (RL (22,[(2,1,3)])) (RL (27,[(0,0,2),(1,0,2)]))))) (RN (RN (RN (RN (RL (10,[])) (RL (27,[(0,2,3),(1,1,2)]))) (RL (27,[(0,3,4),(2,2,5)]))) (RN (RN (RL (26,[(2,0,1)])) (RL (27,[(0,2,4),(2,1,5)]))) (RL (27,[(0,2,4),(2,3,5),(0,0,3)])))) (RN (RN (RN (RL (18,[(0,1,2),(2,0,3)])) (RL (27,[(3,2,4),(0,3,4)]))) (RL (18,[(3,0,1)]))) (RN (RL (26,[(2,3,4)])) (RL (27,[(2,0,2),(0,2,4)]))))))) (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (27,[(3,0,4)]))) (RL (26,[(3,1,4),(1,3,5)]))) (RN (RN (RL (26,[(1,1,3)])) (RL (27,[(1,1,2),(0,3,5)]))) (RL (26,[(0,1,2),(1,3,5),(1,3,4)])))) (RN (RN (RN (RL (11,[])) (RL (27,[(3,2,3),(1,1,2)]))) (RL (27,[(0,2,3),(2,0,5)]))) (RN (RL (18,[(0,0,1)])) (RL (27,[(3,0,3),(1,1,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (27,[(0,2,3),(0,4,5)]))) (RL (27,[(0,0,2)]))) (RN (RN (RL (21,[(2,1,3)])) (RL (27,[(0,2,4),(2,0,5)]))) (RL (27,[(0,0,3),(1,1,2)])))) (RN (RN (RN (RL (14,[])) (RL (27,[(2,1,2),(3,2,4),(0,3,4)]))) (RL (27,[(0,2,4),(2,3,5),(0,3,4)]))) (RN (RL (26,[(2,0,1),(2,3,4)])) (RL (27,[(2,0,2),(3,0,2)])))))) (RN (RN (RN (RN (RN (RL (13,[])) (RL (27,[(3,2,4),(0,2,3),(2,0,6)]))) (RL (22,[(1,1,3)]))) (RN (RN (RL (20,[(2,3,4)])) (RL (27,[(2,1,2),(0,2,4)]))) (RL (26,[(0,3,4),(2,0,5)])))) (RN (RN (RN (RL (17,[])) (RL (27,[(0,1,3),(0,2,4)]))) (RL (27,[(0,3,4)]))) (RN (RL (25,[(1,3,4)])) (RL (27,[(3,2,4),(0,0,2)]))))) (RN (RN (RN (RN (RL (8,[])) (RL (27,[(3,2,4),(0,2,3)]))) (RL (22,[(1,1,3),(0,0,4)]))) (RN (RN (RL (26,[(0,3,4)])) (RL (27,[(3,2,4),(2,3,5)]))) (RL (27,[(3,0,3)])))) (RN (RN (RN (RL (21,[(3,1,3)])) (RL (27,[(1,1,2),(0,3,5),(0,3,4)]))) (RL (22,[(0,1,3),(1,2,4)]))) (RN (RL (18,[(2,0,1)])) (RL (27,[(3,0,2),(1,1,2)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (12,[])) (RL (27,[(3,0,4),(2,2,5)]))) (RL (26,[(2,0,1),(3,3,4)]))) (RN (RN (RL (25,[(3,3,4)])) (RL (27,[(1,1,2)]))) (RL (23,[(3,2,3)])))) (RN (RN (RN (RL (2,[])) (RL (27,[(3,2,3),(2,4,5)]))) (RL (27,[(0,2,3),(1,0,5)]))) (RN (RL (18,[(1,1,2)])) (RL (27,[(3,0,3),(0,3,4),(1,1,2)]))))) (RN (RN (RN (RN (RL (22,[])) (RL (27,[(0,2,3),(2,1,5)]))) (RL (26,[(3,1,4),(2,3,4)]))) (RN (RN (RL (21,[(1,1,3)])) (RL (27,[(0,2,4)]))) (RL (27,[(0,0,3)])))) (RN (RN (RN (RL (21,[(0,1,3)])) (RL (27,[(3,1,3)]))) (RL (27,[(2,1,2),(3,2,4),(2,3,6),(0,3,4)]))) (RN (RL (25,[(0,3,4),(2,2,5)])) (RL (27,[(2,0,2),(2,4,5)])))))) (RN (RN (RN (RN (RN (RL (18,[])) (RL (27,[(0,2,3),(2,0,5),(1,1,2)]))) (RL (21,[(0,1,3),(1,2,4)]))) (RN (RN (RL (18,[(0,1,2),(1,0,3)])) (RL (27,[(2,1,2)]))) (RL (26,[(2,3,4),(0,1,2)])))) (RN (RN (RN (RL (18,[(2,1,2)])) (RL (27,[(0,1,3),(1,2,5)]))) (RL (27,[(3,2,3),(1,1,2),(0,3,6)]))) (RN (RL (25,[(2,3,4)])) (RL (27,[(0,0,2),(1,1,2)]))))) (RN (RN (RN (RN (RL (19,[])) (RL (27,[(2,1,2),(0,2,3)]))) (RL (21,[(1,1,3),(0,0,4)]))) (RN (RN (RL (26,[(3,1,3)])) (RL (27,[(3,2,4),(0,2,4)]))) (RL (27,[(3,2,4),(0,0,3)])))) (RN (RN (RN (RL (16,[])) (RL (27,[(0,3,4),(1,1,2)]))) (RL (22,[(0,1,3),(2,0,4)]))) (RN (RL (26,[(1,3,4)])) (RL (27,[(3,0,2)]))))))) (RN (RN (RN (RN (RN (RN (RL (7,[])) (RL (27,[(0,2,3)]))) (RL (19,[(0,1,2)]))) (RN (RN (RL (23,[(1,2,3)])) (RL (27,[(2,1,2),(2,3,5)]))) (RL (26,[(2,3,4),(0,1,2),(1,3,6)])))) (RN (RN (RN (RL (18,[(0,1,2)])) (RL (27,[(3,2,3),(2,1,2)]))) (RL (27,[(0,2,3),(2,4,5)]))) (RN (RL (22,[(3,1,3)])) (RL (27,[(0,0,2),(2,4,5)]))))) (RN (RN (RN (RN (RL (21,[])) (RL (27,[(2,1,2),(0,2,3),(2,4,6)]))) (RL (27,[(2,0,2)]))) (RN (RN (RL (22,[(0,1,3)])) (RL (27,[(0,2,4),(2,3,5)]))) (RL (27,[(0,0,3),(0,2,4)])))) (RN (RN (RN (RL (18,[(3,1,2)])) (RL (27,[(0,3,4),(0,2,4)]))) (RL (27,[(3,2,4),(2,3,5),(0,3,4)]))) (RN (RL (26,[(0,1,2),(1,3,5)])) (RL (27,[(2,0,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (20,[])) (RL (27,[(3,2,3),(0,2,3)]))) (RL (26,[(0,1,2)]))) (RN (RN (RL (26,[])) (RL (27,[(2,1,2),(3,2,4),(2,3,6)]))) (RL (26,[(0,3,4),(1,1,5)])))) (RN (RN (RN (RL (9,[])) (RL (27,[(3,2,4),(0,1,3)]))) (RL (27,[(0,3,4),(1,2,5)]))) (RN (RL (26,[(3,3,4)])) (RL (27,[(1,0,2)]))))) (RN (RN (RN (RN (RL (4,[])) (RL (27,[(3,2,3)]))) (RL (26,[(3,3,4),(0,1,2)]))) (RN (RN (RL (26,[(3,1,4)])) (RL (27,[(3,2,4)]))) (RL (27,[(3,0,3),(0,3,4)])))) (RN (RN (RN (RL (25,[])) (RL (27,[(2,3,4)]))) (RL (22,[(2,1,3),(3,1,3)]))) (RN (RL (26,[(2,0,1),(1,3,4)])) (RL (27,[(0,0,4)])))))))))
def stop_t : Tabs := (176,118,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (13,12)) (RL (26,54))) (RN (RL (20,60)) (RL (20,5)))) (RN (RN (RL (52,54)) (RL (27,63))) (RN (RL (11,3)) (RL (43,33))))) (RN (RN (RN (RL (13,5)) (RL (28,44))) (RN (RL (53,55)) (RL (13,3)))) (RN (RN (RL (52,36)) (RL (37,41))) (RL (11,35))))) (RN (RN (RN (RN (RL (13,9)) (RL (15,5))) (RN (RL (52,48)) (RL (39,9)))) (RN (RN (RL (43,35)) (RL (21,17))) (RN (RL (31,63)) (RL (58,10))))) (RN (RN (RN (RL (30,62)) (RL (39,54))) (RN (RL (37,45)) (RL (28,4)))) (RN (RN (RL (28,60)) (RL (29,23))) (RL (30,24)))))) (RN (RN (RN (RN (RN (RL (39,38)) (RL (37,47))) (RN (RL (43,42)) (RL (28,16)))) (RN (RN (RL (52,60)) (RL (52,44))) (RN (RL (59,51)) (RL (52,4))))) (RN (RN (RN (RL (20,22)) (RL (59,63))) (RN (RL (28,22)) (RL (27,18)))) (RN (RN (RL (43,41)) (RL (15,14))) (RL (53,61))))) (RN (RN (RN (RN (RL (26,18)) (RL (39,33))) (RN (RL (11,7)) (RL (53,45)))) (RN (RN (RL (58,42)) (RL (26,14))) (RL (11,25)))) (RN (RN (RN (RL (39,35)) (RL (15,3))) (RN (RL (26,2)) (RL (31,23)))) (RN (RN (RL (30,22)) (RL (39,45))) (RL (11,19))))))) (RN (RN (RN (RN (RN (RN (RL (11,9)) (RL (20,54))) (RN (RL (28,24)) (RL (26,16)))) (RN (RN (RL (37,5)) (RL (52,16))) (RN (RL (30,14)) (RL (43,45))))) (RN (RN (RN (RL (11,10)) (RL (43,3))) (RN (RL (13,1)) (RL (26,46)))) (RN (RN (RL (43,47)) (RL (13,7))) (RL (13,61))))) (RN (RN (RN (RN (RL (39,7)) (RL (20,48))) (RN (RL (58,50)) (RL (43,63)))) (RN (RN (RL (39,47)) (RL (21,61))) (RN (RL (37,33)) (RL (59,35))))) (RN (RN (RN (RL (26,10)) (RL (11,41))) (RN (RL (58,48)) (RL (28,8)))) (RN (RN (RL (37,36)) (RL (29,25))) (RL (37,61)))))) (RN (RN (RN (RN (RN (RL (39,55)) (RL (39,51))) (RN (RL (31,55)) (RL (29,60)))) (RN (RN (RL (21,5)) (RL (53,49))) (RN (RL (13,41)) (RL (52,45))))) (RN (RN (RN (RL (28,12)) (RL (26,22))) (RN (RL (26,24)) (RL (27,55)))) (RN (RN (RL (26,62)) (RL (20,0))) (RL (20,18))))) (RN (RN (RN (RN (RL (20,16)) (RL (26,8))) (RN (RL (20,4)) (RL (11,18)))) (RN (RN (RL (58,62)) (RL (30,54))) (RL (59,57)))) (RN (RN (RN (RL (13,45)) (RL (27,19))) (RN (RL (20,12)) (RL (39,22)))) (RN (RN (RL (58,56)) (RL (15,45))) (RL (15,47)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D3 : BTree StP := BL []
theorem stop_I3 : LevelNT true stop_T 3 stop_D3 := levelEmpty
noncomputable def stop_G4x0 : List StP := [([w3,w41,w6,w0,w67],[1,2,5,11,16,17,30,48,77,116])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G4x0_ok : K true stop_T stop_t 3 stop_D3 stop_G4x0 = true := by decide +kernel
noncomputable def stop_D4 : BTree StP := (BL stop_G4x0)
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := (LL stop_B stop_W stop_I3 stop_G4x0_ok)
noncomputable def stop_G5x0 : List StP := [([w8,w17,w14,w0,w1,w5],[1,3,5,6,9,10,14,15,18,21,25,77]),([w8,w83,w3,w2,w0,w1],[2,5,6,8,10,11,14,25,29,30,77]),([w8,w17,w3,w30,w0,w1],[2,6,7,9,11,16,28,77,82]),([w12,w35,w3,w19,w0,w1],[1,2,4,5,6,7,8,11,12,16,28,33,101]),([w83,w12,w4,w3,w0,w1],[1,4,10,11,12,16,28,33,108]),([w12,w35,w58,w6,w0,w1],[4,10,12,16,17,22,28,30,45,65]),([w11,w12,w35,w3,w0,w1],[1,4,6,7,11,12,16,22,28,33]),([w12,w3,w6,w0,w67,w1],[1,3,11,16,19,22,28,65,77,97]),([w84,w11,w12,w4,w3,w1],[1,4,6,7,10,11,12,16,28,33]),([w45,w3,w32,w6,w0,w1],[1,2,3,4,5,7,9,11,12,13,18,28]),([w35,w3,w32,w6,w0,w1],[1,2,4,5,7,10,11,12,13,16,28,45]),([w13,w35,w3,w19,w2,w1],[1,2,4,5,6,7,8,11,12,13,16,22,28,31,122]),([w4,w106,w6,w33,w0,w1],[1,2,3,6,7,8,9,11,12,20,28,82]),([w20,w83,w4,w3,w2,w1],[1,2,4,5,6,8,11,12,13,33,36,131]),([w3,w6,w2,w0,w107,0xffffaaa0ffffaa00],[1,3,8,10,11,12,13,16,19,28,34,44,104]),([w3,w41,w6,w0,w15,w25],[1,2,3,4,5,6,7,8,11,16,17,19,36,119,0]),([w3,w6,w2,w0,w67,w23],[1,2,3,4,5,8,11,17,19,20,22,28,48,0]),([w20,w3,w6,w2,w0,w67],[1,2,3,4,5,8,11,16,17,19,20,22,28,131]),([w17,w85,w4,w0,w1,w5],[1,5,7,11,20,21,23,27,35,54]),([w17,w4,w3,w68,w0,w1],[1,2,3,7,8,11,14,18,20,28,64])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
noncomputable def stop_G5x1 : List StP := [([0xfff0aaaffffaaaa,w12,w3,w6,w0,w1],[1,3,6,7,9,11,14,18,65,77,97]),([w4,w3,w32,w6,w0,w46],[1,2,3,4,5,7,9,11,12,13,18,28]),([0x3000f03030f0f0,w4,w3,w6,w0,w1],[2,5,7,9,10,11,14,18,20,28,30])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := by decide +kernel
noncomputable def stop_G5x2 : List StP := [([w4,w6,w105,w33,w0,w1],[2,4,6,7,8,9,11,12,20,28,41,44,82]),([w28,w17,w14,w4,w0,w1],[1,3,4,6,8,9,11,14,15,20,21,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := by decide +kernel
noncomputable def stop_D5 : BTree StP := (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL stop_G5x2))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) (LL stop_B stop_W stop_I4 stop_G5x2_ok))
noncomputable def stop_G6x0 : List StP := [([w8,w12,w3,w19,w6,w0,w1],[1,2,3,4,5,6,7,9,11,14,18,22,25,28,65,119,120,143]),([w8,w12,w3,w6,w0,w15,w1],[1,2,3,4,5,6,7,8,11,14,16,19,22,28,40,65,119,120,143]),([w8,w29,w12,w3,w6,w0,w1],[1,2,3,4,5,6,7,9,11,14,16,22,25,28,33,119,120]),([w8,w11,w12,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,11,14,18,19,22,25,28,33,119,120]),([w8,w14,w31,w2,w0,w1,w5],[1,3,4,6,8,9,11,14,15,21,25,27]),([w8,w17,w3,w6,w0,w1],[1,2,3,4,5,7,8,9,10,14,17,18,25,28,119,120,121]),([w8,w3,w30,w6,w0,w1],[1,2,3,4,5,7,8,9,11,13,15,16,17,25,50,119,120,121]),([w8,w3,w19,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,11,13,14,16,22,28,40,121,0]),([w8,w11,w3,w2,w0,w15,w1],[1,2,3,4,5,6,8,11,14,33,36,40,119,140]),([w8,w29,w11,w3,w2,w0,w1],[1,2,3,4,5,7,8,14,15,17,22,25,0]),([w8,w29,w17,w3,w2,w0,w1],[2,3,4,5,7,9,10,11,14,17,25,36,119,0]),([w8,w3,w30,w2,w10,w0,w1],[1,4,5,6,7,9,11,12,15,16,21,23,27,35,119,0]),([w8,w3,w19,w30,w2,w0,w1],[1,2,4,5,7,9,10,11,12,13,14,16,33,119,0]),([w29,w17,w4,w27,w3,w0,w1],[1,3,4,5,6,7,9,11,12,13,18,31,36,82]),([w12,w4,w6,w108,w0,w1],[1,2,3,4,5,6,9,12,17,19,22,26,28,44,119,122,127]),([w12,w4,w6,w109,w0,w1],[1,2,3,4,5,6,7,9,12,17,21,29,44,119,127]),([w45,w12,w3,w6,w0,w1],[1,2,3,4,5,8,11,12,18,19,21,28,44,122,136,143])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
noncomputable def stop_G6x1 : List StP := [([0xa0a0a0aaaaaaaaa,w12,w4,w3,w19,w0,w1],[1,2,3,5,7,8,9,11,12,16,20,22,28,29,44,119]),([w12,w3,w19,w6,w0,w1,w25],[1,2,3,4,5,6,7,9,11,12,18,20,22,28,36,119,120,143,0]),([w12,w4,w3,w19,w0,w15,w1],[1,2,3,4,5,6,7,8,11,12,16,18,22,28,36,40,101,0]),([w12,w35,w3,w6,w0,w15,w1],[2,4,5,7,8,11,16,19,20,22,28,36,44,119,196,0]),([w12,w35,w3,w6,w0,w1],[1,2,3,4,5,7,8,11,12,16,19,22,28,44,122,127,136,143,0]),([w12,0x5550555055005500,w3,w6,w0,w15,w1],[1,2,3,5,6,8,9,11,14,16,19,20,22,28,36,119,143,145]),([w12,w3,w6,w0,w15,w1,w25],[1,2,3,4,5,6,7,8,11,12,16,19,20,22,28,36,119,120,0]),([w12,w4,w58,w6,w0,w15,w1],[1,3,5,9,11,14,16,17,18,19,20,22,28,36,119,120,0]),([w11,w12,w4,w3,w0,w15,w1],[1,3,4,6,11,16,18,19,22,28,33,36,40,119,0]),([w29,w12,w3,w6,w0,w1,w25],[1,2,3,4,5,6,7,9,11,12,16,20,22,28,33,119,120]),([w29,w11,w12,w4,w3,w0,w1],[1,2,3,4,5,6,7,8,11,12,16,18,22,28,33,122,0]),([w12,w4,w3,w6,w0,w110,w1],[1,2,3,5,6,7,8,11,14,16,20,22,28,45,119,120,143,157]),([w4,w3,w32,w0,w42,w1,w5],[1,5,9,16,20,23,26,27,35,38,44]),([w4,w3,w32,w6,w10,w0,w1],[2,4,5,6,7,9,11,16,18,19,20,23,27,30,35,52,65,119,120]),([w4,w3,w19,w32,w6,w0,w1],[1,2,3,4,5,6,7,9,11,12,16,18,19,65,119,120,125,0]),([w4,w3,w32,w6,w0,w15,w1],[1,2,3,5,6,7,8,11,13,14,16,19,20,28,65,67,119,125,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
noncomputable def stop_G6x2 : List StP := [([w29,w4,w3,w32,w6,w0,w1],[1,2,3,4,5,6,7,9,11,12,13,16,19,28,33,119,122]),([w11,w4,w3,w32,w6,w0,w1],[1,2,3,4,5,6,7,8,11,12,16,18,19,33,67,119,122]),([w13,w17,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,18,28,46,120,122,129]),([w13,w4,w3,w30,w6,w0,w1],[1,2,3,4,5,7,8,9,11,12,15,16,46,120,122,129]),([w13,w45,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,28,29,46,122,136,0]),([w13,w4,w3,w19,w2,w15,w1],[1,2,3,4,5,6,8,9,11,13,16,22,28,33,36,40,65,122,0]),([w13,w35,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,11,12,13,16,19,28,46,121,122,127,136,0]),([w31,w2,w26,w0,w1,w25,w5],[4,6,8,10,11,12,15,20,21,27,30,31]),([w114,w17,w4,w3,w6,w0,w1],[1,2,3,4,5,6,8,9,11,12,18,28,31,60,120]),([w35,w3,w19,w2,w0,w1],[1,2,3,4,5,7,8,10,11,13,14,16,20,22,28,36,121,122,127,0]),([w83,w4,w3,w2,w0,w1],[1,2,3,5,8,10,11,13,14,18,20,33,36,122,131,0]),([w35,w58,w3,w6,w2,w0,w1],[1,2,4,5,8,10,11,13,16,19,20,22,28,36,136,143,0]),([w11,w35,w3,w2,w0,w1],[1,2,3,4,5,7,8,10,11,13,14,16,19,20,22,121,127,140,0]),([w4,w3,w41,w6,w0,w15,w1],[1,2,3,5,6,7,8,11,12,13,16,19,28,36,83,119,121,0]),([w11,w4,w3,w2,w0,w110,w1],[1,2,3,5,6,8,11,14,19,20,119,121,140]),([w11,w4,w3,w41,w6,w0,w1],[1,2,3,5,6,7,8,11,12,16,18,19,33,68,83,119,121,127,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
noncomputable def stop_G6x3 : List StP := [([0xffff0000ffff00,w4,w3,w6,w2,w0],[1,3,4,6,8,10,12,13,14,16,17,28,48,56,62,63,94,119,122]),([w16,w85,w4,w2,w0,w1,w5],[2,3,5,6,7,10,12,16,17,20,22,25,33,37]),([w17,w4,w3,w30,w0,w1],[1,2,3,4,7,9,10,11,12,13,14,18,28,54,131,0]),([w4,w3,w68,w2,w10,w0,w1],[2,4,5,6,7,8,10,11,13,14,16,18,20,22,30,65,121,124,0]),([w4,w3,0xf000f0f000000000,w68,w2,w0,w1],[1,2,5,6,7,10,11,12,13,14,16,20,22,119,120])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := by decide +kernel
noncomputable def stop_G6x4 : List StP := [([w4,w3,w6,w2,w37,w15,w1],[1,3,5,6,7,8,13,14,16,19,20,22,28,43,44,107,119,121,217]),([w11,w4,w3,w6,w2,w37,w1],[1,2,3,5,6,7,8,9,14,15,16,18,19,20,22,25,33,43,218]),([w4,w3,w106,w2,w0,w1,w5],[1,2,3,7,11,13,14,15,18,19,20,22,34,119]),([w16,w14,w4,w2,w71,w0,w1],[1,2,3,4,5,6,7,11,12,13,16,17,19,33,37,66,119]),([w14,w4,w2,w0,w54,w1,w5],[1,3,5,6,7,8,11,15,16,20,21,23,27,57,119,147]),([w4,w44,w6,w2,w0,w15,w1],[2,3,5,6,7,8,10,11,13,14,16,19,20,28,36,119,121]),([w11,w4,w44,w6,w2,w0,w1],[1,2,3,5,6,7,8,11,14,15,16,19,20,25,33,41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := by decide +kernel
noncomputable def stop_G6x5 : List StP := [([w8,w31,w2,w26,w0,w1,w5],[2,3,4,6,8,10,12,15,17,21,25,31]),([w8,w16,w14,w2,w0,w1,w5],[2,3,4,6,7,10,12,15,16,17,21,25,33,34]),([0xaaa00000aa00,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,7,8,11,14,16,17,20,22,25,28,36,119,140]),([w3,w6,w2,w0,0xfff05550ff005500,w15,w1],[1,2,3,5,6,8,9,10,11,14,16,17,20,22,25,28,36,121]),([w14,w31,w4,w2,w71,w0,w1],[2,3,4,5,6,7,10,11,12,13,16,17,19,33,37,66,119]),([w14,w31,w2,w0,w1,w25,w5],[1,3,4,6,7,8,9,10,11,12,15,20,21,27]),([w3,w6,w2,w0,w67,w1,w5],[1,2,3,4,5,8,16,17,19,20,22,26,52,121,168]),([w20,w16,w11,w4,w3,w2,w1],[1,2,3,4,5,6,7,8,11,12,13,15,16,18,21,33,62,86,127,133]),([w3,w6,w2,w0,w15,w1,0xffffaaa0ffffaa00],[1,2,3,4,5,7,8,10,11,13,16,19,20,22,28,36,119,121,140,154,0]),([w60,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,11,13,14,16,22,28,40,88,119,121]),([0xaaaaa00aaaaaa,w3,w6,w2,w0,w15,w1],[1,2,3,5,6,7,8,11,14,16,17,20,22,25,28,36,119,121]),([w11,w60,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,11,14,15,16,18,22,25,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := by decide +kernel
noncomputable def stop_G6x6 : List StP := [([w8,w16,w11,w3,w2,w0,w1],[1,2,3,4,5,7,8,14,15,17,22,25,138]),([w17,w16,w4,w27,w3,w0,w1],[1,3,4,6,9,11,12,13,18,21,31,54]),([w11,w4,w3,w2,w0,w54,w1],[1,2,3,5,6,8,11,14,19,20,21,119,140]),([w17,w20,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,28,41,47,121,122,131,134]),([w35,w3,w6,w2,w0,w107,w1],[1,2,4,5,8,13,16,17,19,20,22,28,34,36,121,154,0]),([w29,w20,w3,w6,w2,w0,w25],[1,2,3,4,5,6,7,8,9,14,16,17,20,22,25,28,131,208]),([w29,w20,w11,w4,w3,w2,w1],[1,2,3,4,5,6,7,8,11,12,13,15,16,18,33,62,86,127,131,0]),([w84,w11,w4,w3,w2,w1],[1,2,3,4,5,6,7,8,10,11,12,13,14,16,19,21,121,127,140,0]),([w4,w3,w41,w6,w18,w0],[1,3,4,7,12,13,14,17,18,21,34,48,56,103,119,121,122,132]),([w17,w4,w3,w2,w0,w54,w1],[1,2,3,5,6,7,10,11,13,14,16,20,21,28,124,129,146,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := by decide +kernel
noncomputable def stop_G6x7 : List StP := [([w8,w17,w27,w3,w0,w1,w5],[1,2,3,4,5,6,9,11,18,21,25,26,31,37,50,60,121]),([w8,w69,w2,w0,w1,w5],[1,2,4,5,6,10,12,13,14,17,25,30,37,46,90,119]),([w8,w9,w7,w26,w0,w1,w5],[1,2,3,4,5,6,12,16,17,25,39,105,119]),([w8,w19,w2,w26,w0,w1,w5],[1,2,4,6,8,12,15,16,17,21,22,25,26,30,31,119,147,156]),([w8,w9,w14,w7,w0,w1,w5],[1,3,4,5,6,11,12,14,16,25,26,27,39,42,119]),([w8,w14,w19,w2,w0,w1,w5],[1,3,4,5,6,8,9,14,15,16,18,19,21,25,119,120,147,0]),([w8,w14,w2,w10,w0,w1,w5],[1,4,5,6,7,9,11,12,15,16,21,23,27,35,57,119,0]),([w8,w17,w3,w7,w0,w1,w5],[1,3,4,6,7,8,9,11,12,15,21,23,26,27,28,39,119,0]),([w8,w17,w16,w3,w2,w0,w1],[2,3,4,5,6,7,9,10,11,14,16,17,21,25,28,119,0]),([w84,w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,16,21,28,119,122,0]),([0xf0f0f00ffffff00,w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,11,12,18,19,28,119,127]),([w69,w2,w0,w1,w25,w5],[1,2,4,5,6,10,12,13,17,20,30,37,46,90,119,123]),([w16,w4,w3,w32,w6,w0,w1],[1,2,3,4,5,7,9,11,12,15,19,29,70,119,122]),([w17,w4,w3,w32,w0,w1,w5],[2,4,6,9,10,14,15,16,18,20,21,26,30,71,119,122]),([w13,w17,w4,w3,w7,w1,w5],[1,3,4,6,8,9,11,12,15,18,24,31]),([w13,w45,w3,w7,w2,w1,w5],[1,2,3,4,5,6,8,9,11,12,15,29,31,187])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := by decide +kernel
noncomputable def stop_G6x8 : List StP := [([w45,w2,w26,w0,w1,w5],[2,4,8,10,13,14,15,17,18,20,21,24,30,31,122,133,156,187]),([w45,w14,w3,w2,w0,w1,w5],[1,3,4,6,7,8,9,11,12,15,29]),([w17,w14,w4,w3,w0,w1,w5],[1,3,4,6,8,9,11,12,15,18,21]),([w45,w14,w2,w0,w1,w5],[1,2,3,4,6,9,10,12,13,14,15,17,34,38,122,133,147]),([w17,w14,w4,w0,w1,w5],[1,2,3,4,6,9,10,12,14,15,17,18,34,38,122,133,0]),([0xffff0000ffff000,w4,w3,w2,w0,w5],[1,2,3,4,6,8,10,12,13,14,15,16,17,21,48,87,119]),([w4,w3,w2,w0,0xff0f00f0ff0f00f0,w5],[1,3,4,5,6,10,11,12,13,14,16,34,48,51,56,68,119]),([w72,w2,w0,w48,w25,w5],[3,4,5,6,9,11,13,14,15,19,20,26,27,31,119,120,136]),([w4,w72,w2,w0,w112,w1,w5],[1,8,11,16,19,20,23,26,27,35,111]),([w4,w72,w2,w10,w0,w1,w5],[1,6,8,9,11,16,19,20,23,26,27,31,35,36]),([0x3330330033303300,w2,w0,w48,w25,w5],[1,3,4,5,6,7,11,14,15,16,19,20,27,31,119,120,136]),([w3,w2,w0,w112,w48,w25,w5],[1,3,4,5,6,7,11,15,16,17,19,20,23,26,31,112,120]),([w35,w58,w3,w2,w0,w1,w5],[1,2,4,8,10,13,16,19,20,22,26,36]),([w20,w4,w3,w30,w6,w0,w1],[1,2,3,4,5,7,8,9,11,12,37,47,64,121,134,208]),([w20,w4,w3,w19,w2,w15,w1],[1,2,4,5,6,8,11,12,13,16,19,28,36,47,88,121,131,0]),([w4,w3,w6,w2,0xf0fff00000ff0000,w0,w1],[1,2,3,4,5,6,8,11,12,15,16,18,19,21,119,121,122,131]),([w3,w6,w2,w0,w15,w25,w23],[1,2,3,4,5,6,7,8,11,14,16,17,19,20,22,28,36,119,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := by decide +kernel
noncomputable def stop_G6x9 : List StP := [([w20,w3,w6,w2,w0,w15,w25],[1,2,3,4,5,6,8,9,11,14,16,17,19,20,22,25,28,119,131,0]),([w85,w4,w2,w10,w0,w1,w5],[1,3,5,6,7,11,16,20,22,23,27,35,37,57,119,0]),([w17,w4,w3,w61,w0,w1,w5],[1,2,6,8,9,12,14,17,23,26,35,37,38,119,121,131,0]),([w17,w4,w3,0xf030f03030303030,w0,w1,w5],[2,4,6,9,10,14,15,16,18,20,21,26,30,61,119,121]),([0xccc0c0c0ccc0ccc,w4,w68,w2,w0,w1,w5],[2,3,5,7,8,10,12,16,17,18,20,22,23,84,119,120])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := by decide +kernel
noncomputable def stop_G6x10 : List StP := [([w11,w4,w3,w2,w37,w1,w5],[1,2,3,6,7,9,11,15,16,18,19,20,23,33,34,43]),([w4,w3,w106,w6,w2,w0,w1],[1,2,3,5,7,8,11,13,14,18,19,20,22,28,119,0]),([w11,w4,0xcccc0c00cccccc00,w6,w2,w0,w1],[1,2,3,5,6,7,8,11,14,15,16,20,22,25,33,41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := by decide +kernel
noncomputable def stop_G6x11 : List StP := [([0xa00aaaaaa00aaaa,w11,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,11,14,15,16,18,22,25,33])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x11_ok : K true stop_T stop_t 5 stop_D5 stop_G6x11 = true := by decide +kernel
noncomputable def stop_G6x12 : List StP := [([w13,w4,w3,w7,w2,w46,w5],[1,2,3,4,5,6,8,9,11,12,15,29,31,188]),([w31,w36,w4,w3,w0,w1,w5],[1,3,5,6,9,11,20,23,27,37,38,44]),([w11,w36,w4,w3,w0,w1,w5],[1,2,3,5,6,7,8,15,18,19,20,22,23,24,33,119]),([w16,w36,w4,w3,w6,w0,w1],[1,2,3,5,6,7,8,9,11,14,16,20,22,25,28,33,70,119,120,122]),([w29,w36,w4,w3,w6,w0,w1],[1,2,3,5,6,7,8,9,11,14,16,20,22,25,28,33,119,120,122]),([w11,w36,w4,w3,w6,w0,w1],[1,2,3,5,6,7,8,11,14,15,16,18,19,20,22,25,33,119,120]),([w4,w3,w6,w2,w0,w70,w1],[2,5,7,9,13,18,20,23,27,28,30,35,52,120,0]),([w11,w4,w3,w87,w6,w0,w1],[1,2,3,5,6,7,8,11,14,16,18,20,22,25,33]),([w4,w2,w26,w0,w46,w5],[2,4,8,10,13,14,15,17,18,20,21,24,30,31,122,133,156,188]),([w14,w4,w3,w2,w0,w46,w5],[1,3,4,6,8,9,11,12,15,18,21]),([w14,w4,w2,w0,w46,w5],[1,2,3,4,6,9,10,12,13,14,15,17,34,38,122,133,147]),([w11,0xf00ffffff00ff00,w4,w3,w2,w0,w1],[1,2,3,5,6,8,11,13,14,19,20,21,22,140]),([w11,w4,w3,0xf0f00000f0f0f000,w6,w0,w1],[1,2,3,5,6,7,8,11,12,13,18,19,22,33,68,121,127,131]),([w11,0xf00fff0ff00ff00,w4,w3,w2,w0,w1],[1,2,3,5,6,8,11,13,14,19,20,22,121,140]),([w88,w4,w3,w41,w6,w0],[1,3,4,6,12,13,14,16,17,19,34,51,56,119,121,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x12_ok : K true stop_T stop_t 5 stop_D5 stop_G6x12 = true := by decide +kernel
noncomputable def stop_G6x13 : List StP := [([w12,w4,w3,w6,0xff00f000ff000000,w0,w1],[1,2,3,4,7,9,11,12,18,21,28,34,40,44,48,85,119,143]),([w12,w4,w3,w6,0xf0f0fff00000ff00,w0,w1],[1,2,3,4,5,6,7,8,11,16,19,20,22,25,26,44,119,143]),([w36,w4,w3,w19,w0,w1,w5],[1,2,5,6,9,15,16,18,20,22,23,24,35,38,75,102,119]),([w36,w4,w3,w30,w0,w1,w5],[1,2,6,9,10,11,13,16,20,23,24,37,38,61,119]),([w4,w3,w2,w0,0xffcfff0fcccc0000,w1,w5],[2,3,7,8,9,13,18,20,23,26,32,35])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x13_ok : K true stop_T stop_t 5 stop_D5 stop_G6x13 = true := by decide +kernel
noncomputable def stop_G6x14 : List StP := [([w12,w4,w3,w6,w0,w46],[1,2,3,4,5,6,8,11,12,19,21,29,44,122,136,143]),([w12,w4,w3,w19,w0,w1,w53],[1,2,3,4,5,6,7,8,9,11,12,16,18,22,25,29,81,119]),([w11,w12,w4,w3,w0,w1,w53],[1,2,3,4,5,6,7,11,12,18,19,22,25,29,81,106,119,0]),([w86,w11,w12,w4,w3,w0,w1],[1,3,4,6,7,11,14,16,18,19,20,22,29,81]),([w12,w4,w3,w6,0xff000f00ff00ff00,w0,w1],[1,2,3,4,5,7,8,11,12,18,22,28,45,119,122]),([w4,w21,w2,w0,w70,w1,w5],[2,3,6,7,8,9,11,12,13,20,23,26,32,35,43]),([w13,w4,w3,w6,w2,w0,w46],[1,2,3,4,5,6,7,8,9,11,12,28,29,46,122,136,0]),([w36,w4,w3,w6,w10,w0,w1],[2,5,7,9,11,18,20,22,23,24,27,30,35,52,0]),([w36,w4,w3,w19,w6,w0,w1],[1,2,3,5,6,7,8,9,11,14,15,16,18,20,22,25,36,119,120,143,0]),([w36,w4,w3,w6,w0,w15,w1],[1,2,3,5,6,7,8,11,14,16,19,20,22,28,36,119,120,143]),([0x3000f03030f0f0,w4,w3,w2,w0,w1,w5],[2,5,7,9,10,11,13,14,18,20,26,30,61,119,0]),([w34,w4,w2,w0,w70,w1,w5],[1,2,5,6,9,11,13,15,20,23,32,35,37,38,61]),([w4,w3,0xf0c0f000c0c00000,w2,w0,w1,w5],[1,2,3,4,9,11,13,14,15,18,20,26,31,34,119,121]),([w4,w3,w87,w6,w0,w15,w1],[1,2,3,5,6,7,8,11,13,14,16,20,22,26,36,119,121]),([0xfff0aaaffffaaaa,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,15,17,18,20,36,121,131,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x14_ok : K true stop_T stop_t 5 stop_D5 stop_G6x14 = true := by decide +kernel
noncomputable def stop_G6x15 : List StP := [([w59,w3,w6,w2,w0,w15,w1],[1,2,3,5,6,7,8,11,14,16,17,20,22,25,28,36,119,121]),([w4,w3,w2,w105,w0,w1,w5],[1,2,3,4,5,7,9,11,12,13,18,20,24,55,119,121]),([w4,w24,w3,w30,w6,w0,w1],[1,2,3,4,5,7,9,11,13,20,25,54,55,120,121,122,129,134]),([w14,w4,w111,w2,w0,w1,w5],[6,7,8,10,11,12,13,15,16,20,21,27,30,45,119]),([w43,w31,w3,w2,w0,w25,w5],[1,3,4,5,6,7,8,10,11,14,15,20,21,27])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x15_ok : K true stop_T stop_t 5 stop_D5 stop_G6x15 = true := by decide +kernel
noncomputable def stop_G6x16 : List StP := [([w28,w17,w4,w27,w3,w0,w1],[1,2,3,4,9,11,13,14,20,21,26,27,28,31,54]),([w11,w59,w3,w6,w2,w0,w1],[1,2,3,5,6,7,8,11,14,15,16,18,20,22,25,33]),([w17,w4,w24,w3,w6,w0,w1],[1,2,4,5,7,8,9,10,11,12,18,20,28,55,120,121,129,134,0]),([w4,w3,w6,w2,w105,w0,w1],[1,2,4,5,7,8,9,10,11,12,13,18,20,28,55,119,121,0]),([0x3330fff03300ff00,w4,w3,w6,w2,w0,w1],[1,2,5,7,8,11,12,13,16,20,22,28,119,121]),([w2,w26,w0,w25,w47,w5],[1,2,4,8,10,15,16,17,18,20,21,24,30,31,119,131,133]),([w28,w4,w19,w2,w26,w0,w1],[1,4,6,8,11,12,13,15,20,21,22,27,28,30,36,58,100,119,147]),([w14,w2,w0,w25,w47,w5],[1,2,3,4,6,7,10,15,16,17,19,20,21,34,119]),([w28,w14,w4,w19,w2,w0,w1],[1,3,4,6,8,9,11,13,14,15,19,20,21,27,58,100,119,120,0]),([w28,w14,w4,w2,w10,w0,w1],[1,4,5,6,7,9,11,13,14,15,19,20,27,35,57,58,119,0]),([w28,w17,w4,w3,w7,w0,w1],[1,3,4,7,9,11,12,13,20,21,26,27,28,54,0]),([w4,w3,w19,w111,w2,w0,w1],[4,6,7,8,10,11,13,14,16,20,21,22,26,27,30,52,124]),([w3,w2,w0,w113,w25,w5],[1,2,3,4,5,6,7,11,15,17,19,20,23,26,29,119,121,136]),([0xf00000f0f00000,w17,w4,w3,w6,w0,w1],[2,3,4,5,6,8,10,11,14,21,28,31,41,87,121,122,131,134])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x16_ok : K true stop_T stop_t 5 stop_D5 stop_G6x16 = true := by decide +kernel
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL ((stop_G6x0 ++ stop_G6x1) ++ (stop_G6x2 ++ stop_G6x3))) (BL stop_G6x4)) (BL stop_G6x5)) (BN (BL stop_G6x6) (BN (BL (stop_G6x7 ++ (stop_G6x8 ++ stop_G6x9))) (BL stop_G6x10)))) (BL stop_G6x11)) (BN (BL stop_G6x12) (BN (BL stop_G6x13) (BL stop_G6x14)))) (BN (BL stop_G6x15) (BL stop_G6x16)))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LA (LA (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LA (LL stop_B stop_W stop_I5 stop_G6x2_ok) (LL stop_B stop_W stop_I5 stop_G6x3_ok))) (LL stop_B stop_W stop_I5 stop_G6x4_ok)) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LN (LA (LL stop_B stop_W stop_I5 stop_G6x7_ok) (LA (LL stop_B stop_W stop_I5 stop_G6x8_ok) (LL stop_B stop_W stop_I5 stop_G6x9_ok))) (LL stop_B stop_W stop_I5 stop_G6x10_ok)))) (LL stop_B stop_W stop_I5 stop_G6x11_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x12_ok) (LN (LL stop_B stop_W stop_I5 stop_G6x13_ok) (LL stop_B stop_W stop_I5 stop_G6x14_ok)))) (LN (LL stop_B stop_W stop_I5 stop_G6x15_ok) (LL stop_B stop_W stop_I5 stop_G6x16_ok)))
noncomputable def stop_G7x0 : List StP := [([w8,w16,w27,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,11,13,15,16,22,25,31,33,37,50,60,119,120,121,125]),([w8,w12,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,14,22,25,29,44,119,120,0]),([w8,w16,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,13,14,16,17,19,25,26,33,37,43,120]),([w8,w31,w3,w7,w2,w0,w1,w5],[1,3,4,5,6,7,8,9,11,12,15,16,21,23,27,39,120,121,138,0]),([w8,w16,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,15,16,17,21,25,39,50,74,120,121,140,0]),([w8,w9,w3,w2,w0,w42,w1,w5],[1,4,5,6,7,8,9,11,16,21,23,26,27,30,35,40,42,120,121,123]),([w8,w3,w2,w0,w42,w1,w5],[1,2,4,6,8,9,11,16,18,23,26,30,35,38,40,56,119,120,121,123,146]),([w8,w3,w6,w2,w10,w0,w1],[2,4,5,6,7,8,9,15,16,17,18,22,23,25,27,30,35,36,52,119,120,121,123,183,0]),([w8,w3,w19,w6,w2,w0,w1],[2,4,5,6,7,8,9,10,14,15,16,17,18,22,25,30,36,119,120,121,124,125,138,177,183,0]),([w8,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,10,11,13,14,16,17,19,22,25,28,36,40,119,120,121,124,154,168,177,182,0]),([w8,w29,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,13,14,16,17,22,25,28,33,119,120,121,146,182,184,0]),([w8,w11,w3,w6,w2,w0,w1],[2,4,5,6,7,8,10,14,15,16,17,18,19,22,25,30,33,119,120,121,124,131,140,177,182,0]),([w8,w16,w3,w30,w2,w0,w1,w5],[1,3,4,5,7,9,11,15,16,17,21,25,33,37,50,119,120,121,0]),([w12,w4,w21,w6,w0,w1],[1,2,3,4,5,6,7,9,10,12,13,14,16,17,19,44,119,120,122,155,0]),([w92,w12,w4,w6,w0,w1],[1,2,3,4,5,6,7,9,10,11,12,14,17,19,29,44,71,119,120,122,127,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
noncomputable def stop_G7x1 : List StP := [([w12,w4,w3,w19,w6,w0,w1],[2,4,5,6,7,8,9,10,11,12,16,18,22,30,36,44,119,120,122,129,143,157,161,0]),([w12,w4,w3,w6,w0,w15,w1],[1,2,3,4,5,6,7,8,11,13,14,16,19,20,22,36,44,119,120,122,127,143,157,160,161,0]),([w29,w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,13,16,22,33,44,119,120,122,129,143,157,160,0]),([w11,w12,w4,w3,w6,w0,w1],[2,4,5,6,7,8,10,11,12,16,18,19,22,30,33,44,119,120,122,127,143,157,160,231,0]),([w93,w4,w3,w6,w0,w1],[1,2,3,4,5,6,8,10,12,13,14,17,19,21,29,119,120,122]),([w4,w3,w6,w2,w108,w0,w1],[1,3,4,5,6,8,9,10,11,12,13,14,19,22,28,41,64,119,120,121,122,127,0]),([w4,w3,w32,w6,w0,w1],[1,2,3,4,5,6,8,11,12,13,16,19,21,44,119,120,128,0]),([w13,w31,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,9,11,14,15,16,19,33,34,46,56,119,121,122]),([w13,w16,w4,w3,w7,w2,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,19,21,31,33,46,74,119,120,122]),([w13,w31,w4,w3,w7,w2,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,15,16,19,21,27,31,33,144]),([w13,w4,w3,w2,w0,w42,w1,w5],[1,2,3,4,6,7,8,9,11,14,16,18,19,23,26,35,46,56,119,120,121,123,129,0]),([w13,w9,w4,w3,w2,w42,w1,w5],[1,2,3,5,6,7,8,9,11,16,19,20,21,23,26,27,35,69,79,123,129]),([w13,w4,w3,w6,w2,w10,w0,w1],[2,3,4,5,6,7,8,9,11,15,16,18,19,23,32,35,52,69,119,120,122,123,129,0]),([w4,w3,w6,w2,0xf0fcf0fc00cc00cc,w0,w1],[2,4,5,6,8,9,10,12,14,15,16,17,19,22,30,119,120,121,122,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
noncomputable def stop_G7x2 : List StP := [([w13,w4,w3,w19,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,14,15,16,18,19,46,119,122,125,129,171,0]),([w13,w4,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,8,9,11,13,14,16,19,22,28,40,67,119,122,125,126,127,0]),([w13,w29,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,13,14,16,19,28,33,46,119,121,122,129,0]),([w13,w11,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,8,9,11,12,15,16,18,19,22,33,67,119,122,127,162,0]),([w31,w4,w2,w26,w0,w1,w5],[2,4,6,8,10,13,14,15,16,17,20,21,30,31,119,120,122,144,156,0]),([w22,w4,w2,w26,w0,w1,w5],[2,4,8,10,12,13,16,17,18,22,26,30,38,40,47,93,119,120,122,133]),([w14,w31,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,8,9,12,13,15,16,38,119,121,122,125]),([w22,w14,w4,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,15,16,17,40,47,59,119,122]),([w16,w14,w4,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,12,13,14,15,16,17,19,33,34,119,122,125,147,253,0]),([w9,w4,w3,w2,w0,0xff3fff3f00000000,w1,w5],[1,3,5,6,7,8,9,11,12,16,20,21,24,25,27,35,42,121,123,127]),([w91,w4,w3,w2,w0,w42,w1,w5],[1,2,3,4,5,6,9,11,12,16,18,21,23,26,31,32,35,120,0]),([w9,w4,w3,w2,w0,0xff0fffff00000000,w1,w5],[1,3,5,6,7,8,9,11,20,21,23,24,27,42,120,121,123,127]),([w98,w4,w3,w2,w0,w42,w1,w5],[1,4,5,6,7,8,9,11,12,16,21,23,26,27,31,35,121,122,124,131,134])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
noncomputable def stop_G7x3 : List StP := [([w22,w4,w3,w2,w0,w48,w5],[1,2,3,4,5,6,7,10,12,13,15,16,17,23,24,31,40,48,59,119,121,136]),([w4,w3,w2,w0,0xff00fff000000000,w1],[1,2,3,5,7,8,9,10,11,13,18,20,22,23,24,32,119,121,123,124]),([w4,w3,w2,w10,w0,w15,w1],[5,6,7,8,11,13,16,18,19,20,23,24,27,30,35,36,88,121,122,123,124,127,152]),([w17,w4,w3,w6,w0,w1],[1,2,3,4,5,7,8,9,10,12,14,17,18,28,119,120,121,122,126,129,134,149,209,0]),([w4,w3,w30,w6,w0,w1],[1,2,3,4,5,7,8,9,11,12,13,41,54,119,120,121,122,126,129,134,144,210,0]),([w4,w3,w6,w2,w0,0xffc0ffc0ff00ff00,w1],[2,4,5,7,8,10,11,13,14,18,22,28,30,40,119,121,122,126,127]),([0x3f003f00ff00ff00,w4,w3,w6,w2,w0,w1],[2,4,5,6,7,8,10,12,14,15,17,22,29,30,119,121,122,127]),([w4,w3,w6,w2,w0,0xff0cff0cffccffcc,w1],[1,2,3,4,5,8,9,10,12,13,14,17,18,21,28,31,119,121,122,127]),([w4,w3,w6,w2,w109,w0,w1],[1,2,3,4,5,6,8,9,10,11,12,14,15,21,29,31,41,46,119,121,122,127,0]),([w45,w3,w6,w2,w0,w1],[1,2,3,4,5,6,8,10,12,14,15,17,19,21,29,121,122,124,129,134,136,212,221,0]),([0xa0a0a0aaaaaaaaa,w4,w3,w19,w2,w0,w1],[1,2,3,5,6,7,8,9,11,13,14,16,18,19,20,28,29,30,119,121,122,127,134,0]),([w3,w19,w6,w2,w0,w1,w25],[1,2,3,4,5,6,7,8,9,10,12,15,16,17,18,19,20,36,119,120,121,124,125,131,209,0]),([w118,w4,w6,w2,w0,w1],[1,2,3,4,5,6,8,10,12,14,15,17,19,21,29,119,121,122,126]),([w4,w3,w19,w2,w0,w15,w1],[1,2,3,5,6,7,8,10,11,13,14,16,18,19,20,28,36,88,121,122,127,131,0]),([w35,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,7,8,10,11,13,14,16,17,19,20,22,28,36,119,121,122,127,136,154,197,0]),([w35,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,10,12,13,14,16,17,19,22,28,121,122,124,127,136,197,199,0]),([w4,w58,w3,w6,w2,w0,w15,w1],[1,2,3,5,8,9,11,13,14,16,18,19,20,22,28,36,119,120,127,160,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
noncomputable def stop_G7x4 : List StP := [([w11,w4,w3,w2,w0,w15,w1],[1,2,3,5,6,8,10,11,13,14,16,18,19,20,22,33,36,119,122,127,131,140,0]),([w29,w3,w6,w2,w0,w1,w25],[1,2,3,4,5,6,7,8,9,10,12,13,16,17,19,20,28,33,119,120,121,131,146,154,210,216,0]),([w29,w11,w4,w3,w2,w0,w1],[2,4,5,6,7,8,10,12,13,14,15,16,17,18,19,30,33,86,121,122,126,127,131,214,0]),([w11,w4,0xc0ccc0cc00cc00cc,w3,w6,w2,w0,w1],[1,2,3,4,5,6,8,9,11,12,15,16,18,19,22,33,119,120,127,161]),([w4,w3,w6,w2,w0,0xfff0ff00ff00ff00,w1],[1,2,3,5,7,8,10,11,13,14,15,18,19,20,41,59,119,120,121,122,127]),([w4,w3,w6,w2,w0,w110,w1],[2,5,6,7,8,10,13,14,16,17,20,22,28,30,45,119,120,121,122,124,126,127,132,185,0]),([w4,w3,w6,w2,w18,w0,w23],[1,3,4,7,8,9,10,12,13,14,15,17,18,40,48,56,63,94,103,119,121,122,124,125,132,0]),([w4,w3,w41,w6,w0,w1],[1,2,3,5,8,12,13,14,17,18,19,21,119,120,121,124,125,136,153,277,0]),([w4,w3,0xf000f0f000000000,w2,w0,w1],[1,2,3,5,7,8,9,10,11,13,14,15,18,20,22,119,120,121,125,126]),([w4,w3,w41,w2,w18,w0,w5],[1,3,4,5,7,10,11,12,13,15,18,21,23,40,48,54,56,119,122,123,132,136,0]),([w22,w4,w3,w61,w2,w0,w5],[1,2,3,4,5,6,7,8,9,10,12,13,16,17,23,40,62,84,119,121,123]),([0xf00000f0f0f0f0,w4,w3,w2,w0,w1],[1,2,3,5,7,9,10,11,13,14,18,20,28,54,119,120,129]),([w17,w20,w4,w3,w2,w0,w1,w5],[3,4,5,6,7,9,10,11,12,16,21,23,26,27,47,119,122,124,129,131,146,0]),([w29,w17,w4,w3,w2,w0,w1],[2,4,5,6,7,9,10,12,13,14,16,17,18,26,28,30,36,119,121,122,129,131,0]),([w4,w3,w30,w2,w10,w0,w1],[1,3,5,6,7,9,11,13,15,16,18,20,21,23,27,35,37,119,121,122,123,129,131,0]),([w4,w3,w19,w30,w2,w0,w1],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,18,33,37,119,121,122,129,131,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
noncomputable def stop_G7x5 : List StP := [([w8,w3,w2,w0,w73,w1,w5],[4,6,7,10,11,14,15,16,25,26,27,30,34,45,119,120,121,123]),([w8,w3,w2,w0,0xff33ff33ff00ff00,w1,w5],[1,2,3,4,6,7,10,11,15,19,23,27,29,34,40,45,119,120,121,123,125]),([w8,w16,w90,w3,w2,w0,w1,w5],[1,2,3,4,5,7,9,10,13,14,16,17,18,19,25,26,33,37,119,120,121]),([w4,w21,w2,w0,w116,w1,w5],[2,3,4,6,8,9,10,11,13,14,15,19,26,32,41,46,59,119,120,123,130]),([w4,w3,w7,w2,w0,w73,w1,w5],[1,4,5,6,7,8,9,11,12,16,21,25,27,30,39,54,57,119,120,121,125,127]),([w9,w4,w3,w2,w0,w73,w1,w5],[1,3,5,6,7,8,9,11,14,16,20,21,24,25,27,35,42,57,121,123,127]),([w4,w3,w6,w2,w0,w37,w1],[1,2,3,5,8,9,10,11,13,14,15,18,20,25,31,43,44,51,119,120,121,125,127,178,0]),([w50,w4,w3,w2,w0,w37,w1],[1,2,3,5,9,10,11,13,14,18,20,28,31,43,44,51,54,119,120,127,129]),([w4,w3,w7,w2,w0,w63,w1,w5],[1,5,6,7,8,9,11,12,15,20,21,23,27,35,39,119,120,121,127]),([w4,w3,w7,w2,w0,w54,w1,w5],[1,3,5,6,7,8,11,13,15,16,20,21,22,27,50,57,89,119,120,126,136,138,0]),([w9,w4,w3,w2,w0,w63,w1,w5],[1,3,5,6,7,8,9,11,20,21,23,24,27,42,120,121,123,127]),([w4,w44,w6,w2,w0,w1],[2,3,5,6,7,8,9,10,13,14,15,17,19,20,25,119,121,124,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
noncomputable def stop_G7x6 : List StP := [([w8,w115,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,13,14,15,17,25,34,45,64,119,120,121,123]),([w8,w31,w3,w2,w0,w1,w5],[1,2,3,4,6,9,10,13,14,15,16,17,25,34,38,119,120,121,123,138]),([w16,w4,w3,w32,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,19,33,71,119,121,122,123,0]),([w4,w7,w2,w26,w0,w1,w23,w5],[1,2,3,4,6,7,8,12,13,14,15,17,21,26,31,63,76,119,133,178]),([w4,w2,w26,w0,w1,w23,w5],[2,4,8,10,12,13,15,17,18,22,23,26,30,38,63,93,119,120,122,125,133,148,156,178,251]),([w16,w14,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,8,9,12,13,15,16,19,33,119,121,122,125]),([w14,w31,w4,w2,w0,w1,w5],[1,2,3,4,6,9,10,12,13,14,15,16,17,34,38,119,122,125,147,0]),([w14,w4,w7,w2,w0,w1,w23,w5],[1,3,4,5,6,7,8,11,12,13,14,15,19,21,27,63,76,119,120,128,133]),([w14,w4,w2,w0,w1,w23,w5],[1,2,3,4,6,7,9,10,12,13,15,17,23,34,48,59,119,122,128,147,252]),([w20,w4,w3,w19,w2,w0,w1,w5],[1,3,4,6,7,8,9,11,12,15,16,21,22,23,26,27,47,119,120,121,122,133,134,137,140,142]),([w20,w11,w4,w3,w2,w0,w1,w5],[1,3,4,5,6,9,11,12,16,19,22,23,27,37,62,119,121,122,126,127,133,140,0]),([w4,w3,w2,w120,w0,w1,w5],[1,2,3,4,5,6,10,12,14,17,19,37,49,119,121,122,123,127]),([w20,w16,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,12,13,15,16,17,21,47,70,119,121,122,134,273,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := by decide +kernel
noncomputable def stop_G7x7 : List StP := [([w16,w4,w3,w61,w2,w0,w1,w5],[2,3,5,6,7,8,9,10,12,16,17,21,23,37,74,119,120,121,122,283,0]),([w20,w4,w3,w30,w2,w0,w1,w5],[1,3,4,5,6,7,9,11,12,15,16,21,23,27,37,47,119,122,129,136,138,186,286,0]),([w16,w3,w30,w2,w0,w1,w25,w5],[1,3,4,5,7,9,10,11,12,15,16,17,20,21,33,37,119,120,121,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := by decide +kernel
noncomputable def stop_G7x8 : List StP := [([w4,w3,w7,w2,w71,w0,w1,w5],[2,4,5,6,7,8,9,11,16,17,21,25,30,39,50,54,66,91,119,121,125,127,144]),([w14,w4,w7,w2,w71,w0,w1,w5],[1,2,4,5,6,7,8,9,11,12,16,17,21,25,30,39,54,66,122,125,128,144,176,0]),([w14,w4,w2,w71,w0,w1,w5],[2,5,6,7,10,11,14,15,16,17,20,25,30,37,45,66,119,122,125,128,176,0]),([w75,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,19,29,119,120,121,122]),([w22,w20,w4,w3,w6,w2,w0],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,40,47,62,119,121,122,0]),([w60,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,9,10,13,14,15,17,18,19,25,119,120,121,0]),([w16,w90,w3,w2,w0,w1,w25,w5],[1,2,3,4,5,7,9,10,12,13,16,17,18,19,20,26,33,37,119,120,121,123])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := by decide +kernel
noncomputable def stop_G7x9 : List StP := [([w8,w16,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,13,14,16,17,22,25,28,33,70,119,120,121,184,0]),([w8,w16,w3,w2,w10,w0,w1],[2,4,5,6,7,9,13,15,16,17,18,23,24,25,27,30,33,35,36,119,121,123,0]),([w16,w4,w27,w3,w2,w10,w0,w1],[1,2,3,4,5,6,9,11,12,13,15,16,18,31,33,36,37,60,119,0]),([w20,w31,w4,w3,w2,w0,w1,w5],[1,3,4,5,6,7,9,11,12,16,21,23,27,37,47,119,121,122,134,258]),([w75,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,29,39,119,120,121,122,123]),([w60,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,23,25,39,119,120,121,123,125]),([w9,w4,w3,w2,w0,0xff0fffff00000000,w1],[1,2,3,5,7,8,9,10,11,13,18,20,21,23,24,32,42,119,120,121,123]),([w20,w4,w3,w2,w0,w42,w1,w5],[1,4,6,7,8,9,11,12,16,21,23,26,27,30,35,47,119,121,122,124,131,134]),([w75,w9,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,17,21,24,29,42,119,121,122,123]),([0x3300f3003300f300,w4,w99,w2,w0,w1,w5],[1,2,3,5,6,8,9,10,11,12,13,16,20,21,23,24,31,41,46,119,120,121,137]),([w20,w4,w3,w6,w2,w10,w0,w1],[3,4,5,6,7,8,9,11,12,15,16,21,23,27,35,41,47,52,119,121,122,123,124,131,134,0]),([w20,w4,w3,w19,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,15,16,18,22,47,119,120,121,122,124,131,134,0]),([w20,w4,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,8,9,11,12,13,16,19,22,28,62,119,121,124,126,127,154,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := by decide +kernel
noncomputable def stop_G7x10 : List StP := [([0xfff00000ff00,w4,w3,w6,w2,w0,w15,w1],[1,2,4,5,7,8,11,13,16,19,20,22,28,36,40,119,121,127,134,140,154,0]),([w20,w11,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,8,9,11,12,15,16,18,19,22,62,119,121,122,126,127,131,0]),([w4,w3,w6,w2,w0,0xff0fff00ffffff00,w1],[1,2,3,4,5,8,9,10,12,13,14,15,17,18,31,51,119,121,151]),([0xff0000f0fff0f0,w4,w3,w2,w0,w1],[1,2,3,8,10,11,13,14,15,18,20,21,28,31,45,119,120,129]),([w17,w16,w4,w3,w2,w0,w1],[2,4,5,6,7,9,10,12,13,14,16,17,18,21,26,28,30,119,121,122,129,131,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := by decide +kernel
noncomputable def stop_G7x11 : List StP := [([w4,w3,w7,w2,w0,w63,w1],[1,2,3,5,7,8,9,10,11,12,13,15,18,20,21,23,32,39,119,120,121,123,125]),([w9,w60,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,13,14,17,18,21,24,25,42,119,120,121,123]),([w9,w4,w3,w2,w0,w63,w1],[1,2,3,5,7,8,9,10,11,13,18,20,21,23,24,32,42,119,120,121,123]),([w4,w3,w6,w2,w0,w54,w1],[1,2,3,5,6,7,8,10,13,14,15,16,17,20,21,45,119,120,121,122,124,126,127,185,0]),([w4,w3,w2,w10,w0,w54,w1],[2,6,7,8,11,13,16,18,20,21,23,26,30,32,35,57,120,121,123,124,126,129,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := by decide +kernel
noncomputable def stop_G7x12 : List StP := [([w8,w27,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,9,11,15,16,18,22,23,31,35,36,37,50,56,60,119,121,125,0]),([w8,w21,w2,w0,w49,w1,w5],[2,4,5,7,8,9,10,11,13,14,17,18,24,25,30,43,56,95,119,123,0]),([w8,w21,w3,w2,w10,w0,w1,w5],[1,2,4,6,7,8,9,11,16,18,19,23,26,30,35,40,43,119,120,121]),([w8,w13,w38,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,11,12,14,15,17,25,29,34,56,67,98,119,120,123,0]),([w8,w13,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,11,15,16,18,19,23,24,35,40,56,98,120,121,123]),([w8,0xcc00cc00ff00ff00,w3,w2,w0,w1,w5],[1,2,3,4,7,10,13,14,15,17,18,19,25,34,45,119,120,121,123,125,133]),([w8,w7,w2,w26,w0,w1,w5],[1,2,4,7,8,10,12,13,14,15,17,18,21,22,25,26,30,39,119,120,125,133,156,0]),([w8,w2,w26,w0,w1,w5],[2,4,7,8,10,13,14,17,18,22,25,26,30,119,120,125,145,148]),([w8,w14,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,17,21,25,39,119,120,125,147,0]),([w8,w14,w2,w0,w1,w5],[1,2,3,4,6,9,10,13,14,15,17,25,34,38,119,147,0]),([w8,w9,w3,w7,w0,w1,w5],[1,2,3,4,5,6,7,8,12,14,15,17,21,24,25,29,39,42,119,123,0]),([w8,w3,w19,w7,w2,w0,w1,w5],[1,3,4,5,6,7,8,9,11,12,15,16,21,25,27,39,119,120,121,125,138,177,0]),([w8,w3,w19,w2,w0,w1,w5],[1,2,3,4,6,9,10,14,15,16,17,18,22,25,26,34,38,119,120,121,124,138,140,146]),([w8,w3,w7,w2,w10,w0,w1,w5],[1,4,5,6,7,8,9,11,12,15,16,21,23,27,35,39,49,57,119,120,121,0]),([w8,w29,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,13,14,15,16,17,22,25,26,38,119,120,121,123,138,146])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := by decide +kernel
noncomputable def stop_G7x13 : List StP := [([w8,w9,w3,w2,w10,w0,w1,w5],[1,4,5,6,7,8,9,11,16,21,23,26,27,30,35,40,42,57,121,123,168]),([w8,w3,w6,w2,w0,w15,w1,w5],[1,2,3,4,5,7,8,11,14,16,17,22,25,26,40,52,119,120,121,140,168]),([w8,w3,w2,w0,w15,w1,w5],[1,2,3,4,5,6,7,8,10,11,13,16,17,19,22,23,26,36,40,119,120,121,123,124,168,182]),([w8,w11,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,14,15,17,22,25,52,119,120,121,123,140]),([w8,w11,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,14,15,16,17,18,19,22,25,33,34,119,120,121,123,133,140,177,0]),([w8,w89,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,12,15,16,18,19,23,26,27,35,36,50,119,120,121]),([w8,w17,w3,w2,w10,w0,w1,w5],[1,4,5,6,7,9,11,12,21,23,26,27,35,36,119,120,121,0]),([w8,w17,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,14,16,17,18,24,25,26,38,119,120,121,131,146,183,0]),([w8,w3,w30,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,11,12,13,14,15,16,17,25,37,38,119,120,121,123,138,184,0]),([w91,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,11,14,15,16,18,19,23,26,31,35,56,57,160]),([w4,w3,w2,w0,0xffc0ffc0ff00ff00,w1,w5],[4,5,7,10,11,13,14,18,20,22,24,27,30,54,119,121,123,127]),([0x3f003f00ff00ff00,w4,w3,w2,w0,w1,w5],[2,4,6,7,10,12,14,15,17,22,29,30,34,119,121,123,127]),([w114,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,6,8,9,11,14,15,16,18,19,23,26,31,35,36,56,125])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := by decide +kernel
noncomputable def stop_G7x14 : List StP := [([w17,w4,w27,w3,w10,w0,w1,w5],[1,2,5,6,9,11,18,20,21,23,24,26,27,31,35,36,37,60,119,121,0]),([w17,w4,w27,w3,w0,w1,w5],[1,2,3,4,5,6,9,10,11,12,14,18,21,24,26,31,32,37,60,120,121,122,129,149,227,0]),([w12,w4,w3,w6,w0,w1,w23],[1,2,3,4,5,6,8,9,11,12,13,14,16,19,44,48,51,119,120,143,157,232,0]),([w22,w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,8,9,11,13,14,16,19,40,44,47,51,119,122,143,157,0]),([w93,w4,w3,w7,w0,w1,w5],[1,2,3,4,7,8,9,10,12,13,14,15,17,18,21,24,26,39,61,119,122,123]),([w93,w4,w3,w6,w0,w1,w5],[1,2,3,4,5,6,8,10,12,14,17,19,24,26,49,52,119,120,122,127]),([w4,0xc000c000f0f0f0f0,w3,w2,w0,w1,w5],[1,3,4,5,6,9,10,11,12,13,14,15,27,37,38,64,119,121,122,123,126,129]),([w69,w4,w21,w2,w0,w1,w5],[1,2,4,6,8,9,10,11,13,14,26,30,34,41,43,46,95,119,122,123]),([w69,w4,w2,w0,w1,w5],[1,2,4,5,6,10,13,14,17,30,37,43,113,119,122,123,128,130,137,142,0]),([w9,w4,w21,w3,w7,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,15,18,21,24,39,41,119,122,123]),([w4,w3,w2,w108,w0,w1,w5],[1,3,4,6,8,9,10,11,12,13,14,19,22,26,41,64,119,121,122,123,127]),([w9,w4,w3,w32,w0,w1,w5],[2,4,5,6,7,9,10,12,15,21,24,29,30,32,42,71,119,123,0]),([w4,w3,w32,w6,w0,w1,w5],[2,4,5,6,8,10,11,12,15,19,30,32,39,52,71,119,120,122,123,127,144,0]),([w4,w3,w32,w2,w10,w0,w1,w5],[1,2,5,6,7,9,11,15,16,18,19,20,23,35,56,57,71,119,120,121,122,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := by decide +kernel
noncomputable def stop_G7x15 : List StP := [([0xc000c0f0f0f0f0,w4,w3,w2,w0,w1,w5],[1,3,4,5,6,9,10,11,12,14,16,26,27,37,38,119,121,123,126,127,129,149]),([w13,w69,w4,w2,w0,w1,w5],[2,3,4,5,6,8,9,10,11,13,14,15,32,43,46,69,119,122,123,130]),([w13,w4,w3,w19,w2,w0,w1,w5],[1,2,3,4,6,7,9,11,12,15,16,18,19,26,34,46,119,120,137,142,144,161]),([w13,w9,w4,w3,w7,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,15,21,24,29,46,79,119,123,125,128]),([w13,w4,w3,w7,w2,w10,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,15,16,18,19,21,23,27,31,35,89,119,120,0]),([w13,w4,w3,w19,w7,w2,w1,w5],[1,2,3,4,5,6,8,9,11,12,15,16,18,19,31,119,125,144,171,0]),([w13,w9,w4,w3,w2,w10,w1,w5],[1,3,4,5,6,7,8,9,11,14,16,18,19,21,23,26,27,35,44,69,79,123,129]),([w4,w3,w2,0xf0fcf0fc00cc00cc,w0,w1,w5],[1,2,3,4,6,9,10,12,14,15,16,17,19,22,34,119,121,122,123,127]),([w13,w11,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,9,11,12,15,16,18,19,22,33,34,67,119,122,144]),([w13,w16,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,19,33,69,70,119,121,122,129,0]),([w13,w17,w4,w3,w2,w0,w1,w5],[2,3,4,5,6,7,9,10,11,14,16,18,19,26,44,46,119,120,122,129,149,0]),([w13,w4,w3,w30,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,11,12,13,15,16,19,33,37,46,119,120,122,123,129,0]),([0x3000f0003000f0,w4,w3,w2,w0,w1,w5],[1,2,3,5,8,9,10,11,13,18,20,21,23,24,31,32,43,119,121,123,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := by decide +kernel
noncomputable def stop_G7x16 : List StP := [([w4,w44,w2,w0,w37,w1,w5],[2,3,6,8,9,10,11,13,20,23,26,31,32,43,51,119,120,121,123]),([w4,w3,0xf0c0f000f0c0f000,w2,w0,w1,w5],[1,2,3,5,8,10,11,13,15,18,20,21,23,31,32,43,50,119,120,121,123,125,127]),([w9,w4,w7,w26,w0,w1,w5],[1,2,4,5,7,8,12,13,15,17,18,21,24,26,30,39,40,79,120,122,128,133,0]),([w4,w19,w2,w26,w0,w1,w5],[2,4,6,8,10,14,15,16,17,18,20,21,22,26,30,31,119,120,122,133,144,145,156,176,0]),([w9,w14,w4,w3,w7,w0,w1,w5],[1,2,3,4,5,6,7,8,12,15,16,26,39,42,61,119,128]),([w14,w4,w3,w19,w2,w0,w1,w5],[1,2,3,4,6,8,9,12,15,16,18,19,21,119,120,122,125,0]),([w14,w4,w3,w2,w10,w0,w1,w5],[1,2,5,6,7,9,15,16,18,19,20,23,35,57,119,120,121,122,125,0]),([w9,w14,w4,w7,w0,w1,w5],[1,2,3,4,5,6,7,8,12,13,15,17,21,26,34,39,42,119,122,128,133,0]),([w14,w4,w19,w2,w0,w1,w5],[1,2,3,4,6,9,10,12,14,15,16,17,18,19,34,38,119,120,122,133,144,147,0]),([w14,w4,w2,w10,w0,w1,w5],[1,2,6,7,9,11,15,16,18,19,20,23,30,32,34,35,57,119,122,133,144,147,0]),([w45,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,29,39,121,122,133,134,136,138,187,0]),([w118,w4,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,29,39,119,120,121,122]),([w17,w4,w3,w7,w0,w1,w5],[1,2,3,4,6,7,8,9,10,12,14,15,17,18,21,24,26,28,39,119,121,122,123,129,133,0]),([w118,w4,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,14,15,17,29,34,45,119,121,122]),([w9,0xaa0aaaaaaa0aaaaa,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,13,14,17,18,21,24,25,42,119,120,121,123])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := by decide +kernel
noncomputable def stop_G7x17 : List StP := [([w9,w4,w3,w61,w0,w1,w5],[1,2,3,5,7,8,9,10,12,13,17,18,21,23,24,42,84,92,119,123,203]),([w98,w4,w3,w2,w0,0xffff00f0ffff00f0,w5],[1,2,3,4,5,6,8,10,12,13,16,17,19,21,23,24,40,68,109,119,123,136,0]),([w98,w9,w3,w2,w0,w25,w5],[1,3,4,5,6,7,9,11,14,15,16,20,21,25,26,27,42,119,123,124,131,203,215]),([w9,w4,0xcccccc0ccccccc0c,w2,w0,w1,w5],[2,3,5,6,7,8,9,10,13,17,20,21,23,24,42,119,121,123,124]),([w9,w4,w3,w41,w0,w1,w5],[1,2,3,5,7,12,13,15,17,18,19,21,23,24,42,54,68,119,121,123,136,204]),([w119,w4,w3,w2,w0,0xff0f0000ff0f0000,w5],[1,3,4,9,10,11,12,13,15,18,23,24,26,40,48,51,56,92,119,121,123,132,0]),([w119,w9,w3,w2,w0,w25,w5],[1,3,4,5,6,7,8,11,14,16,19,20,21,26,27,42,119,121,123,131,204]),([0xa0aaaa00a0aaaa,w9,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,17,21,24,29,42,119,121,122,123]),([w9,w4,w3,w30,w0,w1,w5],[1,3,4,5,7,9,11,12,13,15,16,21,24,27,37,42,82,119,121,122,123,129]),([w4,w72,w2,w0,w48,w1,w5],[2,3,5,6,9,10,12,13,15,17,20,23,24,31,48,59,119,120,136,0]),([w4,w72,w2,w0,w1,w5],[2,3,6,8,10,13,17,20,23,26,31,45,119,120,123,0]),([0x3330330033303300,w4,w2,w0,w48,w1,w5],[1,2,3,4,5,6,7,12,13,15,16,17,23,24,31,35,48,59,119,120,123,136,0]),([w4,w3,w2,w10,w0,w48,w1,w5],[1,4,6,7,11,12,15,16,19,23,26,27,30,31,34,35,36,48,120,121,123,129,131,0]),([w4,w3,w2,w0,w112,w48,w1,w5],[1,2,6,7,12,15,16,17,19,20,23,26,30,31,34,35,48,120,121,127,129,136,0]),([w4,w3,w2,w0,0xffccff0cffccff0c,w1,w5],[1,2,3,5,8,9,10,11,13,18,20,21,23,24,31,32,43,119,121,123,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := by decide +kernel
noncomputable def stop_G7x18 : List StP := [([w4,w3,w2,w0,0xff0cff0cffccffcc,w1,w5],[1,2,3,4,5,8,9,10,12,13,14,17,18,21,24,31,119,121,123,127]),([w4,w3,w2,w109,w0,w1,w5],[1,2,3,4,6,9,10,11,12,14,15,21,29,31,34,41,46,119,121,122,127]),([w3,w6,w2,w0,w15,w1,w25,w5],[1,2,3,4,5,7,8,10,11,12,16,17,19,20,22,26,52,119,120,121,131,133,168,0]),([w35,w3,w2,w0,w15,w1,w5],[1,2,3,4,5,7,8,10,11,13,14,16,17,19,20,22,24,36,119,121,123,124,127,136,196,199,0]),([w4,w58,w3,w2,w0,w15,w1,w5],[1,2,3,8,9,11,13,14,16,18,19,20,22,26,36,119,120,123,0]),([w11,w4,0xc0ccc0cc00cc00cc,w3,w2,w0,w1,w5],[1,2,3,4,6,9,11,12,15,16,18,19,22,33,34,119,120,127]),([w16,w11,w4,w3,w2,w0,w1],[2,4,6,7,10,12,13,14,15,16,17,18,19,30,33,34,86,121,122,126,127,133,151,161,0]),([w4,w3,w6,w2,w0,w15,w1,w23],[1,2,3,4,5,6,7,8,11,12,13,16,19,22,28,36,83,119,121,126,127,189,0]),([w4,w3,w6,w2,w0,w107,w15,w1],[1,2,4,5,6,8,9,11,13,16,17,19,20,22,28,34,36,40,119,121,127,154,0]),([w29,w20,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,12,13,16,17,22,28,47,119,121,122,134,0]),([w11,w4,w3,w6,w2,w0,w1,w23],[1,2,3,4,5,6,7,8,11,12,15,16,18,19,22,33,83,119,121,122,126,127,131,171,0]),([w84,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,14,16,17,21,28,119,120,121,122,124,127,0]),([w4,0xcccc0c0ccccccccc,w6,w2,w0,w1],[2,3,5,8,10,13,14,17,18,19,20,21,25,28,119,121,124,126])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := by decide +kernel
noncomputable def stop_G7x19 : List StP := [([0xf0f0f00ffffff00,w4,w3,w6,w2,w0,w1],[2,4,5,6,7,8,10,12,14,15,16,17,18,19,22,30,119,120,121,127,0]),([w4,w3,w6,w2,w120,w0,w1],[1,2,3,4,5,6,8,10,12,14,17,19,21,37,119,121,122,127]),([w4,w3,w2,w120,w0,w1],[1,2,3,4,5,8,10,11,12,13,14,18,19,21,119,122,127]),([0xffff0000ffff00,w4,w3,w2,w0,w5],[1,3,4,6,8,10,11,12,13,14,16,48,56,75,118,119,120,122,123,124,137,142,0]),([w85,w4,w2,w0,w1,w5],[2,3,5,6,7,10,13,17,20,22,23,37,119,120,0]),([w4,w3,w61,w2,w10,w0,w1,w5],[1,5,6,7,8,9,11,12,16,21,23,27,35,37,57,119,120,121,122,124,131,0]),([w4,w3,0xf030f03030303030,w2,w10,w0,w1,w5],[1,2,5,6,7,9,11,15,16,18,19,20,23,32,35,36,61,119,120,121,157,0]),([w89,w17,w4,w3,w2,w0,w1,w5],[2,4,5,6,7,9,10,14,16,18,20,26,27,30,36,119,120,126,129,0]),([w114,w17,w4,w3,w2,w0,w1,w5],[2,3,4,5,6,9,10,11,14,16,18,21,26,31,44,119,120,129,0]),([w4,w3,w2,w0,0xfff0ff00fff0fff0,w1,w5],[1,2,3,4,6,7,9,10,13,15,16,17,19,20,23,31,34,119,120,121,123,136]),([w4,w3,w68,w2,w0,w1,w5],[1,2,3,5,6,7,8,10,12,13,16,17,20,23,45,84,119,120,121,123,127,185,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := by decide +kernel
noncomputable def stop_G7x20 : List StP := [([w4,w21,w2,w0,w37,w1,w5],[2,3,6,7,8,9,10,11,13,20,23,26,32,41,43,93,119,120,123]),([w4,w44,w2,w0,w49,w1,w5],[2,8,9,10,11,13,18,20,23,26,30,32,38,90,119,120,121,123]),([w38,w4,w2,w0,w37,w1,w5],[1,2,3,5,6,11,12,13,16,20,22,23,31,32,35,37,41,43,51,119,120,123,125]),([w38,w4,w44,w2,w0,w1,w5],[1,2,3,5,6,8,9,11,12,13,16,20,22,23,24,31,35,41,51,119,120,121,123]),([w4,w3,w7,w2,w0,w37,w1,w5],[1,2,3,5,6,7,8,11,15,20,21,29,31,50,76,119,120,123]),([w4,w3,0xf0c0f000f0c0f000,w2,w0,w37,w1,w5],[1,2,3,5,6,8,15,20,21,29,31,38,43,50,119,120,123,125]),([w4,w3,w6,w2,w0,w37,w1,w5],[1,2,3,5,6,7,8,9,11,14,15,20,25,27,38,43,52,119,120,121,123,127,0]),([w4,w3,w2,w10,w0,w37,w1,w5],[1,2,6,7,8,9,11,16,20,23,26,27,30,35,36,38,43,120,121,123]),([w4,w3,w2,w0,0xffccff0000000000,w37,w1,w5],[1,2,6,8,9,11,16,20,23,26,27,30,31,35,38,43,121,123,127]),([w9,w4,w62,w3,w7,w0,w1,w5],[1,2,3,4,5,6,7,8,11,14,15,16,17,21,24,39,42,78,119]),([w4,w44,w7,w2,w0,w1,w5],[1,2,3,5,6,7,8,9,13,15,17,20,23,35,50,51,76,119,120,121,123,178]),([w9,w4,w44,w2,w0,w1,w5],[2,3,5,6,7,8,9,10,13,17,20,23,24,42,51,119,120,121,123]),([w4,w3,w2,w0,0xffccff00ffccffcc,w1,w5],[1,2,3,5,8,9,10,11,13,18,20,23,24,31,32,38,43,49,119,121,123,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := by decide +kernel
noncomputable def stop_G7x21 : List StP := [([w94,w95,w4,w3,w2,w0,w5],[1,3,4,5,8,9,10,11,12,13,14,16,18,23,24,27,31,51,94,119]),([0xa0aaaaaaaaaaaaa,w3,w6,w2,w0,w1],[1,2,3,5,6,7,8,9,10,14,15,17,19,20,25,29,119,120,121,126]),([0xa0a0aaaa0000aaaa,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,19,29,119,120,121,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := by decide +kernel
noncomputable def stop_G7x22 : List StP := [([w36,w4,w3,w6,w0,w1],[1,2,3,5,6,7,8,9,10,11,13,14,19,20,25,29,44,119,120,125,0]),([w36,w4,w3,w2,w10,w0,w1,w5],[1,2,5,6,7,9,11,16,19,20,23,24,27,35,36,61,119,121,122,0]),([w4,0xc0f000f0c0f000f0,w3,w2,w0,w1,w5],[1,2,3,4,8,10,12,13,14,16,17,18,21,26,31,34,119,121,123,127]),([w4,w3,w87,w6,w0,w1],[1,2,3,5,6,7,8,9,13,14,17,18,19,20,25,119,120,121,0]),([w4,0xcccc0ccccccc0ccc,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,21,39,119,120,121,122]),([w4,w3,w7,w2,w0,w46,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,29,39,121,122,133,134,136,138,188,0]),([w4,w99,w2,w0,0xffccff0cffccff0c,w1,w5],[2,3,5,6,8,9,10,11,13,20,21,23,24,31,32,43,119,120,121,137]),([w11,w4,w3,w2,0xf0ff000000ff0000,w0,w1,w5],[1,3,4,5,6,9,11,12,16,19,22,23,27,33,37,119,121,126,127,133,140]),([w4,w3,w121,w6,w0,w1],[1,2,3,5,7,8,9,13,14,17,19,20,54,119,120,121,124,126,129,136]),([0xfff0000ffff0000,w4,w3,w6,w2,w0],[1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,22,119,120,121,122]),([w4,w3,w6,w2,w0,0xfff0f0f0ff000000,w1],[1,2,3,4,5,6,8,10,17,19,21,28,29,34,40,53,119,121,122,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := by decide +kernel
noncomputable def stop_G7x23 : List StP := [([w11,w4,w3,w6,w2,w0,w1,0xffff0f00ffffff00],[1,2,3,4,5,6,7,8,11,12,13,15,18,19,22,33,119,121,126,127,131,171,0]),([w20,w4,w3,w6,w2,w0,w53],[1,2,3,4,5,6,7,8,9,10,12,14,17,20,21,22,25,28,29,53,119,121,122,126]),([w4,w3,0xf000ff000000ff00,w6,w2,w0,w1],[1,2,3,4,5,6,8,9,10,12,15,16,17,31,40,47,51,119,121])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := by decide +kernel
noncomputable def stop_G7x24 : List StP := [([0x3000f0003000f000,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,12,13,14,15,16,17,18,21,24,31,119,120,121,122,123,127]),([w36,w4,w3,w7,w0,w1,w5],[1,2,3,7,8,9,10,12,13,15,18,20,21,23,24,32,39,61,75,119,123,125,0]),([w36,w4,w3,w6,w0,w1,w5],[1,2,3,5,6,7,8,9,10,11,14,19,20,24,25,32,52,75,119,120,127,0]),([0xccccccc0ccccccc,w4,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,17,21,39,119,120,122,123]),([w4,w3,w74,w2,w0,w47,w5],[1,2,3,4,8,10,12,13,14,15,17,18,19,20,21,24,48,50,87,119,122,132,136,138,0]),([0xfff0000ffff0000,w4,w3,w7,w2,w0,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,21,39,119,120,121,122,123]),([0x3300f3003300f300,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,11,12,13,14,16,18,21,24,31,41,46,119,121,122,127]),([w11,w4,w3,w6,w2,0xf0ff000000ff0000,w0,w1],[1,2,3,4,5,6,8,9,11,12,15,16,18,19,22,33,119,121,126,127,131,0]),([w4,w3,w6,w2,0xff00f000ff000000,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,34,40,44,48,119,120,121,122,124,127,131,0]),([w88,w4,w3,w6,w2,w0,w23],[1,3,4,5,6,8,9,10,12,13,14,15,16,17,19,20,25,51,56,119,121,132,0]),([w4,w3,w6,w2,0xf0f0fff00000ff00,w0,w1],[1,2,3,4,5,6,7,8,10,11,16,17,19,22,26,40,64,119,121,122,124,127,0]),([0xf00ff000f000f00,w4,w3,w2,w0,w1,w5],[1,2,3,4,7,8,9,10,12,13,14,16,17,18,19,26,31,119,120,121,122,136]),([0xf0f0f000f000f0,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,10,12,13,14,17,18,24,45,119,121,122,123,127,131,137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x24_ok : K true stop_T stop_t 6 stop_D6 stop_G7x24 = true := by decide +kernel
noncomputable def stop_G7x25 : List StP := [([w12,w4,w3,w6,w0,w1,w53],[1,2,3,4,5,6,7,8,9,11,14,22,25,29,44,68,81,119,122,127,143,0]),([w86,w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,11,14,19,20,22,29,44,58,81,119,120,143,157,0]),([w16,w36,w4,w3,w2,w0,w1,w5],[1,2,3,5,6,7,9,10,11,13,14,16,19,20,24,25,33,61,119,120,121,122,0]),([w4,w3,w2,w10,w0,w70,w1,w5],[1,2,5,6,7,9,13,20,23,26,27,35,36,38,119,121,122]),([w4,w3,w2,w0,w70,w1,w5],[1,2,8,9,13,18,20,23,26,30,32,35,38,119,120,121,122,127,0]),([w96,w43,w4,w3,w2,w0,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,20,50,62,110,119,122,123,0]),([w4,w3,w2,w0,0xfff0f0f0ff000000,w1,w5],[1,2,3,4,5,6,8,10,17,19,24,29,40,49,53,119,121,122,123,127]),([w4,w3,w6,w2,w0,w46],[1,2,3,4,5,6,8,10,12,14,15,17,19,21,29,121,122,124,129,134,136,213,222,0]),([w4,w3,w19,w2,w0,w1,w53],[2,4,5,6,7,8,9,10,11,12,16,18,19,25,28,29,30,53,119,121,122,127,0]),([w11,w4,w3,w2,w0,w1,w53],[2,4,5,6,7,8,10,11,12,18,19,22,25,29,30,53,73,119,121,122,126,127,140,0]),([w86,w11,w4,w3,w2,w0,w1],[2,4,5,6,7,8,10,11,14,15,16,18,19,20,22,29,30,53,119,120,121,124,126,127,140,192,0]),([0xf00ff00ff00ff00,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,10,12,14,15,16,17,19,59,119,121,122,127]),([w4,w3,w6,w2,0xff000f00ff00ff00,w0,w1],[2,4,5,7,8,10,12,13,14,15,17,18,22,30,45,119,120,121,122,124,127,131,0]),([w4,w3,w121,w2,w10,w0,w1],[1,2,3,5,6,7,9,11,18,19,20,23,26,29,32,35,53,54,119,120,121,123,129])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x25_ok : K true stop_T stop_t 6 stop_D6 stop_G7x25 = true := by decide +kernel
noncomputable def stop_G7x26 : List StP := [([w9,w117,w4,w3,w2,w0,w1,w5],[3,6,7,8,9,10,11,13,14,20,21,25,26,27,34,42,120,121,122,123]),([w96,w4,w2,w26,w0,w1,w5],[1,2,4,8,10,12,13,14,15,16,17,18,20,21,22,24,26,30,31,119,122,125,133]),([w96,w14,w4,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,12,13,14,15,16,17,19,20,21,34,119,120,122]),([0xaaaaaaa0aaaaaaa,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,29,39,119,120,121,122,123]),([w56,w4,w3,w7,w0,w1,w5],[1,2,3,4,7,8,9,10,13,14,15,17,18,20,21,34,39,75,102,119,122,123]),([0xa000aaaaa000aaaa,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,21,25,39,119,120,121,123,125]),([w4,w3,w7,0xf000ffff00000000,w2,w0,w1,w5],[1,3,4,5,6,7,8,9,11,15,20,21,27,39,50,115,119,120,121,122,127]),([w4,w3,w7,w111,w2,w0,w1,w5],[1,6,7,8,10,11,13,15,16,20,21,22,26,27,39,50,119,120,121,0]),([0x3300ff0033003300,w4,w3,w2,w0,w1,w5],[1,3,4,5,8,9,10,11,12,13,14,16,18,24,27,31,38,49,119,121,127])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x26_ok : K true stop_T stop_t 6 stop_D6 stop_G7x26 = true := by decide +kernel
noncomputable def stop_G7x27 : List StP := [([w4,w21,w24,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,16,19,20,24,25,27,35,41,43,55,119,121,123,169,0]),([w59,w3,w7,w2,w0,w1,w5],[1,2,3,5,6,7,8,9,10,15,17,20,21,23,29,39,50,119,120,121,123,125]),([w4,w3,w2,0xfcfcf0f0cccc0000,w0,w1,w5],[1,2,3,4,5,6,8,9,10,12,13,17,24,38,53,119,122,123,127]),([w11,w4,w24,w3,w2,w0,w1,w5],[1,2,3,4,6,7,11,12,15,16,18,19,20,22,25,33,34,55,119,120,122,126,127,133,140,0]),([w16,w4,w24,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,13,15,16,19,20,25,33,55,70,119,120,121,122,129,134,0]),([w17,w4,w24,w3,w2,w0,w1,w5],[2,4,5,6,9,10,11,16,18,20,24,25,26,30,38,55,119,120,122,124,129,131,146,191,0]),([w55,w4,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,11,12,19,20,22,28,29,36,44,64,72,119,120,121,127,0]),([w55,w11,w4,w3,w6,w2,w0,w1],[2,4,5,6,7,8,10,11,12,15,16,18,19,20,22,25,30,33,44,72,119,120,127,0]),([w28,w4,w7,w2,w26,w0,w1,w5],[1,3,4,6,7,8,11,12,13,15,20,21,22,26,27,39,58,119,120,122,156,0]),([w28,w14,w4,w7,w2,w0,w1,w5],[1,3,4,5,6,7,8,9,11,12,13,15,20,21,27,39,58,120,122,147,0]),([w97,w3,w7,w2,w0,w1,w5],[1,2,3,5,6,7,8,9,10,15,17,20,21,23,29,39,50,119,120,121,123,125]),([w97,w9,w3,w2,w0,w1,w5],[1,2,3,5,6,7,8,9,10,17,20,21,23,24,29,42,119,120,121,123]),([0xf00000f0f00000,w17,w4,w3,w2,w0,w1,w5],[2,4,5,6,10,14,16,17,21,23,24,26,30,31,119,121,122,129,131,146,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x27_ok : K true stop_T stop_t 6 stop_D6 stop_G7x27 = true := by decide +kernel
noncomputable def stop_G7x28 : List StP := [([w28,w4,w27,w3,w2,w10,w0,w1],[1,2,3,4,6,9,11,15,18,20,22,29,34,36,50,53,54,57,58,60,119,0]),([w28,w4,w21,w3,w2,w10,w0,w1],[1,2,3,4,6,7,8,9,10,11,14,18,19,20,26,29,43,53,58,119,120,121]),([w50,w95,w4,w3,w2,w0,w1],[1,2,3,4,5,9,10,11,12,13,16,18,26,31,37,51,119,122,127,129]),([w31,w4,w24,w3,w2,w0,w1,w5],[1,2,3,4,6,8,9,11,13,15,16,20,25,27,38,55,119,121,122,129,134,0]),([w29,w4,w24,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,13,16,19,20,25,28,33,55,119,120,121,122,129,134,198,0]),([w11,w4,w24,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,11,12,15,16,18,19,20,22,25,33,55,119,120,122,126,127,131,220,0]),([w28,w4,w3,w19,w7,w2,w0,w1],[1,3,4,5,6,7,8,9,11,12,15,20,21,27,29,39,53,58,119,120,121,192,0]),([w28,w4,w3,w7,w2,w10,w0,w1],[1,3,4,5,6,7,8,9,11,12,13,15,20,21,27,35,39,57,58,119,120,121,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x28_ok : K true stop_T stop_t 6 stop_D6 stop_G7x28 = true := by decide +kernel
noncomputable def stop_G7x29 : List StP := [([w117,w4,w3,w7,w2,w0,w1,w5],[1,3,5,6,7,8,9,11,12,13,15,20,21,25,27,39,119,120,121,122]),([w4,w3,w7,w2,0xfcccf000fcccf000,w0,w1,w5],[1,2,3,6,7,8,11,15,20,21,24,29,31,39,50,119,122,123,125]),([w4,w3,w2,0xfcccf000fcccf000,w0,w1,w5],[1,2,3,8,10,11,13,15,18,20,21,24,25,27,31,43,50,119,120,121,125,127]),([w4,w7,w2,w26,w0,w1,w47,w5],[1,2,4,6,7,8,12,13,15,17,21,24,30,31,39,119,122,133]),([w4,w2,w26,w0,w1,w47,w5],[1,2,4,8,10,12,13,15,17,18,21,24,30,31,119,120,122,125,133,156,0]),([w14,w4,w7,w2,w0,w1,w47,w5],[1,2,3,4,6,7,8,12,13,15,17,19,21,34,39,119,122,125,133]),([w14,w4,w2,w0,w1,w47,w5],[1,2,3,4,6,7,10,12,13,15,17,19,21,34,119,122,147,0]),([w3,w7,w2,w0,w25,w47,w5],[1,2,3,4,6,7,8,10,15,16,17,19,20,21,24,39,119,121,124,125,131,133,255]),([w4,w3,w7,0xf0f000f0f0f000f0,w0,w1,w5],[1,2,3,4,5,6,7,8,13,14,15,16,17,19,20,21,26,39,87,119,121,122,123,136]),([w4,w3,w7,0xf000ffff00000000,w2,w0,w1],[1,3,5,7,8,9,10,11,12,13,14,15,18,20,21,27,39,119,120,121,122,123,125]),([w43,w4,w3,w19,w2,w0,w1,w5],[1,2,3,4,5,6,9,12,16,17,22,26,37,38,119,120,121,122,124,133,134,138]),([w43,w31,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,8,9,12,13,15,16,17,38,119,121,122,134,0]),([w4,w3,w2,0xf0ff00fff0f00000,w0,w1,w5],[1,2,3,4,5,10,13,14,15,16,17,19,25,37,49,119,121,123,136])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x29_ok : K true stop_T stop_t 6 stop_D6 stop_G7x29 = true := by decide +kernel
noncomputable def stop_G7x30 : List StP := [([w38,w4,0xcccc00cccccc00cc,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,16,18,24,27,41,44,67,119,122,123]),([w9,w59,w3,w2,w0,w1,w5],[1,2,3,5,6,7,8,9,10,17,20,21,23,24,29,42,119,120,121,123]),([w95,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,8,9,10,11,12,13,15,16,18,31,41,51,119,121,122,127]),([w4,w3,0xccfc00f0ccfc00f0,w2,w0,w1,w5],[1,2,3,4,5,10,12,13,16,17,18,21,24,31,119,121,123,127]),([w4,w24,w3,w2,w0,w42,w1,w5],[1,2,4,5,6,9,11,16,20,24,25,27,35,38,55,119,121,122,124,134,0]),([w4,w24,w3,w6,w2,w10,w0,w1],[2,4,5,6,7,8,9,11,15,16,18,19,20,25,27,30,35,36,52,55,119,120,121,122,124,129,134,0]),([w4,w24,w3,w19,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,11,15,16,18,19,20,25,36,55,119,120,121,122,124,129,134,191,0]),([w4,w24,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,11,12,13,16,19,20,22,28,36,55,119,120,122,124,127,154,219,0]),([w28,w14,w4,w2,w0,w1,w5],[1,3,4,6,7,9,10,11,13,14,15,20,21,27,34,53,58,119,122,147,0]),([w4,w3,w2,w10,w0,w113,w1,w5],[1,2,5,6,7,9,13,14,19,23,24,31,32,35,36,119,121,122,131]),([w4,w3,w2,w0,w113,w1,w5],[1,2,5,13,14,15,17,18,19,23,24,30,35,49,119,120,121,122,136,0]),([w4,w3,w6,w2,0xff000000ff00ff00,w0,w1],[1,2,3,4,5,7,8,10,12,13,14,15,17,18,21,45,119,120,121,122,127,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x30_ok : K true stop_T stop_t 6 stop_D6 stop_G7x30 = true := by decide +kernel
noncomputable def stop_G7x31 : List StP := [([w59,w3,w6,w2,w0,w1],[1,2,3,5,6,7,8,9,10,14,15,17,19,20,25,29,119,120,121,0]),([w4,w24,w3,w19,w2,w0,w1,w5],[1,2,3,4,6,8,9,11,15,16,18,19,20,25,26,38,55,119,120,121,122,124,129,134,0]),([w4,w3,w6,w2,0xfcfcf0f0cccc0000,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,17,19,28,53,119,120,122,127]),([w4,w3,0xccff00ffcccc0000,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,12,13,16,17,24,38,119,121,122,123]),([w4,w24,w3,w30,w2,w0,w1,w5],[1,2,3,4,5,6,9,11,13,15,16,20,25,37,38,55,119,120,122,129,138,186,0]),([w28,w11,w4,w3,w2,w0,w1],[1,3,4,6,7,10,11,14,15,16,18,19,20,22,27,29,34,53,119,120,121,123,126,127,140,192,0]),([w97,w3,w6,w2,w0,w1],[1,2,3,5,6,7,8,9,10,14,15,17,19,20,25,29,119,120,121,126]),([w17,0xff0000ffff0000,w4,w3,w2,w0,w1,w5],[2,4,5,6,10,16,17,21,23,24,26,30,31,117,119,121,122,129,131,146]),([w28,w17,w4,w3,w2,w0,w1],[1,3,4,5,6,7,9,10,11,14,18,20,21,26,27,28,29,53,119,120,121,122,129,146,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x31_ok : K true stop_T stop_t 6 stop_D6 stop_G7x31 = true := by decide +kernel
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL ((stop_G7x0 ++ stop_G7x1) ++ (stop_G7x2 ++ (stop_G7x3 ++ stop_G7x4)))) (BL stop_G7x5)) (BN (BL (stop_G7x6 ++ stop_G7x7)) (BL stop_G7x8))) (BN (BN (BL (stop_G7x9 ++ stop_G7x10)) (BL stop_G7x11)) (BN (BL (((stop_G7x12 ++ stop_G7x13) ++ (stop_G7x14 ++ stop_G7x15)) ++ ((stop_G7x16 ++ stop_G7x17) ++ (stop_G7x18 ++ stop_G7x19)))) (BL stop_G7x20)))) (BL stop_G7x21)) (BN (BL stop_G7x22) (BN (BN (BL stop_G7x23) (BL stop_G7x24)) (BL stop_G7x25)))) (BN (BN (BL stop_G7x26) (BN (BL stop_G7x27) (BL stop_G7x28))) (BN (BL stop_G7x29) (BN (BL stop_G7x30) (BL stop_G7x31)))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LA (LA (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LA (LL stop_B stop_W stop_I6 stop_G7x3_ok) (LL stop_B stop_W stop_I6 stop_G7x4_ok)))) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LN (LA (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)) (LL stop_B stop_W stop_I6 stop_G7x8_ok))) (LN (LN (LA (LL stop_B stop_W stop_I6 stop_G7x9_ok) (LL stop_B stop_W stop_I6 stop_G7x10_ok)) (LL stop_B stop_W stop_I6 stop_G7x11_ok)) (LN (LA (LA (LA (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LL stop_B stop_W stop_I6 stop_G7x13_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x14_ok) (LL stop_B stop_W stop_I6 stop_G7x15_ok))) (LA (LA (LL stop_B stop_W stop_I6 stop_G7x16_ok) (LL stop_B stop_W stop_I6 stop_G7x17_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x18_ok) (LL stop_B stop_W stop_I6 stop_G7x19_ok)))) (LL stop_B stop_W stop_I6 stop_G7x20_ok)))) (LL stop_B stop_W stop_I6 stop_G7x21_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x22_ok) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x23_ok) (LL stop_B stop_W stop_I6 stop_G7x24_ok)) (LL stop_B stop_W stop_I6 stop_G7x25_ok)))) (LN (LN (LL stop_B stop_W stop_I6 stop_G7x26_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x27_ok) (LL stop_B stop_W stop_I6 stop_G7x28_ok))) (LN (LL stop_B stop_W stop_I6 stop_G7x29_ok) (LN (LL stop_B stop_W stop_I6 stop_G7x30_ok) (LL stop_B stop_W stop_I6 stop_G7x31_ok)))))
noncomputable def stop_G8x0 : List StP := [([w8,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,14,15,17,19,25,29,119,124,125,139,163,0]),([w50,w8,w3,w2,w0,w1],[1,2,3,4,5,6,7,9,10,11,14,15,25,28,29,37,50,119,120,124,141,163]),([w12,w4,w3,w6,w0,w1],[1,2,3,4,5,6,7,8,9,11,12,13,16,22,32,119,120,124,130,150,230,0]),([w115,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,13,14,15,17,34,45,64,119,120,121,122,124,126,129,130,234,0]),([w4,w21,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,9,10,11,12,13,14,15,18,19,41,43,119,122,125,126,128,130,0]),([w50,w4,w21,w3,w2,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,14,18,19,26,37,41,43,119,120,122,130]),([w13,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,19,29,32,46,119,125,126,128,130,155,0]),([w50,w13,w4,w3,w2,w0,w1],[1,2,3,4,5,6,7,9,10,11,12,14,15,19,28,29,32,37,46,119,120,130]),([w13,w16,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,11,12,13,14,15,16,19,32,33,34,69,119,120,121,122,123,124,126,129,130,0]),([w31,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,9,10,12,13,14,15,16,17,34,38,119,120,121,122,124,126,128,129,134,144,151,170,174,202,0]),([w9,w4,w3,w2,w0,w42,w1,w5],[1,2,5,6,7,8,9,11,16,18,20,21,23,24,30,32,35,42,119,120,121,122,123,125,126,129,131,134,137,142,149,152,0]),([w4,w3,w2,w0,w42,w1,w5],[1,2,6,8,9,11,16,18,20,23,26,30,32,35,38,119,120,121,122,124,126,128,129,134,149,152,162,165,264,0]),([w9,w20,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,17,18,21,23,24,42,47,49,119,120,122,123,124,128,139,152,266,0]),([w9,w16,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,16,17,21,24,42,49,74,119,120,121,122,123,124,126,128,129,0]),([w4,w3,w6,w2,w10,w0,w1],[2,4,5,6,7,8,9,15,16,17,18,19,20,23,27,30,35,36,52,119,121,122,124,125,126,128,129,130,134,162,165,274,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
noncomputable def stop_G8x1 : List StP := [([w4,0xc0c0c0c000000000,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,10,11,12,14,17,18,19,22,29,37,96,119,121,125,126,130,0]),([w92,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,14,17,18,19,29,37,41,66,119,122,125,126,127,128,130,150,0]),([w4,w3,w19,w6,w2,w0,w1],[2,4,5,6,7,8,9,10,12,14,15,16,17,18,19,30,36,119,121,122,124,125,126,128,129,134,139,151,162,165,179,0]),([w4,w3,w6,w2,w0,w15,w1],[1,2,3,4,5,6,7,8,10,11,13,14,16,19,20,22,24,36,41,119,122,124,125,126,127,139,150,154,173,179,180,189,206,0]),([w29,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,14,16,17,19,24,33,119,121,122,124,125,126,129,134,152,170,174,180,0]),([w11,w4,w3,w6,w2,w0,w1],[2,4,5,6,7,8,10,12,14,15,16,17,18,19,22,30,33,119,122,124,125,126,127,131,150,171,172,179,180,195,0]),([w4,w3,w2,w18,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,16,18,21,24,32,35,40,48,49,57,119,120,121,122,123,124,126,129,132,133,134,137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
noncomputable def stop_G8x2 : List StP := [([w13,w4,w3,w2,w0,w73,w1,w5],[1,2,3,4,6,7,9,11,14,15,16,19,25,26,32,34,35,46,119,120,123,130]),([w4,w3,w2,w0,w73,w1,w5],[4,6,7,10,11,14,15,16,25,26,27,30,34,45,119,120,121,124,126,129,130,240,0]),([0xff00cc00ff00cc,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,12,14,15,17,29,37,45,119,120,123,124]),([w4,w3,w2,w0,w116,w1,w5],[1,2,3,4,7,10,11,12,13,14,15,18,19,32,34,46,59,119,120,123,124,126,128,130,135,137,142,0]),([w4,w62,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,18,22,29,96,119,120,121,125,126,130]),([w4,w3,w2,w0,0xff33ff33ff00ff00,w1,w5],[1,3,4,6,7,8,10,11,12,14,19,26,27,29,45,119,120,123,124,125,126,128,130,137,142,247,0]),([w4,w3,w2,w0,w63,w1,w5],[1,2,3,5,6,7,8,10,11,20,23,24,32,45,119,120,121,124,126,129,141,0]),([w4,w3,w2,w0,w54,w1,w5],[1,2,3,5,6,7,10,13,15,16,17,20,21,23,37,45,57,119,120,123,124,132,135,137,141,142,185,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
noncomputable def stop_G8x3 : List StP := [([w8,w16,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,13,14,15,16,17,19,25,33,119,120,121,123,124,184,0]),([w4,w27,w3,w2,w0,w1,w23,w5],[1,2,3,4,7,9,10,11,12,13,15,18,23,31,32,34,48,50,54,59,60,119,120,121,123,125,175,225]),([w22,w4,w27,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,15,16,31,32,37,40,47,59,60,119,120,121,122,123,125,175]),([w16,w4,w27,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,16,19,31,32,33,37,60,119,120,121,122,123,125,129,130,170,175,228,0]),([w12,w4,w3,w2,w0,w1,w23,w5],[1,2,3,4,5,9,10,11,12,13,15,18,19,23,24,32,48,61,80,119,120,121,123,143,233,0]),([w22,w12,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,11,12,13,15,16,19,24,26,32,40,47,61,80,119,120,121,122,123,143,0]),([w115,w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,14,19,26,37,41,43,64,119,120,122]),([w4,w21,w3,w2,w0,w1,w23,w5],[1,2,3,4,5,7,9,10,11,12,13,15,18,19,23,24,41,43,48,59,119,120,121,122,123,130,169,236]),([w22,w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,19,24,40,41,43,59,62,119,120,121,122,123,124,130,135]),([w16,w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,14,16,19,26,33,37,41,43,119,120,121,122,123,129,169,237,0]),([w4,w3,w2,w0,w49,w1,w23,w5],[2,4,5,8,10,11,12,13,15,18,19,21,23,30,31,32,43,51,63,119,120,121,123,124,125,135,239,0]),([w22,w4,w3,w2,w0,w49,w1,w5],[2,4,5,8,10,11,12,13,18,19,21,24,30,31,32,40,43,47,51,64,119,120,121,122,123,125,137])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
noncomputable def stop_G8x4 : List StP := [([w13,w4,w3,w2,w0,w1,w23,w5],[1,2,3,4,6,7,9,10,11,12,15,19,23,29,32,34,46,48,59,119,120,121,123,124,130,135,181,242]),([w22,w13,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,19,32,40,46,59,62,119,120,121,122,123,137,181]),([w38,w4,w3,w2,w0,w1,w23,w5],[1,2,3,4,10,11,12,13,15,16,18,19,21,23,31,34,41,46,51,63,119,120,121,122,123,125,133,148,211,245,0]),([w22,w38,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,10,11,12,13,16,19,21,24,31,40,41,46,47,51,119,120,121,122,123,124,133,135,0]),([w31,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,21,39,119,120,121,122,125,126,129,134,138,144,151,202,0]),([w4,w3,w7,w2,w18,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,32,39,40,49,63,119,120,122,123,124,128,139,0]),([w4,w3,w7,w2,w0,w1,w23,w5],[1,2,3,4,5,7,8,10,12,13,15,17,18,19,21,23,51,63,76,119,120,121,122,123,125,128,133,138,153,259,0]),([w22,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,12,13,15,16,17,19,21,40,47,51,76,119,120,121,122,123,124,125,128,133,135,138,0]),([w20,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,23,39,47,49,119,120,122,123,125,138,139,151,153,260,0]),([w16,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,21,39,49,74,119,120,121,122,123,124,125,126,129,130,138,172,261,0]),([w9,w4,w3,w2,w18,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,17,18,21,24,32,40,42,49,63,119,122,123,124,139,164,0]),([w9,w4,w3,w2,w0,w1,w23,w5],[1,2,3,4,5,7,8,10,12,13,17,18,19,21,23,24,51,63,99,119,120,121,122,123,124,125,128,135,138,146,153,265,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
noncomputable def stop_G8x5 : List StP := [([w22,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,12,13,16,17,19,21,24,40,47,51,99,119,121,122,123,124,135]),([w4,w3,w6,w2,w18,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,15,17,21,22,32,34,40,48,52,119,120,121,122,123,124,126,127,132,0]),([w20,w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,15,17,21,22,23,47,52,119,120,121,122,123,124,126,127,132,207,0]),([w20,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,18,21,23,24,32,35,47,49,57,119,120,121,122,123,124,126,129,132,133,134,137,142,285,0]),([w16,w4,w3,w30,w2,w0,w1,w5],[1,3,4,5,7,9,10,11,12,13,14,15,16,17,21,27,33,37,119,121,122,123,124,126,129,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
noncomputable def stop_G8x6 : List StP := [([w8,0x3333333300000000,w3,w2,w0,w1,w5],[2,4,5,6,10,11,13,14,15,16,17,19,25,30,37,49,66,119,120,121,125,145,148,0]),([0x3333330033333300,w4,w2,w0,w1,w5],[1,2,3,4,6,8,12,13,14,16,17,19,26,35,49,120,124,125,128,130,145,148,167]),([w16,w4,w90,w3,w2,w0,w1,w5],[1,2,3,4,5,7,9,10,12,13,14,15,16,17,18,19,24,33,41,119,120,121,122,123,126,129,0]),([w16,w4,w3,w2,0xff000000ffff0000,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,16,17,21,24,25,33,37,119,121,122,123,124,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := by decide +kernel
noncomputable def stop_G8x7 : List StP := [([w50,w20,w4,w3,w2,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,14,18,21,26,37,47,119,120,124,132,279,0]),([w75,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,12,14,15,17,29,37,38,119,120,124,141,0]),([w22,w20,w4,w3,w2,w0,w5],[1,2,3,4,5,6,7,9,10,12,13,15,16,17,23,37,40,47,62,119,120,122,123,124,132,135,142,0]),([w60,w3,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,13,14,15,17,18,25,38,119,120,124,141,0]),([w4,w3,w2,w0,w63,w1],[1,2,3,5,7,8,9,10,11,13,18,20,21,23,24,32,119,120,124,126,135,141,0]),([w20,w16,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,12,13,15,16,17,21,23,37,47,49,74,119,120,121,122,123,124,126,129,132,287,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := by decide +kernel
noncomputable def stop_G8x8 : List StP := [([w8,w27,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,14,15,22,25,29,32,37,50,60,119,120,125,0]),([w8,w12,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,14,15,21,24,25,29,32,61,119,120,0]),([w8,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,13,14,16,17,19,24,25,43,119,120,0]),([w8,w3,w2,w0,w49,w1,w5],[2,4,5,8,9,10,11,13,14,15,18,21,25,30,31,32,43,119,120,123,125,137,142,145,148,0]),([w8,w13,w3,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,11,14,15,19,25,29,32,34,46,119,120,123,124,135,0]),([w8,w38,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,11,12,14,15,17,21,25,29,31,46,119,120,125,145,148,0]),([w8,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,21,25,29,39,119,120,124,125,138,139,163,0]),([w8,w9,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,14,17,21,24,25,29,42,119,120,123,124,125,137,139,142,146,163,0]),([w8,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,14,15,17,19,25,52,119,120,121,124,125,163,0]),([w8,w3,w2,w10,w0,w1,w5],[1,2,4,5,6,7,8,9,11,16,18,19,23,24,30,32,35,36,40,119,120,121,124,141,183,0]),([w4,0xc000c000c000c000,w3,w2,w0,w1,w5],[2,7,10,13,15,17,18,20,22,23,26,30,34,45,50,91,119,120,122,125,126,155]),([w91,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,11,12,14,15,22,24,29,32,45,119,120,123,125,126,128,149,0]),([w4,0xc0c0c0c000000000,w3,w2,w0,w1,w5],[1,3,4,5,6,7,10,11,12,14,15,17,18,19,22,27,29,37,119,120,121,125,0]),([w4,w27,w21,w2,w0,w1,w5],[2,3,4,5,7,9,10,11,13,14,15,18,19,32,37,41,43,114,119,122,125,128]),([w4,w27,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,11,15,16,18,19,20,23,31,32,35,36,37,60,119,120,121,122,125,129,130,134,162,175,226,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := by decide +kernel
noncomputable def stop_G8x9 : List StP := [([w4,w3,w2,w0,0xff30ff30ff30ff30,w1,w5],[1,2,3,4,6,7,9,10,11,12,14,15,19,29,32,34,67,119,120,123,126,130]),([w4,w3,0xcf00cf00cf00cf00,w2,w0,w1,w5],[1,2,3,4,7,8,9,10,12,13,14,17,18,19,26,119,120,122,126]),([w12,w4,w21,w2,w0,w1,w5],[1,2,3,4,5,7,9,10,11,12,13,14,15,18,19,24,32,41,43,119,120,122,130,155,0]),([w13,w4,w21,w2,w0,w1,w5],[2,3,4,5,6,9,10,11,13,14,15,19,24,32,41,43,46,119,122,123,124,130]),([w93,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,10,12,13,14,17,18,19,24,26,49,119,120,122,126,128,0]),([w4,0xcc00cc0000000000,w3,w2,w0,w1,w5],[1,2,6,7,8,13,17,20,21,23,26,27,29,30,35,45,119,120,121,122,126]),([w4,w21,w2,w0,w49,w1,w5],[2,4,7,8,9,10,11,13,14,18,20,26,30,32,41,43,95,119,120,122,123,125,128,130,137,142,235,0]),([w4,w21,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,15,18,41,89,119,120,122,128,130,0]),([w4,w21,w3,w7,w2,w1,w5],[1,2,4,5,7,8,9,11,12,13,14,15,18,19,21,35,39,41,43,119,122,128,130,0]),([w9,w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,18,24,41,42,119,122,123,125,128,130,0]),([w9,w4,w21,w3,w2,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,18,19,21,22,24,41,43,119,122,125,128,0]),([w4,w21,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,19,41,43,52,119,121,122,124,126,127,128,130,0]),([w4,w21,w3,w2,w10,w0,w1,w5],[1,2,3,6,7,8,9,11,16,18,19,20,23,26,35,41,43,119,120,121,122,124,126,129,130,133,134,169,0]),([w4,w3,w32,w2,w0,w1,w5],[1,2,3,4,5,6,7,10,11,12,14,15,29,32,45,71,119,120,126,128,144,155,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := by decide +kernel
noncomputable def stop_G8x10 : List StP := [([w13,w38,w4,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,11,12,14,15,29,32,34,41,46,69,119,120,122,123,128,130,133,137,142,241,0]),([w13,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,29,32,46,89,119,120,122,123,125,128,130,144,0]),([w13,w4,w3,w7,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,19,21,22,29,32,119,125,128,130,144,0]),([w13,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,24,29,32,42,46,119,120,122,123,128,130,149,0]),([w13,w9,w4,w3,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,19,21,24,29,32,67,79,119,123,128,130,149,0]),([w13,w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,19,32,46,52,119,120,121,122,123,124,126,127,128,130,0]),([w13,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,11,12,15,16,18,19,23,24,32,35,69,119,120,121,122,123,129,130,134,137,142,181,243,0]),([w4,0xcc00cc00ff00ff00,w3,w2,w0,w1,w5],[1,2,3,4,7,10,12,13,14,15,17,18,19,34,45,119,120,122,124,125,126,128,130,131,133,145,148,169,248,0]),([w4,0xc000c000c000c000,w3,w7,w2,w0,w1,w5],[2,5,7,8,9,10,13,15,17,18,20,21,23,30,39,50,91,119,120,122,125,128,155,0]),([w4,w7,w2,w26,w0,w1,w5],[1,2,4,7,8,10,12,13,14,15,17,18,20,21,22,26,30,39,120,122,125,128,131,133,145,155,167,200,0]),([w4,w2,w26,w0,w1,w5],[2,4,7,8,10,13,14,17,18,20,22,26,30,120,125,128,130,145,148,167,200,0]),([w14,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,21,29,39,119,120,122,125,128,144,0]),([w14,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,14,15,29,34,45,119,120,126,128,144,0]),([w14,w4,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,17,21,39,119,122,128,130,133,155,176,201,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := by decide +kernel
noncomputable def stop_G8x11 : List StP := [([w14,w4,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,13,14,15,17,34,45,119,128,155,176,201,0]),([w9,w4,w3,w7,w0,w1,w5],[1,2,3,4,5,7,8,12,13,15,17,18,21,24,39,42,122,123,124,128,133,137,142,254,0]),([w4,w3,w19,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,18,21,39,119,120,121,122,125,126,128,129,133,134,138,139,144,151,179,0]),([w4,w3,w19,w2,w0,w1,w5],[1,2,3,4,6,9,10,12,14,15,16,17,18,19,26,34,38,119,120,121,122,124,126,129,130,132,134,135,144,151,152,162,165,172,257,0]),([w4,w3,w7,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,15,16,18,21,23,32,35,39,49,57,119,120,121,122,124,125,126,128,129,130,133,134,138,0]),([w91,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,21,24,29,32,42,119,120,122,123,125,128,149,0]),([w9,w4,0xcc0ccc0ccc0ccc0c,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,18,21,24,41,42,119,120,122,123,128]),([w4,0xcc0ccc0ccc0ccc0c,w3,w2,w0,w1,w5],[1,2,3,4,7,8,10,11,12,13,14,18,26,41,45,119,120,122,126,128]),([w98,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,9,10,12,13,15,17,18,21,23,24,42,119,120,122,123,124,139,152,153,0]),([w9,w4,w3,w2,w0,w1,0xffff00f0ffff00f0,w5],[1,2,3,4,5,6,7,8,10,12,13,16,17,19,21,24,40,42,119,121,122,123,124,0]),([w119,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,10,12,13,17,18,19,21,23,24,42,119,121,122,123,124,125,128,138,146,153,0]),([w9,w4,w3,w2,w0,0xff0f0000ff0f0000,w1,w5],[1,2,3,4,5,7,9,10,12,13,15,17,18,21,24,32,40,42,119,122,123,124,139,0]),([w29,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,16,17,21,24,42,119,120,121,122,123,126,129,152,180,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x11_ok : K true stop_T stop_t 7 stop_D7 stop_G8x11 = true := by decide +kernel
noncomputable def stop_G8x12 : List StP := [([w29,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,8,9,10,12,13,14,15,16,17,19,26,38,119,120,121,122,123,124,126,129,149,151,152,170,173,263,0]),([w9,w4,w3,w2,w10,w0,w1,w5],[1,2,3,5,6,7,8,9,11,16,18,20,21,23,24,32,35,42,49,57,119,120,121,122,123,124,125,126,129,131,134,137,142,173,0]),([w4,w3,w2,w0,w48,w1,w5],[1,2,3,4,7,10,12,13,15,17,18,23,31,34,48,59,119,120,123,124,126,128,130,135,136,153,268,0]),([w4,w3,w2,w0,0xff00fff0ff00fff0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,17,18,22,23,24,62,119,120,123,124,132,271,0]),([w92,w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,14,16,17,19,37,41,52,119,120,121,122,124,125,126,127,130]),([w92,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,12,14,15,17,18,29,37,38,41,66,71,119,120,122,124,126,127,128,130,0]),([w4,w3,w6,w2,w0,w15,w1,w5],[1,3,5,7,8,10,11,14,16,17,19,20,22,24,25,27,52,119,120,121,122,123,124,126,127,132,137,142,160,172,173,0]),([w4,w3,w2,w0,w15,w1,w5],[1,3,6,7,8,10,11,13,16,19,20,22,23,26,27,36,119,120,122,123,124,126,127,128,132,137,142,160,173,180,189,206,0]),([w11,w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,12,14,15,17,19,22,52,119,120,121,122,124,126,127,131,133,161,172,173,195,0]),([w11,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,14,15,16,17,18,19,22,33,34,119,120,122,124,126,127,128,131,133,140,161,171,172,179,195,0]),([w16,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,19,33,70,119,121,122,124,125,126,128,129,130,134,170,174,275,0]),([w4,w3,w6,w2,w18,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,22,32,34,40,48,119,120,122,124,126,139,0]),([w4,w3,w6,w2,w0,w1,w23],[1,2,3,4,5,8,9,10,12,13,14,15,17,18,19,48,51,119,121,124,125,126,128,136,153,276,0]),([w22,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,8,9,10,12,13,15,16,17,19,40,47,51,119,121,122,124,125,126,136,164,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x12_ok : K true stop_T stop_t 7 stop_D7 stop_G8x12 = true := by decide +kernel
noncomputable def stop_G8x13 : List StP := [([w20,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,21,22,47,119,120,124,126,139,207,0]),([w50,w4,w3,w2,w18,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,18,21,24,32,40,48,54,119,120,122,124,132]),([w4,w3,w2,w18,w0,w23,w5],[1,3,4,7,9,10,11,12,13,15,18,23,34,40,56,63,83,119,120,122,123,124,132,135,142,0]),([w16,w4,w3,w2,w18,w0,w1,w5],[1,2,3,4,5,6,7,9,10,12,13,16,17,21,24,32,37,40,48,49,74,119,121,122,123,124,129,132,137]),([w4,w3,w41,w2,w0,w1,w5],[1,2,3,5,7,10,12,13,15,17,18,19,21,23,54,119,120,124,125,128,135,136,153,281,0]),([w4,w3,w61,w2,w0,w1,w5],[1,2,3,5,8,9,10,12,13,17,18,23,38,84,119,120,124,126,128,130,282,0]),([w89,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,9,15,16,18,19,20,23,24,27,32,35,36,119,120,121,122,126,129,130,134,181,289,0]),([w89,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,12,14,15,27,29,32,34,45,119,120,124,126,130]),([w17,w4,w3,w2,w10,w0,w1,w5],[1,2,3,5,6,7,9,11,18,20,21,23,24,26,32,35,36,119,120,121,122,124,126,129,131,134,146,149,0]),([w17,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,9,10,12,13,14,17,18,24,26,38,119,120,122,124,126,128,129,131,146,149,152,162,165,290,0]),([w16,w4,w3,w2,w10,w0,w1],[2,4,6,7,9,13,16,17,18,20,23,24,27,30,33,35,36,54,121,122,123,124,126,129,130,292,0]),([w4,w3,w30,w2,w0,w1,w5],[1,3,4,5,6,9,10,11,12,13,14,15,16,27,37,38,119,120,122,124,126,128,129,138,144,151,170,174,186,293,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x13_ok : K true stop_T stop_t 7 stop_D7 stop_G8x13 = true := by decide +kernel
noncomputable def stop_G8x14 : List StP := [([w8,w62,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,11,15,17,18,23,29,38,40,78,119,120,121]),([0xcc00cc00000000,w4,w3,w2,w0,w1,w5],[1,3,4,6,7,10,11,12,13,14,15,17,18,21,27,34,45,119,120,121,123,126]),([w4,w3,w2,w0,w37,w1,w5],[1,2,3,5,8,9,10,11,13,18,20,23,24,31,32,43,51,119,120,123,124,126,135,137,142,178,0]),([w4,w3,w2,w0,0xff00ffccff00ffcc,w1,w5],[2,5,7,10,13,15,17,18,20,22,23,30,37,49,119,120,123,125,137,142,148]),([w4,w62,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,15,17,18,21,29,39,78,119,120,121,122,125,128,144,0]),([w9,w4,w62,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,14,17,18,21,24,29,42,78,119,120,121,122,123,125,0]),([w4,w44,w3,w2,w0,w1,w5],[1,2,3,5,8,9,10,13,18,20,23,24,38,119,120,124,135,0]),([w4,w44,w2,w0,w1,w5],[2,3,5,6,8,9,10,13,17,20,23,24,38,119,124,0]),([w4,0xcc00cccccc00cccc,w3,w2,w0,w1,w5],[1,2,3,5,8,10,11,13,18,19,20,23,24,41,49,119,120]),([w4,w90,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,10,12,13,14,17,18,24,41,45,119,120,122,124,126,130])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x14_ok : K true stop_T stop_t 7 stop_D7 stop_G8x14 = true := by decide +kernel
noncomputable def stop_G8x15 : List StP := [([w55,w4,w3,w39,w2,w0,w5],[1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,19,20,21,23,25,56,119,120])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x15_ok : K true stop_T stop_t 7 stop_D7 stop_G8x15 = true := by decide +kernel
noncomputable def stop_G8x16 : List StP := [([w36,w4,w3,w2,w0,w1,w5],[1,2,3,5,9,10,11,13,18,20,23,24,32,38,61,75,119,120,124,125,126,0]),([w94,w4,w24,w3,w2,w0,w5],[1,2,3,4,5,9,10,11,12,13,14,18,20,23,24,25,27,38,85,119,120,124,125,130,132,0]),([w4,w3,w87,w2,w0,w1,w5],[1,2,3,5,6,9,10,13,15,16,17,20,23,26,38,119,120,0]),([0xc0ccccc0c0ccccc,w4,w3,w2,w0,w1,w5],[1,2,3,6,9,10,11,13,15,16,20,23,34,38,41,119,120]),([0xf0fffff00000000,w4,w3,w2,w0,w1,w5],[1,2,3,6,8,9,10,11,20,23,26,29,32,38,53,119,120,121,124,126,129,136,141,166]),([w4,w99,w3,w2,w0,w1,w5],[1,2,3,5,8,9,10,13,18,20,23,24,38,119,120,124,125,0]),([w4,w99,w2,w0,w1,w5],[2,3,5,6,7,10,13,17,20,22,23,24,54,119,124,190,0]),([w88,w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,15,17,19,25,52,119,120,121,123,124,126,127,132]),([w4,w3,0xf0f0000000000000,w6,w2,w0,w1],[1,2,3,4,5,6,8,10,13,14,15,16,17,19,20,21,73,119,120,121,124,126,139,0]),([w4,w3,w6,w2,w0,w1,w53],[1,2,3,4,5,6,7,8,9,10,12,17,19,24,25,29,53,73,119,121,122,124,125,126,127,136,150,223,0]),([w86,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,10,14,17,19,20,22,24,29,53,58,119,121,124,125,126,128,129,136,166,0]),([w88,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,17,19,25,58,119,120,121,124,126,127,139,0]),([w4,w3,w121,w2,w0,w1,w5],[1,2,3,5,6,9,10,17,20,23,26,29,38,53,54,119,120,124,129,136,141,166,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x16_ok : K true stop_T stop_t 7 stop_D7 stop_G8x16 = true := by decide +kernel
noncomputable def stop_G8x17 : List StP := [([w117,w4,w3,w2,w0,w1,w5],[1,3,6,9,10,11,13,14,15,19,20,25,27,34,38,53,119,120,121,126,129,141,0]),([w102,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,13,14,15,16,17,20,31,59,119,120,122,123,124,126,135,136,164]),([w16,w4,w3,w39,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,13,14,15,16,17,19,23,31,33,68,119,120,121,122,123,124,126,129,132,136,174,270,0]),([w94,w4,w3,w2,w18,w0,w5],[1,3,4,5,7,9,10,11,12,13,14,18,21,23,24,40,56,85,119,122,124,132]),([w56,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,9,10,13,14,17,18,20,34,38,75,119,120,122,124,126,128,0]),([w4,w3,0xf0f000f0f0f000f0,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,10,13,14,16,17,19,20,21,26,119,120,122,123,124,125,128,135,136,164,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x17_ok : K true stop_T stop_t 7 stop_D7 stop_G8x17 = true := by decide +kernel
noncomputable def stop_G8x18 : List StP := [([w28,w4,w27,w3,w2,w0,w1,w5],[1,3,4,6,9,10,11,14,15,20,21,27,29,31,34,44,50,53,54,58,60,119,120,121,125,137,175,0]),([w28,w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,14,15,19,20,24,29,41,43,45,53,58,119,120,121,122,124,130,137,169,0]),([w28,w13,w4,w3,w2,w0,w1,w5],[1,3,4,6,7,9,10,11,14,15,19,20,27,29,34,44,45,46,53,58,119,120,121,123,124,126,137]),([w9,w4,w24,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,18,20,21,24,25,27,42,55,119,120,122,123,139,0]),([w4,w3,w2,0xff00cc00ff00cc00,w0,w1,w5],[1,3,4,5,7,8,9,10,13,14,18,20,24,41,44,45,119,120,122,124]),([w28,w4,w3,w7,w2,w0,w1,w5],[1,3,4,5,6,7,8,9,10,11,12,14,15,20,21,27,29,39,53,58,119,120,121,122,124,125,126,137,138,166,0]),([w28,w9,w4,w3,w2,w0,w1,w5],[1,3,4,6,7,8,9,10,11,14,20,21,26,27,29,34,42,53,58,119,120,121,122,123,124,125,126,137,138,142,146,166]),([w4,0xcccc00cccccc00cc,w3,w2,w0,w1,w5],[1,2,3,4,9,10,11,12,13,15,18,27,34,38,119,120,123,124,135,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x18_ok : K true stop_T stop_t 7 stop_D7 stop_G8x18 = true := by decide +kernel
noncomputable def stop_G8x19 : List StP := [([w4,w24,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,9,10,11,12,13,15,18,19,20,25,55,119,120,125,126,128,139,190,0]),([w16,w4,w24,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,15,16,19,20,24,25,27,33,55,119,120,121,122,123,124,126,129,132,198,0]),([w4,w3,w2,0xff003300ff003300,w0,w1,w5],[1,3,4,5,7,10,12,13,15,18,22,37,41,44,49,119,120,122,125,133,137,148]),([w55,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,15,16,20,21,25,39,41,44,72,119,120,121,122,125,137]),([w55,w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,8,9,10,12,13,16,20,21,25,26,34,41,42,44,72,119,120,121,122,123,125,137]),([w4,0xcc00ff00cc00ff00,w3,w2,w0,w1,w5],[1,2,3,4,5,7,10,13,14,15,17,18,19,20,37,59,119,120,122,123,124,126,128,130,135,145]),([w4,w3,w6,w2,w0,w101,w1],[1,2,3,4,5,6,7,8,9,10,13,14,15,16,17,19,20,70,73,119,120,121,124,126,139,0]),([0xff0000ffff0000,w4,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,16,18,21,23,24,32,35,36,119,120,121,122,123,124,126,129,132,291,0]),([w4,w3,w2,0xff000000ff00ff00,w0,w1,w5],[1,2,3,4,5,7,10,13,14,15,17,18,20,21,37,45,119,120,122,124,131,133,137,141,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x19_ok : K true stop_T stop_t 7 stop_D7 stop_G8x19 = true := by decide +kernel
noncomputable def stop_G8x20 : List StP := [([w4,w3,w74,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,20,21,39,119,120,122,123,124,128,139,164,0]),([w4,w3,w7,w2,w0,w1,w47,w5],[1,2,3,4,7,8,10,12,13,15,17,18,19,21,24,39,50,119,121,122,124,125,133,137,138,153,0]),([w96,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,6,7,8,10,12,13,14,15,16,17,19,20,21,24,39,119,121,122,124,125,128,133,138,0]),([w43,w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,15,17,18,21,39,50,119,120,122,123,124,125,138,139,151,256,0]),([0xa0aaaaa0a0aaaaa,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,14,15,17,25,29,38,119,120,124,141,163]),([w22,w4,w3,w39,w2,w0,w5],[1,2,3,4,5,6,8,9,10,12,13,14,15,16,17,19,23,40,80,119,120,122,123,124,132,135,136,164,0]),([w4,w3,w39,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,14,15,16,18,19,23,26,31,32,35,36,68,119,120,121,122,123,124,126,129,131,132,134,136,141,165,269,0]),([w4,w3,w2,0xff000f00ff000f00,w0,w1,w5],[1,2,3,4,7,9,10,13,14,15,17,18,20,22,34,119,120,122,124]),([w4,0xcccc0000cccccccc,w3,w2,w0,w1,w5],[2,5,9,10,13,14,18,20,24,25,27,30,38,54,119,120,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x20_ok : K true stop_T stop_t 7 stop_D7 stop_G8x20 = true := by decide +kernel
noncomputable def stop_G8x21 : List StP := [([w4,w21,w24,w2,w0,w1,w5],[2,3,4,5,6,7,8,9,10,11,12,13,19,20,24,25,27,41,43,55,119,120,123,124,0]),([w38,w4,w24,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,16,20,22,24,25,27,32,35,41,119,120,123,125,148,0]),([w59,w3,w2,w0,w1,w5],[1,2,3,5,6,9,10,15,17,20,23,29,37,38,119,120,124,141,0]),([w55,w4,w3,w6,w2,w0,w1],[1,2,3,4,5,6,7,8,9,10,12,13,15,16,17,20,22,25,56,72,119,120,121,125,128,0]),([0x8888aaaa8888aaaa,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,12,14,15,17,29,38,119,120,124,128,145]),([0xffffff00000000,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,10,12,14,15,17,29,37,45,53,119,120,121,122,124,126,129,137,141]),([w97,w3,w2,w0,w1,w5],[1,2,3,5,6,8,9,10,15,17,20,23,29,38,119,120,124,141,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x21_ok : K true stop_T stop_t 7 stop_D7 stop_G8x21 = true := by decide +kernel
noncomputable def stop_G8x22 : List StP := [([w100,w4,w21,w2,w0,w1,w5],[2,3,4,6,7,8,9,10,11,12,14,19,26,27,29,32,41,64,119,120,123,130,0]),([w95,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,12,13,16,17,18,24,31,51,119,120,122,123,124,126,135,141,0]),([w4,w24,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,15,18,20,21,25,27,39,55,119,120,122,123,125,128,139,0]),([w4,w24,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,15,19,20,25,27,52,55,119,120,121,122,123,124,126,127,128,132,0]),([w50,w4,w24,w3,w2,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,18,20,25,28,54,55,119,120,124,132,0]),([w4,w24,w3,w2,w10,w0,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,16,18,19,20,24,25,27,35,36,55,119,120,121,122,123,124,126,129,132,134,141,191,0]),([w4,w3,w7,w2,w0,w101,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,13,14,15,16,17,20,21,37,38,39,73,119,120,121,122,123,124,125,138,139,0]),([w9,w4,w3,w2,w0,w101,w1,w5],[1,2,3,4,5,6,7,8,9,10,13,14,16,17,20,21,24,38,42,73,119,120,121,122,123,124,137,139,0]),([w4,0xccccfcfcccccfcfc,w2,w0,w1,w5],[2,3,4,6,8,10,14,17,19,26,29,49,119,120,124,128,130,132,145]),([w28,w4,w3,w6,w2,w0,w1],[1,3,4,5,6,8,10,14,15,17,19,20,21,27,29,52,53,58,119,120,121,124,125,126,128,129,136,166,0]),([0xcccccc00cccccc,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,10,12,13,15,16,19,34,44,49,56,119,120,137]),([w28,w4,w3,w2,w10,w0,w1],[1,4,5,6,7,9,11,14,15,18,19,20,24,27,29,30,35,53,57,58,119,120,121,124,126,129,134,135,137,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x22_ok : K true stop_T stop_t 7 stop_D7 stop_G8x22 = true := by decide +kernel
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (stop_G8x0 ++ stop_G8x1)) (BL stop_G8x2)) (BN (BL (stop_G8x3 ++ (stop_G8x4 ++ stop_G8x5))) (BL stop_G8x6))) (BN (BL stop_G8x7) (BN (BL ((stop_G8x8 ++ (stop_G8x9 ++ stop_G8x10)) ++ (stop_G8x11 ++ (stop_G8x12 ++ stop_G8x13)))) (BL stop_G8x14)))) (BL stop_G8x15)) (BL stop_G8x16)) (BN (BN (BL stop_G8x17) (BN (BL stop_G8x18) (BL stop_G8x19))) (BN (BL stop_G8x20) (BN (BL stop_G8x21) (BL stop_G8x22)))))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LA (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LL stop_B stop_W stop_I7 stop_G8x2_ok)) (LN (LA (LL stop_B stop_W stop_I7 stop_G8x3_ok) (LA (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok))) (LL stop_B stop_W stop_I7 stop_G8x6_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x7_ok) (LN (LA (LA (LL stop_B stop_W stop_I7 stop_G8x8_ok) (LA (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok))) (LA (LL stop_B stop_W stop_I7 stop_G8x11_ok) (LA (LL stop_B stop_W stop_I7 stop_G8x12_ok) (LL stop_B stop_W stop_I7 stop_G8x13_ok)))) (LL stop_B stop_W stop_I7 stop_G8x14_ok)))) (LL stop_B stop_W stop_I7 stop_G8x15_ok)) (LL stop_B stop_W stop_I7 stop_G8x16_ok)) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x17_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x18_ok) (LL stop_B stop_W stop_I7 stop_G8x19_ok))) (LN (LL stop_B stop_W stop_I7 stop_G8x20_ok) (LN (LL stop_B stop_W stop_I7 stop_G8x21_ok) (LL stop_B stop_W stop_I7 stop_G8x22_ok)))))
noncomputable def stop_G9x0 : List StP := [([0x3333333300000000,w4,w3,w2,w0,w1,w5],[2,4,5,6,10,11,13,14,15,16,17,19,25,30,37,49,66,120,124,125,126,128,130,132,135,145,148,167,249,0]),([w4,w3,w6,w2,w0,w1],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,19,128,139,150,158,205,0]),([w50,w4,w3,w2,w0,w1],[1,2,3,4,5,7,9,10,11,12,13,14,18,24,54,124,128,130,132,150,158,278,0]),([w4,w3,w2,w18,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,17,18,21,24,32,40,48,119,120,124,128,130,132,135,141,159,0]),([w4,w3,w2,w0,w1,w23,w5],[1,2,3,4,9,10,12,13,15,17,18,19,23,34,48,80,124,128,130,135,153,280,0]),([w22,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,12,13,16,17,19,24,40,47,80,124,128,130,135,164,0]),([w20,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,9,10,12,13,15,17,18,21,23,37,47,119,120,124,128,130,132,135,141,150,159,284,0]),([w16,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,7,9,10,12,13,14,15,16,17,19,33,37,124,126,128,130,132,135,150,174,294,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
noncomputable def stop_G9x1 : List StP := [([w8,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,14,15,17,25,29,38,124,135,159,163,0]),([w4,w27,w3,w2,w0,w1,w5],[1,2,3,4,5,7,10,11,12,13,14,15,18,19,22,32,37,60,119,124,125,128,130,132,135,224,0]),([w12,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,9,10,11,12,13,14,15,18,24,32,38,61,119,120,124,128,130,132,135,145,229,0]),([w4,w21,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,18,19,24,41,43,119,124,128,130,132,135,193,194,0]),([w4,w3,w2,w0,w49,w1,w5],[2,4,5,7,8,9,10,11,13,14,18,20,22,24,30,32,43,120,124,125,128,130,132,135,145,148,167,194,238,0]),([w13,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,9,10,11,12,14,15,19,29,32,34,46,119,124,128,130,132,135,155,193,194,0]),([w38,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,11,12,13,14,16,18,22,24,41,46,120,124,125,128,130,132,135,145,148,167,193,244,0]),([w4,w62,w3,w2,w0,w1,w5],[1,2,3,4,5,6,8,9,10,11,12,14,17,18,24,29,38,78,119,120,124,126,128,130,132,135,145,246,0]),([w4,w3,w7,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,14,15,17,18,21,39,124,128,130,132,135,139,151,158,250,0]),([w9,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,7,8,9,10,12,13,14,17,18,21,24,42,124,128,130,132,135,139,152,158,262,0]),([w4,w3,w6,w2,w0,w1,w5],[1,2,3,4,5,6,7,8,9,10,12,14,15,17,19,52,124,126,128,130,132,135,139,150,158,205,0]),([w4,w3,w2,w10,w0,w1,w5],[1,2,3,5,6,7,8,9,11,13,18,19,20,23,24,32,35,36,124,126,128,130,132,135,150,165,288,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x1_ok : K true stop_T stop_t 8 stop_D8 stop_G9x1 = true := by decide +kernel
noncomputable def stop_G9x2 : List StP := [([w4,w24,w3,w2,w0,w1,w5],[1,2,3,4,5,9,10,11,12,13,18,20,24,25,27,38,54,55,119,120,124,128,130,132,135,141,159,190,0]),([w4,w3,w2,w0,w1,0xffffccccffffcccc,w5],[1,2,3,4,5,8,9,10,11,12,13,14,18,24,38,55,56,119,120,124,128,130,145,0]),([w55,w4,w3,w2,w0,w1,w5],[1,2,3,4,6,7,10,11,12,13,15,16,19,20,21,25,34,56,72,119,120,124,128,130,135,0]),([w100,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,6,10,11,12,14,15,19,27,29,37,49,72,119,120,124,128,130,132,135,145,159,0]),([w4,w3,w39,w2,w0,w1,w5],[1,2,3,4,5,8,10,13,14,15,17,18,19,23,49,68,119,120,124,128,130,132,135,139,141,158,159,267,0]),([w94,w4,w3,w2,w0,w1,w5],[1,2,3,4,5,9,10,13,14,17,18,23,24,38,85,92,119,124,125,128,130,135,158,272,0]),([w4,w3,w2,w0,w101,w1,w5],[1,2,3,4,5,6,8,9,10,13,14,16,17,20,24,38,73,119,120,124,128,130,135,141,159,0]),([w28,w4,w3,w2,w0,w1,w5],[1,3,4,6,7,9,10,11,14,15,20,21,27,29,34,53,58,120,124,128,130,141,166,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x2_ok : K true stop_T stop_t 8 stop_D8 stop_G9x2 = true := by decide +kernel
noncomputable def stop_D9 : BTree StP := (BN (BN (BN (BN (BL stop_G9x0) (BL stop_G9x1)) (BL [])) (BL [])) (BL stop_G9x2))
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LN (LN (LN (LN (LL stop_B stop_W stop_I8 stop_G9x0_ok) (LL stop_B stop_W stop_I8 stop_G9x1_ok)) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I8 stop_G9x2_ok))
noncomputable def stop_G10x0 : List StP := [([w4,w3,w2,w0,w1,w5],[1,2,3,4,5,8,9,10,12,13,14,17,18,24,38,150,158,159,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (878211414856083456 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xc3008a0fc30a800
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
    let r0 : Row := ⟨20, by decide⟩
    let r1 : Row := ⟨22, by decide⟩
    let r2 : Row := ⟨30, by decide⟩
    let r3 : Row := ⟨62, by decide⟩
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

def witness : Circuit := ⟨[⟨.or, [0,4]⟩,⟨.or, [1,2]⟩,⟨.and, [1,4]⟩,⟨.or, [8,3]⟩,⟨.and, [2,5]⟩,⟨.not, [10]⟩,⟨.and, [3,11]⟩,⟨.or, [10,4]⟩,⟨.and, [7,6]⟩,⟨.not, [9]⟩,⟨.and, [13,15]⟩,⟨.or, [16,12]⟩,⟨.and, [17,14]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_129467__k13

theorem PEqualNP.Outside.V_meta_129467__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (878211414856083456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (878211414856083456 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129467__k13.LB.upper, PEqualNP.Outside.V_meta_129467__k13.LB.lower⟩
