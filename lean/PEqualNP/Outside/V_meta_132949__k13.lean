import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull requests #142272
   (grayboywilliams, V_meta_128109__k13.lean) and #141867 (b-chase, V_meta_127691__k13.lean). Namespace and row payload changed. -/

namespace PEqualNP.Outside.V_meta_132949__k13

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
theorem landD (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem shrD (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
def bitv (v i : Nat) : Nat := Nat.land (Nat.shiftRight v i) 1
theorem bitv_toNat (v i : Nat) : bitv v i = (Nat.testBit v i).toNat := by
  unfold bitv
  rw [landD, shrD, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
def sameM (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) true (Nat.beq (bitv v p.2) 1) (Nat.beq (bitv v p.1) 1))
    (Nat.beq (bitv v p.1) (bitv v p.2)) u
theorem sameM_eq (u : Bool) (p : Nat × Nat) (v : Nat) : sameM u p v = same u p v := by
  unfold sameM same
  rw [bitv_toNat, bitv_toNat]
  cases u <;> cases Nat.testBit v p.1 <;> cases Nat.testBit v p.2 <;> rfl
def mkSepsSM (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : List SepS :=
  ss.filterMap fun q => match bad2 (sameM u q) s with | some bs => some (q, bs) | none => none
theorem mkSepsSM_eq (u : Bool) (s : List Nat) (ss : List (Nat × Nat)) : mkSepsSM u s ss = mkSepsS u s ss := by
  unfold mkSepsSM mkSepsS
  congr 1; funext q
  rw [show sameM u q = same u q from funext (sameM_eq u q)]
def kbit (kk : Bool × Bool) : Nat := bif kk.1 then (bif kk.2 then 8 else 2) else (bif kk.2 then 4 else 1)
def bitOK (m : Nat) (kk : Bool × Bool) : Bool := Nat.beq (Nat.land m (kbit kk)) (kbit kk)
def code4 (qa qb : Bool) : Nat := bif qa then (bif qb then 15 else 3) else (bif qb then 5 else 1)
theorem code4_lt (qa qb : Bool) : code4 qa qb < 16 := by cases qa <;> cases qb <;> decide
set_option maxRecDepth 100000 in
theorem bitOK_lor : ∀ a c : Fin 16, ∀ k1 k2 : Bool,
    bitOK (Nat.lor a.val c.val) (k1, k2) = (bitOK a.val (k1, k2) || bitOK c.val (k1, k2)) := by decide +kernel
set_option maxRecDepth 100000 in
theorem bitOK_clear : ∀ n m : Fin 16, ∀ k1 k2 : Bool,
    bitOK (Nat.land n.val (Nat.xor 15 m.val)) (k1, k2) = (bitOK n.val (k1, k2) && !bitOK m.val (k1, k2)) := by decide +kernel
theorem bitOK_code4 : ∀ qa qb k1 k2 : Bool, bitOK (code4 qa qb) (k1, k2) = ((!k1 || qa) && (!k2 || qb)) := by decide
set_option maxRecDepth 100000 in
theorem zero16 : ∀ n : Fin 16, Nat.beq n.val 0 =
    (!bitOK n.val (true, true) && !bitOK n.val (true, false) && !bitOK n.val (false, true) && !bitOK n.val (false, false)) := by decide +kernel
theorem lor_lt16 {a c : Nat} (ha : a < 16) (hc : c < 16) : Nat.lor a c < 16 :=
  Nat.or_lt_two_pow (n := 4) ha hc
theorem land_lt16 {a : Nat} (c : Nat) (ha : a < 16) : Nat.land a c < 16 :=
  Nat.lt_of_le_of_lt Nat.and_le_left ha
def relCode (a b : Nat) : List Nat → Nat :=
  List.rec (motive := fun _ => Nat) 15
    (fun x _ ih => Bool.rec (motive := fun _ => Nat)
      (Bool.rec (motive := fun _ => Nat) 0 (Nat.land ih 3) (Nat.beq x b))
      (Bool.rec (motive := fun _ => Nat) (Nat.land ih 5) (Nat.land ih 1) (Nat.beq x b)) (Nat.beq x a))
theorem relCode_spec (a b : Nat) : ∀ bs : List Nat,
    relCode a b bs = bif allIn2 a b bs then code4 (!(mem1 a bs)) (!(mem1 b bs)) else 0
  | [] => rfl
  | x :: xs => by
    have e1 : relCode a b (x :: xs) = Bool.rec (motive := fun _ => Nat)
        (Bool.rec (motive := fun _ => Nat) 0 (Nat.land (relCode a b xs) 3) (Nat.beq x b))
        (Bool.rec (motive := fun _ => Nat) (Nat.land (relCode a b xs) 5) (Nat.land (relCode a b xs) 1) (Nat.beq x b))
        (Nat.beq x a) := rfl
    have e2 : allIn2 a b (x :: xs) = ((Nat.beq x a || Nat.beq x b) && allIn2 a b xs) := rfl
    have e3 : mem1 a (x :: xs) = (Nat.beq x a || mem1 a xs) := rfl
    have e4 : mem1 b (x :: xs) = (Nat.beq x b || mem1 b xs) := rfl
    rw [e1, e2, e3, e4, relCode_spec a b xs]
    cases Nat.beq x a <;> cases Nat.beq x b <;> cases allIn2 a b xs <;> cases mem1 a xs <;> cases mem1 b xs <;> rfl
def mkSepsPM (a b : Nat) (sepsS : List SepS) : List ((Nat × Nat) × Nat) :=
  sepsS.filterMap fun q => stK (relCode a b q.2) fun c =>
    Bool.rec (motive := fun _ => Option ((Nat × Nat) × Nat)) (some (q.1, c)) none (Nat.beq c 0)
theorem mkSepsPM_eq (a b : Nat) (sepsS : List SepS) :
    mkSepsPM a b sepsS = (mkSepsP a b sepsS).map (fun e => (e.1, code4 e.2.1 e.2.2)) := by
  unfold mkSepsPM mkSepsP
  rw [List.map_filterMap]
  congr 1; funext q
  rw [stK_eq, relCode_spec]
  cases allIn2 a b q.2 <;> cases mem1 a q.2 <;> cases mem1 b q.2 <;> rfl
def mkCutsPM (k a b : Nat) (cutsS : List CutS) : List CutP0 :=
  cutsS.filterMap fun c => match c with
    | (d, L, pr, P, bs, tot) =>
      stK (relCode a b bs) fun rc =>
        Bool.rec (motive := fun _ => Option CutP0)
          (some (d, Nat.add k pr, Nat.add L tot, P, cnF d a, cnF d b, Nat.beq (Nat.land rc 2) 2, Nat.beq (Nat.land rc 4) 4))
          none (Nat.beq rc 0)
theorem mkCutsPM_eq (k a b : Nat) (cutsS : List CutS) : mkCutsPM k a b cutsS = mkCutsPF k a b cutsS := by
  unfold mkCutsPM mkCutsPF
  congr 1; funext c
  rcases c with ⟨d, L, pr, P, bs, tot⟩
  dsimp only
  rw [stK_eq, relCode_spec]
  cases allIn2 a b bs <;> cases mem1 a bs <;> cases mem1 b bs <;> rfl
def maskZ (u : Bool) (z : Nat) (sepsP : List ((Nat × Nat) × Nat)) : Nat :=
  sepsP.foldl (fun acc q => bif sameM u q.1 z then Nat.lor acc q.2 else acc) 0
def orCodes : List (Bool × Bool) → Nat → Nat
  | [], acc => acc
  | q :: l, acc => orCodes l (Nat.lor acc (code4 q.1 q.2))
theorem maskZ_aux (u : Bool) (z : Nat) : ∀ (sepsP : List SepP) (acc : Nat),
    (sepsP.map (fun e => (e.1, code4 e.2.1 e.2.2))).foldl (fun acc q => bif sameM u q.1 z then Nat.lor acc q.2 else acc) acc =
      orCodes (mkSepsZ u z sepsP) acc
  | [], _ => rfl
  | q :: l, acc => by
    have e : mkSepsZ u z (q :: l) = (bif same u q.1 z then q.2 :: mkSepsZ u z l else mkSepsZ u z l) := by
      unfold mkSepsZ
      rw [List.filterMap_cons]
      cases same u q.1 z <;> rfl
    rw [e, List.map_cons, List.foldl_cons, sameM_eq]
    cases same u q.1 z
    · exact maskZ_aux u z l acc
    · exact maskZ_aux u z l _
theorem maskZ_eq (u : Bool) (z : Nat) (sepsP : List SepP) :
    maskZ u z (sepsP.map (fun e => (e.1, code4 e.2.1 e.2.2))) = orCodes (mkSepsZ u z sepsP) 0 :=
  maskZ_aux u z sepsP 0
theorem orCodes_lt : ∀ (l : List (Bool × Bool)) (acc : Nat), acc < 16 → orCodes l acc < 16
  | [], _, h => h
  | q :: l, acc, h => orCodes_lt l _ (lor_lt16 h (code4_lt q.1 q.2))
theorem orCodes_bit (kk : Bool × Bool) : ∀ (l : List (Bool × Bool)) (acc : Nat), acc < 16 →
    bitOK (orCodes l acc) kk = (bitOK acc kk || l.any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
  | [], acc, _ => by simp [orCodes]
  | q :: l, acc, h => by
    have hc := code4_lt q.1 q.2
    have e : orCodes (q :: l) acc = orCodes l (Nat.lor acc (code4 q.1 q.2)) := rfl
    rw [e, orCodes_bit kk l _ (lor_lt16 h hc)]
    have b1 := bitOK_lor ⟨acc, h⟩ ⟨code4 q.1 q.2, hc⟩ kk.1 kk.2
    have b2 := bitOK_code4 q.1 q.2 kk.1 kk.2
    rw [show ((kk.1, kk.2) : Bool × Bool) = kk from rfl] at b1 b2
    dsimp only at b1
    rw [b1, b2, List.any_cons, Bool.or_assoc]
def needBit (k rl m nk bit : Nat) : Nat :=
  bif Nat.blt k (Nat.add rl nk) || Nat.beq (Nat.land m bit) bit then 0 else bit
def needMask (k rl m : Nat) : Nat :=
  Nat.lor (needBit k rl m 2 8) (Nat.lor (needBit k rl m 1 2) (Nat.lor (needBit k rl m 1 4) (needBit k rl m 0 1)))
theorem needMask_bit (k rl m : Nat) (ka kb : Bool) :
    bitOK (needMask k rl m) (ka, kb) = !(Nat.blt k (Nat.add rl (Nat.add (bl ka) (bl kb))) || bitOK m (ka, kb)) := by
  unfold needMask needBit
  generalize h1 : (Nat.blt k (Nat.add rl 2) || Nat.beq (Nat.land m 8) 8) = c1
  generalize h2 : (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 2) 2) = c2
  generalize h3 : (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 4) 4) = c3
  generalize h4 : (Nat.blt k (Nat.add rl 0) || Nat.beq (Nat.land m 1) 1) = c4
  cases ka <;> cases kb
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl false) (bl false))) || bitOK m (false, false)) = c4 := h4
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl false) (bl true))) || bitOK m (false, true)) = c3 := h3
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl true) (bl false))) || bitOK m (true, false)) = c2 := h2
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
  · have e : (Nat.blt k (Nat.add rl (Nat.add (bl true) (bl true))) || bitOK m (true, true)) = c1 := h1
    rw [e]; cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
theorem needMask_lt (k rl m : Nat) : needMask k rl m < 16 := by
  unfold needMask needBit
  generalize (Nat.blt k (Nat.add rl 2) || Nat.beq (Nat.land m 8) 8) = c1
  generalize (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 2) 2) = c2
  generalize (Nat.blt k (Nat.add rl 1) || Nat.beq (Nat.land m 4) 4) = c3
  generalize (Nat.blt k (Nat.add rl 0) || Nat.beq (Nat.land m 1) 1) = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
def ckill (kk : Bool × Bool) (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : Bool :=
  match c with
  | (kp, ltz, ca, cb, ava, avb, avz) =>
    (!kk.1 || ava) && (!kk.2 || avb) &&
    Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1)
      (Nat.add (bif kk.1 then 0 else ca) (bif kk.2 then 0 else cb))) ltz
def bits4 (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : Nat :=
  Nat.lor (bif ckill (true, true) c then 8 else 0) (Nat.lor (bif ckill (true, false) c then 2 else 0)
    (Nat.lor (bif ckill (false, true) c then 4 else 0) (bif ckill (false, false) c then 1 else 0)))
theorem bits4_bit (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) (kk : Bool × Bool) : bitOK (bits4 c) kk = ckill kk c := by
  unfold bits4
  rcases kk with ⟨ka, kb⟩
  cases ka <;> cases kb <;>
    generalize ckill (true, true) c = c1 <;> generalize ckill (true, false) c = c2 <;>
    generalize ckill (false, true) c = c3 <;> generalize ckill (false, false) c = c4 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl
theorem bits4_lt (c : Nat × Nat × Nat × Nat × Bool × Bool × Bool) : bits4 c < 16 := by
  unfold bits4
  generalize ckill (true, true) c = c1; generalize ckill (true, false) c = c2
  generalize ckill (false, true) c = c3; generalize ckill (false, false) c = c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> decide
def cutOne (u : Bool) (z : Nat) (c : CutP0) : Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool) :=
  match c with
  | (d, kp, lt, P, ca, cb, ava, avb) =>
    stK (Nat.add lt (cnF d z)) fun ltz =>
      Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
        (let avz := avF u d P z
         Bool.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat × Bool × Bool × Bool)) none
           (some (kp, ltz, ca, cb, ava, avb, avz)) (avz || (ava && avb)))
        (Nat.blt kp ltz)
theorem mkCutsZF_def (u : Bool) (z : Nat) (cutsP : List CutP0) : mkCutsZF u z cutsP = cutsP.filterMap (cutOne u z) := by
  unfold mkCutsZF
  congr 1
theorem mkCutsZF_cons (u : Bool) (z : Nat) (c : CutP0) (cs : List CutP0) :
    mkCutsZF u z (c :: cs) = (match cutOne u z c with | some e => e :: mkCutsZF u z cs | none => mkCutsZF u z cs) := by
  rw [mkCutsZF_def, mkCutsZF_def, List.filterMap_cons]
  cases cutOne u z c <;> rfl
def cutMask (u : Bool) (z : Nat) (c : CutP0) : Nat :=
  match cutOne u z c with
  | some e => bits4 e
  | none => 0
theorem cutMask_lt (u : Bool) (z : Nat) (c : CutP0) : cutMask u z c < 16 := by
  unfold cutMask
  cases cutOne u z c with
  | none => decide
  | some e => exact bits4_lt e
def cutMaskF (u : Bool) (z : Nat) (c : CutP0) : Nat :=
  match c with
  | (d, kp, lt, P, ca, cb, ava, avb) =>
    stK (Nat.add lt (cnF d z)) fun ltz =>
      Bool.rec (motive := fun _ => Nat) 0
        (let avz := avF u d P z
         Bool.rec (motive := fun _ => Nat) 0
           (Nat.lor (bif ((!true || ava) && (!true || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif true then 0 else ca) (bif true then 0 else cb))) ltz) then 8 else 0)
             (Nat.lor (bif ((!true || ava) && (!false || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif true then 0 else ca) (bif false then 0 else cb))) ltz) then 2 else 0)
               (Nat.lor (bif ((!false || ava) && (!true || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif false then 0 else ca) (bif true then 0 else cb))) ltz) then 4 else 0)
                 (bif ((!false || ava) && (!false || avb) && Nat.blt (Nat.add (bif avz then kp else Nat.add kp 1) (Nat.add (bif false then 0 else ca) (bif false then 0 else cb))) ltz) then 1 else 0))))
           (avz || (ava && avb)))
        (Nat.blt kp ltz)
theorem cutMaskF_eq (u : Bool) (z : Nat) (c : CutP0) : cutMaskF u z c = cutMask u z c := by
  rcases c with ⟨d, kp, lt, P, ca, cb, ava, avb⟩
  unfold cutMaskF cutMask cutOne
  simp only [stK_eq]
  cases Nat.blt kp (Nat.add lt (cnF d z))
  · rfl
  · cases h : (avF u d P z || (ava && avb))
    · simp only [h]
    · simp only [h]; rfl
def cutLoop (u : Bool) (z : Nat) (cuts : List CutP0) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun need => need)
    (fun c _ ih need => Bool.rec (motive := fun _ => Nat)
      (stK (Nat.land need (Nat.xor 15 (cutMaskF u z c))) fun need2 => ih need2) 0 (Nat.beq need 0)) cuts
theorem bitOK_zero (kk : Bool × Bool) : bitOK 0 kk = false := by
  rcases kk with ⟨ka, kb⟩; cases ka <;> cases kb <;> rfl
theorem cutLoop_spec (u : Bool) (z : Nat) (kk : Bool × Bool) : ∀ (cuts : List CutP0) (need : Nat), need < 16 →
    bitOK (cutLoop u z cuts need) kk = (bitOK need kk && !((mkCutsZF u z cuts).any (ckill kk)))
  | [], need, _ => by
    have e : cutLoop u z [] need = need := rfl
    have e2 : mkCutsZF u z [] = [] := rfl
    rw [e, e2]; simp
  | c :: cs, need, h => by
    have e : cutLoop u z (c :: cs) need = Bool.rec (motive := fun _ => Nat)
        (stK (Nat.land need (Nat.xor 15 (cutMaskF u z c))) fun need2 => cutLoop u z cs need2) 0 (Nat.beq need 0) := rfl
    rw [e, cutMaskF_eq]
    cases h0 : Nat.beq need 0
    · have hl : Nat.land need (Nat.xor 15 (cutMask u z c)) < 16 := land_lt16 _ h
      show bitOK (stK (Nat.land need (Nat.xor 15 (cutMask u z c))) fun need2 => cutLoop u z cs need2) kk = _
      rw [stK_eq, cutLoop_spec u z kk cs _ hl]
      have b := bitOK_clear ⟨need, h⟩ ⟨cutMask u z c, cutMask_lt u z c⟩ kk.1 kk.2
      rw [show ((kk.1, kk.2) : Bool × Bool) = kk from rfl] at b
      dsimp only at b
      rw [b, mkCutsZF_cons]
      unfold cutMask
      cases cutOne u z c with
      | none => simp [bitOK_zero]
      | some e2 => simp [bits4_bit, Bool.and_assoc]
    · have hz : need = 0 := Nat.eq_of_beq_eq_true h0
      subst hz
      show bitOK 0 kk = _
      rw [bitOK_zero]; rfl
def linkOK (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (kws : List KwD) (rest : List Nat) (a b z : Nat)
    (kk : Bool × Bool) : Bool :=
  let kid := kidN rest a b z kk.1 kk.2
  (un && stK (h6AuxF 0 kid) fun hk => (btreeGetF next hk).any (fun q => beqL kid q.1)) ||
  (!u && !kws.isEmpty && (Nat.beq kid.length (Nat.add k 1) && kws.any (kwList kid)))
def pairOKM (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) : Bool :=
  (opsOf u).all fun o =>
    stK (nb o p.1 p.2.1) fun z =>
      mem1 z s || Nat.beq z 0 || Nat.beq z full ||
        stK (maskZ u z (mkSepsPM p.1 p.2.1 sepsS)) fun m =>
          stK (needMask k p.2.2.length m) fun need0 =>
            Nat.beq need0 0 ||
              stK (cutLoop u z (mkCutsPM k p.1 p.2.1 cutsS) need0) fun rem =>
                keeps.all fun kk => !(bitOK rem kk) || linkOK u k next un kws p.2.2 p.1 p.2.1 z kk
theorem empty_or_all {α : Type} (q : α → Bool) : ∀ l : List α, (l.isEmpty || l.all q) = l.all q
  | [] => rfl
  | _ :: _ => rfl
theorem filter_all {α : Type} (p q : α → Bool) : ∀ l : List α, (l.filter p).all q = l.all (fun x => !p x || q x)
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons]
    cases hp : p x <;> simp [hp, filter_all p q l]
theorem any_imp {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) : ∀ l : List α, l.any p = true → l.any q = true
  | [], h0 => by cases h0
  | x :: l, h0 => by
    rw [List.any_cons, Bool.or_eq_true] at h0 ⊢
    rcases h0 with h1 | h1
    · exact Or.inl (h x h1)
    · exact Or.inr (any_imp h l h1)
theorem keeps_all (f : Bool × Bool → Bool) :
    keeps.all f = (f (true, true) && f (true, false) && f (false, true) && f (false, false)) := by
  simp [keeps, Bool.and_assoc]
theorem fh : ∀ s a c l : Bool, (!(!(s || a) && !c) || l) = (!(!(s || a)) || (c || l)) := by decide
set_option maxRecDepth 100000 in
theorem big : ∀ s1 s2 s3 s4 a1 a2 a3 a4 r1 r2 r3 r4 : Bool, (a1 = true → a2 = true ∧ a3 = true ∧ a4 = true) →
    ((!(!(s1 || a1)) && !(!(s2 || a2)) && !(!(s3 || a3)) && !(!(s4 || a4))) ||
      ((!(!(s1 || a1)) || r1) && (!(!(s2 || a2)) || r2) && (!(!(s3 || a3)) || r3) && (!(!(s4 || a4)) || r4))) =
    (a1 || ((!(!(s1 || a1)) || r1) && (!(!(s2 || a2)) || r2) && (!(!(s3 || a3)) || r3) && (!(!(s4 || a4)) || r4))) := by
  decide +kernel
theorem assemble (S A C L : Bool × Bool → Bool) (need0 rem : Nat) (hlt : need0 < 16)
    (himp : A (true, true) = true → ∀ kk, A kk = true)
    (hn : ∀ kk, bitOK need0 kk = !(S kk || A kk))
    (hr : ∀ kk, bitOK rem kk = (bitOK need0 kk && !C kk)) :
    (Nat.beq need0 0 || keeps.all (fun kk => !(bitOK rem kk) || L kk)) =
    (A (true, true) || ((keeps.filter (fun kk => !(S kk || A kk))).isEmpty ||
      (keeps.filter (fun kk => !(S kk || A kk))).all (fun kk => C kk || L kk))) := by
  rw [empty_or_all, filter_all, keeps_all, keeps_all]
  have hz := zero16 ⟨need0, hlt⟩
  dsimp only at hz
  rw [hz]
  simp only [hr, hn, fh]
  exact big (S (true, true)) (S (true, false)) (S (false, true)) (S (false, false))
    (A (true, true)) (A (true, false)) (A (false, true)) (A (false, false))
    (C (true, true) || L (true, true)) (C (true, false) || L (true, false))
    (C (false, true) || L (false, true)) (C (false, false) || L (false, false))
    (fun h => ⟨himp h _, himp h _, himp h _⟩)
theorem pairOKM_eq (u : Bool) (k : Nat) (next : BTree StP) (un : Bool) (sepsS : List SepS) (cutsS : List CutS)
    (kws : List KwD) (s : List Nat) (p : Nat × Nat × List Nat) :
    pairOKM u k next un sepsS cutsS kws s p = pairOKK u k next un sepsS cutsS kws s p := by
  unfold pairOKM pairOKK
  dsimp only
  congr 1; funext o
  simp only [stK_eq]
  congr 1
  rw [mkSepsPM_eq, maskZ_eq, mkCutsPM_eq]
  have hm : orCodes (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)) 0 < 16 := orCodes_lt _ _ (by decide)
  have hlt := needMask_lt k p.2.2.length (orCodes (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)) 0)
  exact assemble
    (fun kk => Nat.blt k (Nat.add p.2.2.length (Nat.add (bl kk.1) (bl kk.2))))
    (fun kk => (mkSepsZ u (nb o p.1 p.2.1) (mkSepsP p.1 p.2.1 sepsS)).any (fun q => (!kk.1 || q.1) && (!kk.2 || q.2)))
    (fun kk => (mkCutsZF u (nb o p.1 p.2.1) (mkCutsPF k p.1 p.2.1 cutsS)).any (ckill kk))
    (fun kk => linkOK u k next un kws p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) kk)
    _ _ hlt
    (fun h kk => any_imp (fun q hq => by
      rcases kk with ⟨ka, kb⟩
      revert hq; cases q.1 <;> cases q.2 <;> cases ka <;> cases kb <;> simp) _ h)
    (fun kk => by
      rcases kk with ⟨ka, kb⟩
      rw [needMask_bit, orCodes_bit (ka, kb) _ _ (by decide), bitOK_zero, Bool.false_or])
    (fun kk => cutLoop_spec u _ kk _ _ hlt)
def stOKM (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) : Bool :=
  asc st.1 && !(mem1 T st.1) &&
  let sh := splitHints t st.2
  (pairs st.1).all (pairOKM u k next sh.1 (mkSepsSM u st.1 sh.2.1) (mkCutsSF u k st.1 sh.2.2.1) sh.2.2.2 st.1)
theorem stOKM_eq (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (st : StP) :
    stOKM u T t k next st = stOKK u T t k next st := by
  unfold stOKM stOKK
  simp only [mkSepsSM_eq]
  congr 1; congr 1; funext p
  exact pairOKM_eq ..
def stOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (p : StP) : Bool :=
  stOKM u T t k next p
def levelOKP (u : Bool) (T : Nat) (t : Tabs) (k : Nat) (next : BTree StP) (D : List StP) : Bool :=
  D.all (stOKP u T t k next)
theorem levelLeaf {u R T E t k next xs} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hI : LevelNT u T k next) (h : levelOKP u T t k next xs = true) :
    LevelNT u T (k+1) (.leaf xs) := by
  intro _ p hp
  have hM : stOKM u T t k next p = true := List.all_eq_true.mp h p hp
  rw [stOKM_eq, stOKK_eq] at hM
  exact stStep hB ht hI (stOKF_sound hM)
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

def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xf0f0f0f0f0f0f0f0
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xaa00aa00aa00aa00
def w7 : Nat := 0xa0a0a0a0a0a0a0a0
def w8 : Nat := 0x3300330033003300
def w9 : Nat := 0xff000000ff00
def w10 : Nat := 0xffffff00ffffff00
def w11 : Nat := 0xffffffffcccccccc
def w12 : Nat := 0xcccc0000cccc
def w13 : Nat := 0xcc00cc00cc00cc00
def w14 : Nat := 0xf0f00000f0f0
def w15 : Nat := 0xaaaaaaaa
def w16 : Nat := 0x2222222222222222
def w17 : Nat := 0x3333333300000000
def w18 : Nat := 0xffccffccffccffcc
def w19 : Nat := 0xaaaa0000aaaa0000
def w20 : Nat := 0xffffccccffffcccc
def w21 : Nat := 0xffff3300ffff3300
def w22 : Nat := 0xa0a0a0a0a0a0a0a
def w23 : Nat := 0x8888888888888888
def w24 : Nat := 0xf0f00000f0f00000
def w25 : Nat := 0xffffaa00ffffaa00
def w26 : Nat := 0xcc00cc00cc00cc
def w27 : Nat := 0xffffffff22222222
def w28 : Nat := 0xaa00aa00aa00aa
def w29 : Nat := 0xcccccccc
def w30 : Nat := 0x3030303030303030
def w31 : Nat := 0x55ff55ff00000000
def w32 : Nat := 0xeecceecceecceecc
def w33 : Nat := 0xcccccccc00000000
def w34 : Nat := 0x33333333cccccccc
def w35 : Nat := 0x55ff000055ff0000
def w36 : Nat := 0xcccccccceeeeeeee
def w37 : Nat := 0xaaaa0000aaaa
def w38 : Nat := 0xf0c0f0c0f0c0f0c0
def w39 : Nat := 0xc0c0c0c0c0c0c0c0
def w40 : Nat := 0xf0f0f0f000000000
def w41 : Nat := 0xff000000ff0000
def w42 : Nat := 0x30f030f030f030f0
def w43 : Nat := 0x22222222
def w44 : Nat := 0xf0f0f0f0
def w45 : Nat := 0xf000f000f000f000
def w46 : Nat := 0xaaaaaaaa00000000
def w47 : Nat := 0xff003300ff003300
def w48 : Nat := 0xccff0000ccff0000
def w49 : Nat := 0x5f005f005f005f00
def w50 : Nat := 0x44cc44cc44cc44cc
def w51 : Nat := 0xcccc0000cccc0000
def w52 : Nat := 0xaaaaaa00aaaaaa00
def w53 : Nat := 0x88aa88aa88aa88aa
def w54 : Nat := 0xffffcc00ffffcc00
def w55 : Nat := 0xecececececececec
def w56 : Nat := 0xffa0ffa0ffa0ffa0
def w57 : Nat := 0xeeeeeeeeeeeeeeee
def w58 : Nat := 0xffff00ccffff00cc
def w59 : Nat := 0x33cc33cc33cc33cc
def w60 : Nat := 0xaa88aa88aa88aa88
def w61 : Nat := 0xaaaa00aaaaaa00aa
def w62 : Nat := 0xffcc0000ffcc
def w63 : Nat := 0xff000000ff000000
def w64 : Nat := 0xffff0000cccc0000
def w65 : Nat := 0xaa00aa00eecceecc
def w66 : Nat := 0xffff0f0fcccc0c0c
def w67 : Nat := 0xffffffffaa00aa00
def w68 : Nat := 0xcccc00cccccc00cc
def w69 : Nat := 0xff00cc00ff00cc00
def w70 : Nat := 0xf0fffff0c0ccccc
def w71 : Nat := 0xaaaa8888aaaa8888
def w72 : Nat := 0xffffa0a0ffffa0a0
def w73 : Nat := 0xf0f03030f0f0
def w74 : Nat := 0x88888888aaaaaaaa
def w75 : Nat := 0xaaaaaaaa22222222
def w76 : Nat := 0x2200220022002200
def w77 : Nat := 0xff00cc00ff00cc
def w78 : Nat := 0x3300ff003300ff00
def w79 : Nat := 0xdddddddd00000000
def w80 : Nat := 0xf0f0f0f0c0c0c0c0
def w81 : Nat := 0xfcfcfcfcfcfcfcfc
def w82 : Nat := 0x3320332033203320
def w83 : Nat := 0x3300ffcc3300ffcc
def w84 : Nat := 0xccffcc00ccffcc00
def w85 : Nat := 0xf000f000f000f0
def w86 : Nat := 0x55ff55ff44cc44cc
def w87 : Nat := 0xa0a0a0aaaaaaaaa
def w88 : Nat := 0xfcfcccccf0f00000
def w89 : Nat := 0xaaaaaaaa88888888
def w90 : Nat := 0x4444444444444444
def w91 : Nat := 0xfff0fff0fff0fff0
def w92 : Nat := 0xffffaaaaffffaaaa
def w93 : Nat := 0xeca0eca0eca0eca0
def w94 : Nat := 0x7700770077007700
def w95 : Nat := 0xaaaa2222aaaa2222
def w96 : Nat := 0xff00ffccff00ffcc
def w97 : Nat := 0xccccffccccccffcc
def w98 : Nat := 0xcc000000cc00
def w99 : Nat := 0xddffddffcccccccc
def w100 : Nat := 0xff00ff000f000f00
def w101 : Nat := 0xffffffff30303030
def w102 : Nat := 0x2a2a2a2a2a2a2a2a
def w103 : Nat := 0x5050505050505050
def w104 : Nat := 0x3333000033330000
def w105 : Nat := 0xffff8888ffff8888
def w106 : Nat := 0xcf00cf00cf00cf00
def w107 : Nat := 0xcceecceecceeccee
def w108 : Nat := 0xffff3030ffff3030
def w109 : Nat := 0x8800880088008800
def w110 : Nat := 0x3333330033333300
def w111 : Nat := 0xcccccc00cccccc00
def w112 : Nat := 0xfcfcccccfcfccccc
def w113 : Nat := 0xf00ff000f00ff00
def w114 : Nat := 0x55ff55ff00220022
def w115 : Nat := 0xffff0000cccc
def w116 : Nat := 0xffffffff88888888
def w117 : Nat := 0xccccccccfcfcfcfc
def w118 : Nat := 0xeeeeeeeecccccccc
def w119 : Nat := 0x4c4c4c4c4c4c4c4c
def w120 : Nat := 0xff30ff30ff30ff30
def w121 : Nat := 0x5555000055550000
def w122 : Nat := 0x5555444455554444
def w123 : Nat := 0x5f4c5f4c5f4c5f4c
def w124 : Nat := 0xe0c0e0c0e0c0e0c0
def w125 : Nat := 0xaaaa2200aaaa2200
def w126 : Nat := 0xcc80cc80cc80cc80
def w127 : Nat := 0xaaaaaa88aaaaaa88
def w128 : Nat := 0x22aa22aa22aa22aa
def w129 : Nat := 0xffaaff00ffaaff00
def w130 : Nat := 0xffffc0c0ffffc0c0
def w131 : Nat := 0xfcf0fcf0fcf0fcf0
def w132 : Nat := 0xa2a0a2a0a2a0a2a
def w133 : Nat := 0x330000003300
def w134 : Nat := 0xaa000000aa00
def w135 : Nat := 0xaa00aa00faf0faf0
def w136 : Nat := 0xfcfcfcfccccccccc
def w137 : Nat := 0xcfcfcfcf00000000
def w138 : Nat := 0x3f003f003f003f00
def w139 : Nat := 0x8a8a8a8a8a8a8a8a
def w140 : Nat := 0xff88ff88ff88ff88
def w141 : Nat := 0xfafafafafafafafa
def w142 : Nat := 0xfffff0f0fffff0f0
def w143 : Nat := 0xffff2222ffff2222
def w144 : Nat := 0xf5c4f5c4f5c4f5c4
def w145 : Nat := 0xffcc00ccffcc00cc
def w146 : Nat := 0xffccff00ffccff00
def w147 : Nat := 0xcc00cccccc00cccc
def w148 : Nat := 0xcc44cc44cc44cc44
def w149 : Nat := 0xfff0ff00fff0ff00
def w150 : Nat := 0xccffccccccffcccc
def w151 : Nat := 0xf0c0f0c0f0c0f0c
def w152 : Nat := 0xf0f0f0f020202020
def w153 : Nat := 0xbb33bb33aa00aa00
def w154 : Nat := 0x77ff77ff22222222
def w155 : Nat := 0x33330000cccc
def w156 : Nat := 0x88008800cccccccc
def w157 : Nat := 0xeac0eac0eac0eac0
def w158 : Nat := 0xaa00aaa0aaa0aa
def w159 : Nat := 0x7777777700000000
def w160 : Nat := 0xffffffffa0a0a0a0
def w161 : Nat := 0xffff00aaffff00aa
def w162 : Nat := 0xaaa0aaa0aaa0aaa
def w163 : Nat := 0xcececececececece
def w164 : Nat := 0xecec0000ecec
def w165 : Nat := 0xffa00000ffa0
def w166 : Nat := 0x5f0000005f00
def w167 : Nat := 0xff00a000ff00a000
def w168 : Nat := 0xa0a0ececa0a0ecec
def w169 : Nat := 0xa0a0ffa0a0a0ffa0
def w170 : Nat := 0x70f070f070f070f0
def w171 : Nat := 0xeccceccceccceccc
def w172 : Nat := 0x4ccc4ccc4ccc4ccc
def w173 : Nat := 0xaaaa22aaaaaa22aa
def w174 : Nat := 0xffff8800ffff8800
def w175 : Nat := 0xccfcccfcccfcccfc
def w176 : Nat := 0xffff2200ffff2200
def w177 : Nat := 0xa000a000a000a000
def w178 : Nat := 0x50f050f050f050f0
def w179 : Nat := 0xccee0000ccee
def w180 : Nat := 0x5500ff005500ff00
def w181 : Nat := 0xffc0ffc0ffc0ffc0
def w182 : Nat := 0x33ff00cc33ff00cc
def w183 : Nat := 0xfcccfcccfcccfccc
def w184 : Nat := 0xcccccc00cccccc
def w185 : Nat := 0xfffff000fffff000
def s0_T : Nat := 0xacacacacacacacac
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_Y : ∀ q ∈ s0_Z, SliceN true s0_R s0_T q := by
  intro q h; cases h
def s0_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s0_t : Tabs := (0,4,s0_C.map (mkCut true s0_Z),(RN (RN (RL (2,0)) (RL (3,1))) (RN (RL (2,6)) (RL (5,1)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_W : TabsP true s0_R s0_T s0_t := ⟨cutsGoodT s0_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s0_D1 : BTree StP := BL []
theorem s0_I1 : LevelNT true s0_T 1 s0_D1 := levelEmpty
noncomputable def s0_G2x0 : List StP := [([w0,w2,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s0_G2x0_ok : K true s0_T s0_t 1 s0_D1 s0_G2x0 = true := by decide +kernel
noncomputable def s0_D2 : BTree StP := (BL s0_G2x0)
theorem s0_I2 : LevelNT true s0_T 2 s0_D2 := (LL s0_B s0_W s0_I1 s0_G2x0_ok)
theorem s0_L : LowN true s0_R s0_T 3 := lowSearchT s0_B s0_I2 0 rfl
def s1_T : Nat := 0xe8e8e8e8e8e8e8e8
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_Y : ∀ q ∈ s1_Z, SliceN true s1_R s1_T q := by
  intro q h; cases h
def s1_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s1_t : Tabs := (0,6,s1_C.map (mkCut true s1_Z),(RN (RN (RN (RL (3,1)) (RL (6,2))) (RL (5,1))) (RN (RN (RL (3,2)) (RL (6,4))) (RL (5,4)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_W : TabsP true s1_R s1_T s1_t := ⟨cutsGoodT s1_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s1_D2 : BTree StP := BL []
theorem s1_I2 : LevelNT true s1_T 2 s1_D2 := levelEmpty
noncomputable def s1_G3x0 : List StP := [([w0,w2,w1],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s1_G3x0_ok : K true s1_T s1_t 2 s1_D2 s1_G3x0 = true := by decide +kernel
noncomputable def s1_D3 : BTree StP := (BL s1_G3x0)
theorem s1_I3 : LevelNT true s1_T 3 s1_D3 := (LL s1_B s1_W s1_I2 s1_G3x0_ok)
theorem s1_L : LowN true s1_R s1_T 4 := lowSearchT s1_B s1_I3 0 rfl
def s2_T : Nat := 0xa8aca8aca8aca8ac
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s2_slice : SliceN true s2_R s2_T (0xff00ff00ff00ff,3,[0,1,2]) := mkSlice (w := 0) s2_B s0_B s0_L rfl
theorem s2_L : LowN true s2_R s2_T 4 := lowProjected (k := 3) s2_B s2_slice (by decide)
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
noncomputable def s3_G3x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s3_G3x0_ok : K true s3_T s3_t 2 s3_D2 s3_G3x0 = true := by decide +kernel
noncomputable def s3_D3 : BTree StP := (BL s3_G3x0)
theorem s3_I3 : LevelNT true s3_T 3 s3_D3 := (LL s3_B s3_W s3_I2 s3_G3x0_ok)
theorem s3_L : LowN true s3_R s3_T 4 := lowSearchT s3_B s3_I3 0 rfl
def s4_T : Nat := 0xaaecaaecaaecaaec
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s4_slice : SliceN true s4_R s4_T (0xf0f0f0f0f0f0f0f,3,[0,1,3]) := mkSlice (w := 0) s4_B s0_B s0_L rfl
theorem s4_L : LowN true s4_R s4_T 4 := lowProjected (k := 3) s4_B s4_slice (by decide)
def s5_T : Nat := 0xaee0aee0aee0aee
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_Y : ∀ q ∈ s5_Z, SliceN true s5_R s5_T q := by
  intro q h; cases h
def s5_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s5_t : Tabs := (0,6,s5_C.map (mkCut true s5_Z),(RN (RN (RN (RL (2,4)) (RL (6,0))) (RL (5,4))) (RN (RN (RL (2,10)) (RL (11,10))) (RL (5,13)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_W : TabsP true s5_R s5_T s5_t := ⟨cutsGoodT s5_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s5_D2 : BTree StP := BL []
theorem s5_I2 : LevelNT true s5_T 2 s5_D2 := levelEmpty
noncomputable def s5_G3x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s5_G3x0_ok : K true s5_T s5_t 2 s5_D2 s5_G3x0 = true := by decide +kernel
noncomputable def s5_D3 : BTree StP := (BL s5_G3x0)
theorem s5_I3 : LevelNT true s5_T 3 s5_D3 := (LL s5_B s5_W s5_I2 s5_G3x0_ok)
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchT s5_B s5_I3 0 rfl
def s6_T : Nat := 0x2e2e2e2e2e2e2e2e
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_Y : ∀ q ∈ s6_Z, SliceN true s6_R s6_T q := by
  intro q h; cases h
def s6_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s6_t : Tabs := (0,4,s6_C.map (mkCut true s6_Z),(RN (RN (RL (1,0)) (RL (5,4))) (RN (RL (2,0)) (RL (5,7)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_W : TabsP true s6_R s6_T s6_t := ⟨cutsGoodT s6_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s6_D1 : BTree StP := BL []
theorem s6_I1 : LevelNT true s6_T 1 s6_D1 := levelEmpty
noncomputable def s6_G2x0 : List StP := [([w0,w2,w1],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s6_G2x0_ok : K true s6_T s6_t 1 s6_D1 s6_G2x0 = true := by decide +kernel
noncomputable def s6_D2 : BTree StP := (BL s6_G2x0)
theorem s6_I2 : LevelNT true s6_T 2 s6_D2 := (LL s6_B s6_W s6_I1 s6_G2x0_ok)
theorem s6_L : LowN true s6_R s6_T 3 := lowSearchT s6_B s6_I2 0 rfl
def s7_T : Nat := 0x6666666666666666
def s7_R : List Nat := [0,1]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_Y : ∀ q ∈ s7_Z, SliceN true s7_R s7_T q := by
  intro q h; cases h
def s7_C : RTree (Nat × List (Nat × Nat × Nat)) := RE
def s7_t : Tabs := (0,4,s7_C.map (mkCut true s7_Z),(RN (RN (RL (1,0)) (RL (2,0))) (RN (RL (1,3)) (RL (2,3)))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_W : TabsP true s7_R s7_T s7_t := ⟨cutsGoodT s7_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s7_D1 : BTree StP := BL []
theorem s7_I1 : LevelNT true s7_T 1 s7_D1 := levelEmpty
noncomputable def s7_G2x0 : List StP := [([w0,w2],[1,2,3,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s7_G2x0_ok : K true s7_T s7_t 1 s7_D1 s7_G2x0 = true := by decide +kernel
noncomputable def s7_D2 : BTree StP := (BL s7_G2x0)
theorem s7_I2 : LevelNT true s7_T 2 s7_D2 := (LL s7_B s7_W s7_I1 s7_G2x0_ok)
theorem s7_L : LowN true s7_R s7_T 3 := lowSearchT s7_B s7_I2 0 rfl
def s8_T : Nat := 0x88a088a088a088a0
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s8_slice : SliceN true s8_R s8_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3]) := mkSlice (w := 1) s8_B s0_B s0_L rfl
theorem s8_L : LowN true s8_R s8_T 4 := lowProjected (k := 3) s8_B s8_slice (by decide)
def s9_T : Nat := 0x606060606060606
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s9_slice : SliceN true s9_R s9_T (0xf0f0f0f0f0f0f0f,3,[0,1]) := mkSlice (w := 0) s9_B s7_B s7_L rfl
theorem s9_L : LowN true s9_R s9_T 4 := lowProjected (k := 3) s9_B s9_slice (by decide)
def s10_T : Nat := 0x9898989898989898
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s10_slice : SliceN true s10_R s10_T (0xf0f0f0f0f0f0f0f0,3,[0,1]) := phaseSlice (w := 4) (flip := true) s7_B s7_L rfl
theorem s10_L : LowN true s10_R s10_T 4 := lowProjected (k := 3) s10_B s10_slice (by decide)
def s11_T : Nat := 0x1a1a1a1a1a1a1a1a
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s11_slice : SliceN true s11_R s11_T (0x3333333333333333,3,[0,2]) := mkSlice (w := 0) s11_B s7_B s7_L rfl
theorem s11_L : LowN true s11_R s11_T 4 := lowProjected (k := 3) s11_B s11_slice (by decide)
def s12_T : Nat := 0x8ac08ac08ac08ac0
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
def s12_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,3,2]),(0xcccccccccccccccc,3,[0,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_Y : ∀ q ∈ s12_Z, SliceN true s12_R s12_T q := by
  unfold s12_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s12_B s0_B s0_L rfl,mkSlice (w := 2) s12_B s0_B s0_L rfl,by simp⟩
def s12_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s12_t : Tabs := (2,9,s12_C.map (mkCut true s12_Z),(RN (RN (RN (RN (RL (6,2)) (RL (9,0))) (RL (9,8))) (RN (RL (6,14)) (RL (15,13)))) (RN (RN (RL (6,4)) (RL (9,13))) (RN (RL (9,1)) (RL (15,14))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_W : TabsP true s12_R s12_T s12_t := ⟨cutsGoodT s12_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s12_D2 : BTree StP := BL []
theorem s12_I2 : LevelNT true s12_T 2 s12_D2 := levelEmpty
noncomputable def s12_G3x0 : List StP := [([w6,w2,w1,w3],[1,2,6,7,9]),([w0,w39,w1,w3],[1,3,4,5,8])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G3x0_ok : K true s12_T s12_t 2 s12_D2 s12_G3x0 = true := by decide +kernel
noncomputable def s12_D3 : BTree StP := (BL s12_G3x0)
theorem s12_I3 : LevelNT true s12_T 3 s12_D3 := (LL s12_B s12_W s12_I2 s12_G3x0_ok)
noncomputable def s12_G4x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6,7,8,10,11,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s12_G4x0_ok : K true s12_T s12_t 3 s12_D3 s12_G4x0 = true := by decide +kernel
noncomputable def s12_D4 : BTree StP := (BL s12_G4x0)
theorem s12_I4 : LevelNT true s12_T 4 s12_D4 := (LL s12_B s12_W s12_I3 s12_G4x0_ok)
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchT s12_B s12_I4 0 rfl
def s13_T : Nat := 0xaae8aae8aae8aae8
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
def s13_Z : List SliceD := [(0xff00ff00ff00ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_Y : ∀ q ∈ s13_Z, SliceN true s13_R s13_T q := by
  unfold s13_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s13_B s1_B s1_L rfl,by simp⟩
def s13_C : RTree (Nat × List (Nat × Nat × Nat)) := (RL (0,[]))
def s13_t : Tabs := (1,19,s13_C.map (mkCut true s13_Z),(RN (RN (RN (RN (RN (RL (6,14)) (RL (3,8))) (RL (9,10))) (RN (RL (3,1)) (RL (5,0)))) (RN (RN (RN (RL (5,1)) (RL (13,12))) (RL (6,0))) (RN (RL (3,2)) (RL (15,14))))) (RN (RN (RN (RN (RL (9,1)) (RL (7,0))) (RL (3,0))) (RN (RL (6,4)) (RL (9,8)))) (RN (RN (RL (6,2)) (RL (9,12))) (RN (RL (5,4)) (RL (3,4)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_W : TabsP true s13_R s13_T s13_t := ⟨cutsGoodT s13_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s13_D2 : BTree StP := BL []
theorem s13_I2 : LevelNT true s13_T 2 s13_D2 := levelEmpty
noncomputable def s13_G3x0 : List StP := [([w0,w2,0xf8f8f8f8f8f8f8f8,w3],[1,2,3,4,9,16]),([0x7070707070707070,w0,w2,w3],[1,2,3,4,9,10]),([w0,w2,w1,w140],[1,2,3,4,9,17]),([w0,w2,0xe0e0e0e0e0e0e0e0,w3],[1,2,3,4,9,10]),([0xe0e0e0e0e0e0e0e,w0,w2,w3],[1,2,3,4,9,18]),([0xee00ee00ee00ee,w0,w2,w1],[1,2,3,4,5,7,9]),([w0,w55,w1,w3],[1,2,4,5,6,7,12]),([w119,w0,w1,w3],[1,2,3,4,9,10]),([w0,w2,w1,w56],[1,2,4,5,6,7,12]),([w0,0xc8c8c8c8c8c8c8c8,w1,w3],[1,2,3,5,6,9,13]),([0x3232323232323232,w0,w1,w3],[1,2,3,4,5,6]),([0xfa00fa00fa00fa,w0,w2,w1],[1,2,3,5,6,8,12]),([w0,w39,w81,w3],[1,2,11,14,15]),([w0,w2,w1,0xff0cff0cff0cff0c],[1,2,3,6,7,8,11]),([w0,w2,w1,w120],[1,2,4,5,7,8,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G3x0_ok : K true s13_T s13_t 2 s13_D2 s13_G3x0 = true := by decide +kernel
noncomputable def s13_D3 : BTree StP := (BL s13_G3x0)
theorem s13_I3 : LevelNT true s13_T 3 s13_D3 := (LL s13_B s13_W s13_I2 s13_G3x0_ok)
noncomputable def s13_G4x0 : List StP := [([w23,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,20,0]),([w0,w2,w57,w1,w3],[1,2,3,4,5,6,7,8,9,20,0]),([w16,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,10]),([w90,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,10]),([w7,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,12,20,0]),([w0,w2,w1,w141,w3],[1,2,3,4,5,6,7,8,12,20,0]),([w22,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,13]),([w103,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,13]),([w0,w39,w2,w1,w3],[1,2,3,4,5,6,14,15,0]),([w0,w2,w1,w81,w3],[1,2,3,4,5,6,14,15,0]),([0xc0c0c0c0c0c0c0c,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,11,20,0]),([w30,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,11,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G4x0_ok : K true s13_T s13_t 3 s13_D3 s13_G4x0 = true := by decide +kernel
noncomputable def s13_D4 : BTree StP := (BL s13_G4x0)
theorem s13_I4 : LevelNT true s13_T 4 s13_D4 := (LL s13_B s13_W s13_I3 s13_G4x0_ok)
noncomputable def s13_G5x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6,7,19,20,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s13_G5x0_ok : K true s13_T s13_t 4 s13_D4 s13_G5x0 = true := by decide +kernel
noncomputable def s13_D5 : BTree StP := (BL s13_G5x0)
theorem s13_I5 : LevelNT true s13_T 5 s13_D5 := (LL s13_B s13_W s13_I4 s13_G5x0_ok)
theorem s13_L : LowN true s13_R s13_T 6 := lowSearchT s13_B s13_I5 0 rfl
def s14_T : Nat := 0xeef8eef8eef8eef8
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := [(0x3333333333333333,3,[0,2,3]),(0xf0f0f0f0f0f0f0f,4,[0,1,3]),(0x5555555555555555,3,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_Y : ∀ q ∈ s14_Z, SliceN true s14_R s14_T q := by
  unfold s14_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s14_B s0_B s0_L rfl,mkSlice (w := 0) s14_B s1_B s1_L rfl,mkSlice (w := 0) s14_B s0_B s0_L rfl,by simp⟩
def s14_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RL (0,[])))
def s14_t : Tabs := (3,18,s14_C.map (mkCut true s14_Z),(RN (RN (RN (RN (RN (RL (3,1)) (RL (9,0))) (RL (5,1))) (RN (RL (9,1)) (RL (5,8)))) (RN (RN (RL (13,12)) (RL (3,0))) (RN (RL (10,2)) (RL (6,8))))) (RN (RN (RN (RN (RL (3,2)) (RL (10,0))) (RL (6,2))) (RN (RL (4,0)) (RL (5,12)))) (RN (RN (RL (14,12)) (RL (4,12))) (RN (RL (4,8)) (RL (6,12)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_W : TabsP true s14_R s14_T s14_t := ⟨cutsGoodT s14_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s14_D1 : BTree StP := BL []
theorem s14_I1 : LevelNT true s14_T 1 s14_D1 := levelEmpty
noncomputable def s14_G2x0 : List StP := [([0x3322332233223322,w0,w91],[1,8,11,13]),([0x5544554455445544,w2,w91],[2,8,11,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G2x0_ok : K true s14_T s14_t 1 s14_D1 s14_G2x0 = true := by decide +kernel
noncomputable def s14_D2 : BTree StP := (BL s14_G2x0)
theorem s14_I2 : LevelNT true s14_T 2 s14_D2 := (LL s14_B s14_W s14_I1 s14_G2x0_ok)
noncomputable def s14_G3x0 : List StP := [([0x3322332233223322,w0,w1,w3],[1,3,4,5,6,11,0]),([w0,w2,0xffaaffaaffaaffaa,w91],[1,2,4,5,6,8,0]),([w0,w2,0xf5f0f5f0f5f0f5f0,w3],[1,2,3,4,5,6,8]),([0x5500550055005500,w0,w2,w91],[1,2,3,4,5,6,7]),([0x5544554455445544,w2,w1,w3],[1,2,3,4,5,6,0]),([w0,w2,w18,w91],[1,2,3,6,7,8,0]),([w0,w2,0xf3f0f3f0f3f0f3f0,w3],[1,2,3,4,6,7,8]),([w8,w0,w2,w91],[1,2,3,4,5,6,7])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G3x0_ok : K true s14_T s14_t 2 s14_D2 s14_G3x0 = true := by decide +kernel
noncomputable def s14_D3 : BTree StP := (BL s14_G3x0)
theorem s14_I3 : LevelNT true s14_T 3 s14_D3 := (LL s14_B s14_W s14_I2 s14_G3x0_ok)
noncomputable def s14_G4x0 : List StP := [([w0,w2,w57,w1,w3],[1,2,3,4,5,6,7,9,10,12,20]),([w0,w2,w1,w3,0xffaaffaaffaaffaa],[1,2,3,4,5,7,9,10,14,20,0]),([0x5500550055005500,w0,w2,w1,w3],[1,2,3,4,5,6,7,9,17,19,0]),([w0,w2,w1,w3,w18],[1,2,3,4,5,7,9,10,16,21,0]),([w8,w0,w2,w1,w3],[1,2,3,4,5,6,7,10,18,19,0]),([w0,w2,w3,w91],[1,2,3,4,5,8,9,10,19,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G4x0_ok : K true s14_T s14_t 3 s14_D3 s14_G4x0 = true := by decide +kernel
noncomputable def s14_D4 : BTree StP := (BL s14_G4x0)
theorem s14_I4 : LevelNT true s14_T 4 s14_D4 := (LL s14_B s14_W s14_I3 s14_G4x0_ok)
noncomputable def s14_G5x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,7,9,10,12,19,20,21,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s14_G5x0_ok : K true s14_T s14_t 4 s14_D4 s14_G5x0 = true := by decide +kernel
noncomputable def s14_D5 : BTree StP := (BL s14_G5x0)
theorem s14_I5 : LevelNT true s14_T 5 s14_D5 := (LL s14_B s14_W s14_I4 s14_G5x0_ok)
theorem s14_L : LowN true s14_R s14_T 6 := lowSearchT s14_B s14_I5 0 rfl
def s15_T : Nat := 0x1ade1ade1ade1ade
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := [(0x33003300330033,3,[0,2]),(0x5555555555555555,3,[2,1,3]),(0xf0f0f0f0f0f0f0f0,3,[3,0,1])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_Y : ∀ q ∈ s15_Z, SliceN true s15_R s15_T q := by
  unfold s15_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s15_B s7_B s7_L rfl,mkSlice (w := 0) s15_B s6_B s6_L rfl,phaseSlice (w := 4) (flip := true) s0_B s0_L rfl,by simp⟩
def s15_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (1,[])) (RL (2,[]))) (RL (0,[])))
def s15_t : Tabs := (3,12,s15_C.map (mkCut true s15_Z),(RN (RN (RN (RN (RL (2,0)) (RL (6,14))) (RL (11,10))) (RN (RN (RL (4,0)) (RL (7,15))) (RL (1,0)))) (RN (RN (RN (RL (2,10)) (RL (7,5))) (RL (12,14))) (RN (RN (RL (4,5)) (RL (11,15))) (RL (1,5))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_W : TabsP true s15_R s15_T s15_t := ⟨cutsGoodT s15_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s15_D3 : BTree StP := BL []
theorem s15_I3 : LevelNT true s15_T 3 s15_D3 := levelEmpty
noncomputable def s15_G4x0 : List StP := [([w103,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,13])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G4x0_ok : K true s15_T s15_t 3 s15_D3 s15_G4x0 = true := by decide +kernel
noncomputable def s15_D4 : BTree StP := (BL s15_G4x0)
theorem s15_I4 : LevelNT true s15_T 4 s15_D4 := (LL s15_B s15_W s15_I3 s15_G4x0_ok)
noncomputable def s15_G5x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6,10,11,12,13,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s15_G5x0_ok : K true s15_T s15_t 4 s15_D4 s15_G5x0 = true := by decide +kernel
noncomputable def s15_D5 : BTree StP := (BL s15_G5x0)
theorem s15_I5 : LevelNT true s15_T 5 s15_D5 := (LL s15_B s15_W s15_I4 s15_G5x0_ok)
theorem s15_L : LowN true s15_R s15_T 6 := lowSearchT s15_B s15_I5 0 rfl
def s16_T : Nat := 0x8888a0f08888a0f0
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,12,13),(1,17,19),(2,0,4),(3,4,12),(4,3,19)]
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := [(0xaa00aa00aa00aa,3,[1,2,4]),(0xff00ff00ff00ff00,4,[0,1,2,4]),(0xcc00cc00cc00cc,3,[0,2,4]),(0xf0f0f0f0f0f0f0f0,4,[4,3,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_Y : ∀ q ∈ s16_Z, SliceN true s16_R s16_T q := by
  unfold s16_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 1) s16_B s0_B s0_L rfl,mkSlice (w := 8) s16_B s8_B s8_L rfl,mkSlice (w := 2) s16_B s0_B s0_L rfl,phaseSlice (w := 4) (flip := true) s5_B s5_L rfl,by simp⟩
def s16_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RL (0,[])) (RL (2,[]))) (RN (RL (1,[])) (RL (3,[]))))
def s16_t : Tabs := (4,19,s16_C.map (mkCut true s16_Z),(RN (RN (RN (RN (RN (RL (13,12)) (RL (15,11))) (RL (27,11))) (RN (RL (31,29)) (RL (6,2)))) (RN (RN (RN (RL (4,20)) (RL (27,9))) (RL (4,12))) (RN (RL (13,9)) (RL (13,1))))) (RN (RN (RN (RN (RL (19,18)) (RL (19,3))) (RL (4,8))) (RN (RL (4,0)) (RL (6,14)))) (RN (RN (RL (19,17)) (RL (4,18))) (RN (RL (19,1)) (RL (13,29)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_W : TabsP true s16_R s16_T s16_t := ⟨cutsGoodT s16_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s16_D2 : BTree StP := BL []
theorem s16_I2 : LevelNT true s16_T 2 s16_D2 := levelEmpty
noncomputable def s16_G3x0 : List StP := [([w14,w0,w51,w3],[1,2,8,10,12,15,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G3x0_ok : K true s16_T s16_t 2 s16_D2 s16_G3x0 = true := by decide +kernel
noncomputable def s16_D3 : BTree StP := (BL s16_G3x0)
theorem s16_I3 : LevelNT true s16_T 3 s16_D3 := (LL s16_B s16_W s16_I2 s16_G3x0_ok)
noncomputable def s16_G4x0 : List StP := [([w0,w51,w1,w3,w4],[1,2,3,4,5,6,7,8,16,0]),([w14,w0,w2,w3,w4],[1,2,3,4,5,7,9,13,18,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G4x0_ok : K true s16_T s16_t 3 s16_D3 s16_G4x0 = true := by decide +kernel
noncomputable def s16_D4 : BTree StP := (BL s16_G4x0)
theorem s16_I4 : LevelNT true s16_T 4 s16_D4 := (LL s16_B s16_W s16_I3 s16_G4x0_ok)
noncomputable def s16_G5x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,11,14,17,20,21,22,23,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s16_G5x0_ok : K true s16_T s16_t 4 s16_D4 s16_G5x0 = true := by decide +kernel
noncomputable def s16_D5 : BTree StP := (BL s16_G5x0)
theorem s16_I5 : LevelNT true s16_T 5 s16_D5 := (LL s16_B s16_W s16_I4 s16_G5x0_ok)
theorem s16_L : LowN true s16_R s16_T 6 := lowSearchT s16_B s16_I5 0 rfl
def s17_T : Nat := 0xbebebebebebebebe
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s17_slice : SliceN true s17_R s17_T (0x5555555555555555,3,[1,2]) := mkSlice (w := 0) s17_B s7_B s7_L rfl
theorem s17_L : LowN true s17_R s17_T 4 := lowProjected (k := 3) s17_B s17_slice (by decide)
def s18_T : Nat := 0x898089808980898
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[3,0,1]),(0xff00ff00ff00ff,4,[0,1,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_Y : ∀ q ∈ s18_Z, SliceN true s18_R s18_T q := by
  unfold s18_Z
  simp only [List.forall_mem_cons]
  exact ⟨phaseSlice (w := 4) (flip := true) s17_B s17_L rfl,mkSlice (w := 0) s18_B s10_B s10_L rfl,by simp⟩
def s18_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RL (0,[])) (RL (1,[])))
def s18_t : Tabs := (2,13,s18_C.map (mkCut true s18_Z),(RN (RN (RN (RN (RL (4,0)) (RL (3,0))) (RN (RL (4,5)) (RL (11,10)))) (RN (RN (RL (7,15)) (RL (11,2))) (RL (3,1)))) (RN (RN (RN (RL (4,12)) (RL (11,1))) (RL (4,6))) (RN (RN (RL (11,15)) (RL (11,9))) (RL (3,2))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_W : TabsP true s18_R s18_T s18_t := ⟨cutsGoodT s18_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s18_D2 : BTree StP := BL []
theorem s18_I2 : LevelNT true s18_T 2 s18_D2 := levelEmpty
noncomputable def s18_G3x0 : List StP := [([w23,w57,w1,w3],[1,2,3,4,9]),([w0,w2,0xd0d0d0d0d0d0d0d0,w3],[1,2,3,4,6,7]),([w0,w2,w1,0xff22ff22ff22ff22],[1,2,3,4,6,10]),([w0,0xb0b0b0b0b0b0b0b0,w2,w3],[1,2,3,4,5,8]),([w0,w2,w1,0xff44ff44ff44ff44],[1,2,3,4,5,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G3x0_ok : K true s18_T s18_t 2 s18_D2 s18_G3x0 = true := by decide +kernel
noncomputable def s18_D3 : BTree StP := (BL s18_G3x0)
theorem s18_I3 : LevelNT true s18_T 3 s18_D3 := (LL s18_B s18_W s18_I2 s18_G3x0_ok)
noncomputable def s18_G4x0 : List StP := [([w23,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,0]),([w0,w2,w57,w1,w3],[1,2,3,4,5,6,7,8,0]),([w16,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,14,15,0]),([w90,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G4x0_ok : K true s18_T s18_t 3 s18_D3 s18_G4x0 = true := by decide +kernel
noncomputable def s18_D4 : BTree StP := (BL s18_G4x0)
theorem s18_I4 : LevelNT true s18_T 4 s18_D4 := (LL s18_B s18_W s18_I3 s18_G4x0_ok)
noncomputable def s18_G5x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6,12,13,14,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s18_G5x0_ok : K true s18_T s18_t 4 s18_D4 s18_G5x0 = true := by decide +kernel
noncomputable def s18_D5 : BTree StP := (BL s18_G5x0)
theorem s18_I5 : LevelNT true s18_T 5 s18_D5 := (LL s18_B s18_W s18_I4 s18_G5x0_ok)
theorem s18_L : LowN true s18_R s18_T 6 := lowSearchT s18_B s18_I5 0 rfl
def s19_T : Nat := 0xebe8ebe8ebe8ebe8
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,3,1]),(0xff00ff00ff00ff,4,[0,1,2]),(0x3333333333333333,3,[0,3,2]),(0xff00ff00ff00ff00,4,[1,2,0]),(0x5555555555555555,4,[1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_Y : ∀ q ∈ s19_Z, SliceN true s19_R s19_T q := by
  unfold s19_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s19_B s0_B s0_L rfl,mkSlice (w := 0) s19_B s1_B s1_L rfl,mkSlice (w := 0) s19_B s0_B s0_L rfl,phaseSlice (w := 8) (flip := true) s9_B s9_L rfl,mkSlice (w := 0) s19_B s10_B s10_L rfl,by simp⟩
def s19_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (0,[])) (RL (2,[]))) (RL (3,[]))) (RN (RL (1,[])) (RL (4,[]))))
def s19_t : Tabs := (5,12,s19_C.map (mkCut true s19_Z),(RN (RN (RN (RN (RL (3,2)) (RL (5,0))) (RL (3,1))) (RN (RN (RL (14,10)) (RL (6,4))) (RL (8,0)))) (RN (RN (RN (RL (13,12)) (RL (6,2))) (RL (5,1))) (RN (RN (RL (14,12)) (RL (9,1))) (RL (3,0))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_W : TabsP true s19_R s19_T s19_t := ⟨cutsGoodT s19_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s19_D2 : BTree StP := BL []
theorem s19_I2 : LevelNT true s19_T 2 s19_D2 := levelEmpty
noncomputable def s19_G3x0 : List StP := [([0x5454545454545454,w2,w1,w3],[1,2,3,4,8,9])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G3x0_ok : K true s19_T s19_t 2 s19_D2 s19_G3x0 = true := by decide +kernel
noncomputable def s19_D3 : BTree StP := (BL s19_G3x0)
theorem s19_I3 : LevelNT true s19_T 3 s19_D3 := (LL s19_B s19_W s19_I2 s19_G3x0_ok)
noncomputable def s19_G4x0 : List StP := [([w0,w2,w1,w81,w3],[1,2,3,4,5,6,7,10,11,13,14,15,16,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G4x0_ok : K true s19_T s19_t 3 s19_D3 s19_G4x0 = true := by decide +kernel
noncomputable def s19_D4 : BTree StP := (BL s19_G4x0)
theorem s19_I4 : LevelNT true s19_T 4 s19_D4 := (LL s19_B s19_W s19_I3 s19_G4x0_ok)
noncomputable def s19_G5x0 : List StP := [([w0,w2,w1,w3],[1,2,3,4,5,6,7,12,13,14,15,16,17,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s19_G5x0_ok : K true s19_T s19_t 4 s19_D4 s19_G5x0 = true := by decide +kernel
noncomputable def s19_D5 : BTree StP := (BL s19_G5x0)
theorem s19_I5 : LevelNT true s19_T 5 s19_D5 := (LL s19_B s19_W s19_I4 s19_G5x0_ok)
theorem s19_L : LowN true s19_R s19_T 6 := lowSearchT s19_B s19_I5 0 rfl
def s20_T : Nat := 0xeacaeacaeacaeaca
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s20_slice : SliceN true s20_R s20_T (0xff00ff00ff00ff,3,[1,0,2]) := mkSlice (w := 0) s20_B s0_B s0_L rfl
theorem s20_L : LowN true s20_R s20_T 4 := lowProjected (k := 3) s20_B s20_slice (by decide)
def s21_T : Nat := 0x808a808a808a808a
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s21_slice : SliceN true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1]) := phaseSlice (w := 1) (flip := true) s6_B s6_L rfl
theorem s21_L : LowN true s21_R s21_T 4 := lowProjected (k := 3) s21_B s21_slice (by decide)
def s22_T : Nat := 0xa888a0cca888a0cc
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,2,10),(4,2,18)]
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
def s22_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4]),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4]),(0xf0f0f0f0f0f0f0f,4,[1,0,4,3]),(0xc0c0c0c0c0c0c0c,3,[3,4,0]),(0xf0f00000f0f0,3,[0,1,3]),(0xaaaa0000aaaa,3,[2,1,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_Y : ∀ q ∈ s22_Z, SliceN true s22_R s22_T q := by
  unfold s22_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) s22_B s2_B s2_L rfl,mkSlice (w := 1) s22_B s20_B s20_L rfl,mkSlice (w := 0) s22_B s21_B s21_L rfl,phaseSlice (w := 2) (flip := true) s6_B s6_L rfl,mkSlice (w := 4) s22_B s0_B s0_L rfl,mkSlice (w := 1) s22_B s0_B s0_L rfl,by simp⟩
def s22_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RL (3,[])) (RL (1,[]))) (RL (2,[]))) (RN (RN (RL (0,[])) (RL (5,[]))) (RL (4,[]))))
def s22_t : Tabs := (6,35,s22_C.map (mkCut true s22_Z),(RN (RN (RN (RN (RN (RN (RL (19,18)) (RL (23,22))) (RL (13,1))) (RN (RL (29,21)) (RL (2,12)))) (RN (RN (RL (13,12)) (RL (29,5))) (RN (RL (6,4)) (RL (13,21))))) (RN (RN (RN (RN (RL (27,25)) (RL (29,28))) (RL (19,17))) (RN (RL (3,11)) (RL (13,5)))) (RN (RN (RL (2,0)) (RL (2,8))) (RN (RL (6,14)) (RL (15,10)))))) (RN (RN (RN (RN (RN (RL (2,10)) (RL (29,17))) (RL (15,14))) (RN (RL (2,18)) (RL (3,10)))) (RN (RN (RL (15,11)) (RL (2,1))) (RN (RL (27,26)) (RL (15,5))))) (RN (RN (RN (RL (27,11)) (RL (23,5))) (RN (RL (6,22)) (RL (13,9)))) (RN (RN (RL (29,25)) (RL (2,11))) (RN (RL (7,5)) (RL (23,18))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_W : TabsP true s22_R s22_T s22_t := ⟨cutsGoodT s22_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s22_D2 : BTree StP := BL []
theorem s22_I2 : LevelNT true s22_T 2 s22_D2 := levelEmpty
noncomputable def s22_G3x0 : List StP := [([w0,w68,w45,w4],[1,5,7,17,19,25,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G3x0_ok : K true s22_T s22_t 2 s22_D2 s22_G3x0 = true := by decide +kernel
noncomputable def s22_D3 : BTree StP := (BL s22_G3x0)
theorem s22_I3 : LevelNT true s22_T 3 s22_D3 := (LL s22_B s22_W s22_I2 s22_G3x0_ok)
noncomputable def s22_G4x0 : List StP := [([w12,w23,w0,w1,w3],[1,2,4,5,6,11,13,17,28,36]),([w49,w0,w2,w3,w4],[1,2,3,4,7,10,14]),([w0,w2,0xf500f500f500f500,w3,w4],[1,2,3,4,5,6,7,8,10]),([w12,w22,w0,w2,w3],[1,2,3,4,5,7,10,11,20,31]),([w0,w2,w1,w3,w161],[1,2,3,4,5,6,7,8,21]),([w26,w0,w51,w1,w3],[1,2,4,5,6,7,10,12,16,21,36]),([w12,0xf000f000f000f00,w0,w2,w3],[1,2,3,4,5,7,10,14,19]),([w162,w0,w2,w3,w4],[1,2,3,4,7,10,11]),([w0,w2,w45,w4,w10],[1,2,3,5,6,7,8,10,11,17]),([w9,w0,w2,w45,w4],[1,2,3,4,5,6,7,8,0]),([0xa0aaa0aaa0aaa0aa,w0,w2,w3,w4],[1,2,3,4,6,7,8,10,17]),([w52,w2,w1,w3,w4],[1,2,3,5,6,7,8,9]),([w0,w68,w1,w3,w4],[1,3,5,6,8,9,13,27,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G4x0_ok : K true s22_T s22_t 3 s22_D3 s22_G4x0 = true := by decide +kernel
noncomputable def s22_D4 : BTree StP := (BL s22_G4x0)
theorem s22_I4 : LevelNT true s22_T 4 s22_D4 := (LL s22_B s22_W s22_I3 s22_G4x0_ok)
noncomputable def s22_G5x0 : List StP := [([w23,w0,w2,w1,w3,w4],[1,3,4,5,6,7,8,9,11,12,15,22,36,0]),([w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,16,36,37,38,39,40,0]),([w22,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,32,37,39,40,0]),([w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,11,12,13,15,26,33,37,38]),([w28,w0,w2,w1,w3,w4],[1,2,3,4,5,6,11,12,14,15,16,24,37,38,39,0]),([w0,w13,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,12,18,19,23,36]),([w26,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,30,36,37,38,0]),([w0,w51,w2,w1,w3],[1,2,3,4,5,6,7,8,9,12,16,36,39,0]),([w12,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,18,20,35,39]),([w12,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,12,18,20,36,39,0]),([w0,w2,w45,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,36,37,38,0]),([0xf000f000f000f00,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,15,37,38,39,0]),([w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,8,9,10,13,29,37,38,40,0]),([w9,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,21,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G5x0_ok : K true s22_T s22_t 4 s22_D4 s22_G5x0 = true := by decide +kernel
noncomputable def s22_D5 : BTree StP := (BL s22_G5x0)
theorem s22_I5 : LevelNT true s22_T 5 s22_D5 := (LL s22_B s22_W s22_I4 s22_G5x0_ok)
noncomputable def s22_G6x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,12,13,36,37,38,39,40,41,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s22_G6x0_ok : K true s22_T s22_t 5 s22_D5 s22_G6x0 = true := by decide +kernel
noncomputable def s22_D6 : BTree StP := (BL s22_G6x0)
theorem s22_I6 : LevelNT true s22_T 6 s22_D6 := (LL s22_B s22_W s22_I5 s22_G6x0_ok)
theorem s22_L : LowN true s22_R s22_T 7 := lowSearchT s22_B s22_I6 0 rfl
def s23_T : Nat := 0x1adede001adede
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,17,25),(4,2,18)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
def s23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,4,[0,1,3,4]),(0x55005500550055,3,[2,1,4]),(0xf0f0f0f0f0f0f0f0,4,[4,0,3,1]),(0x3300000033,3,[0,2]),(0xf000f000f000f0,3,[4,0,1]),(0xaaaaaaaaaaaaaaaa,4,[4,2,3,1]),(0xff000000ff00,4,[1,0,2]),(0x3300330033003300,4,[0,2,4]),(0x3333000033330000,4,[0,2,3]),(0xff000000ff0000,4,[0,1,2]),(0xff00ff00ff00ff,6,[0,1,2,4])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_Y : ∀ q ∈ s23_Z, SliceN true s23_R s23_T q := by
  unfold s23_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s23_B s5_B s5_L rfl,mkSlice (w := 0) s23_B s6_B s6_L rfl,phaseSlice (w := 4) (flip := true) s4_B s4_L rfl,mkSlice (w := 0) s23_B s7_B s7_L rfl,phaseSlice (w := 4) (flip := true) s0_B s0_L rfl,phaseSlice (w := 1) (flip := true) s3_B s3_L rfl,mkSlice (w := 8) s23_B s17_B s17_L rfl,mkSlice (w := 8) s23_B s9_B s9_L rfl,mkSlice (w := 16) s23_B s9_B s9_L rfl,mkSlice (w := 16) s23_B s11_B s11_L rfl,mkSlice (w := 0) s23_B s15_B s15_L rfl,by simp⟩
def s23_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (3,[])) (RL (9,[]))) (RL (8,[]))) (RN (RN (RL (1,[])) (RL (10,[]))) (RL (6,[])))) (RN (RN (RN (RL (0,[])) (RL (4,[]))) (RL (5,[]))) (RN (RN (RL (2,[])) (RL (10,[(3,0,2)]))) (RL (7,[])))))
def s23_t : Tabs := (12,37,s23_C.map (mkCut true s23_Z),(RN (RN (RN (RN (RN (RN (RL (19,18)) (RL (3,5))) (RL (12,8))) (RN (RL (4,5)) (RL (17,23)))) (RN (RN (RN (RL (2,18)) (RL (17,18))) (RL (6,22))) (RN (RL (12,28)) (RL (20,21))))) (RN (RN (RN (RN (RL (9,25)) (RL (6,0))) (RL (19,22))) (RN (RL (1,5)) (RL (7,31)))) (RN (RN (RL (2,0)) (RL (9,13))) (RN (RL (1,0)) (RL (2,26)))))) (RN (RN (RN (RN (RN (RL (19,27)) (RL (3,27))) (RL (17,25))) (RN (RL (19,23)) (RL (20,16)))) (RN (RN (RL (20,22)) (RL (12,13))) (RN (RL (10,8)) (RL (2,5))))) (RN (RN (RN (RN (RL (20,28)) (RL (6,30))) (RL (6,5))) (RN (RL (7,5)) (RL (15,13)))) (RN (RN (RL (4,0)) (RL (7,23))) (RN (RL (9,8)) (RL (3,0))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_W : TabsP true s23_R s23_T s23_t := ⟨cutsGoodT s23_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s23_D3 : BTree StP := BL []
theorem s23_I3 : LevelNT true s23_T 3 s23_D3 := levelEmpty
noncomputable def s23_G4x0 : List StP := [([w22,w30,w57,w3,w4],[3,4,5,8,11,13,15,18,30]),([w41,w0,w163,w1,w4],[5,6,7,8,9,25,37]),([w22,w2,0xdcdcdcdcdcdcdcdc,w3,w4],[1,2,3,5,7,16,18]),([w41,w22,w103,w2,w4],[1,2,4,5,6,7,13,15,19,34])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G4x0_ok : K true s23_T s23_t 3 s23_D3 s23_G4x0 = true := by decide +kernel
noncomputable def s23_D4 : BTree StP := (BL s23_G4x0)
theorem s23_I4 : LevelNT true s23_T 4 s23_D4 := (LL s23_B s23_W s23_I3 s23_G4x0_ok)
noncomputable def s23_G5x0 : List StP := [([w22,w2,w57,w1,w3,w4],[1,2,3,4,5,7,8,9,11,13,15,20,38,39,0]),([w30,w0,w57,w1,w3,w4],[1,2,3,4,5,7,8,12,13,15,20,25,35,40,0]),([w16,w2,w1,w141,w3,w4],[1,2,3,5,6,7,8,15,18,19,20,23,45]),([w0,w2,w55,w1,w3,w4],[1,2,3,4,5,7,8,10,15]),([w7,w0,w2,w81,w3,w4],[1,2,3,6,7,9,10,11,12,16,18,24,45]),([w41,w7,w0,w2,w1,w4],[1,2,3,4,5,7,8,9,11,12,15,19,27,38,46]),([0x3232323232323232,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,10,11]),([w41,w0,w2,w1,w141,w4],[1,2,4,5,6,7,8,9,11,19,20,27,31,38,46]),([w0,w2,w163,w1,w3,w4],[1,2,4,5,7,8,9,10,13]),([w0,w163,w1,w3,w4],[1,2,3,4,5,6,10,12,13,14,17,22,40,0]),([w22,w103,w2,w3,w4],[1,2,3,4,6,14,16,17,19,21,26,39,40,0]),([w22,w30,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,38,39,0]),([w41,w22,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,11,13,20,38,0]),([w0,w2,0xdcdcdcdcdcdcdcdc,w1,w3,w4],[1,2,3,5,7,10,16,18,23,0]),([w41,w103,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,11,13,15,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G5x0_ok : K true s23_T s23_t 4 s23_D4 s23_G5x0 = true := by decide +kernel
noncomputable def s23_D5 : BTree StP := (BL s23_G5x0)
theorem s23_I5 : LevelNT true s23_T 5 s23_D5 := (LL s23_B s23_W s23_I4 s23_G5x0_ok)
noncomputable def s23_G6x0 : List StP := [([w0,w2,w57,w1,w3,w4],[1,2,4,5,7,9,10,12,13,17,20,24,28,38,39,40,41,43,0]),([w16,w0,w2,w1,w3,w4],[1,2,3,4,6,9,10,11,12,14,17,18,21,32,38,39,40,41,0]),([w7,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,11,12,14,16,17,19,24,26,38,39,40,42,44,0]),([w0,w2,w1,w141,w3,w4],[1,2,3,4,5,6,8,10,12,13,14,19,22,23,29,38,39,40,41,42,43,44,47,0]),([w22,w0,w2,w1,w3,w4],[1,2,3,4,6,11,12,14,17,21,22,26,29,38,39,40,41,42,0]),([w103,w0,w2,w1,w3,w4],[1,2,3,4,6,8,9,10,12,14,16,21,23,38,39,40,41,42,44,49,0]),([w0,w2,w1,w81,w3,w4],[1,2,3,4,6,7,8,9,10,16,18,21,28,33,38,39,40,41,43,0]),([w30,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,22,25,38,39,40,41,43,0]),([w41,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,10,12,36,38,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G6x0_ok : K true s23_T s23_t 5 s23_D5 s23_G6x0 = true := by decide +kernel
noncomputable def s23_D6 : BTree StP := (BL s23_G6x0)
theorem s23_I6 : LevelNT true s23_T 6 s23_D6 := (LL s23_B s23_W s23_I5 s23_G6x0_ok)
noncomputable def s23_G7x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,6,10,12,14,17,21,22,38,42,44,48,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s23_G7x0_ok : K true s23_T s23_t 6 s23_D6 s23_G7x0 = true := by decide +kernel
noncomputable def s23_D7 : BTree StP := (BL s23_G7x0)
theorem s23_I7 : LevelNT true s23_T 7 s23_D7 := (LL s23_B s23_W s23_I6 s23_G7x0_ok)
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchT s23_B s23_I7 0 rfl
def s24_T : Nat := 0x8aaac0508aaac050
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,4,5),(1,12,14),(2,0,4),(3,4,12),(4,1,17)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := [(0xa0a0a0a0a0a0a0a0,3,[1,4,3]),(0xffff0000ffff,4,[2,1,3,0]),(0xaa00aa00aa00aa00,3,[1,4,2]),(0xf0f00000f0f0,3,[0,3,1]),(0x30003000300030,3,[0,4]),(0xcc00cc00cc00cc00,3,[0,2,4]),(0xcc00cc00cc00cc,4,[0,4,2]),(0xff00ff00ff00ff00,5,[0,1,2,4]),(0xf0f0f0f0f0f0f0f0,6,[4,3,0,1]),(0x3333333333333333,6,[0,4,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_Y : ∀ q ∈ s24_Z, SliceN true s24_R s24_T q := by
  unfold s24_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 5) s24_B s0_B s0_L rfl,mkSlice (w := 0) s24_B s21_B s21_L rfl,mkSlice (w := 9) s24_B s0_B s0_L rfl,phaseSlice (w := 4) (flip := true) s6_B s6_L rfl,phaseSlice (w := 4) (flip := true) s7_B s7_L rfl,mkSlice (w := 10) s24_B s0_B s0_L rfl,mkSlice (w := 2) s24_B s10_B s10_L rfl,mkSlice (w := 8) s24_B s12_B s12_L rfl,phaseSlice (w := 4) (flip := true) s15_B s15_L rfl,mkSlice (w := 0) s24_B s18_B s18_L rfl,by simp⟩
def s24_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RL (2,[])) (RL (7,[(0,0,3)]))) (RN (RL (5,[])) (RL (9,[(0,0,1)])))) (RN (RN (RL (0,[])) (RL (8,[]))) (RL (8,[(3,0,2)])))) (RN (RN (RN (RL (4,[])) (RL (3,[]))) (RN (RL (7,[])) (RL (9,[(2,0,1)])))) (RN (RN (RL (1,[])) (RL (9,[]))) (RL (6,[])))))
def s24_t : Tabs := (14,25,s24_C.map (mkCut true s24_Z),(RN (RN (RN (RN (RN (RL (4,5)) (RL (4,0))) (RN (RL (17,16)) (RL (25,9)))) (RN (RN (RL (4,20)) (RL (15,13))) (RL (27,11)))) (RN (RN (RN (RL (25,29)) (RL (15,5))) (RL (14,30))) (RN (RN (RL (6,2)) (RL (27,26))) (RL (17,0))))) (RN (RN (RN (RN (RL (4,12)) (RL (6,7))) (RL (21,29))) (RN (RN (RL (14,12)) (RL (25,24))) (RL (15,30)))) (RN (RN (RN (RL (31,29)) (RL (15,11))) (RL (17,1))) (RN (RN (RL (15,7)) (RL (31,30))) (RL (21,5)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_W : TabsP true s24_R s24_T s24_t := ⟨cutsGoodT s24_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s24_D4 : BTree StP := BL []
theorem s24_I4 : LevelNT true s24_T 4 s24_D4 := levelEmpty
noncomputable def s24_G5x0 : List StP := [([w8,w19,w0,w1,w3,w4],[1,2,3,4,5,6,9,11,12,14,17,19,26,27,34]),([w37,w8,w0,w1,w3,w4],[1,2,3,4,5,9,11,12,15,17,19,20,21,22,26,27]),([0xa0a0f0f0a0a0f0f0,w0,w2,w3,w4],[1,2,3,4,6,7,8,10,13,16,23,26,28])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G5x0_ok : K true s24_T s24_t 4 s24_D4 s24_G5x0 = true := by decide +kernel
noncomputable def s24_D5 : BTree StP := (BL s24_G5x0)
theorem s24_I5 : LevelNT true s24_T 5 s24_D5 := (LL s24_B s24_W s24_I4 s24_G5x0_ok)
noncomputable def s24_G6x0 : List StP := [([w19,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,14,18,26,27,28,29,30,32,34,35,38,0]),([w0,w2,w1,w3,w4,w92],[1,2,3,4,5,6,7,8,9,10,13,14,16,24,26,27,28,29,30,32]),([w37,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,15,20,21,24,26,27,28,29,30,32,39,0]),([w121,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,16,18,26,27,28,29,30,31,33,0]),([w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,22,25,26,27,31,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G6x0_ok : K true s24_T s24_t 5 s24_D5 s24_G6x0 = true := by decide +kernel
noncomputable def s24_D6 : BTree StP := (BL s24_G6x0)
theorem s24_I6 : LevelNT true s24_T 6 s24_D6 := (LL s24_B s24_W s24_I5 s24_G6x0_ok)
noncomputable def s24_G7x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,23,27,31,33,36,37,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s24_G7x0_ok : K true s24_T s24_t 6 s24_D6 s24_G7x0 = true := by decide +kernel
noncomputable def s24_D7 : BTree StP := (BL s24_G7x0)
theorem s24_I7 : LevelNT true s24_T 7 s24_D7 := (LL s24_B s24_W s24_I6 s24_G7x0_ok)
theorem s24_L : LowN true s24_R s24_T 8 := lowSearchT s24_B s24_I7 0 rfl
def s25_T : Nat := 0xeeeef8b8eeeef8b8
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,1,17)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := [(0xffff0000ffff,4,[2,0,1,3]),(0xf000f000f000f00,4,[0,1,4]),(0xff000000ff,3,[0,2,1]),(0x3300330033003300,3,[0,2,4]),(0xf000f000f000f,4,[0,1,4]),(0x33003300330033,3,[0,2,4]),(0x5500550055005500,3,[1,2,4]),(0x55005500550055,4,[1,4,2]),(0xf000f000f000f0,4,[1,4,0]),(0x5050505050505050,4,[4,3,1]),(0xff00ff00ff00ff00,6,[0,1,2,4]),(0xff00ff00ff00ff,6,[0,1,4,2])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_Y : ∀ q ∈ s25_Z, SliceN true s25_R s25_T q := by
  unfold s25_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s25_B s20_B s20_L rfl,mkSlice (w := 8) s25_B s1_B s1_L rfl,mkSlice (w := 0) s25_B s0_B s0_L rfl,mkSlice (w := 8) s25_B s0_B s0_L rfl,mkSlice (w := 0) s25_B s1_B s1_L rfl,mkSlice (w := 0) s25_B s0_B s0_L rfl,mkSlice (w := 8) s25_B s0_B s0_L rfl,mkSlice (w := 0) s25_B s10_B s10_L rfl,phaseSlice (w := 4) (flip := true) s9_B s9_L rfl,phaseSlice (w := 4) (flip := true) s11_B s11_L rfl,mkSlice (w := 8) s25_B s14_B s14_L rfl,mkSlice (w := 0) s25_B s19_B s19_L rfl,by simp⟩
def s25_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (1,[])) (RL (10,[(1,0,3),(3,1,4)]))) (RL (7,[]))) (RN (RN (RL (9,[])) (RL (10,[(3,1,3)]))) (RL (5,[])))) (RN (RN (RN (RL (0,[])) (RL (10,[(1,1,3),(3,0,4),(1,2,3)]))) (RL (10,[(1,1,3)]))) (RN (RN (RL (8,[])) (RL (11,[]))) (RL (10,[(1,0,1)]))))) (RN (RN (RN (RN (RL (2,[])) (RL (10,[(3,0,3)]))) (RL (10,[(1,1,3),(3,0,4)]))) (RN (RN (RL (3,[])) (RL (10,[(1,2,3)]))) (RL (10,[])))) (RN (RN (RN (RL (6,[])) (RL (10,[(1,1,3),(1,2,3)]))) (RL (11,[(1,1,2),(3,0,4)]))) (RN (RN (RL (4,[])) (RL (11,[(1,1,2)]))) (RL (10,[(1,0,3)]))))))
def s25_t : Tabs := (24,36,s25_C.map (mkCut true s25_Z),(RN (RN (RN (RN (RN (RN (RL (14,10)) (RL (12,24))) (RL (7,6))) (RN (RL (25,9)) (RL (18,0)))) (RN (RN (RL (26,10)) (RL (5,6))) (RN (RL (4,0)) (RL (18,6))))) (RN (RN (RN (RN (RL (14,6)) (RL (18,2))) (RL (21,20))) (RN (RL (11,9)) (RL (29,28)))) (RN (RN (RL (5,1)) (RL (5,20))) (RN (RL (18,16)) (RL (7,20)))))) (RN (RN (RN (RN (RN (RL (11,10)) (RL (13,9))) (RL (14,28))) (RN (RL (22,6)) (RL (19,2)))) (RN (RN (RL (26,24)) (RL (30,28))) (RN (RL (4,20)) (RL (3,16))))) (RN (RN (RN (RN (RL (3,1)) (RL (25,8))) (RL (25,24))) (RN (RL (17,1)) (RL (12,20)))) (RN (RN (RL (17,16)) (RL (19,16))) (RN (RL (4,6)) (RL (11,24))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_W : TabsP true s25_R s25_T s25_t := ⟨cutsGoodT s25_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s25_D3 : BTree StP := BL []
theorem s25_I3 : LevelNT true s25_T 3 s25_D3 := levelEmpty
noncomputable def s25_G4x0 : List StP := [([w57,w1,w3,w92,w20],[1,2,4,11,13,17,18,21,23,30,32]),([0xeeee0000eeee,w14,w0,w2,w3],[1,4,5,11,12,13,17,36]),([w90,w121,w1,w3,w20],[1,2,4,5,11,13,15,21,23,31]),([w122,w2,w3,w4,w142],[1,2,3,4,5,6,8,13,29,55]),([w14,w122,w2,w3,w4],[1,2,4,5,8,11,12,13,29])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G4x0_ok : K true s25_T s25_t 3 s25_D3 s25_G4x0 = true := by decide +kernel
noncomputable def s25_D4 : BTree StP := (BL s25_G4x0)
theorem s25_I4 : LevelNT true s25_T 4 s25_D4 := (LL s25_B s25_W s25_I3 s25_G4x0_ok)
noncomputable def s25_G5x0 : List StP := [([w2,w57,w1,w3,w4,w92],[1,2,4,5,8,9,11,12,13,15,17,20,21,23,39,41,0]),([w0,w2,w1,w3,w4,0xffffeeeeffffeeee],[1,2,3,4,6,9,10,13,14,16,17,37,38,46]),([0xeeee0000eeee,w0,w2,w1,w3,w4],[1,2,3,4,5,6,13,14,19,28,37,38,0]),([w0,w2,w1,w3,w4,0xffff4444ffff4444],[1,2,3,4,5,6,7,8,10,12,20,26,37,38,46]),([w90,w121,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,11,12,13,17,24,26,27,41,46,0]),([0x3333222233332222,w0,w2,w1,w3,w4],[1,2,3,4,7,8,9,10,16,37,38,53]),([w0,w2,0xddddccccddddcccc,w1,w3,w4],[1,2,3,4,6,7,8,9,10,15,17,24,37,38,46]),([w0,w2,0xeeeeaaaaeeeeaaaa,w1,w3,w4],[1,2,3,7,9,11,14,16,18,37,38,42]),([w2,0xeeeeaaaaeeeeaaaa,w1,w3,w4],[1,2,3,7,9,11,14,16,18,19,38,39,42]),([w71,w2,w1,w3,w4,w20],[1,2,3,5,10,13,14,15,16,18,19,22,40,45,46]),([w122,w0,w2,w1,w3,w4],[1,2,3,4,6,7,9,10,37,38,46,48]),([w122,w2,w1,w3,w4],[1,2,3,4,9,10,13,19,22,46,48,0]),([w0,w2,w3,w4,w20,w142],[1,2,3,4,5,6,7,8,10,14,15,18,37,38,41,56,0]),([w14,w0,w2,w3,w4,w20],[1,2,3,4,5,6,7,8,10,12,15,35,37,38,39,41,0]),([w0,0xaaaaeeeeaaaaeeee,w2,w1,w3,w4],[1,2,3,4,6,8,9,13,14,17,37,38]),([w12,w0,w2,w3,w4,w142],[1,2,3,4,6,7,8,10,12,14,15,28,37,38,39]),([w12,w14,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,12,14,15,25,37,38]),([w0,0xbbbbaaaabbbbaaaa,w2,w1,w3,w4],[1,2,3,7,8,9,10,11,16,20,37,38])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x0_ok : K true s25_T s25_t 4 s25_D4 s25_G5x0 = true := by decide +kernel
noncomputable def s25_G5x1 : List StP := [([w0,w57,w1,w3,w4,w20],[1,2,4,5,6,8,10,11,12,13,15,17,18,21,39,0]),([w12,w0,w57,w1,w3,w4],[1,2,4,5,6,8,9,11,13,14,15,16,17,21]),([w14,w0,w2,w57,w3,w4],[1,2,3,4,5,6,8,11,12,13,14,17,21,37,38,39,0]),([w90,w0,w1,w3,w4,w20],[1,2,4,5,6,7,8,10,11,12,15,16,18,20,40,0]),([w14,w90,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,11,12,14,20,24,37,38]),([w0,w2,w1,w3,w92,w20],[1,2,3,4,5,6,7,8,9,10,12,15,18,20,23,42,0]),([w104,w0,w2,w1,w3,w92],[2,3,5,6,8,9,10,11,12,13,14,16,20,23,34,41]),([w14,w0,w2,w3,w4,w92],[1,2,3,5,6,7,8,9,11,12,16,20,37,38,39,41]),([w121,w0,w2,w1,w3,w20],[1,2,4,5,6,7,8,9,10,12,14,15,17,18,40,0]),([w122,w2,w1,w3,w4,w20],[1,2,3,4,5,10,12,13,15,18,19,22,40,46,48])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G5x1_ok : K true s25_T s25_t 4 s25_D4 s25_G5x1 = true := by decide +kernel
noncomputable def s25_D5 : BTree StP := (BN (BL s25_G5x0) (BL s25_G5x1))
theorem s25_I5 : LevelNT true s25_T 5 s25_D5 := (LN (LL s25_B s25_W s25_I4 s25_G5x0_ok) (LL s25_B s25_W s25_I4 s25_G5x1_ok))
noncomputable def s25_G6x0 : List StP := [([w0,w2,w57,w1,w3,w4],[1,2,3,4,5,6,7,8,9,11,13,14,17,21,37,38,39,40,41,42,43,44,45,51,0]),([w90,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,10,11,24,27,37,38,39,40,41,42,43,44,45,49,0]),([w0,w2,w1,w3,w4,w92],[1,2,3,5,6,7,8,9,11,12,16,23,27,37,38,39,40,41,42,43,44,45,52,0]),([w121,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,12,17,22,26,37,38,39,40,41,42,43,44,45,54,0]),([w0,w51,w2,w1,w3,w4],[1,2,3,5,6,7,9,11,14,16,18,19,37,38,39,40,42,43,44,45,0]),([w0,w2,w1,w3,w4,w20],[1,2,3,4,5,7,9,10,15,18,19,22,37,38,39,40,42,43,44,45,47,60,0]),([w12,w0,w2,w1,w3,w4],[1,2,3,4,5,7,9,14,15,19,22,25,37,38,39,40,42,43,44,47,49,0]),([w104,w0,w2,w1,w3,w4],[1,2,3,5,6,7,9,10,11,16,19,25,37,38,39,40,42,43,44,47,57,0]),([w0,w2,w3,w4,w142],[1,2,3,4,5,6,7,8,10,33,37,38,39,41,43,58,0]),([w14,w0,w2,w3,w4],[1,3,5,6,7,10,11,12,16,17,20,37,39,41,43,44,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G6x0_ok : K true s25_T s25_t 5 s25_D5 s25_G6x0 = true := by decide +kernel
noncomputable def s25_D6 : BTree StP := (BL s25_G6x0)
theorem s25_I6 : LevelNT true s25_T 6 s25_D6 := (LL s25_B s25_W s25_I5 s25_G6x0_ok)
noncomputable def s25_G7x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,7,9,10,19,22,37,43,44,45,50,59,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s25_G7x0_ok : K true s25_T s25_t 6 s25_D6 s25_G7x0 = true := by decide +kernel
noncomputable def s25_D7 : BTree StP := (BL s25_G7x0)
theorem s25_I7 : LevelNT true s25_T 7 s25_D7 := (LL s25_B s25_W s25_I6 s25_G7x0_ok)
theorem s25_L : LowN true s25_R s25_T 8 := lowSearchT s25_B s25_I7 0 rfl
def s26_T : Nat := 0xaae8ebe8aae8ebe8
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,8,24)]
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
def s26_Z : List SliceD := [(0xf0f00000f0f,3,[0,3,1]),(0xff000000ff0000,4,[0,1,2]),(0xff000000ff,4,[0,1,2]),(0x3333333333333333,4,[0,3,2,4]),(0x333300003333,3,[0,3,2]),(0x555500005555,4,[1,2,3]),(0x5500550055005500,4,[4,1,2]),(0xffff0000ffff0000,6,[0,1,2,3]),(0x5555555555555555,6,[1,2,3,4]),(0xffff0000ffff,6,[0,1,2,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_Y : ∀ q ∈ s26_Z, SliceN true s26_R s26_T q := by
  unfold s26_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 0) s26_B s0_B s0_L rfl,mkSlice (w := 16) s26_B s1_B s1_L rfl,mkSlice (w := 0) s26_B s1_B s1_L rfl,mkSlice (w := 0) s26_B s2_B s2_L rfl,mkSlice (w := 0) s26_B s0_B s0_L rfl,mkSlice (w := 0) s26_B s10_B s10_L rfl,phaseSlice (w := 8) (flip := true) s17_B s17_L rfl,mkSlice (w := 16) s26_B s13_B s13_L rfl,mkSlice (w := 0) s26_B s18_B s18_L rfl,mkSlice (w := 0) s26_B s19_B s19_L rfl,by simp⟩
def s26_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RL (0,[])) (RL (8,[(1,0,1)]))) (RL (7,[]))) (RN (RN (RL (3,[])) (RL (9,[(1,1,2)]))) (RL (7,[(3,1,2)])))) (RN (RN (RN (RL (5,[])) (RL (8,[(3,0,1)]))) (RL (7,[(0,1,2),(1,1,2)]))) (RN (RL (7,[(1,1,2)])) (RL (8,[(0,0,1)]))))) (RN (RN (RN (RN (RL (1,[])) (RL (8,[(2,0,1)]))) (RL (7,[(0,1,2)]))) (RN (RL (2,[])) (RL (8,[])))) (RN (RN (RN (RL (6,[])) (RL (9,[]))) (RL (7,[(2,1,2)]))) (RN (RL (4,[])) (RL (8,[(1,0,1),(0,0,1)]))))))
def s26_t : Tabs := (21,20,s26_C.map (mkCut true s26_Z),(RN (RN (RN (RN (RN (RL (3,2)) (RL (22,20))) (RL (8,12))) (RN (RL (8,10)) (RL (25,24)))) (RN (RN (RN (RL (14,10)) (RL (6,4))) (RL (19,17))) (RN (RL (14,30)) (RL (29,28))))) (RN (RN (RN (RN (RL (9,1)) (RL (3,1))) (RL (14,12))) (RN (RL (8,24)) (RL (21,17)))) (RN (RN (RN (RL (22,30)) (RL (23,17))) (RL (22,18))) (RN (RL (6,0)) (RL (31,30)))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_W : TabsP true s26_R s26_T s26_t := ⟨cutsGoodT s26_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s26_D3 : BTree StP := BL []
theorem s26_I3 : LevelNT true s26_T 3 s26_D3 := levelEmpty
noncomputable def s26_G4x0 : List StP := [([0x3c3c3c3c3c3c3c3c,w0,w81,w3,w4],[1,2,3,4,8,12,13,18,20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G4x0_ok : K true s26_T s26_t 3 s26_D3 s26_G4x0 = true := by decide +kernel
noncomputable def s26_D4 : BTree StP := (BL s26_G4x0)
theorem s26_I4 : LevelNT true s26_T 4 s26_D4 := (LL s26_B s26_W s26_I3 s26_G4x0_ok)
noncomputable def s26_G5x0 : List StP := [([w0,w39,w81,w3,w4],[1,2,3,4,5,6,7,8,11,12,13,16,21,31,36,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G5x0_ok : K true s26_T s26_t 4 s26_D4 s26_G5x0 = true := by decide +kernel
noncomputable def s26_D5 : BTree StP := (BL s26_G5x0)
theorem s26_I5 : LevelNT true s26_T 5 s26_D5 := (LL s26_B s26_W s26_I4 s26_G5x0_ok)
noncomputable def s26_G6x0 : List StP := [([w0,w39,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,13,14,16,19,21,22,23,24,25,30,35,0]),([w0,w2,w1,w81,w3,w4],[1,2,3,4,5,6,7,9,10,12,13,16,17,21,22,23,24,25,27,37,41,0]),([0xc0c0c0c0c0c0c0c,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,15,17,21,22,23,24,25,26,27,28,32,38]),([w30,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,15,21,22,23,24,25,26,27,33,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G6x0_ok : K true s26_T s26_t 5 s26_D5 s26_G6x0 = true := by decide +kernel
noncomputable def s26_D6 : BTree StP := (BL s26_G6x0)
theorem s26_I6 : LevelNT true s26_T 6 s26_D6 := (LL s26_B s26_W s26_I5 s26_G6x0_ok)
noncomputable def s26_G7x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,10,11,14,15,22,23,24,26,29,34,40,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s26_G7x0_ok : K true s26_T s26_t 6 s26_D6 s26_G7x0 = true := by decide +kernel
noncomputable def s26_D7 : BTree StP := (BL s26_G7x0)
theorem s26_I7 : LevelNT true s26_T 7 s26_D7 := (LL s26_B s26_W s26_I6 s26_G7x0_ok)
theorem s26_L : LowN true s26_R s26_T 8 := lowSearchT s26_B s26_I7 0 rfl
def s27_T : Nat := 0xa8aaec80a8aaec80
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,2,10),(4,1,17)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
def s27_Z : List SliceD := [(0xcccccccccccccccc,4,[0,3,2,4]),(0xf0f00000f0f0,4,[0,1,3]),(0xc0c0c0c0c0c0c0c,3,[0,3,4]),(0x3333333333333333,4,[0,2,4,3]),(0xff00ff00ff00ff00,4,[0,1,2,4]),(0xaaaa0000aaaa,4,[1,2,3]),(0x2222222222222222,3,[2,4,3]),(0xa0a0a0a0a0a0a0a,3,[1,4,3]),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4]),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4]),(0xaaaaaaaaaaaaaaaa,6,[1,2,4,3])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_Y : ∀ q ∈ s27_Z, SliceN true s27_R s27_T q := by
  unfold s27_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 2) s27_B s4_B s4_L rfl,mkSlice (w := 4) s27_B s1_B s1_L rfl,mkSlice (w := 2) s27_B s0_B s0_L rfl,mkSlice (w := 0) s27_B s8_B s8_L rfl,mkSlice (w := 8) s27_B s3_B s3_L rfl,mkSlice (w := 1) s27_B s1_B s1_L rfl,mkSlice (w := 1) s27_B s0_B s0_L rfl,mkSlice (w := 1) s27_B s0_B s0_L rfl,mkSlice (w := 0) s27_B s12_B s12_L rfl,mkSlice (w := 4) s27_B s13_B s13_L rfl,mkSlice (w := 1) s27_B s14_B s14_L rfl,by simp⟩
def s27_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (9,[(0,0,2),(1,1,4)]))) (RN (RL (9,[(0,1,2)])) (RL (9,[(0,1,2),(1,1,2)])))) (RN (RN (RL (8,[(0,1,2)])) (RL (10,[(1,1,3),(1,2,3)]))) (RL (10,[(3,0,3),(1,2,3)])))) (RN (RN (RN (RL (3,[])) (RL (9,[(1,0,2),(3,1,4)]))) (RL (9,[(0,0,2),(1,3,4)]))) (RN (RN (RL (9,[])) (RL (9,[(0,0,1),(1,2,4)]))) (RL (9,[(1,0,1)]))))) (RN (RN (RN (RN (RL (0,[])) (RL (9,[(3,0,1)]))) (RN (RL (8,[(0,0,3)])) (RL (10,[(1,1,3),(3,0,4)])))) (RN (RN (RL (10,[(3,0,3),(1,2,4)])) (RL (10,[(1,0,3),(3,1,4),(1,2,3)]))) (RL (10,[(1,0,3),(1,2,3)])))) (RN (RN (RN (RL (6,[])) (RL (10,[(1,1,3)]))) (RL (10,[]))) (RN (RN (RL (9,[(3,1,2)])) (RL (9,[(0,0,1),(1,3,4)]))) (RL (10,[(3,1,3),(1,2,3)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (10,[(3,1,3)]))) (RN (RL (9,[(1,1,2)])) (RL (9,[(2,1,2),(1,3,4)])))) (RN (RN (RL (7,[])) (RL (10,[(3,1,3),(1,2,4)]))) (RL (9,[(3,0,2)])))) (RN (RN (RN (RL (4,[])) (RL (10,[(1,0,1)]))) (RL (9,[(0,0,2)]))) (RN (RN (RL (9,[(3,1,2),(1,3,4)])) (RL (9,[(0,0,1),(2,2,4)]))) (RL (9,[(2,0,2)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (9,[(2,0,1)]))) (RL (10,[(1,0,3)]))) (RN (RN (RL (10,[(3,0,3)])) (RL (10,[(1,0,3),(3,1,4)]))) (RL (9,[(0,0,1)])))) (RN (RN (RN (RL (8,[])) (RL (10,[(1,1,3),(3,0,4),(1,2,3)]))) (RL (9,[(2,1,2)]))) (RN (RN (RL (10,[(1,2,3)])) (RL (9,[(0,0,2),(2,1,4)]))) (RL (9,[(1,0,2)])))))))
def s27_t : Tabs := (51,85,s27_C.map (mkCut true s27_Z),(RN (RN (RN (RN (RN (RN (RN (RL (7,3)) (RL (23,5))) (RL (17,3))) (RN (RN (RL (11,3)) (RL (27,18))) (RL (7,4)))) (RN (RN (RN (RL (7,6)) (RL (14,8))) (RL (10,12))) (RN (RL (10,18)) (RL (11,2))))) (RN (RN (RN (RN (RL (21,5)) (RL (10,5))) (RL (13,4))) (RN (RN (RL (19,25)) (RL (31,25))) (RL (13,8)))) (RN (RN (RN (RL (27,26)) (RL (15,12))) (RL (7,22))) (RN (RL (31,30)) (RL (11,8)))))) (RN (RN (RN (RN (RN (RL (7,5)) (RL (29,12))) (RL (13,28))) (RN (RN (RL (14,12)) (RL (29,24))) (RL (17,20)))) (RN (RN (RN (RL (10,8)) (RL (15,3))) (RL (14,28))) (RN (RL (29,28)) (RL (10,6))))) (RN (RN (RN (RN (RL (14,6)) (RL (13,26))) (RL (19,2))) (RN (RL (10,2)) (RL (17,8)))) (RN (RN (RN (RL (13,5)) (RL (23,22))) (RL (27,9))) (RN (RL (19,1)) (RL (14,2))))))) (RN (RN (RN (RN (RN (RN (RL (17,25)) (RL (23,18))) (RL (10,9))) (RN (RN (RL (14,30)) (RL (27,24))) (RL (10,0)))) (RN (RN (RN (RL (29,25)) (RL (14,22))) (RL (14,4))) (RN (RL (19,18)) (RL (7,18))))) (RN (RN (RN (RN (RL (10,26)) (RL (11,18))) (RL (17,9))) (RN (RL (17,1)) (RL (10,16)))) (RN (RN (RN (RL (13,12)) (RL (17,0))) (RL (15,9))) (RN (RL (10,3)) (RL (13,25)))))) (RN (RN (RN (RN (RN (RL (17,16)) (RL (10,4))) (RL (13,1))) (RN (RN (RL (11,1)) (RL (29,30))) (RL (10,30)))) (RN (RN (RN (RL (13,9)) (RL (15,5))) (RL (27,3))) (RN (RL (21,20)) (RL (7,1))))) (RN (RN (RN (RN (RL (27,25)) (RL (13,30))) (RL (21,25))) (RN (RL (29,5)) (RL (17,24)))) (RN (RN (RN (RL (19,3)) (RL (27,1))) (RL (17,5))) (RN (RL (11,9)) (RL (17,18)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_W : TabsP true s27_R s27_T s27_t := ⟨cutsGoodT s27_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def s27_D2 : BTree StP := BL []
theorem s27_I2 : LevelNT true s27_T 2 s27_D2 := levelEmpty
noncomputable def s27_G3x0 : List StP := [([w9,w82,w7,w19],[2,3,11,40,53,125]),([w9,w123,w19,w2],[2,3,11,21,53,128]),([w71,w93,w3,w4],[2,3,4,6,33,69]),([w12,w53,w7,w10],[1,3,5,11,23,53]),([w35,w0,w13,w124],[2,4,7,9,18,20]),([w35,w0,w13,w38],[2,4,7,9,18,20]),([w83,w0,w84,w1],[3,4,6,7,9,17])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G3x0_ok : K true s27_T s27_t 2 s27_D2 s27_G3x0 = true := by decide +kernel
noncomputable def s27_D3 : BTree StP := (BL s27_G3x0)
theorem s27_I3 : LevelNT true s27_T 3 s27_D3 := (LL s27_B s27_W s27_I2 s27_G3x0_ok)
noncomputable def s27_G4x0 : List StP := [([w23,w125,w1,w3,w21],[1,2,3,5,7,12,47]),([w49,w0,w126,w3,w4],[2,3,4,5,6,11,13]),([w7,w19,w126,w3,w4],[2,3,5,8,10,12,15]),([w82,w7,w19,w3,w4],[3,4,5,6,7,8,9,10,13,0]),([w19,w2,w93,w3,w4],[2,3,4,5,6,9,10,13,15,21,71]),([w123,w19,w2,w3,w4],[3,4,5,6,7,8,9,10,13,0]),([w7,w19,w2,w3,w58],[2,5,8,9,10,11,12,15,20]),([w9,w7,0xaaaaff00aaaaff00,w2,w3],[2,3,5,6,9,11,12,13,55]),([w0,w93,w3,w18,w4],[1,2,3,4,6,11,13,22,94]),([w59,w7,w0,w3,w4],[3,5,6,9,11,16,50,76]),([w7,0xaaaa0088aaaa0088,w2,w3,w4],[1,2,4,6,7,8,9,10,11,16]),([w7,w125,w2,w3,w21],[2,3,5,7,8,9,12]),([0x5f005f4c5f005f4c,w0,w2,w3,w4],[3,4,5,6,7,11,13,15]),([w0,w13,w144,w3,w4],[3,4,5,6,7,8,11,12,53]),([w22,w59,w0,w3,w4],[3,4,6,8,11,16,20,50]),([w8,w0,w144,w3,w4],[2,3,4,5,6,7,8,9,11,20]),([0x66cc66cc66cc66cc,w0,w1,w3,w4],[3,4,5,6,7,9,11,20]),([w6,w0,w13,w124,w4],[2,3,4,6,7,8,9,10,13,0]),([w127,w2,w1,w3,w25],[1,2,4,6,7,8,9,12,19]),([w6,w0,w13,w38,w4],[2,3,4,6,7,8,9,10,13,0]),([w59,w0,w131,w3,w4],[1,3,4,6,9,11,16,21,68]),([w0,w13,0xfcc0fcc0fcc0fcc0,w3,w4],[3,4,5,6,7,11,12,13]),([w42,w59,w0,w3,w4],[1,3,4,5,6,11,12,14,16,20]),([0x30c030c030c030c,w59,w0,w2,w4],[2,4,6,16,21,26,50]),([0x30c030c030c030c0,w59,w0,w3,w4],[1,3,8,9,10,11,13,20,21]),([0x30c030c030c030c,w59,w0,w3,w4],[4,6,11,16,21,26,50]),([w132,w0,w13,w3,w4],[3,4,5,6,7,8,9,11,12,14]),([w132,w60,w2,w3,w4],[4,5,6,7,8,9,11,12,21,83]),([w132,w8,w0,w3,w4],[2,4,5,6,7,8,11,20]),([0xa0a0a080a0a0a08,w127,w2,w3,w4],[2,4,6,7,8,11,16])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x0_ok : K true s27_T s27_t 3 s27_D3 s27_G4x0 = true := by decide +kernel
noncomputable def s27_G4x1 : List StP := [([w7,w52,w2,w56,w4],[2,3,4,7,8,9,10,12,15]),([w7,w61,w2,w56,w4],[1,2,3,5,7,11,15,16,26]),([w49,w7,w52,w2,w4],[2,3,6,7,8,9,12,13,15,58]),([w49,w7,w61,w2,w4],[3,5,6,11,12,13,15]),([w7,0xaaaa0022aaaa0022,w2,w3,w4],[2,4,5,6,7,9,10,13]),([w22,w127,w2,w3,w4],[2,4,6,7,8,9,11,12,16]),([w128,w35,w2,w1,w3],[1,3,4,5,6,11,12,14]),([w170,w0,w2,w3,w25],[2,3,4,5,6,7,9,11]),([w35,w170,w0,w2,w3],[1,3,4,5,6,7,9,12,15]),([0x77ff220077ff2200,w0,w2,w1,w3],[1,2,3,4,5,6,7,11,35]),([w0,w2,0xddff8800ddff8800,w1,w3],[1,3,4,5,6,7,11,12,14]),([w0,w2,w124,w3,w25],[1,2,4,5,6,7,9,12]),([w35,w0,w13,w32,w1],[3,4,5,6,7,8,9,11,12,0]),([w35,w0,w2,w124,w3],[1,3,4,5,7,9,11,17,18,0]),([w0,w171,w1,w3,w25],[2,3,4,5,6,7,9,11]),([w35,w0,w171,w1,w3],[1,3,4,5,6,7,9,11,17]),([w172,w0,w1,w3,w25],[2,3,4,5,6,7,9,11]),([w172,w35,w0,w1,w3],[1,3,4,5,6,11,12,14]),([w0,w2,w1,w120,w25],[1,2,4,5,6,7,9,11,12]),([w0,w2,w106,w1,w25],[2,3,4,5,6,7,9,11]),([w42,w0,w2,w3,w25],[1,2,3,5,6,9,11,12,13]),([w0,w2,w38,w3,w25],[1,2,4,5,6,7,9,12]),([w42,w35,w0,w2,w3],[1,3,4,5,6,11,12,14]),([w35,w0,w13,w1,w18],[3,4,5,6,7,8,9,12,20,0]),([w35,w0,w2,w38,w3],[1,3,4,5,7,9,11,17,18,0]),([w0,w2,w1,w3,0xffffaa80ffffaa80],[2,4,5,6,7,8,19,35])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x1_ok : K true s27_T s27_t 3 s27_D3 s27_G4x1 = true := by decide +kernel
noncomputable def s27_G4x2 : List StP := [([w9,w82,w0,w1,w4],[2,3,4,5,6,7,9,11,12,15,40]),([w9,w7,w19,w2,w56],[2,3,4,5,7,8,9,10,11,12,126,0]),([w165,w7,w19,w2,w3],[2,3,5,8,10,12,15]),([w82,w7,w0,w4,w10],[1,2,3,4,5,6,7,9,10,11,15,125]),([w9,w82,w7,w0,w4],[3,4,5,6,7,9,11,12,15,22,0]),([w9,w49,w7,w19,w2],[3,5,6,11,12,13,15,116]),([w9,w7,w19,w2,w18],[2,3,5,8,9,10,11,12,13,15,112,0]),([w62,w7,w19,w2,w3],[2,7,8,9,10,11,39]),([w9,w8,w7,w19,w2],[2,3,5,7,9,10,11,12,13,20,24,86,110]),([w123,w0,w2,w4,w10],[1,2,3,4,5,6,7,8,13,15,128]),([w9,w123,w0,w2,w4],[3,5,6,7,9,11,12,13,15,16,0]),([w53,w7,w2,w4,w10],[1,2,3,5,6,7,10,11,17,55,0]),([w9,w53,w7,w2,w4],[1,2,3,5,6,7,11,12,16,17,24]),([w9,w7,w52,w2,w3],[3,5,6,7,9,12,13,32,86]),([w77,w0,w2,w1,w25],[1,2,4,6,7,9,11,12,15]),([w9,w60,w19,w2,w1],[2,8,10,12,14,19,55]),([w0,w13,w38,w63,w4],[3,6,7,8,9,10,13]),([w9,w8,w0,w38,w4],[2,3,4,6,7,9,10,11,20]),([w0,w2,w38,w145,w4],[2,4,7,8,9,10,12,19]),([w78,w0,w2,w1,w21],[1,2,3,4,5,7,9,11,12]),([w83,w0,w1,w3,w21],[1,3,4,5,7,8,9,11,17]),([w0,0xcccc33cccccc33cc,w1,w3,w4],[1,2,3,4,9,11,16,42,43])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x2_ok : K true s27_T s27_t 3 s27_D3 s27_G4x2 = true := by decide +kernel
noncomputable def s27_G4x3 : List StP := [([w0,w2,w1,w3,0xffff2a00ffff2a00],[2,3,4,5,6,7,9,11])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x3_ok : K true s27_T s27_t 3 s27_D3 s27_G4x3 = true := by decide +kernel
noncomputable def s27_G4x4 : List StP := [([w164,w7,w19,w2,w3],[2,3,5,7,8,9,10]),([w0,w2,0xccff8800ccff8800,w1,w3],[1,3,4,5,6,11,12,14]),([0x303070f0303070f0,w0,w2,w3,w25],[2,3,4,5,6,7,9,11]),([w0,w2,0xf0f0e0c0f0f0e0c0,w3,w25],[1,2,4,6,7,9,12,22]),([w0,w1,0xfcfcecccfcfceccc,w3,w25],[2,3,4,7,9,11,18,22]),([0xc0c4ccc0c0c4ccc,w0,w1,w3,w25],[2,3,4,5,6,7,9,11]),([0x77ff330077ff3300,w0,w2,w1,w3],[1,2,3,4,5,6,7,9,12]),([0xaa00eeccaa00eecc,w0,w2,w1,w10],[1,2,4,5,8,9,12,18,23]),([w9,w8,w0,w1,w130],[1,2,3,4,7,11,12,14,20,41]),([w0,w68,w1,w3,w21],[1,2,3,4,8,9,12,16,50]),([w173,w2,w1,w3,w21],[1,2,3,4,5,6,7,9,12]),([w8,0xa8aaa0a0a8aaa0a0,w2,w48,w3],[3,5,6,7,9,11,12,15,20,99]),([w12,w83,w0,w1,w10],[1,2,3,4,7,9,11,12,22,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x4_ok : K true s27_T s27_t 3 s27_D3 s27_G4x4 = true := by decide +kernel
noncomputable def s27_G4x5 : List StP := [([w166,w7,w19,w2,w3],[2,3,5,7,11,12,13,15,127]),([w7,w52,w2,w3,w72],[2,3,5,6,7,10,12,22,32,58]),([w7,w168,w19,w2,w3],[2,3,4,5,8,12,15]),([w7,w19,w2,w47,w3],[2,3,5,8,9,12,13]),([w8,w7,w95,w3,w4],[2,3,5,6,8,9,11,12,13]),([w0,w2,w1,w3,0xffff8a00ffff8a00],[2,3,4,5,6,7,9,11]),([w0,w2,w1,w47,w129],[1,3,8,9,12,13,14,15]),([0xaaaa20aaaaaa20aa,w2,w1,w3,w4],[2,3,4,5,6,7,9,11]),([w8,w0,w1,w108,w10],[1,2,3,4,6,9,10,11,15]),([w0,w2,w1,0xffcc3300ffcc3300,w10],[1,3,4,8,9,12,13,15]),([w8,w83,w0,w1,w10],[1,2,3,4,6,9,12,14,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x5_ok : K true s27_T s27_t 3 s27_D3 s27_G4x5 = true := by decide +kernel
noncomputable def s27_G4x6 : List StP := [([w49,w0,w2,w72,w10],[1,3,4,5,6,7,11,13,58]),([w7,w19,w2,w167,w3],[2,3,5,8,9,10,13]),([w7,w169,w19,w2,w3],[2,3,4,5,8,9,15])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x6_ok : K true s27_T s27_t 3 s27_D3 s27_G4x6 = true := by decide +kernel
noncomputable def s27_G4x7 : List StP := [([w12,w94,w0,w1,w10],[1,3,4,7,9,11,12,14]),([w8,w0,w1,w105,w10],[1,2,3,4,6,7,11,12,15,17,53]),([w12,w76,w0,w1,w10],[1,3,4,7,9,11,12,14,15,32]),([w8,w0,w1,w143,w10],[1,2,3,4,6,7,9,11,12,15]),([w7,w95,w55,w3,w4],[2,3,4,5,7,12,15,22]),([w7,0xbbaa3300bbaa3300,w2,w3,w4],[2,3,4,5,6,7,8,9,10]),([w7,w19,w2,w3,w21],[2,3,5,7,8,9,10]),([w7,0xaaaa8800aaaa8800,w2,w3,w4],[2,3,4,5,6,7,8,9,10]),([w7,w71,w13,w3,w4],[1,3,6,7,10,11,13,33,0]),([w7,w125,w2,w3,w4],[2,3,4,5,6,7,8,9,10,12]),([w12,w8,w7,w0,w10],[1,2,3,4,5,6,7,9,11,12,15,0]),([w12,w22,w8,w0,w10],[1,3,4,6,9,11,12,15,53]),([w6,w71,w13,w1,w4],[2,6,7,8,10,12,15,16]),([w12,w0,w107,w1,w10],[1,2,5,7,9,11,12,13,14,15]),([0xaaccee00aaccee,w0,w2,w1,w10],[1,2,3,5,6,7,12,13,14,15]),([w12,w8,w0,w1,w10],[1,3,4,6,9,11,12,14,15]),([0xffcc0000ffcc00,w0,w2,w1,w3],[1,3,4,5,6,9,12,15,25]),([w12,0x33ff330033ff3300,w0,w1,w3],[1,2,4,7,9,11,12]),([w12,w0,w84,w1,w3],[1,3,5,6,8,9,12,13]),([w83,w0,w2,w1,w10],[1,2,4,5,9,11,12,18,23]),([w59,w0,w1,w3,w21],[1,3,8,9,12,13,16,18]),([w12,w53,w0,w1,w10],[1,3,4,6,7,12,14,22,0]),([w0,w2,w1,w146,w21],[1,2,3,4,5,6,7,9,12]),([w0,w147,w1,w3,w21],[1,2,3,4,5,6,7,9,12]),([w12,w8,w0,w84,w1],[1,2,4,7,9,12,14,22,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x7_ok : K true s27_T s27_t 3 s27_D3 s27_G4x7 = true := by decide +kernel
noncomputable def s27_G4x8 : List StP := [([w12,w23,w52,w1,w3],[1,2,4,7,9,11,12,34,47]),([w12,w7,w19,w55,w3],[2,3,4,5,6,11,12,15,39]),([w12,w8,w7,w19,w3],[2,3,5,6,7,8,9,10,11,13,39,86]),([w0,w93,w3,w4,w20],[2,3,4,5,6,11,12,13,15,33,0]),([w12,w53,w7,w3,w4],[1,2,3,4,5,6,7,10,11,86,0]),([w12,w7,w52,w2,w3],[2,3,5,6,7,9,12,13,16]),([w12,w8,w0,w1,w129],[1,5,7,9,11,12,13,14,15]),([w78,w0,w2,w38,w4],[1,2,4,5,7,9,10,16,19]),([w59,w0,w48,w1,w3],[1,3,4,5,6,11,12,14,16]),([w0,w2,w84,w1,w21],[1,2,4,6,7,9,12,15]),([w12,w0,w84,w1,w10],[1,2,3,4,6,7,9,12,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G4x8_ok : K true s27_T s27_t 3 s27_D3 s27_G4x8 = true := by decide +kernel
noncomputable def s27_D4 : BTree StP := (BN (BN (BN (BN (BN (BL s27_G4x0) (BL s27_G4x1)) (BL s27_G4x2)) (BL s27_G4x3)) (BL s27_G4x4)) (BN (BL s27_G4x5) (BN (BL s27_G4x6) (BN (BL s27_G4x7) (BL s27_G4x8)))))
theorem s27_I4 : LevelNT true s27_T 4 s27_D4 := (LN (LN (LN (LN (LN (LL s27_B s27_W s27_I3 s27_G4x0_ok) (LL s27_B s27_W s27_I3 s27_G4x1_ok)) (LL s27_B s27_W s27_I3 s27_G4x2_ok)) (LL s27_B s27_W s27_I3 s27_G4x3_ok)) (LL s27_B s27_W s27_I3 s27_G4x4_ok)) (LN (LL s27_B s27_W s27_I3 s27_G4x5_ok) (LN (LL s27_B s27_W s27_I3 s27_G4x6_ok) (LN (LL s27_B s27_W s27_I3 s27_G4x7_ok) (LL s27_B s27_W s27_I3 s27_G4x8_ok)))))
noncomputable def s27_G5x0 : List StP := [([w23,w0,w2,0xf080f080f080f080,w3,w4],[1,2,4,5,8,10,11,13,14,16,17,34]),([w0,w2,w1,w3,w4,0xffff0088ffff0088],[2,4,6,7,8,10,12,14,19]),([w23,w0,w2,w38,w3,w4],[1,2,4,5,8,9,10,11,14,16,17,34]),([w8,w0,0xbb88bb88bb88bb88,w1,w3,w4],[1,3,4,6,7,8,10,11,14,16,17,21,32,87]),([w0,w2,w1,0xf888f888f888f888,w3,w4],[1,2,4,5,11,12,14,16,17,19,34,40,87]),([0x88f888f888f888f8,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,10,11,14,17]),([w23,w0,w175,w1,w3,w4],[1,2,4,8,9,10,14,16,17,22,28]),([w26,w0,w55,w1,w3,w4],[1,2,3,7,8,9,13,15,16,18,19,87,94]),([w0,w2,0xec00ec00ec00ec00,w1,w3,w4],[1,2,3,5,6,7,11,12,13,21,28,40,86,88,94]),([w0,w126,w1,w3,w4],[2,3,4,5,6,8,10,11,12,13,14,15,87,90,91,92]),([w82,w0,w1,w3,w4],[1,3,4,5,6,8,10,11,14,15,50,87,91,122,0]),([w0,w2,w93,w1,w3,w4],[1,2,3,4,5,6,11,15,16,21,29,86,87,90,92,94]),([0xa0eca0eca0eca0ec,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,11,12,13,15,87]),([w0,w2,w55,w3,w56,w4],[1,2,3,4,5,6,10,11,12,13,15,16,40,87,92]),([w7,w19,w2,w55,w3,w4],[2,3,4,5,6,7,9,11,12,13,15,45,86,104,114,0]),([w26,w7,w0,w55,w3,w4],[1,2,3,5,6,7,8,9,11,12,13,15,16,26,87,94]),([w7,w0,w2,0xec00ec00ec00ec00,w3,w4],[1,2,3,4,5,6,7,9,11,12,13,21,40,87,92,94]),([0xec00ec00ec00ec,w7,w0,w2,w3,w4],[1,3,5,6,7,9,10,11,13,26]),([w119,w49,w0,w2,w3,w4],[1,2,3,4,5,6,11,12,13,15,46,75,87]),([w119,w7,w19,w2,w3,w4],[2,3,4,5,6,7,9,10,11,12,13,15,49,86,92]),([w49,w0,w2,w3,w56,w4],[1,3,4,6,11,13,22,36,40,86,0]),([w7,w19,w2,w3,w56,w4],[2,3,4,5,6,8,9,10,12,13,15,40,86,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x0_ok : K true s27_T s27_t 4 s27_D4 s27_G5x0 = true := by decide +kernel
noncomputable def s27_G5x1 : List StP := [([w7,w0,w126,w3,w56,w4],[2,3,4,5,6,11,12,13,14,15,16,40,87,0]),([w7,w0,w126,w3,w4],[2,3,4,5,6,8,10,11,12,13,14,15,87,92,94,0]),([w82,w7,w0,w3,w56,w4],[1,3,4,5,6,7,11,12,13,14,15,16,40,92]),([w82,w7,w0,w3,w4],[1,3,4,5,6,7,8,9,10,11,13,15,87,122,136,0]),([w49,w7,w19,w2,w3,w4],[2,3,4,5,6,8,9,12,13,15,36,45,86,111,0]),([w7,w19,w13,w2,w3,w4],[2,3,4,5,6,7,9,10,11,13,15,21,86,92,104,0]),([w7,w19,w2,w3,w18,w4],[2,3,4,5,6,7,8,9,10,11,13,21,86,104,0]),([w26,w7,w19,w2,w3,w4],[2,3,4,5,6,7,8,9,10,11,15,20,26,86,0]),([w8,w7,w19,w2,w3,w4],[2,3,4,5,6,7,9,10,11,13,20,86,0]),([w7,w0,w2,w93,w3,w4],[1,2,3,4,5,6,11,13,15,16,21,29,92,94]),([w0,w2,w93,w3,w4],[1,2,3,4,5,6,10,13,15,16,21,86,87,92,94,0]),([w7,w0,w13,w3,w18,w4],[1,2,3,4,5,6,7,9,11,12,13,94,0]),([w123,w0,w2,w3,w4],[1,3,4,5,6,7,8,10,11,13,15,86,129,0]),([w7,0xa0eca0eca0eca0ec,w0,w2,w3,w4],[2,3,5,6,9,11,12,13,15,26]),([w26,w8,w7,w0,w3,w4],[1,2,6,7,8,9,10,11,13,16,26,0]),([w53,w7,w2,w3,w4],[1,3,4,5,6,7,10,11,13,17,86,87,0]),([w0,w2,0xce0ace0ace0ace0a,w3,w4],[1,2,3,5,6,8,9,10,13,14,15,17,87,92]),([w22,w0,w13,w3,w18,w4],[1,2,3,4,6,7,8,11,12,14,22,28,0]),([w0,w2,w144,w3,w18,w4],[1,2,4,5,6,7,10,11,21,29,86,0]),([w0,w2,w144,w3,w4],[1,2,4,5,6,7,8,9,10,11,14,87,95,0]),([w22,w8,w0,w3,w18,w4],[1,3,4,5,6,8,10,11,14,20,21,28,86,0]),([w26,w22,w8,w0,w3,w4],[1,2,4,6,7,8,9,10,11,14,16,0]),([w28,w6,w13,w2,w1,w4],[1,2,4,5,6,7,9,10,11,13,14,23,30]),([w128,w6,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,12,13,30,61,88,0]),([w170,w6,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,30,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x1_ok : K true s27_T s27_t 4 s27_D4 s27_G5x1 = true := by decide +kernel
noncomputable def s27_G5x2 : List StP := [([w109,w0,w32,w1,w3,w4],[1,3,4,5,6,8,11,12,13,17,32,84,118,0]),([w6,w0,w13,w32,w1,w4],[1,2,3,4,5,6,7,8,9,11,12,13,21,0]),([w6,w0,w2,w124,w3,w4],[1,2,4,5,6,7,8,9,10,11,13,30,0]),([w0,w13,w32,w1,w3,w4],[1,2,3,5,6,7,8,11,12,13,21,28,94,118]),([w53,w6,w2,w1,w3,w4],[1,3,4,5,6,7,11,12,14,17,27,30,34,88]),([w76,w50,w0,w1,w3,w4],[1,2,3,4,5,6,8,11,12,14,32,77,0]),([w8,w50,w0,w1,w3,w4],[1,2,3,5,6,7,8,10,11,14,20,26,32]),([w162,w6,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,14,23,29,30,53,88]),([w6,w0,w171,w1,w3,w4],[1,2,3,4,5,6,7,8,9,13,23,30,87,118,0]),([w172,w6,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,30,0]),([w0,w2,w157,w1,w3,w4],[1,4,7,8,11,12,16,18,23,29,41,88,92]),([0x2a002a002a002a00,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,10,13,29,86,0]),([w0,0xba30ba30ba30ba30,w2,w1,w3,w4],[1,4,5,6,8,10,11,14,15,23]),([0x8a008a008a008a00,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,12,13,15,23,86,87,0]),([w6,w0,w2,w1,w120,w4],[1,2,3,4,6,7,8,9,10,11,13,15,16,30,0]),([w6,w0,w2,w106,w1,w4],[1,3,4,5,6,7,8,9,13,15,23,30,36,88,0]),([w30,w6,w0,w13,w1,w4],[2,4,5,6,7,8,12,13,15,19,28]),([w42,w6,w0,w2,w3,w4],[1,2,3,4,5,6,8,9,10,13,23,30,0]),([w6,w0,w13,w1,w18,w4],[1,2,3,4,5,6,7,8,9,12,13,21,50,0]),([w6,w0,w2,w38,w3,w4],[1,2,4,5,6,7,8,9,10,11,13,30,0]),([w28,0x30b030b030b030b0,w0,w2,w3,w4],[1,2,3,4,5,6,7,10,11,13,14,37]),([w30,w0,w148,w1,w3,w4],[1,5,6,11,12,13,14,15,19,23,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x2_ok : K true s27_T s27_t 4 s27_D4 s27_G5x2 = true := by decide +kernel
noncomputable def s27_G5x3 : List StP := [([w0,0xc0eac0eac0eac0ea,w2,w1,w3,w4],[1,3,5,6,7,9,10,11,13,23]),([0x30ba30ba30ba30ba,w0,w2,w1,w3,w4],[1,3,5,6,11,12,13,14,15,23,87]),([w28,w0,w2,w106,w1,w4],[1,2,3,4,5,6,7,11,13,14,15,23,36]),([w28,w30,w0,w13,w1,w4],[2,4,5,6,7,11,12,13,14,15,17,19]),([w28,w42,w0,w2,w3,w4],[1,2,3,4,5,6,10,11,13,14,23,37]),([w128,w19,w2,w1,w3,w4],[1,2,3,5,6,7,9,10,11,13,35,82,90,92,104]),([w42,w19,w0,w2,w3,w4],[1,2,4,5,6,8,9,10,11,23,35,104]),([w60,w19,w2,w1,w3,w4],[1,2,4,5,6,8,9,10,17,19,21,35,56,88,104,0]),([w19,w0,w2,w38,w3,w4],[1,2,4,5,6,7,8,9,10,11,35,104]),([w0,0xaaee00ccaaee00cc,w2,w1,w3,w4],[1,2,8,11,12,14,15,16,18,20,26]),([w9,w0,0xaaaaff00aaaaff00,w2,w1,w3],[1,2,3,5,6,9,11,12,14,24,38,0]),([w37,w42,w0,w2,w3,w4],[1,2,3,5,6,8,9,10,13,17,28,39]),([w37,w0,w2,w38,w3,w4],[1,2,4,5,6,8,9,10,17,29,32,39]),([0xaa220000aa22,w0,w2,w1,w3,w4],[1,4,5,7,8,9,12,14,15,16,18,32]),([0xaa0a0000aa0a,w0,w2,w1,w3,w4],[2,4,5,6,7,9,10,12,14,16,17,19,32]),([w37,w0,w2,w1,w3,0xffff00f0ffff00f0],[2,3,4,5,6,9,10,11,12,17,29,36,39,87]),([w102,w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,11,12,17,19,87]),([0xaa80aa80aa80aa80,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,11,12,19,23,28,30,86,87,92,0]),([w0,w13,w1,w181,w4],[2,3,4,5,6,7,8,9,10,12,13,17,87,90,91,92]),([0x80aa80aa80aa80aa,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,10,11,13,14,37,87]),([w139,w0,w13,w1,w3,w4],[1,2,3,4,5,6,7,8,11,12,14,15,16,19,28,94]),([w8,w139,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,11,12,14,16,17,19,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x3_ok : K true s27_T s27_t 4 s27_D4 s27_G5x3 = true := by decide +kernel
noncomputable def s27_G5x4 : List StP := [([0xaa20aa20aa20aa20,w0,w2,w1,w3,w4],[1,4,5,6,8,9,10,11,13,15,23]),([0x20aa20aa20aa20aa,w0,w2,w1,w3,w4],[1,3,4,5,6,11,12,13,15,23,29,87]),([w0,w13,w1,0xfc30fc30fc30fc30,w3,w4],[1,2,3,5,6,8,9,12,13,15,16,19,42,94]),([w0,w13,w131,w3,w18,w4],[1,2,3,4,5,6,7,8,10,13,0]),([w42,w0,w13,w3,w18,w4],[1,2,3,4,5,6,9,12,13,17,19,94,0]),([0x8a0a8a0a8a0a8a0a,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,16,27,87]),([w59,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,12,14,16,18,20,21,86,87]),([w0,w13,w2,w38,w3,w4],[1,2,4,5,6,7,8,9,10,13,21,87,88,103]),([w59,w0,w2,w1,w4],[1,2,4,5,7,9,10,16,18,21,42,87,92,0]),([w60,w0,w13,w1,w3,w4],[1,2,3,4,6,7,8,9,10,11,16,19,21,28,91,94]),([w59,w0,w13,w1,w3,w4],[1,2,3,6,8,9,10,13,16,20,21,94,0]),([w59,w0,w1,w3,w4],[1,3,8,9,10,11,13,16,18,21,42,0]),([w0,w13,w38,w3,w4],[2,3,5,7,8,9,10,13,18,19,88,91,94,0]),([w0,w13,w1,w183,w3,w4],[1,2,3,5,6,7,8,13,19,21,28,40,87,91]),([w0,w13,w2,w1,w149,w4],[1,2,3,4,6,7,8,9,10,13,21,22,86,87]),([w0,w13,w2,0xf000f0f0f000f0f0,w3,w4],[1,2,3,4,6,7,8,9,10,13,21,22,86,87]),([w8,w60,w0,w1,w3,w4],[1,3,4,6,7,8,9,10,11,16,17,21,28,87]),([w60,w0,w2,w38,w3,w4],[1,4,7,8,9,11,12,16,17,18,21,86,87,0]),([w151,w60,w0,w2,w3,w4],[1,4,7,8,9,11,12,16,17,18,21,86,87]),([0xa080a080a080a080,w60,w0,w2,w3,w4],[1,6,7,8,10,11,13,16,17,21,86,0]),([0xa080a080a080a08,w60,w0,w2,w3,w4],[6,7,8,9,11,16,17,21,87]),([w8,w0,w38,w3,w4],[2,3,4,5,7,8,9,10,17,18,19,27,87,88,91,0]),([w132,w0,w2,w3,w18,w4],[1,2,4,5,6,7,8,9,10,14,21,86,95,0]),([w132,w0,w2,w3,w4],[1,2,4,5,6,7,8,9,10,11,27,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x4_ok : K true s27_T s27_t 4 s27_D4 s27_G5x4 = true := by decide +kernel
noncomputable def s27_G5x5 : List StP := [([w9,w0,w2,w1,w145,w4],[1,5,7,8,11,12,13,14,16,38]),([w8,0xaa22aa22aa22aa22,w0,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,20,26]),([0xaaaa0088aaaa0088,w0,w2,w1,w3,w4],[1,2,4,7,8,11,12,14,16,18,0]),([w8,w59,w0,w1,w3,w4],[1,3,4,6,7,8,10,14,16,20,21,87,0]),([0x3333cccc3333cccc,w0,w2,w1,w3],[1,4,5,6,12,15,23,29,31,43,86,87]),([0xaa00aa88aa00aa88,w0,w2,w1,w3,w4],[1,4,5,6,7,8,9,11,12,16,17,28,86,87,92]),([0xa888a888a888a888,w0,w2,w1,w3,w4],[1,2,3,4,5,7,9,11,12,16,17,18,19,28,34,87,88]),([0x88a888a888a888a8,w0,w2,w1,w3,w4],[1,3,4,5,6,7,9,10,11,14,17]),([0xaaaa00a0aaaa00a0,w0,w2,w1,w3,w4],[2,3,4,5,6,7,10,11,12,14,104]),([w0,0xccc0cc00ccc0cc00,w2,w1,w149,w4],[1,2,3,4,7,8,12,18,21,22,29,86,87]),([0xffff0000ffff00,w0,w2,w1,w3],[1,3,4,5,6,11,12,24,25,29,86,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x5_ok : K true s27_T s27_t 4 s27_D4 s27_G5x5 = true := by decide +kernel
noncomputable def s27_G5x6 : List StP := [([w7,w0,w2,w3,w4,w58],[1,2,4,6,8,9,10,11,12,13,15,16,20,89,0]),([w7,w0,w2,w3,w96,w4],[1,2,3,4,5,6,7,9,10,11,13,86,87,92,0]),([w22,w0,w2,w3,w4,w58],[2,4,6,8,10,11,12,14,15,20,28]),([w22,w0,w2,w3,w96,w4],[1,2,3,4,5,6,10,11,17,28,29,86,92,95]),([w134,w0,w2,w1,w3,w25],[1,2,3,4,7,9,12,32,35,38,88]),([w134,w61,w2,w1,w3,w4],[1,2,3,5,6,7,12,32,35,37,88]),([w6,w0,w2,w1,w4,w58],[2,4,6,7,8,9,10,12,13,15,19,30]),([w28,w0,w2,w1,w4,w58],[2,4,6,8,10,12,13,14,15,19,20]),([w19,w0,w2,w1,w3,w58],[2,4,5,8,9,10,12,14,15,19,20,0]),([w37,w0,w2,w1,w3,w58],[1,2,4,5,6,8,9,10,12,15,20,29,32,78,90]),([w30,w0,w111,w1,w3,w4],[1,2,5,6,7,8,12,14,15,19,26,86]),([w0,w13,w1,w3,w4,w58],[2,4,6,8,10,12,14,15,19,20]),([w0,w2,w1,w3,w4,w58],[2,4,6,8,10,12,14,15,19,20]),([w0,w13,w1,w96,w4],[1,2,3,4,5,6,7,8,9,10,13,20,90,91,92]),([w0,w2,w1,w18,w4,w58],[2,4,6,8,10,12,14,15,19,20]),([w0,w111,w1,w18,w4],[1,2,3,4,5,6,7,8,9,10,13,20,90,91,92]),([w8,w0,w2,w1,w4,w58],[1,2,3,6,7,8,10,13,14,15,16,17,20,90]),([w8,w0,w1,w3,w4,w58],[2,3,4,6,7,8,10,12,14,16,19,20,42,91]),([w8,w0,w2,w1,w146,w4],[1,2,3,4,5,6,7,8,9,10,14,20,86,0]),([w8,w0,w147,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,20,86,0]),([w133,w0,w68,w1,w3,w4],[1,3,8,12,14,15,16,26,43,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x6_ok : K true s27_T s27_t 4 s27_D4 s27_G5x6 = true := by decide +kernel
noncomputable def s27_G5x7 : List StP := [([w23,w52,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,30,34,45,88,0]),([w0,w2,w1,w3,w4,0xffff0022ffff0022],[1,2,4,6,7,8,9,10,11]),([w16,w61,w2,w1,w3,w4],[1,2,3,5,6,7,9,11,12,14,49,90]),([w7,w52,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,18,45,51,86,91]),([w7,w61,w2,w1,w3,w4],[1,2,3,4,5,6,7,11,14,37,51,86]),([w9,w7,w0,w2,w3,w10],[1,3,4,5,6,9,11,12,13,24,25,86,89,0]),([w9,w22,w0,w2,w3,w10],[1,3,4,9,11,12,14,24,25,86]),([w28,w6,w2,w1,w3,w25],[1,3,5,6,8,12,14,30,70,89]),([w28,w35,w6,w2,w1,w3],[1,3,5,6,8,12,13,30,37,86]),([w109,w0,w2,w1,w3,w25],[1,3,4,5,6,8,11,12,13,27,106,110,0]),([w0,w2,w32,w1,w3,w25],[1,2,3,4,5,6,7,8,12,21,29,89,106,0]),([w76,w0,w2,w1,w3,w25],[1,2,3,4,5,6,8,11,12,27,29,0]),([w76,w35,w0,w2,w1,w3],[1,3,4,5,6,7,8,9,11,12,14,15,17,0]),([w50,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,12]),([w50,w35,w0,w2,w1,w3],[1,3,4,5,6,7,9,12,15]),([w177,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,11,12,29,86,116,0]),([w178,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,11]),([w178,w35,w0,w2,w1,w3],[1,3,4,5,6,7,9,11,17]),([w6,w0,w13,w2,w1,w25],[1,2,3,4,5,6,7,9,11,12,13,15,21,23,30,89]),([w26,w6,w0,w2,w1,w25],[1,3,4,5,8,9,11,12,13,15,16,112]),([w0,w39,w2,w1,w3,w25],[1,2,3,4,7,9,11,12,18,22,41]),([w30,w0,w2,w1,w3,w25],[1,2,3,5,6,7,11,12,13,28,46,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x7_ok : K true s27_T s27_t 4 s27_D4 s27_G5x7 = true := by decide +kernel
noncomputable def s27_G5x8 : List StP := [([w0,w13,w2,w1,w3,w25],[1,2,3,5,6,7,11,12,13,21,28,106,0]),([w0,w2,w1,w3,w18,w25],[1,2,3,4,5,6,7,11,12,21,29,106,0]),([w26,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,11,12,13,16,50]),([w8,w0,w2,w1,w3,w25],[1,2,3,5,6,7,11,12,26,27,50,89,0]),([w0,w2,w45,w1,w3,w25],[1,2,3,4,7,11,12,18,19,22,29,40]),([w85,w0,w2,w1,w3,w25],[1,2,3,5,6,7,9,11,12,13,63]),([w6,w61,w2,w1,w3,w4],[1,2,3,4,5,6,7,12,14,30,32,35,88]),([w26,w35,w6,w0,w2,w1],[1,2,3,4,5,8,9,12,14,16,17,19]),([w26,w35,w0,w2,w1,w3],[1,3,4,5,6,7,9,11,12,14,15,16,20]),([w8,w35,w0,w2,w1,w3],[1,3,5,6,7,11,12,14,15,20,26,86,0]),([w9,w6,w0,w2,w1,w10],[1,2,3,4,6,7,9,12,13,24,32,55,86]),([w8,w180,w0,w2,w1,w4],[1,2,3,5,6,7,11,12,14,20,24,26,86]),([w0,w2,w1,w3,w4,0xffffaa88ffffaa88],[1,2,4,6,7,8,9,10,11,16,28,35,86,87,88]),([w127,w2,w1,w3,w4],[1,2,4,7,8,9,10,13,16,18,19,87,88,91,0]),([w0,w2,w1,w47,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,25]),([w9,w8,w0,w2,w1,w10],[1,2,3,4,5,6,7,8,9,12,14,16,24,54,86]),([w0,w2,w84,w1,w4,w10],[1,2,3,4,6,7,9,10,15,24,86,91,0]),([w12,w0,w97,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,31])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x8_ok : K true s27_T s27_t 4 s27_D4 s27_G5x8 = true := by decide +kernel
noncomputable def s27_G5x9 : List StP := [([w7,0xaaaaa0a0aaaaa0a0,w2,w3,w4,w72],[2,3,4,5,6,7,8,10,11,15,28,48,86]),([w7,w52,w2,w3,w4],[2,3,4,5,6,7,8,9,10,13,86,89,101,0]),([w7,w61,w2,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,13,86,0]),([w35,w109,w0,w2,w1,w3],[1,3,4,5,6,7,8,11,12,14,17,86,0]),([w35,w0,w2,w32,w1,w3],[1,3,4,5,6,7,8,9,12,15,17,86,89,0]),([w35,w177,w0,w2,w1,w3],[3,4,5,6,7,9,11,12,14,15,17,106,0]),([w35,w6,w0,w13,w2,w1],[1,2,3,4,5,6,7,9,11,12,14,15,23,30,89,0]),([w35,w0,w13,w2,w1,w3],[1,3,4,5,6,7,9,11,12,14,15,86,89,0]),([w35,w0,w2,w1,w3,w18],[1,3,4,5,6,7,9,11,12,15,17,86,0]),([w8,w0,w2,w1,w129,w4],[1,2,3,4,5,6,7,10,11,13,14,15,20,86,0]),([w180,w0,w2,w1,w18,w4],[1,2,3,4,5,6,8,12,14,15,19,86]),([0x5544ffcc5544ffcc,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11]),([0xaa880000aa88,w0,w2,w1,w3,w4],[1,2,4,5,6,9,10,11,16,17,29,32]),([w127,w0,w2,w1,w3,w4],[1,2,4,7,8,11,12,16,18,86,87,0]),([0xaaaa0022aaaa0022,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,0]),([w0,w68,w1,w3,w4,w20],[1,2,3,5,8,12,14,15,16,26,43,86]),([w9,w77,w0,w2,w1,w4],[1,2,4,6,7,8,11,12,14,16,24,86]),([0xaa00aa22aa00aa22,w0,w2,w1,w3,w4],[1,4,5,6,8,9,10,11,13,15,16,23,86]),([0x888888aa888888aa,w0,w2,w1,w3,w4],[1,3,4,7,9,11,12,14,16,17,18,31]),([w98,w0,w97,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,19,32,47,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x9_ok : K true s27_T s27_t 4 s27_D4 s27_G5x9 = true := by decide +kernel
noncomputable def s27_G5x10 : List StP := [([w9,w0,w2,w1,w140,w4],[1,2,3,4,5,6,7,8,12,14,16,19,86]),([0xff880000ff88,w0,w2,w1,w3,w4],[1,2,4,6,8,10,11,14,17]),([w9,w94,w0,w2,w1,w4],[1,2,3,4,5,6,11,12,14,16,17,24,86]),([w9,w8,w23,w0,w1,w4],[1,2,3,4,5,6,7,8,9,10,14,16,17,19]),([0x7777770077777700,w0,w2,w1,w3,w4],[1,2,3,4,9,11,12,14,16,17,18,31]),([w9,w76,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,11,12,14,16,17,24,86]),([w9,0x22002200220022,w0,w2,w1,w4],[1,2,3,4,5,6,8,12,13,14,15,16,19,86]),([w9,w16,w8,w0,w1,w4],[1,2,3,4,5,6,7,9,10,13,16,17,19,20]),([w9,w0,w2,w1,w56,w4],[1,2,3,4,5,6,7,10,11,12,14,16,0]),([w165,w0,w2,w1,w3,w4],[2,3,6,8,10,12,14,15,26]),([w9,w49,w0,w2,w1,w4],[1,2,3,5,6,9,11,12,13,15,16,36,37,44,86]),([0x5f5f5f005f5f5f00,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,11,12,13,15,87]),([w9,w7,w0,w2,w56,w4],[1,2,3,4,5,6,7,10,11,12,13,14,15,16,0]),([w165,w7,w0,w2,w3,w4],[2,3,4,6,8,10,12,13,14,15,16,86,89,0]),([w9,w49,w7,w0,w2,w4],[1,2,3,4,5,6,9,11,12,13,15,16,36,44,86,0]),([0xff00a000ff00a0,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,11,12,13,14,36,86]),([w9,w7,w0,w2,w18,w4],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,17,0]),([w9,w8,w7,w0,w2,w4],[1,2,3,4,5,6,7,9,11,12,13,16,17,20,24,86,0]),([0x5f5f5f005f5f5f00,w7,w0,w2,w3,w4],[2,3,4,5,6,9,11,12,13,15,86,89]),([w7,w52,w2,w3,w4,w10],[2,3,4,6,7,8,9,10,12,13,25,86,89,0]),([w9,w22,w0,w2,w18,w4],[1,2,3,4,5,6,8,11,12,14,15,16,28,86]),([w9,w22,w8,w0,w2,w4],[1,2,3,4,5,6,7,11,12,14,16,20,24,29,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x10_ok : K true s27_T s27_t 4 s27_D4 s27_G5x10 = true := by decide +kernel
noncomputable def s27_G5x11 : List StP := [([w9,w28,w6,w2,w1,w4],[2,3,4,6,8,9,10,11,12,13,14,30]),([w9,w0,w2,w32,w1,w4],[1,2,3,4,5,6,7,8,9,12,15,16,17,32,86]),([w0,w2,0xf0f0a000f0f0a000,w1,w3,w25],[1,2,3,4,5,6,7,8,9,12,28,48,89,116,0]),([0x50f0000050f0,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,11,12,22,52]),([w9,w0,w2,w107,w1,w4],[1,2,3,5,6,7,11,12,13,14,16,20,24,89]),([w9,w19,w0,w2,w1,w18],[1,2,3,4,5,7,8,14,15,16,17,19,86,112,0]),([w9,w8,w19,w0,w2,w1],[1,2,3,4,5,6,9,11,12,14,16,20,24,86,110,0]),([w37,w9,w61,w2,w1,w3],[1,2,3,4,7,11,12,13,14,16,67]),([w9,w0,w2,w1,w181,w4],[1,2,3,4,5,6,8,10,12,14,15,19,24]),([0xffc00000ffc0,w0,w2,w1,w3,w4],[2,4,6,7,8,9,10,12,19]),([w9,w138,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,10,11,12,14,24,86]),([w9,w8,w0,w39,w1,w4],[1,2,3,4,5,6,7,9,10,11,12,17,19,41,0]),([0x3f3f3f003f3f3f00,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,11,12,18]),([w9,w0,w2,w1,w120,w4],[1,2,4,5,6,7,8,11,12,14,16,86]),([0xff300000ff30,w0,w2,w1,w3,w4],[2,4,6,8,10,12,14,15,19,42]),([w9,w0,w2,w106,w1,w4],[1,2,3,5,6,11,12,13,14,15,16,36,44,88]),([w9,w30,w8,w0,w1,w4],[1,2,3,4,5,6,7,9,11,12,14,16,17,42,46,86]),([w0,w2,0xcfcfcf00cfcfcf00,w1,w3,w4],[1,2,3,5,6,9,11,12,13,15,87]),([w9,w42,w0,w2,w3,w4],[1,2,3,4,5,6,11,12,14,15,16,24]),([w41,w42,w0,w2,w3,w4],[1,2,3,4,5,6,8,9,10,13,15,24,87,90,102]),([w9,w8,w0,w2,w1,w4],[1,2,3,5,6,7,8,12,13,14,16,20,24,86]),([0x33ff330033ff3300,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,86,88,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x11_ok : K true s27_T s27_t 4 s27_D4 s27_G5x11 = true := by decide +kernel
noncomputable def s27_G5x12 : List StP := [([w0,w2,w84,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,24,86,87,88,91,0]),([w9,w60,w0,w2,w1,w4],[1,2,4,5,6,7,8,9,11,12,16,17,28,86,0]),([w9,w8,w0,w1,w18,w4],[2,3,4,5,6,8,10,12,14,16,19,20,0]),([w9,w0,w2,w38,w18,w4],[4,5,6,7,8,10,12,14,16,19,86,0]),([w9,w0,w2,w38,w3,w4],[1,2,4,5,6,7,8,10,11,12,14,44,0]),([w9,w151,w0,w2,w18,w4],[1,2,3,4,5,6,8,12,13,14,15,16,19]),([w9,w0,w2,w1,w18,w4],[1,2,3,4,5,6,8,12,14,15,16,19,86]),([0xccffcc00ccffcc,w0,w2,w1,w3,w4],[1,2,4,5,7,8,9,10,11,16]),([w0,w2,w1,w3,w145,w4],[1,2,4,5,7,8,9,11,12,13,15,16,20,38]),([w9,w26,w8,w0,w1,w4],[1,2,4,5,6,7,9,11,12,14,16,21]),([w9,w53,w0,w2,w1,w4],[1,2,3,4,5,6,7,11,12,14,16,17,24,27,0]),([w12,w0,w2,w1,w47,w10],[1,2,3,4,5,6,8,9,12,13,15,23,0]),([w9,0xffff0000ffff00,w0,w2,w1,w3],[1,2,3,4,5,6,9,11,12,14,24,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x12_ok : K true s27_T s27_t 4 s27_D4 s27_G5x12 = true := by decide +kernel
noncomputable def s27_G5x13 : List StP := [([w110,w23,w0,w1,w3,w4],[1,2,4,6,8,9,10,11,14,16,17,34,96]),([w62,w7,w0,w2,w3,w4],[1,2,4,5,6,7,8,9,10,11,89,0]),([w77,w7,w0,w2,w3,w4],[1,2,3,4,6,8,9,10,11,13,15,16,20,86]),([w62,w22,w0,w2,w3,w4],[1,2,4,6,7,8,9,10,11,28]),([w77,w22,w0,w2,w3,w4],[1,2,3,4,6,8,9,10,11,14,15,16,20,86]),([w77,w6,w0,w2,w1,w4],[1,2,3,4,6,7,8,9,10,11,13,15,16,30,0]),([w62,w19,w0,w2,w1,w3],[1,2,4,6,7,8,9,10,16,19,35,0]),([w62,w0,w13,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,19,24,90]),([w0,w13,w150,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,15,16,86,87]),([w62,w8,w0,w1,w3,w4],[1,2,3,5,6,7,8,9,10,11,13,20,91]),([w0,w2,w38,w3,0xffcc0000ffcc0000,w4],[1,2,5,6,7,8,9,10,11,13,21,38,91]),([w62,w0,w2,w38,w3,w4],[1,2,4,6,7,8,9,10,11]),([w62,w151,w0,w2,w3,w4],[1,5,6,7,8,9,10,11,13,15,21,86,91]),([w62,w0,w2,w1,w3,w4],[1,2,4,6,7,8,9,10,11]),([w0,w51,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,11,12,13,87,99,0]),([w9,w0,w2,w1,w96,w4],[2,3,4,5,6,7,8,9,12,15,17,19,44,86]),([0xfccc0000fccc,w0,w2,w1,w3,w4],[1,2,4,6,7,8,9,10,19])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x13_ok : K true s27_T s27_t 4 s27_D4 s27_G5x13 = true := by decide +kernel
noncomputable def s27_G5x14 : List StP := [([w94,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,9,10,11,25,27,0]),([w8,w23,w0,w1,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,14,15,17,0]),([w76,w0,w2,w1,w4,w10],[1,2,3,4,5,6,8,9,10,11,14,15,86,0]),([0xff220000ff22,w0,w2,w1,w3,w4],[2,4,6,8,10,12,14,15,19,20]),([w16,w8,w0,w1,w4,w10],[1,2,3,4,5,6,7,9,10,13,15,19,20,0]),([w49,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,8,9,12,13,15,18,25,36]),([w7,w0,w2,w56,w4,w10],[1,2,3,4,5,6,8,10,12,13,14,15,25,86,87,126,0]),([w7,w0,w2,w3,w4,0xffffffa0ffffffa0],[1,2,3,4,5,6,7,11,13,14,15,16,86,87,89,92]),([w49,w7,w0,w2,w4,w10],[1,2,3,4,5,6,7,8,9,12,13,15,25,36,116,0]),([w9,w7,w19,w2,w3],[2,3,5,6,7,8,9,10,11,12,13,86,92,101,0]),([w7,w0,w2,w18,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,13,17,38,86,92,112,0]),([w8,w7,w0,w2,w4,w10],[1,2,3,4,5,6,7,9,10,11,13,15,17,20,86,110,0]),([w9,w7,w61,w2,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,13,24,86,89]),([w22,w0,w2,w18,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,28,38,86,92]),([w22,w8,w0,w2,w4,w10],[1,2,3,4,5,6,7,9,10,11,15,20,27,86,0]),([w0,w2,w32,w1,w4,w10],[1,2,3,4,5,6,7,8,9,10,32,38,86,89,92]),([w9,w6,w0,w2,w1,w25],[1,2,3,4,5,6,7,9,12,13,24,30,32,89]),([w9,w0,w2,w1,w3,w25],[1,2,3,5,6,7,8,9,11,12,13,24,35,88,89]),([w9,w6,w61,w2,w1,w4],[2,3,4,6,8,9,10,11,12,14,30]),([w0,w2,w107,w1,w4,w10],[1,2,3,5,6,7,9,10,11,13,15,20,27,86,0]),([w37,w9,w0,w2,w1,w18],[1,2,3,4,5,7,8,9,15,16,17,19,29,86]),([w37,w9,w8,w0,w2,w1],[1,2,3,5,7,8,9,10,13,16,17,20,24,27,86]),([w138,w0,w2,w1,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x14_ok : K true s27_T s27_t 4 s27_D4 s27_G5x14 = true := by decide +kernel
noncomputable def s27_G5x15 : List StP := [([w8,w0,w39,w1,w4,w10],[1,2,3,4,5,6,7,9,11,12,15,17,18,19,41]),([w0,w2,w106,w1,w4,w10],[1,2,3,4,5,6,7,8,9,12,13,15,18,25,36]),([w30,w8,w0,w1,w4,w10],[1,2,3,4,5,6,7,9,11,12,15,17,18,27,42,46,86,0]),([w42,w0,w2,w63,w3,w4],[1,2,3,4,5,6,8,9,10,13,15,25]),([w42,w0,w2,w3,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,25]),([w8,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,8,9,10,15,20,27,86,0]),([w0,w13,w1,w63,w18,w4],[1,2,3,4,5,6,7,8,9,10,16,20,29,0]),([w60,w0,w2,w1,w4,w10],[1,2,4,5,6,7,8,9,10,11,17,28,55,86,92]),([w0,w2,w38,w63,w3,w4],[1,2,5,6,7,8,9,10,11,13,25,0]),([w0,w2,w1,w145,w18,w4],[1,2,4,5,8,9,12,15,16,19,20,0]),([w53,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,10,11,14,17,27,38,0]),([w8,w0,w2,w84,w1,w4],[1,2,3,4,5,6,7,9,10,15,17,20,27,91,0]),([w9,w52,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,11,12,24,86,89,91,0]),([0x303030f0303030f0,w0,w2,w3,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x15_ok : K true s27_T s27_t 4 s27_D4 s27_G5x15 = true := by decide +kernel
noncomputable def s27_G5x16 : List StP := [([w22,w0,w2,w3,w4,0xffffffccffffffcc],[1,2,3,4,5,6,7,8,9,11,15,16,86,89,95,0]),([w22,w110,w0,w2,w3,w4],[1,2,3,4,5,6,7,10,11,14,29,31,99]),([w37,w62,w0,w2,w1,w3],[1,2,4,5,6,8,9,10,17,29,32,39,88]),([w125,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,45,0]),([0x88aa000088aa,w0,w2,w1,w3,w21],[1,2,3,4,5,6,8,9,12,17,29,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x16_ok : K true s27_T s27_t 4 s27_D4 s27_G5x16 = true := by decide +kernel
noncomputable def s27_G5x17 : List StP := [([0x2a2a00002a2a,w0,w2,w1,w3,w4],[2,4,5,7,8,9,10,12,14,15,19,32]),([0xaaaa8080aaaa8080,w0,w2,w1,w3,w4],[2,4,5,6,7,8,10,12,14,19,35,87,104]),([w8,w0,w2,w48,0xfcfff0f0fcfff0f0,w3],[1,3,5,6,7,9,11,12,14,15,18,20,99,0]),([w12,w0,w2,w1,w3,w185],[1,2,3,4,5,8,9,10,18,23,31,88])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x17_ok : K true s27_T s27_t 4 s27_D4 s27_G5x17 = true := by decide +kernel
noncomputable def s27_G5x18 : List StP := [([w0,w2,w1,w3,w4,0xffff44ccffff44cc],[1,2,5,7,8,10,12,13,14,15,32]),([w0,0xcccc8800cccc8800,w2,w1,w3,w25],[1,2,3,5,6,7,8,9,11,12,13,33,89,106,110,0]),([w0,w2,w1,w3,w25,0xffffeeccffffeecc],[1,2,3,4,5,6,7,8,9,12,33,89,106,0]),([0x3f0000003f00,w0,w2,w1,w3,w4],[1,3,4,6,11,12,14,15,18,22]),([w182,w0,w1,w3,w4,w20],[2,3,4,6,8,10,12,14,15,16,47]),([w0,w2,w48,w1,w3,w21],[1,2,3,4,6,7,8,9,11,12,13,15,20,86,87,88,99,0]),([w12,w8,w0,w1,w3,w21],[1,2,3,4,5,6,7,9,12,14,20,86,0]),([w98,w8,w0,w2,w1,w21],[1,3,4,5,6,7,8,9,12,14,15,16,17,20,0]),([w12,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,31]),([w98,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,15,87,96,99,0]),([w12,w8,w0,w48,w1,w3],[1,3,4,5,6,7,8,9,11,12,14,15,20,22,0]),([w12,w83,w0,w1,w3,w4],[1,3,5,7,8,9,10,11,13,43,86,90,0]),([w12,0xffcccc00ffcccc,w0,w2,w1,w3],[1,4,5,6,8,9,12,13,15,23,33,88]),([w0,w1,0xfc00cc00fc00cc00,w112,w3,w4],[1,2,3,4,5,7,8,12,16,18,21,29,86,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x18_ok : K true s27_T s27_t 4 s27_D4 s27_G5x18 = true := by decide +kernel
noncomputable def s27_G5x19 : List StP := [([w164,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,10]),([w164,w7,w0,w2,w3,w4],[1,2,3,4,6,7,8,9,10,13,22,86,89,0]),([0xeecc0000eecc,w0,w2,w1,w3,w4],[1,2,4,6,7,8,9,10,32]),([0x44cc000044cc,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,8,9,12,31]),([0x3333220033332200,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,8,9,12,31]),([0x55ff44cc55ff44cc,w0,w2,w1,w3,w4],[1,3,5,6,8,10,14,15,16,23,26,32,86,88]),([0xaa00eeccaa00eecc,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,17,32,86,87,89,92,0]),([w0,w2,w1,w3,w4,0xffff3f00ffff3f00],[1,2,3,4,5,7,8,9,10]),([w0,w13,w1,w3,w4,w130],[2,4,6,7,8,10,11,12,14,15,41]),([w8,w0,w1,w3,w4,w130],[2,4,6,7,8,10,11,12,14,17,18,41,0]),([w9,w0,w2,w1,w3,w130],[2,4,5,7,8,10,11,12,14,18,24,41,86,87,0]),([w0,w2,w1,0xff00c000ff00c000,w3,w4],[1,2,3,5,8,10,13,18,28]),([w0,0xc0c0ffc0c0c0ffc0,w2,w1,w3,w4],[2,4,5,7,8,9,10,12,18,19]),([w8,w78,w0,w2,w48,w1],[1,3,5,6,7,11,12,13,14,15,16,20,0]),([w9,w0,w2,0xf0f030f0f0f030f0,w3,w4],[1,2,3,4,5,6,8,10,11,12,14,15,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x19_ok : K true s27_T s27_t 4 s27_D4 s27_G5x19 = true := by decide +kernel
noncomputable def s27_G5x20 : List StP := [([w0,w2,w1,w3,w4,0xffff5f00ffff5f00],[1,2,3,4,5,8,9,10,13,15]),([w0,w2,w1,w167,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,87]),([w168,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,12,22,87]),([w0,w2,w55,w3,w4,w72],[1,2,3,4,5,6,7,10,11,13,45,48,86,87,92,114]),([w7,w0,w2,w3,w4,0xffff5f00ffff5f00],[1,2,3,4,5,6,8,9,10,13,15,86,89,127]),([w49,w0,w2,w3,w4,w72],[1,2,3,4,5,6,8,10,11,13,15,36,45,62,86,111,0]),([w7,w19,w2,w3,w72],[2,3,5,6,7,8,9,10,11,13,15,16,45,86,92,95,0]),([w7,w0,w2,w167,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,87,0]),([w7,w169,w0,w2,w3,w4],[1,2,3,4,5,8,13,14,15,16,86,89,0]),([w6,w0,w2,w1,w3,0xffffa000ffffa000],[1,2,3,4,5,6,7,8,9,10,13,30,86,89]),([w0,w2,w1,0xf0fc00ccf0fc00cc,w3,w4],[1,2,3,4,6,7,8,11,12,16,20,29,48,86,88]),([w26,w113,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,12,13,16,20]),([w9,w0,w2,w1,w3,w185],[1,2,3,4,5,9,10,14,17,18,19,24,62,88])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x20_ok : K true s27_T s27_t 4 s27_D4 s27_G5x20 = true := by decide +kernel
noncomputable def s27_G5x21 : List StP := [([w133,w23,w0,w1,w3,w4],[1,2,4,5,9,12,14,15,16,17,32,96]),([w0,w2,w1,w3,w4,w176],[1,2,4,6,7,8,9,10,11]),([w0,w2,w1,w3,w176],[1,2,3,4,5,6,7,8,9,11,12,13,87,96]),([w0,w2,w1,0xff002200ff002200,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,88]),([w7,w95,w2,w1,w3,w4],[1,4,5,6,8,9,15,17,19,49,51,86]),([w133,w22,w0,w2,w3,w4],[1,2,3,4,5,7,11,12,14,15,16,29,99]),([w6,w0,w2,w1,w3,w176],[1,2,3,4,5,6,7,8,9,12,13,30,86,89]),([w6,w71,w2,w1,w3,w4],[1,2,4,7,8,12,14,16,18,19,30,35,88,0]),([w28,w95,w2,w1,w3,w4],[1,2,5,6,7,8,9,10,11,13,37,49,90,92]),([w0,0xbb003300bb003300,w2,w1,w3,w4],[1,2,3,5,6,8,10,14,26,86,88]),([w8,0x4444cccc4444cccc,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,20,27,86]),([w173,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,92]),([w0,w2,w1,w3,w4,0xffff88aaffff88aa],[2,3,4,6,7,8,10,11,12,14]),([w8,w71,w0,w1,w3,w4],[1,2,4,6,7,8,10,12,14,16,17,19,87]),([w8,w0,w1,w4,w20,w10],[1,2,3,4,6,7,9,10,12,14,15,16,20,43,86,0]),([w8,w95,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,17,19,20,0]),([w8,w0,w68,w1,w3,w4],[1,2,3,4,6,7,8,9,10,11,16,20,27,54,0]),([w113,w0,0xc0cc00ccc0cc00cc,w2,w1,w4],[1,2,3,4,5,6,7,8,9,12,13,16,20])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x21_ok : K true s27_T s27_t 4 s27_D4 s27_G5x21 = true := by decide +kernel
noncomputable def s27_G5x22 : List StP := [([w0,w2,w1,w3,w4,w174],[1,2,4,6,7,8,9,10,11]),([w0,w2,w1,w3,w174],[1,2,3,4,5,6,7,8,9,10,11,13,92]),([w0,w13,w1,w3,w4,w105],[2,4,6,7,8,10,12,14,15,19]),([w8,w0,w1,w3,w4,w105],[2,4,6,7,8,10,12,14,16,17,19,0]),([w12,w23,w0,w1,w3,w10],[1,2,4,5,6,7,8,9,12,14,25,31,34,86,96,0]),([w8,w0,w1,w3,w4,w143],[1,2,3,5,6,7,8,9,10,13,19,20,0]),([w12,w16,w0,w1,w3,w10],[1,2,3,4,5,6,7,8,9,12,13,25,31,88,0]),([w12,w7,w0,w2,w3,w10],[1,2,3,4,5,6,7,8,9,12,13,25,31,87,89,0]),([w22,w8,w0,w2,w48,w3],[1,3,4,5,6,7,9,11,12,14,15,16,20,99]),([w12,w22,w0,w2,w3,w10],[1,2,3,4,5,6,7,8,9,12,14,25,31,99,0]),([w6,w0,w2,w1,w3,w174],[1,2,3,4,5,6,7,8,9,10,13,30,86,89]),([w6,w0,w2,w1,w69,w4],[1,3,4,5,6,7,8,9,10,13,15,30,38,88]),([w12,w6,w0,w2,w1,w10],[1,2,3,4,6,7,8,9,12,13,15,22,0]),([w28,w0,w2,w1,w69,w4],[1,2,3,4,5,6,8,10,13,14]),([w12,w28,w0,w2,w1,w10],[1,2,3,4,6,7,8,12,13,14,22,89,0]),([w0,0xbbaa3300bbaa3300,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,27,88,0]),([w98,w41,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,11,12,15,16,18,29,89,0]),([w12,w0,w13,w1,w3,w10],[1,3,6,8,9,12,13,15,86,0]),([w0,w13,w1,w3,0xffccccccffcccccc,w4],[3,5,6,7,8,10,11,12,13,15,21,28,86]),([w12,w0,w2,w1,w18,w10],[1,2,4,5,9,11,12,23,86,0]),([w12,w8,w0,w2,w1,w10],[1,3,4,5,8,9,12,14,15,23,0]),([w12,w8,w0,w1,w3,w10],[1,2,3,4,6,7,9,11,12,14,0]),([w12,w8,w0,w1,w4,w10],[1,2,3,4,5,6,7,9,10,11,15,20,27,38,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x22_ok : K true s27_T s27_t 4 s27_D4 s27_G5x22 = true := by decide +kernel
noncomputable def s27_G5x23 : List StP := [([w12,w0,w2,w1,w3,w10],[1,2,3,4,5,6,7,8,9,12,13,25,31,88,0]),([w12,w77,w0,w2,w1,w3],[1,2,4,5,8,11,12,15,16,18,29,80,88]),([w41,w0,w2,w1,w47,w3],[1,3,4,5,8,12,15,16,25,29,88]),([w9,w0,w2,w1,w47,w4],[1,2,3,4,5,7,8,9,10,12,14,20,24,25,88]),([w12,w110,w0,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,31])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x23_ok : K true s27_T s27_t 4 s27_D4 s27_G5x23 = true := by decide +kernel
noncomputable def s27_G5x24 : List StP := [([w0,w2,w1,0xff008800ff008800,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,90]),([w98,w0,w2,w1,w3,w10],[1,3,4,6,8,9,11,12,13,15,18,25,88,89]),([w12,w41,w0,w13,w1,w3],[1,2,3,5,6,7,8,12,13,16,22,28,86,0]),([w12,w9,w8,w0,w1,w4],[1,2,3,4,5,7,9,10,11,12,14,16,20,24,86,0]),([w12,w41,w8,w0,w1,w3],[1,3,4,5,6,9,11,12,14,15,16,22,0]),([w78,w0,w2,w1,w3,w10],[1,2,3,4,9,11,12,14,44,88]),([w12,w0,w2,w1,w96,w10],[1,2,4,5,8,9,11,12,23,25,86,0]),([w12,w0,w2,w1,w3,0xff33ff00ff33ff00],[1,3,4,7,8,9,12,13,16,18,31]),([w12,w0,w111,w1,w3,w10],[1,2,3,6,8,9,12,13,15,31,86,0]),([w184,w0,w2,w1,w3,w10],[1,2,3,4,5,7,9,12,16,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x24_ok : K true s27_T s27_t 4 s27_D4 s27_G5x24 = true := by decide +kernel
noncomputable def s27_G5x25 : List StP := [([w0,w2,w1,w3,w4,0xffff7700ffff7700],[1,2,3,4,5,8,9,10,13,17]),([w12,w94,w0,w1,w3,w4],[1,2,3,4,5,6,8,10,11,14,17,86,0]),([w12,w76,w0,w1,w3,w4],[1,2,3,5,6,7,8,9,10,11,13,14,32,86,0]),([w12,w0,w55,w1,w3,w4],[1,2,3,4,5,6,7,8,9,11,12,22,87]),([w12,w7,w0,w55,w3,w4],[1,2,3,4,5,6,7,9,11,12,13,15,22,87,0]),([w12,w8,w7,w0,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,20,86,0]),([w12,w22,w8,w0,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,20,27,86,0]),([w12,w0,w107,w1,w3,w4],[1,2,3,5,6,7,8,9,10,11,13,20,27,86,0]),([w0,w2,w1,w3,0xff55cc44ff55cc44,w4],[1,3,5,6,7,8,10,13,14,15]),([0xaaccee00aaccee,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,14,88,91,0]),([w12,w8,w19,w0,w1,w3],[1,2,3,4,5,6,7,8,9,10,11,14,16,86,0]),([w0,w2,w1,w3,w108,w10],[1,2,3,4,5,6,7,8,9,10,13,25,65,88,0]),([w12,w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,20,27,86,0]),([w182,w0,w2,w1,w3,w4],[1,2,3,8,11,12,13,15,16,18,20,28,47]),([w182,w0,w13,w1,w3,w4],[2,6,8,9,10,12,13,15,16,19,20,32]),([w83,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,43,86,87,88,90,0]),([w12,w0,w2,w38,w3,w4],[1,2,4,5,6,7,8,9,10,11,31]),([w12,w53,w0,w1,w3,w4],[1,3,4,5,6,7,8,10,11,14,17,27,86,0]),([w8,w0,w2,w1,w21,w10],[1,3,4,5,6,7,8,9,12,14,20,86,0]),([w0,w2,w1,w3,w21,w10],[1,2,3,4,5,6,7,8,9,12,13,25]),([w12,w0,w2,0xf000f0c0f000f0c0,w3,w4],[1,2,4,5,6,7,8,9,10,11,31]),([w12,w0,w1,w183,w3,w4],[1,2,3,4,5,6,7,8,9,12,19,22,31,41])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x25_ok : K true s27_T s27_t 4 s27_D4 s27_G5x25 = true := by decide +kernel
noncomputable def s27_G5x26 : List StP := [([0xf0ccfc00f0ccfc,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,12,22]),([w12,w0,w175,w1,w3,w4],[1,2,4,5,6,7,9,10,11,22]),([w12,w110,w0,w1,w3,w10],[1,2,3,4,5,6,7,8,9,11,12,13,0]),([0xccfc0000ccfc,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,10])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x26_ok : K true s27_T s27_t 4 s27_D4 s27_G5x26 = true := by decide +kernel
noncomputable def s27_G5x27 : List StP := [([w0,w2,w1,0xff00dd00ff00dd00,w3,w4],[1,2,3,5,6,9,10,11,13]),([0xcf000000cf00,w0,w2,w1,w3,w4],[1,2,3,5,6,7,9,11,12,13,15,16,87,89,0]),([0x3030ff303030ff30,w0,w2,w1,w3,w4],[1,2,4,5,8,11,12,14,15,16,42]),([w78,w0,w2,w1,w18,w4],[1,2,3,4,5,6,7,8,9,11,12,14,16,86,0]),([w184,w8,w0,w1,w3,w4],[1,2,3,5,7,8,10,11,14,16,20,25,26,86]),([w9,w173,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,14,24])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x27_ok : K true s27_T s27_t 4 s27_D4 s27_G5x27 = true := by decide +kernel
noncomputable def s27_G5x28 : List StP := [([w0,w2,w1,0xff007700ff007700,w3,w4],[1,2,3,5,6,9,10,11,13]),([w0,w2,w1,w3,w4,0xffffdd00ffffdd00],[1,2,3,4,5,8,9,10,13,15]),([w12,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,8,9,12,31,88]),([w179,w28,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,12,13,14,37]),([w179,w0,w2,w1,w3,w4],[1,2,3,4,6,7,8,9,10]),([w12,w0,w2,w1,w3,w129],[1,2,3,5,6,7,8,9,12,13,14,31,96,0]),([w19,w0,w2,w1,w47,w3],[1,2,3,4,5,6,7,8,9,10,14,96,0]),([w37,w0,w2,w1,w47,w3],[1,2,3,5,6,7,8,9,10,13,17,28,89]),([w0,w2,w1,w3,0xff33cc00ff33cc00,w4],[1,2,3,4,6,8,9,10,13,15,16]),([w0,w13,w97,w1,w3,w4],[1,2,3,4,5,6,7,8,10,14,19,21,32]),([w0,w2,w1,w3,0xffcc3300ffcc3300,w4],[1,2,3,4,5,6,7,8,9,10,27,86,88,0]),([w9,w8,w0,w2,w48,w1],[1,2,3,5,6,7,11,12,13,14,16,20,24,86]),([w8,w0,w51,w2,w1,w10],[1,3,6,9,11,12,13,14,15,16,18,54,0]),([w77,w0,w51,w2,w1,w3],[1,2,4,8,12,14,16,18,19,33]),([0x3333ff003333ff00,w0,w2,w1,w3,w10],[1,2,3,4,5,6,9,11,12,13,44,86]),([w9,w0,w2,w1,w69,w4],[1,2,3,5,6,8,10,12,13,14,15,24,88]),([w12,w52,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,12,16,31,45,0]),([w41,w0,w68,w2,w1,w3],[1,2,3,4,5,12,15,16,29,44])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x28_ok : K true s27_T s27_t 4 s27_D4 s27_G5x28 = true := by decide +kernel
noncomputable def s27_G5x29 : List StP := [([w166,w0,w2,w1,w3,w4],[1,2,3,5,6,7,9,11,12,13,14,15,16,86,87]),([w0,w2,w1,w3,w72,w10],[1,2,3,4,5,6,7,9,10,11,25,35,45,48,86,87]),([w169,w0,w2,w1,w3,w4],[1,2,3,5,8,12,14,15,16,26,87]),([w166,w7,w0,w2,w3,w4],[2,3,4,5,6,7,9,11,12,13,15,16,86,89,0]),([w7,w0,w2,w3,w72,w10],[1,2,3,4,5,6,7,10,11,13,25,35,48,86,87,0]),([w7,w168,w0,w2,w3,w4],[2,3,4,5,8,9,12,13,15,22,86,89,0]),([w14,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,9,10,11,22,52,86]),([0xaaa00000aaa,w0,w2,w1,w3,w4],[1,2,3,5,8,9,10,14,17,26]),([w113,w0,w13,w2,w1,w4],[1,2,3,5,6,7,8,12,13,21,28,86,87,88]),([w0,w2,0xf000fcccf000fccc,w1,w3,w4],[1,2,4,7,8,9,12,18,19,22,87]),([0xaaaaa000aaaaa000,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,45,87,104]),([0xc00cc000c00cc00,w113,w0,w2,w1,w4],[1,2,3,5,6,7,8,12,13,21,28,86,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x29_ok : K true s27_T s27_t 4 s27_D4 s27_G5x29 = true := by decide +kernel
noncomputable def s27_G5x30 : List StP := [([w23,w0,w2,w1,w3,w21],[1,2,3,4,5,9,12,14,16,17,18,72,88]),([w8,w23,w0,w1,w3,w21],[1,2,4,6,7,8,9,11,12,14,16,17]),([w23,w0,w1,w3,w4,w21],[1,2,3,4,6,7,8,9,10,11,14,34]),([w23,w0,w1,w3,w21],[1,2,3,4,7,8,9,12,14,16,17,19,88,96,0]),([w16,w0,w1,w3,w4,w21],[1,2,3,4,6,7,8,9,10,13]),([w16,w0,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,87,88,96]),([w7,w0,w2,w3,w4,w21],[1,2,3,4,6,7,8,9,10,13,89,96,0]),([w7,w0,w2,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,87,96,99,0]),([w22,w8,w0,w2,w3,w21],[1,2,3,4,5,6,7,8,9,12,14,20,86]),([w22,w0,w2,w3,w4,w21],[1,2,3,4,6,7,8,9,10,28]),([w22,w0,w2,w3,w21],[1,2,3,4,5,6,7,8,9,12,14,16,87,96]),([w6,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,30,89]),([w28,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,12,13,14,57]),([w0,w2,0xee00cc00ee00cc00,w1,w3,w4],[1,2,3,5,6,8,10,13,28]),([w19,w0,w2,w1,w3,w21],[1,2,3,4,5,7,8,9,10,14,0]),([w37,w0,w2,w1,w3,w108],[1,2,4,5,6,8,9,10,17,29,32,39,88]),([w37,w0,w2,w1,w3,w21],[1,2,3,4,5,6,8,9,10,17,29,39,88]),([w0,w13,w1,w3,w4,w108],[1,2,3,6,7,8,9,10,11,13,15,86,91]),([w8,w0,w1,w3,w4,w108],[1,2,3,5,6,7,8,9,10,11,13,42,0]),([w0,w13,w2,w1,w3,w21],[1,2,3,5,6,7,8,12,13,21,28,87,99]),([w0,w2,w1,w3,w4,w21],[1,2,3,4,6,7,8,9,10]),([w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,87,88,96,99]),([w0,w2,w1,w63,w3,w54],[1,2,3,4,8,9,10,13,15,25,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x30_ok : K true s27_T s27_t 4 s27_D4 s27_G5x30 = true := by decide +kernel
noncomputable def s27_G5x31 : List StP := [([w26,w0,w2,w1,w3,w21],[1,2,3,4,5,7,8,9,12,13,16,18,20]),([w26,w8,w0,w1,w3,w21],[1,2,7,9,11,12,13,14,16,18,0]),([w53,w0,w2,w1,w3,w21],[1,3,4,5,6,7,8,12,14,17,20,87,88,96]),([w9,w8,w0,w97,w1,w4],[2,3,4,5,6,10,12,14,16,19,20]),([w12,w0,w150,w1,w3],[1,3,4,5,7,8,9,12,14,15,16,17,18,86,87,88,89])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x31_ok : K true s27_T s27_t 4 s27_D4 s27_G5x31 = true := by decide +kernel
noncomputable def s27_G5x32 : List StP := [([w0,w2,w1,w3,w105,w10],[1,2,4,6,7,8,11,12,14,16,25,33,45,90,0]),([w0,w2,w1,w3,w143,w10],[1,2,3,4,5,6,7,8,9,12,13,25,31,88,0]),([w8,w0,w2,w48,w1,w10],[1,2,3,4,5,6,7,9,11,12,14,15,18,20,0]),([w0,w2,w1,w69,w4,w10],[1,2,3,4,5,6,7,8,9,10,13,38])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x32_ok : K true s27_T s27_t 4 s27_D4 s27_G5x32 = true := by decide +kernel
noncomputable def s27_G5x33 : List StP := [([0x770000007700,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,10,11,12,14,17]),([w23,w0,w1,w47,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,25,96]),([0x8888ff888888ff88,w0,w2,w1,w3,w4],[1,2,3,4,5,10,11,14,16,17,34,90]),([w16,w0,w1,w47,w3,w4],[1,2,3,4,5,7,8,9,10,11,13,25,88]),([w7,w71,w2,w3,w4],[1,2,4,6,7,8,10,11,12,13,15,16,86,87,0]),([w7,w95,w2,w3,w4],[2,4,5,6,7,8,9,10,11,13,15,86,92,0]),([w7,w0,w2,w47,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,87,0]),([w22,w0,w2,w47,w3,w4],[1,2,3,4,5,6,7,8,9,10,25,27,99]),([w0,w13,0xeeeecccceeeecccc,w1,w3,w4],[2,3,5,6,7,8,9,10,11,12,13,14,15,16,86]),([w0,w2,0xeeaacc00eeaacc00,w1,w3,w4],[1,2,3,5,6,8,9,10,13,14,15,86]),([w0,w2,w1,0xff003000ff003000,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,88]),([w9,w0,w2,w1,w3,w54],[1,2,3,5,6,8,10,12,14,15,24,26,43,88]),([w0,w2,w1,w47,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,25,88]),([w0,w51,w2,w1,w18,w10],[1,2,3,4,5,6,8,11,12,16,18,23,29,86,0]),([w9,w8,w0,w1,w4,w20],[1,2,3,4,5,6,7,10,12,14,16,20,86]),([w12,w8,w0,w1,w10],[1,2,3,4,6,7,9,11,12,14,15,22,86,0]),([w78,w0,w2,w1,w10],[1,2,3,4,5,7,9,11,12,14,16,18,86,89]),([w0,w68,w2,w1,w3,w10],[1,2,3,4,5,6,9,11,12,13,15,16,54,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x33_ok : K true s27_T s27_t 4 s27_D4 s27_G5x33 = true := by decide +kernel
noncomputable def s27_G5x34 : List StP := [([0x888800008888,w8,w0,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,14,16,17,32]),([0x222200002222,w0,w13,w1,w3,w4],[2,5,7,8,9,10,12,13,14,15,19,32]),([w12,w7,w19,w2,w3],[2,3,5,6,7,8,9,10,13,15,16,86,92,0]),([w0,w2,w1,w3,w25,w20],[1,2,3,4,5,6,7,8,9,12,33,35,38,89,90,0]),([0xaa002200aa002200,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,17,86,88]),([0x22aa000022aa,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,10,15,29,39]),([w37,w12,w8,w0,w1,w3],[1,2,3,4,5,6,7,8,9,10,11,17,27,89]),([w42,0x33ff000033ff0000,w0,w2,w3,w4],[1,2,3,4,5,6,8,9,10,23,47,90]),([0xaaaa8800aaaa8800,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,35,90,0]),([w71,w0,w13,w1,w3,w4],[2,4,6,7,8,10,12,14,15,16,19,0]),([w0,w51,w2,w38,w3,w4],[1,2,4,5,6,7,8,9,10,11,13,33,87,91,103,0]),([w9,w8,w0,w2,w1,w21],[1,2,3,4,5,6,7,8,9,12,14,16,20,24,0]),([w9,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,14,24,47,88,0]),([w41,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,12,13,15,87,88,99,0]),([w8,w78,w0,w2,w1,w4],[1,2,3,5,6,7,10,11,13,14,16,20,86,0]),([w8,w83,w0,w1,w3,w4],[1,3,4,5,6,7,8,9,10,11,20,27,87,90,0]),([w9,w8,w0,w68,w1,w4],[1,2,4,5,7,8,9,11,12,14,16,54]),([0xaa88aa00aa88aa,w0,w2,w1,w3,w4],[1,3,4,5,6,7,10,11,13,14,17]),([w0,w2,w1,w47,w3,w10],[1,2,3,4,7,8,9,12,13,0]),([w0,w2,w1,w47,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,25])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x34_ok : K true s27_T s27_t 4 s27_D4 s27_G5x34 = true := by decide +kernel
noncomputable def s27_G5x35 : List StP := [([w23,w0,w1,w3,w4,w54],[2,3,4,5,8,9,10,12,14,15]),([w16,w0,w1,w3,w4,w54],[1,2,3,4,5,8,9,10,13,15]),([w7,w0,w2,w3,w4,w54],[1,2,3,4,5,6,8,9,10,13,15,89,92,0]),([w22,w0,w2,w3,w4,w54],[1,2,3,4,5,8,9,10,15,27]),([w6,w0,w2,w1,w4,w54],[1,2,3,4,5,8,9,10,13,15]),([w179,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,12,13,87,88,96]),([w28,w0,w2,w1,w4,w54],[1,2,3,4,5,8,10,13,14,15]),([w0,w2,w1,w3,w4,0xffffcf00ffffcf00],[1,2,3,4,5,8,9,10,13,15]),([w0,w2,w131,w3,w4,w54],[1,2,3,4,5,6,9,10,13,15,19,21,86,90]),([w42,w0,w2,w3,w4,w54],[1,2,3,4,5,8,9,10,13,15]),([w8,w0,w2,w1,w4,w54],[1,2,3,4,5,6,7,8,9,10,15,20,27,90]),([w0,w2,w1,w18,w4,w54],[1,2,3,4,5,6,7,8,9,10,15,43,90]),([w0,w2,w1,w3,w4,w54],[1,2,3,4,5,8,9,10,13,15]),([w0,w2,w1,w63,w3,w21],[1,2,3,4,6,7,8,9,10,13,38]),([w0,w111,w1,w3,w4,w20],[2,5,6,7,8,10,11,12,14,15,26,33,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x35_ok : K true s27_T s27_t 4 s27_D4 s27_G5x35 = true := by decide +kernel
noncomputable def s27_G5x36 : List StP := [([w109,w0,w1,w3,w4,w20],[2,4,5,6,8,10,12,13,14,15,17,32,86]),([w94,w0,w1,w3,w4,w20],[1,2,3,4,5,6,10,11,14,16]),([w8,w23,w0,w48,w1,w3],[1,4,7,9,12,14,15,16,17,18,32,96]),([w23,w0,w1,w69,w3,w4],[1,2,3,4,5,6,8,9,10,27]),([w0,0xdd00dd00dd00dd00,w1,w3,w4,w20],[1,2,3,5,7,8,9,11,12,13,16,18,86]),([w16,w0,w1,w69,w3,w4],[1,2,3,4,5,6,8,9,10,13]),([w7,w0,w13,w3,w4,w20],[2,3,4,5,6,7,8,9,10,11,12,13,15,16,0]),([w7,w0,w2,w69,w3,w4],[1,2,3,4,5,6,8,9,10,13]),([w22,w0,w13,w3,w4,w20],[2,4,5,6,7,8,9,10,11,12,14,15,16,29,86]),([w22,w8,w0,w3,w4,w20],[1,2,3,4,5,6,7,8,9,12,14,16,20,43,86]),([w22,w0,w2,w69,w3,w4],[1,2,3,4,5,6,8,10,28,29]),([w22,w0,w2,w97,w3,w4],[1,2,3,4,5,6,7,9,10,28]),([w6,w0,w13,w1,w4,w20],[2,3,4,5,7,8,9,10,11,12,13,15,0]),([0xaa008800aa008800,w0,w2,w1,w3,w4],[1,2,3,5,6,8,10,13,14,26,86,90]),([w0,w2,w1,w3,w4,0xffffcc44ffffcc44],[1,2,3,5,8,10,14,15,26]),([w0,w148,w1,w3,w4,w20],[5,6,8,10,11,12,13,14,15,16,23,86]),([0xaa000000aa,w12,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,12,15,29,31,39,88]),([w28,w0,w13,w1,w4,w20],[2,4,5,7,8,10,11,12,13,14,15,17]),([0x8a8a00008a8a,w0,w2,w1,w3,w4],[1,2,4,5,6,9,10,11,14,16,17,32]),([0x88aa000088aa,w0,w2,w1,w3,w4],[1,2,3,5,8,9,10,14,17,26]),([0xaaaa2020aaaa2020,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,104]),([w128,w0,w1,w3,w4,w20],[1,2,3,4,5,7,8,11,13,16,18,29,86])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x36_ok : K true s27_T s27_t 4 s27_D4 s27_G5x36 = true := by decide +kernel
noncomputable def s27_G5x37 : List StP := [([w0,w13,w131,w3,w4,w20],[2,4,5,6,7,8,10,12,13,14,15,16,19]),([w42,w0,w13,w3,w4,w20],[2,4,5,6,10,11,12,13,14,15,16,17,86]),([w0,w13,w2,w48,w1,w3],[1,3,5,6,7,11,12,13,15,28,86,87,88]),([w0,w13,w1,w3,w4,w20],[2,4,5,6,7,8,10,11,12,13,14,15,16,86]),([w0,w2,w1,w69,w3,w4],[1,2,3,5,6,8,10,13,28]),([w0,w2,w1,0xfcf0cc00fcf0cc00,w3,w4],[1,2,3,4,6,7,8,10,12,18,21,22,29,86,88]),([w0,w13,w1,w112,w3,w4],[1,2,3,4,6,7,8,12,18,21,22,29,86,87]),([w26,w0,w2,w48,w1,w3],[1,3,4,5,7,9,11,12,13,15,16,18,20]),([w26,w8,w0,w48,w1,w3],[1,7,8,9,12,13,14,15,16,18,0]),([w26,w0,w1,w112,w3,w4],[1,2,3,4,7,8,9,11,12,13,16,18,20]),([w53,w0,w2,w48,w1,w3],[1,3,4,5,6,7,11,12,14,17,87]),([w53,w0,w1,w3,w4,w20],[1,3,4,5,6,7,10,11,14,16,17,87]),([w125,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,19,45,88,0]),([0xaaaa88aaaaaa88aa,w0,w2,w1,w3,w4],[2,3,4,5,6,7,10,11,12,14,87]),([0x5500770055007700,w0,w2,w1,w3,w4],[1,3,4,5,6,7,11,12,14]),([0xaa22aa00aa22aa,w0,w2,w1,w3,w4],[1,3,4,5,6,7,10,11,13,15,29]),([w0,w2,w1,0xfc00cc00fc00cc00,w3,w4],[1,2,3,5,6,7,8,10,12,13,21,28,86,88]),([0xfc00cc00fc00cc,w0,w1,w112,w3,w4],[1,2,3,4,7,8,9,11,12,13,16,18,20]),([0x8888aa888888aa88,w0,w2,w1,w3,w4],[1,2,4,5,6,9,10,11,16,17,27,32])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G5x37_ok : K true s27_T s27_t 4 s27_D4 s27_G5x37 = true := by decide +kernel
noncomputable def s27_D5 : BTree StP := (BN (BN (BN (BN (BN (BN (BL ((s27_G5x0 ++ (s27_G5x1 ++ s27_G5x2)) ++ (s27_G5x3 ++ (s27_G5x4 ++ s27_G5x5)))) (BL s27_G5x6)) (BN (BL (s27_G5x7 ++ s27_G5x8)) (BL s27_G5x9))) (BN (BN (BL (s27_G5x10 ++ (s27_G5x11 ++ s27_G5x12))) (BL s27_G5x13)) (BN (BL (s27_G5x14 ++ s27_G5x15)) (BL s27_G5x16)))) (BL s27_G5x17)) (BN (BL s27_G5x18) (BL s27_G5x19))) (BN (BN (BL s27_G5x20) (BN (BN (BL s27_G5x21) (BN (BL (s27_G5x22 ++ s27_G5x23)) (BL s27_G5x24))) (BN (BN (BL (s27_G5x25 ++ s27_G5x26)) (BL s27_G5x27)) (BL s27_G5x28)))) (BN (BL s27_G5x29) (BN (BN (BN (BL (s27_G5x30 ++ s27_G5x31)) (BL s27_G5x32)) (BL s27_G5x33)) (BN (BL s27_G5x34) (BN (BL s27_G5x35) (BL (s27_G5x36 ++ s27_G5x37))))))))
theorem s27_I5 : LevelNT true s27_T 5 s27_D5 := (LN (LN (LN (LN (LN (LN (LA (LA (LL s27_B s27_W s27_I4 s27_G5x0_ok) (LA (LL s27_B s27_W s27_I4 s27_G5x1_ok) (LL s27_B s27_W s27_I4 s27_G5x2_ok))) (LA (LL s27_B s27_W s27_I4 s27_G5x3_ok) (LA (LL s27_B s27_W s27_I4 s27_G5x4_ok) (LL s27_B s27_W s27_I4 s27_G5x5_ok)))) (LL s27_B s27_W s27_I4 s27_G5x6_ok)) (LN (LA (LL s27_B s27_W s27_I4 s27_G5x7_ok) (LL s27_B s27_W s27_I4 s27_G5x8_ok)) (LL s27_B s27_W s27_I4 s27_G5x9_ok))) (LN (LN (LA (LL s27_B s27_W s27_I4 s27_G5x10_ok) (LA (LL s27_B s27_W s27_I4 s27_G5x11_ok) (LL s27_B s27_W s27_I4 s27_G5x12_ok))) (LL s27_B s27_W s27_I4 s27_G5x13_ok)) (LN (LA (LL s27_B s27_W s27_I4 s27_G5x14_ok) (LL s27_B s27_W s27_I4 s27_G5x15_ok)) (LL s27_B s27_W s27_I4 s27_G5x16_ok)))) (LL s27_B s27_W s27_I4 s27_G5x17_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x18_ok) (LL s27_B s27_W s27_I4 s27_G5x19_ok))) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x20_ok) (LN (LN (LL s27_B s27_W s27_I4 s27_G5x21_ok) (LN (LA (LL s27_B s27_W s27_I4 s27_G5x22_ok) (LL s27_B s27_W s27_I4 s27_G5x23_ok)) (LL s27_B s27_W s27_I4 s27_G5x24_ok))) (LN (LN (LA (LL s27_B s27_W s27_I4 s27_G5x25_ok) (LL s27_B s27_W s27_I4 s27_G5x26_ok)) (LL s27_B s27_W s27_I4 s27_G5x27_ok)) (LL s27_B s27_W s27_I4 s27_G5x28_ok)))) (LN (LL s27_B s27_W s27_I4 s27_G5x29_ok) (LN (LN (LN (LA (LL s27_B s27_W s27_I4 s27_G5x30_ok) (LL s27_B s27_W s27_I4 s27_G5x31_ok)) (LL s27_B s27_W s27_I4 s27_G5x32_ok)) (LL s27_B s27_W s27_I4 s27_G5x33_ok)) (LN (LL s27_B s27_W s27_I4 s27_G5x34_ok) (LN (LL s27_B s27_W s27_I4 s27_G5x35_ok) (LA (LL s27_B s27_W s27_I4 s27_G5x36_ok) (LL s27_B s27_W s27_I4 s27_G5x37_ok))))))))
noncomputable def s27_G6x0 : List StP := [([w16,w23,w2,w1,w3,w4],[1,2,4,5,7,9,10,11,13,14,16,17,18,19,34,49,86,88,90]),([0x7070707070707070,w23,w0,w2,w1,w3,w4],[1,2,4,5,7,8,11,12,13,14,16,17,19,34,86,87,90]),([w109,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,14,17,86,87,90,92,93,97,0]),([w23,w0,w2,w1,w3,w140,w4],[1,2,4,5,8,11,12,13,14,16,17,18,34,90,97,113,0]),([w0,w2,w1,w3,w140,w4],[1,2,3,4,5,6,8,10,13,14,17,19,21,86,87,88,89,90,91,93,105,130,0]),([0x88008800880088,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,13,14,16,17,18,19,86,87,90,91,92,0]),([w94,w23,w0,w2,w1,w3,w4],[1,2,3,4,5,9,11,12,14,16,17,18,34,90,91,97]),([w94,w0,w2,w1,w3,w4],[1,2,3,5,6,10,11,14,17,26,86,87,88,89,90,91,97,131,0]),([w30,w23,w0,w2,w1,w3,w4],[1,2,4,5,8,9,11,12,14,15,16,17,19,34,73,86,87,120]),([w23,w0,w13,w1,w3,w4],[1,2,3,4,7,9,10,11,14,15,16,18,19,21,34,89,90,91,92,94,97,0]),([w23,w0,w2,w1,w3,w18,w4],[1,2,4,5,6,7,8,9,11,12,14,16,17,34,90,97,113,0]),([w8,w23,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,12,14,16,17,42,64,88,89,90,105,0]),([w8,w23,w0,w1,w3,w4],[1,2,3,4,7,8,9,10,11,14,16,17,18,19,87,88,89,90,91,97,105,0]),([w23,w0,w2,w45,w1,w3,w4],[1,2,3,4,5,7,9,11,12,14,16,17,18,19,34,40,86,87,90,0]),([w85,w23,w0,w2,w1,w3,w4],[1,2,3,4,5,7,9,11,12,14,16,17,19,28,34,36,86,87,90,0]),([w76,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,14,17,86,87,88,92,97,0]),([w0,w2,w1,w3,0xff22ff22ff22ff22,w4],[1,2,3,5,7,8,9,10,13,14,15,16,18,19,20,86,87,88,89,90,91,92,0]),([0x22002200220022,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,14,17,19,21,86,87,88,91,93,105,0]),([w0,w2,0xdd00dd00dd00dd00,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,13,15,86,87,88,89,90,91,92,93,0]),([w16,w0,w13,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,15,19,21,88,89,90,91,92,94,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x0_ok : K true s27_T s27_t 5 s27_D5 s27_G6x0 = true := by decide +kernel
noncomputable def s27_G6x1 : List StP := [([w16,w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,13,17,19,20,61,87,88,89,91,92,97,0]),([w0,w2,w55,w1,w3,w4],[1,2,3,4,7,8,9,12,13,18,22,86,87,88,89,90,91,93,114,123,0]),([w119,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,12,14,26,46,86,87,88,89,90,92,120]),([w0,w2,w1,w3,w56,w4],[1,2,3,5,6,8,10,11,12,14,15,22,26,40,86,87,88,89,90,91,93,117,124,0]),([w49,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,11,12,13,15,36,86,87,88,89,90,91,93,111,119,0]),([w7,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,13,15,21,51,86,87,90,92,94,102,0]),([w26,w7,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,13,15,16,19,20,26,51,86,87,90,109,0]),([w7,w0,w2,w55,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,15,22,86,87,89,93,98,114,123,0]),([w119,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,10,12,13,14,15,46,86,87,89,92,0]),([w7,w0,w2,w3,w56,w4],[1,2,3,4,5,6,8,10,11,12,13,14,15,16,40,86,87,89,92,93,98,117,124,0]),([w49,w7,w0,w2,w3,w4],[1,2,3,4,5,6,8,9,11,12,13,15,36,86,87,89,92,93,98,111,119,0]),([w7,w19,w2,w3,w4],[1,2,3,4,5,6,7,8,10,13,15,86,98,104,0]),([w7,w0,w13,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,21,86,87,89,92,93,94,102,0]),([w7,w0,w2,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,11,13,17,21,86,87,89,92,93,103,105,0]),([w26,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,20,26,86,87,89,92,109,0]),([w8,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,17,20,86,87,89,92,97,100,0]),([w22,w0,w13,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,15,16,21,29,86,89,92,95,100,102,0]),([w22,w0,w2,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,11,14,16,17,21,28,86,87,89,92,95,100,103,105,0]),([w26,w22,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,15,16,20,27,86,89,92,95,103,109,0]),([w22,w8,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,16,17,20,27,86,87,89,92,95,97,100,103,0]),([w28,w6,w2,w1,w3,w4],[1,3,4,5,6,7,8,9,10,13,14,23,30,37,86,89,91,0]),([w109,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,14,30,88,89,90,97,107,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x1_ok : K true s27_T s27_t 5 s27_D5 s27_G6x1 = true := by decide +kernel
noncomputable def s27_G6x2 : List StP := [([w6,w0,w2,w32,w1,w3,w4],[1,3,4,5,6,7,8,9,10,13,17,30,88,89,90,92,107,0]),([w0,w2,w32,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,17,21,32,86,87,88,89,90,93,105,0]),([w76,w6,w0,w2,w1,w3,w4],[1,3,4,5,6,7,8,9,10,11,13,17,30,88,89,90,92,0]),([w50,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,30,88,89,90,92,0]),([w50,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,32,86,87,88,89,90,92,133,0]),([w177,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,23,30,86,87,89,107,119,0]),([w178,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,23,30,86,87,107,0]),([w6,w0,w39,w2,w1,w3,w4],[1,2,3,4,7,8,9,11,12,13,16,18,23,30,41,86,87,92,0]),([w30,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,11,12,13,23,28,30,46,86,87,88,0]),([w6,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,56,88,89,90,92,107,0]),([w6,w0,w13,w2,w1,w4],[1,2,3,4,5,6,7,8,9,10,13,15,21,23,30,88,89,92,0]),([w6,w0,w2,w1,w3,w18,w4],[1,3,4,5,6,7,8,9,10,11,13,17,30,92,107,0]),([w26,w6,w0,w2,w1,w3,w4],[1,2,3,4,7,8,9,11,12,13,16,18,42,56,91,92,105,0]),([w26,w6,w0,w2,w1,w4],[1,2,3,4,5,7,8,9,10,13,15,16,17,18,19,23,88,89,91,92,105,0]),([w8,w6,w0,w2,w1,w3,w4],[1,3,4,5,6,7,8,9,10,13,17,30,42,88,89,90,92,0]),([w6,w0,w2,w45,w1,w3,w4],[1,2,3,4,7,8,9,12,13,16,18,19,23,30,59,86,87,89,0]),([w85,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,13,23,30,63,86,87,111,0]),([w28,w0,w2,w107,w1,w3,w4],[1,3,5,6,7,8,9,10,13,14,17,37,88,89,90,91,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x2_ok : K true s27_T s27_t 5 s27_D5 s27_G6x2 = true := by decide +kernel
noncomputable def s27_G6x3 : List StP := [([w0,w2,w107,w1,w3,w4],[1,2,3,5,6,7,8,10,14,17,20,26,86,87,88,89,90,91,97,0]),([w28,w0,w148,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,37,88,90,91,92,115,0]),([w0,w148,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,86,87,88,90,91,92,93,0]),([w28,w0,w2,0xf050f050f050f050,w1,w3,w4],[1,2,3,4,7,8,12,13,14,18,19,22,23,37,86,87,91]),([w28,w0,w39,w2,w1,w3,w4],[1,2,3,4,7,8,11,12,13,18,22,23,29,37,41,86,87,90,91,92,0]),([w28,w30,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,12,13,14,23,37,46,86,87,88,91,0]),([w28,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,37,90,91,97,115,0]),([w28,w0,w13,w2,w1,w4],[1,2,3,4,5,6,7,8,10,13,14,15,17,21,23,88,89,91,92,97,0]),([w28,w26,w0,w2,w1,w4],[1,2,3,4,5,7,8,10,13,14,15,16,18,19,20,23,57,88,89,91,92,0]),([w28,w8,w0,w2,w1,w3,w4],[1,3,4,5,6,7,8,10,13,14,17,42,57,88,89,91,92,0]),([w28,w0,w2,w45,w1,w3,w4],[1,2,3,4,7,8,12,13,14,18,19,22,23,57,59,86,87,117]),([w19,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,15,21,35,86,89,90,92,0]),([w19,w0,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,11,14,21,35,86,88,89,91,0]),([w26,w19,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,14,15,20,35,86,90,0]),([w8,w19,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,20,35,86,88,0]),([w37,w0,w39,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,12,15,18,29,32,39,41,87,89,0]),([w37,w30,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,12,13,15,18,28,32,39,46,86,87,88,89,0]),([w37,w0,w13,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,15,21,28,39,86,89,90,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x3_ok : K true s27_T s27_t 5 s27_D5 s27_G6x3 = true := by decide +kernel
noncomputable def s27_G6x4 : List StP := [([w37,w0,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,17,21,29,32,39,86,88,89,0]),([w37,w26,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,15,20,26,27,32,39,86,89,90,0]),([w37,w8,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,17,20,27,39,86,88,89,0]),([w37,w0,w2,w45,w1,w3,w4],[1,2,3,4,5,6,7,8,9,12,17,18,19,29,39,40,86,87,89,0]),([w37,w85,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,12,13,17,28,36,39,86,87,89,0]),([w102,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,12,19,29,86,87,88,90,91,92,93,95,121,0]),([w0,w2,w1,w3,w181,w4],[1,2,3,4,5,6,7,8,9,10,12,13,19,59,86,87,88,89,90,91,92,93,103,0]),([w138,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,86,87,88,89,90,92,93,100,0]),([w0,w39,w13,w1,w3,w4],[1,2,3,7,8,9,10,11,12,13,15,16,18,41,86,87,90,91,92,94,102,0]),([w8,w0,w39,w1,w3,w4],[1,2,3,4,7,8,9,10,11,12,16,17,18,19,27,41,86,87,88,90,91,100,0]),([w139,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,12,14,19,22,28,86,87,88,90,91,92,93,95,113,0]),([w0,w2,w1,w3,w120,w4],[1,2,3,4,5,6,8,9,10,13,15,19,22,42,86,87,88,89,90,91,93,109,0]),([w0,w2,w106,w1,w3,w4],[1,2,3,4,5,6,8,9,11,12,13,15,36,86,87,88,89,90,93,102,0]),([w30,w0,w13,w2,w1,w3,w4],[1,2,3,5,6,7,8,12,13,15,21,28,60,86,87,88,90,109]),([w30,w0,w13,w1,w3,w4],[1,2,3,5,6,7,8,9,11,12,13,14,15,19,86,88,90,91,94,102,0]),([w26,w30,w0,w2,w1,w3,w4],[1,2,4,5,7,8,9,12,15,16,19,20,27,46,86,87,94,102]),([w30,w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,11,12,17,27,42,46,86,87,88,91,94,100,0]),([w128,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,10,11,13,29,86,87,88,90,91,92,93,0]),([w26,w0,w13,w1,w3,w4],[1,2,3,8,9,10,13,15,16,18,19,20,21,86,90,91,92,94,0]),([w26,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,13,15,16,18,19,20,86,87,88,89,90,91,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x4_ok : K true s27_T s27_t 5 s27_D5 s27_G6x4 = true := by decide +kernel
noncomputable def s27_G6x5 : List StP := [([w0,w13,w2,w131,w3,w4],[1,2,3,4,5,6,7,9,10,13,15,16,19,21,86,90,92,93,100,102,0]),([w42,w0,w13,w2,w1,w3,w4],[1,2,3,5,6,8,13,15,17,21,28,86,87,90,94,102]),([w42,w0,w13,w2,w3,w4],[1,2,3,4,5,6,8,9,10,13,15,17,21,86,87,90,92,94,102,0]),([w42,w0,w2,w3,w4],[1,2,3,4,5,6,8,9,10,11,13,15,23,87,90,92,93,95,0]),([w8,w0,w13,w2,w1,w3,w4],[1,4,5,6,10,13,14,87,88,90,91,100,0]),([w8,w0,w13,w2,w1,w4],[1,2,3,5,6,7,9,10,13,15,17,20,21,27,86,87,88,90,92,0]),([w8,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,17,20,27,86,87,88,89,90,91,97,100,0]),([w0,w13,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,12,29,87,88,90,102,103,0]),([w0,w13,w2,w1,w18,w4],[1,2,3,4,5,6,7,8,9,10,13,15,17,21,87,88,90,92,0]),([w0,w13,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,13,19,21,88,90,91,94,134,0]),([w0,w13,w2,w45,w1,w3,w4],[1,2,3,4,8,12,13,14,15,17,18,21,22,40,86,87,88,90,94,0]),([w85,w0,w13,w2,w1,w3,w4],[1,2,3,5,6,8,12,13,15,17,21,28,36,86,87,90,91,94,100]),([w60,w0,w2,w1,w3,w18,w4],[1,4,5,7,8,9,11,12,16,17,18,21,28,87,88,89,92,103,0]),([w60,w0,w2,w1,w3,w4],[1,4,5,7,8,9,10,16,17,18,19,21,28,86,87,88,89,90,91,92,93,105,0]),([w26,w0,w2,w1,w18,w4],[1,2,4,5,7,8,9,10,15,16,17,18,19,20,21,86,87,88,90,92,0]),([w8,w0,w1,w3,w18,w4],[1,3,4,5,6,7,8,9,10,14,17,19,20,21,86,87,88,91,0]),([w0,w2,w38,w3,w18,w4],[1,2,4,5,7,8,9,10,13,17,18,19,21,86,87,88,91,95,0]),([w0,w2,w38,w3,w4],[1,2,4,5,7,8,9,10,13,18,19,87,88,91,93,95,0]),([w151,w0,w2,w3,w18,w4],[1,3,4,5,6,7,8,9,10,13,15,17,19,21,86,87,88,91,93,103,129,0]),([0xaa22aa22aa22aa22,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,19,26,86,87,88,89,90,91,92,0]),([w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,21,86,87,88,89,90,91,92,93,94,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x5_ok : K true s27_T s27_t 5 s27_D5 s27_G6x5 = true := by decide +kernel
noncomputable def s27_G6x6 : List StP := [([w26,w0,w2,0xf030f030f030f030,w1,w3,w4],[1,2,8,9,10,13,14,15,16,17,18,19,20,86,87,90,94]),([w0,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,13,17,19,21,86,87,88,89,90,91,93,103,105,0]),([w26,w8,w0,w2,w1,w3,w4],[1,2,3,5,7,8,10,14,16,18,26,88,90,0]),([w26,w8,w0,w2,w1,w4],[1,2,3,4,5,7,8,9,10,15,16,17,18,20,27,42,87,88,90,92,0]),([w26,w8,w0,w1,w3,w4],[1,2,3,4,7,8,9,10,16,18,19,20,27,42,87,88,90,91,0]),([w26,w0,w2,w45,w1,w3,w4],[1,2,3,4,8,9,10,14,15,16,17,18,19,20,40,86,87,103]),([w8,w53,w0,w2,w1,w3,w4],[1,3,4,5,6,7,10,11,14,17,20,87,88,89,92,97,0]),([w53,w0,w2,w1,w3,w4],[1,3,4,5,6,7,10,11,14,17,27,86,87,88,90,91,92,97,0]),([w162,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,11,14,29,86,87,88,90,91,93,95,115,0]),([w0,w2,w1,w183,w3,w4],[1,2,3,4,5,6,7,9,10,13,19,41,86,87,88,89,90,93,95,103,0]),([0xccc0ccc0ccc0ccc,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,10,13,15,19,23,86,87,88,90,92]),([0xaa0aaa0aaa0aaa0a,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,22,28,86,87,88,89,90,91,93,95,107,0]),([w0,w2,w175,w1,w3,w4],[1,2,3,4,7,8,9,10,13,18,22,86,87,88,89,90,91,100,0]),([w0,0xcc0ccc0ccc0ccc0c,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,10,12,13,15,23,60,86,87,88,90,92,93,102]),([w0,w2,w1,w3,w4,0xffff00f0ffff00f0],[2,3,5,6,8,10,11,12,14,23,26,36,86,87,88,89,90,91,93,0]),([w0,w2,w1,w3,w149,w4],[1,2,3,4,8,9,10,11,13,18,22,86,87,88,89,90,91,0]),([w0,w2,w1,w149,w4],[1,2,3,4,7,8,9,10,11,13,18,22,86,87,89,91,0]),([w0,w2,w1,w63,w3,w10],[1,2,3,4,5,6,7,8,9,10,11,13,16,18,38,74,86,89,91,0]),([w9,w0,w2,w1,w3,w4,w10],[1,3,4,8,9,10,11,12,14,86]),([w0,w2,0xf000f0f0f000f0f0,w3,w4],[1,2,3,4,7,8,9,10,11,13,18,22,86,87,89,91,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x6_ok : K true s27_T s27_t 5 s27_D5 s27_G6x6 = true := by decide +kernel
noncomputable def s27_G6x7 : List StP := [([w26,w0,w2,w1,w3,w4,w58],[1,2,5,8,10,11,12,14,15,16,20,26,86,90,0]),([w0,w2,w1,w3,w4,w58],[1,2,5,8,10,12,14,15,16,19,20,26,86,87,88,89,90,91,135,0]),([0xcc000000cc,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,16,19,20,86,87,89,90,91,92,0]),([w26,w0,w2,w1,w3,0xff330000ff330000,w4],[1,2,3,5,7,8,9,10,11,13,15,16,20,86,90,0]),([w0,w2,w1,w3,w146,w4],[1,2,3,4,5,6,8,9,10,11,13,86,88,89,90,91,0]),([w0,w2,w1,w146,w4],[1,2,3,4,5,6,7,8,9,10,11,13,86,89,90,91,0]),([w0,w2,w1,w3,w96,w4],[1,2,3,4,5,6,7,8,9,10,13,17,19,86,87,88,89,90,91,93,0]),([w0,w111,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,86,87,88,89,90,91,92,93,0]),([w110,w0,w2,w1,w3,w4,w10],[1,2,3,4,6,7,8,9,10,13,16,25,86,88,90,91,0]),([w0,w147,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,13,86,88,89,90,91,0]),([w0,w147,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,86,89,90,91,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x7_ok : K true s27_T s27_t 5 s27_D5 s27_G6x7 = true := by decide +kernel
noncomputable def s27_G6x8 : List StP := [([w6,w0,w2,w1,w3,w4,w25],[1,2,3,4,6,7,8,9,10,13,30,86,89,101,0]),([w6,w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,8,9,11,12,13,23,30,86,89,101,106,0]),([w0,w2,w1,w3,w4,w25],[1,2,3,4,6,7,8,9,10,11,13,86,87,88,89,90,91,101,106,0]),([w0,w2,w1,w3,w25],[1,2,3,4,5,6,7,8,9,11,12,13,89,101,106,0]),([w134,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,12,13,30,32,86,89,101,0]),([w134,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,32,86,87,88,89,90,101,0]),([w35,w6,w0,w2,w1,w3],[1,3,4,5,6,7,8,9,11,12,14,15,23,30,86,89,101,0]),([w35,w0,w2,w1,w3],[1,3,4,5,6,7,9,11,12,14,15,17,86,89,0]),([w28,w0,w2,w1,w3,w4,w161],[1,2,3,4,5,6,7,11,12,13,14,16,37,86,89,91]),([w0,w2,w1,w3,w4,w161],[1,2,3,5,6,7,8,10,11,12,14,16,26,86,87,88,89,90,91]),([0xaa000000aa,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,11,14,15,18,26,86,87,88,89,90,91,0]),([w0,w2,w1,w3,w129,w4],[1,2,3,5,6,7,8,9,10,11,13,14,18,38,86,88,89,90,91,0]),([w180,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,11,12,14,26,86,88,89,90,91,0]),([w0,w51,w2,w1,w3,w20],[1,3,5,8,12,14,15,16,18,22,23,26,33,43,86,87,88,89,0]),([w12,w0,w2,w1,w47,w3,w4],[1,2,3,4,5,7,8,9,10,13,16,31,86,90,91,0]),([w52,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,18,45,86,87,88,89,90,91,101,0]),([w9,w0,w2,w1,w3,w10],[1,2,3,4,5,6,9,11,12,14,16,18,24,25,86,89,91,0]),([w61,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,14,86,87,88,89,90,91,0]),([w9,w41,w0,w2,w1,w3],[1,2,3,5,6,7,11,12,14,16,18,24,26,44,86,89,91,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x8_ok : K true s27_T s27_t 5 s27_D5 s27_G6x8 = true := by decide +kernel
noncomputable def s27_G6x9 : List StP := [([w9,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,16,24,86,87,89,92,0]),([w9,w22,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,14,16,24,66,86,89,92,0]),([w9,w6,w0,w2,w1,w4],[1,2,4,5,6,7,8,9,10,12,13,16,19,23,24,30,86,89,92,0]),([w9,w28,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,10,11,12,13,14,15,16,23,24,86,89,91,92,0]),([w9,w19,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,10,11,12,14,16,18,24,86,89,91,92,101,0]),([w0,w2,w1,w63,w3,w18,w4],[1,3,4,5,6,7,8,10,11,13,14,15,16,25,86,0]),([w9,w0,w2,w1,w18,w4],[1,2,3,4,5,6,7,8,9,10,12,14,15,16,17,19,86,90,91,0]),([w62,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,13,19,22,86,87,88,89,90,91,0]),([w9,w8,w0,w2,w1,w4],[1,2,3,5,6,7,8,10,12,13,14,16,17,20,24,86,90,0]),([w77,w0,w2,w1,w3,w4],[1,2,3,8,10,14,15,16,18,19,20,26,86,87,88,89,90,91,0]),([w0,w2,w1,w3,0xff33ff00ff33ff00,w4],[1,2,3,4,7,8,9,10,11,13,16,18,86,88,89,90,91,0]),([w9,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,11,12,14,16,24,26,86,88,89,90,91,0]),([w52,w0,w2,w1,w3,w4,w10],[1,2,3,4,6,7,8,9,10,11,25,86,89,91,101,0]),([w110,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,13,16,18,31,86,87,88,89,90,91,0]),([w9,w61,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,11,12,14,16,24,86,89,91,0]),([w0,w2,w150,w1,w3,w4],[1,3,4,5,9,10,15,16,18,23,27,33,86,87,88,89,90,91,0]),([w0,w150,w1,w3,w4],[1,3,4,8,9,10,11,15,16,18,23,27,86,88,89,91,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x9_ok : K true s27_T s27_t 5 s27_D5 s27_G6x9 = true := by decide +kernel
noncomputable def s27_G6x10 : List StP := [([w23,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,9,10,11,14,25,34,86,89,90,91,0]),([w9,w23,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,12,14,16,24,34,90,0]),([w16,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,9,10,11,13,25,49,86,88,91,92,0]),([w9,w16,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,12,13,16,24,49,88,89,92,0]),([w7,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,13,18,25,51,86,87,89,91,0]),([w9,w7,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,11,13,16,24,51,86,87,89,0]),([w7,w0,w2,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,13,25,86,87,89,92,101,0]),([w22,w0,w2,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,25,27,86,89,92,0]),([w6,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,13,25,56,86,89,91,101,0]),([w6,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,13,15,18,23,86,89,91,92,101,0]),([w9,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,56,86,89,0]),([w28,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,8,10,11,13,14,18,23,37,38,86,89,91,92,0]),([w9,w28,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,11,12,13,14,16,81,86,89,91,0]),([w37,w9,w0,w2,w1,w3],[1,2,3,5,6,7,9,10,11,12,13,16,18,24,28,67,86,89,91,92,0]),([w0,w39,w2,w1,w3,w4,w10],[1,2,3,5,6,7,8,9,11,12,13,18,25,41,86,87,90,91,0]),([w9,w0,w39,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,11,12,14,24,41,79,86,87,0]),([w30,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,11,12,18,25,27,46,86,87,88,91,0]),([w9,w30,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,11,12,14,16,24,46,86,87,88,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x10_ok : K true s27_T s27_t 5 s27_D5 s27_G6x10 = true := by decide +kernel
noncomputable def s27_G6x11 : List StP := [([w0,w13,w2,w1,w63,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,16,38,86,88,90,0]),([w0,w13,w2,w1,w3,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,21,38,86,90,91,0]),([w9,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,8,12,13,14,15,16,21,24,86,88,90,0]),([w41,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,24,86,90,91,102,0]),([w0,w2,w1,w18,w4,w10],[1,2,3,4,5,6,7,8,9,10,17,18,19,38,86,90,91,112,0]),([w9,w0,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,11,12,14,16,21,44,86,91,0]),([w26,w0,w2,w1,w63,w3,w4],[1,2,3,5,6,7,8,9,10,11,13,15,16,20,38,0]),([w9,w26,w0,w2,w1,w3,w4],[1,2,3,5,6,8,11,12,14,15,16,24,26,0]),([w8,w0,w2,w1,w63,w3,w4],[1,3,4,5,6,7,8,10,13,14,15,16,20,25,86,88,0]),([w8,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,25,27,86,88,91,0]),([w8,w0,w2,w1,w4,w10],[1,2,3,4,5,6,7,8,9,10,15,17,18,20,27,86,90,91,110,0]),([w9,w8,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,12,14,16,26,44,86,88,90,0]),([w41,w8,w0,w2,w1,w3,w4],[1,3,5,6,7,8,10,14,15,20,26,44,86,87,88,100,0]),([w12,w0,w2,w1,w3,w4,w20],[1,2,4,7,9,10,12,14,15,86,88]),([w0,w2,w45,w1,w3,w4,w10],[1,2,3,4,5,6,8,9,10,17,18,19,25,29,40,86,87]),([w9,w0,w2,w45,w1,w3,w4],[1,2,3,4,5,6,8,10,14,16,17,19,40,44,86,87,0]),([w9,w85,w0,w2,w1,w3,w4],[1,2,3,4,5,6,10,11,12,14,16,17,28,44,86]),([w0,w2,0xf0f0f000f0f0f000,w1,w3,w4,w10],[1,2,3,6,8,9,10,13,14,16,17,18,19,25,86,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x11_ok : K true s27_T s27_t 5 s27_D5 s27_G6x11 = true := by decide +kernel
noncomputable def s27_G6x12 : List StP := [([w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,13,18,25,86,88,89,90,91,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x12_ok : K true s27_T s27_t 5 s27_D5 s27_G6x12 = true := by decide +kernel
noncomputable def s27_G6x13 : List StP := [([w0,w2,w1,w3,0xffcc0000ffcc0000,w18,w4],[1,3,4,5,6,7,8,9,10,11,13,15,21,86,88,91,0]),([w0,w2,w1,w3,w4,0xffffffccffffffcc],[1,2,3,4,5,7,8,9,10,13,15,16,18,19,86,87,88,89,91,93,0]),([w62,w0,w2,w1,w3,w18,w4],[1,2,4,5,6,7,8,9,10,11,13,21,86,88,90,91,0]),([w0,w111,w2,w1,w3,w4,w10],[1,2,3,4,5,6,8,9,10,13,15,25,86,88,90,91,0]),([w134,w9,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,12,13,14,16,24,32,89,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x13_ok : K true s27_T s27_t 5 s27_D5 s27_G6x13 = true := by decide +kernel
noncomputable def s27_G6x14 : List StP := [([w0,w2,w1,w3,w4,w130],[2,6,7,8,10,11,12,14,15,18,26,41,86,87,88,89,90,91,92,93,0]),([0x3030f0f03030f0f0,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,86,87,89,90]),([w71,w0,w2,w1,w3,w4,w20],[1,2,4,7,8,11,12,14,15,16,18,33,87,88,89,92]),([w12,w0,w2,w1,w3,w20],[1,4,5,8,9,12,14,15,16,18,22,23,31,33,86,87,88,90,92,0]),([w0,w2,w1,w69,w3,w4,w20],[1,2,3,4,5,6,8,10,12,13,14,15,16,33,88,91,0]),([w12,w104,w0,w2,w1,w3],[1,2,3,4,5,7,8,9,10,13,16,18,22,47,65,86,87,88,89,90,0]),([0xc0ccccc0c0ccccc,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,13,86,87,88,90]),([0xc0ccccc0c0ccccc,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,86,87,89,90])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x14_ok : K true s27_T s27_t 5 s27_D5 s27_G6x14 = true := by decide +kernel
noncomputable def s27_G6x15 : List StP := [([w14,w23,w0,w2,w1,w3,w4],[1,2,3,4,5,7,9,10,11,14,16,17,19,22,34,52,86,87]),([w0,w2,w1,w3,w4,w72],[1,2,3,4,5,6,7,8,9,10,11,29,35,48,86,87,88,89,90,91,93,0]),([w7,w0,w2,w3,w4,w72],[1,2,3,4,5,6,7,8,10,11,13,15,29,48,86,87,89,92,93,98,0]),([w14,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,22,23,30,52,86,87,0]),([w14,w28,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,22,23,37,52,86,87]),([w14,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,21,22,52,86,87,90,94]),([w14,w26,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,15,16,19,20,52,86,87]),([w12,w0,w2,0xf0f03030f0f03030,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,14,15,22,31,86,87]),([w0,w2,w1,w3,w4,w185],[1,2,3,4,5,8,9,10,11,13,18,23,86,87,88,89,90,93,95,0]),([w113,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,11,12,13,86,87,89,0]),([0xf0000000f000,w9,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,10,12,14,17,19,24,86,87,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x15_ok : K true s27_T s27_t 5 s27_D5 s27_G6x15 = true := by decide +kernel
noncomputable def s27_G6x16 : List StP := [([w23,w0,w2,w1,w3,w4,w105],[1,2,4,6,7,8,10,11,12,13,14,16,17,34,86,89,90]),([w0,w2,w1,w3,w4,w105],[1,2,6,7,8,10,12,14,16,19,26,86,87,88,89,90,91,132,0]),([w0,w2,w1,w3,w4,w143],[1,2,4,5,6,7,8,9,10,13,19,22,86,87,88,89,90,91,92,0]),([w133,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,11,12,14,15,26,86,87,88,89,0]),([w0,w2,w1,w3,w4,w20,w10],[1,2,3,4,6,7,8,9,10,12,14,16,25,43,88,90,91,0]),([w12,w0,w2,w1,w3,w10],[1,2,3,4,5,6,7,8,9,10,13,18,22,25,31,86,88,89,0]),([w12,w41,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,10,13,15,16,17,18,22,86,88,89,0]),([w0,w2,w1,w3,0xffccccccffcccccc,w4],[1,3,4,5,6,8,9,10,12,13,15,23,86,87,88,89,90,0]),([w9,w0,w2,w97,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,12,14,16,24,86,88,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x16_ok : K true s27_T s27_t 5 s27_D5 s27_G6x16 = true := by decide +kernel
noncomputable def s27_G6x17 : List StP := [([w12,w23,w0,w1,w3,w4],[1,2,4,5,6,7,8,9,10,11,14,17,19,22,31,34,86,89,90,0]),([w12,w16,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,19,22,31,86,88,89,90,92,0]),([w12,w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,22,31,86,87,89,92,0]),([w12,w22,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,22,27,31,86,89,92,0]),([w12,w19,w0,w2,w1,w3],[1,2,3,4,5,6,7,8,9,10,14,16,18,22,31,86,88,89,92,0]),([w98,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,86,87,89,90,92,93,0]),([w12,w0,w13,w1,w3,w4],[1,2,3,5,6,7,8,9,10,13,15,22,47,86,90,91,92,94,0]),([w0,w51,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,11,13,43,86,87,88,90,91,103,0]),([w26,w104,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,20,47,0]),([w8,w0,w2,w48,w1,w3,w4],[1,3,5,7,10,11,14,15,20,26,87,88,100,0]),([w12,w8,w0,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,17,20,22,27,86,87,88,90,91,0]),([w12,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,22,31,86,88,89,90,91,0]),([w78,w0,w2,w1,w3,w4],[1,2,3,4,5,6,9,10,11,16,27,44,86,88,89,90,0]),([w184,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,13,16,86,88,89,90,0]),([w0,w2,w97,w1,w3,w4],[1,2,3,4,5,6,7,9,10,13,19,32,86,87,88,89,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x17_ok : K true s27_T s27_t 5 s27_D5 s27_G6x17 = true := by decide +kernel
noncomputable def s27_G6x18 : List StP := [([w0,w13,w2,w24,w1,w3,w4],[1,2,3,5,6,7,8,10,12,13,21,22,28,48,86,87,90,0]),([w26,w0,w2,w24,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,16,20,29,48,86,90,91,0]),([w113,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,11,12,13,86,87,88,89,90,0]),([w9,w0,w2,0xf0f000f0f0f000f0,w1,w3,w4],[1,2,3,4,5,6,9,11,12,14,16,17,24,86,87])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x18_ok : K true s27_T s27_t 5 s27_D5 s27_G6x18 = true := by decide +kernel
noncomputable def s27_G6x19 : List StP := [([w12,w7,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,13,15,22,31,51,86,87,89,90,0]),([w12,w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,30,31,86,90,92,0]),([w12,w28,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,13,14,31,37,86,89,90,91,92,0]),([w0,w2,w1,w3,w4,w108],[1,2,4,5,6,7,8,9,10,11,13,86,88,89,91,93,0]),([w12,w30,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,11,12,15,22,28,31,85,86,87]),([0x33ff000033ff0000,w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,13,15,21,86,90,0]),([w104,w0,w13,w2,w1,w3,w4],[1,2,3,5,6,7,10,11,13,15,16,28,31,86,87,88,0]),([w12,w0,w2,w1,w3,w18,w4],[1,2,4,5,6,7,8,9,10,11,13,21,47,86,88,90,0]),([w8,w0,w2,w1,w3,w4,w21],[1,2,3,4,5,7,8,9,10,20,27,86,88,90,0]),([w8,w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,10,14,17,20,86,87,88,96,0]),([w0,w2,w1,w3,w4,w21],[1,2,3,4,5,7,8,9,10,13,86,87,88,89,90,96,99,0]),([w0,w2,w1,w3,w21],[1,2,3,4,5,6,7,8,9,10,13,87,88,96,99,0]),([w12,w8,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,27,31,86,88,90,0]),([w9,w0,w2,w1,w3,w4,w20],[1,2,3,5,6,7,8,10,12,14,16,26,33,44,88,90,0]),([w77,w0,w2,w1,w3,w4,w20],[1,2,8,11,12,14,15,16,18,26,33,88,0]),([w12,w0,w2,w1,w3,w96,w4],[1,2,4,5,6,7,8,9,10,11,13,31,86,88,90,0]),([w12,w0,w2,w45,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,22,23,27,31,40,86,87,90,0]),([w12,w85,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,22,23,31,36,86,87,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x19_ok : K true s27_T s27_t 5 s27_D5 s27_G6x19 = true := by decide +kernel
noncomputable def s27_G6x20 : List StP := [([w0,w2,0xeeeecccceeeecccc,w1,w3,w4],[1,2,3,5,7,8,10,12,14,15,16,18,26,33,86,87,88,89,90,91,0]),([w0,w51,w2,w1,w3,w10],[1,2,3,4,5,6,7,8,9,10,11,13,16,18,22,86,88,89,0]),([w0,w2,w1,w47,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,16,17,25,86,87,88,89,90,0]),([w0,0xcc00ff00cc00ff00,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,12,13,86,88,89,90]),([w133,w9,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,11,12,14,24,26,88,90,0]),([w9,w0,w68,w2,w1,w3,w4],[1,2,3,5,11,12,14,15,16,24,26,86,88,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x20_ok : K true s27_T s27_t 5 s27_D5 s27_G6x20 = true := by decide +kernel
noncomputable def s27_G6x21 : List StP := [([0x888800008888,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,9,10,14,16,17,19,26,86,87,89,90,91,0]),([0x222200002222,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,12,13,14,15,16,18,19,86,87,88,89,91,0]),([0x4444cccc4444cccc,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,14,86,88,89,90,91,0]),([w37,w12,w0,w2,w1,w3],[1,3,4,5,6,8,9,10,15,18,22,23,29,31,39,86,88,89,92,0]),([w8,w0,w51,w2,w1,w3,w4],[1,2,3,5,6,7,10,11,14,20,26,33,86,87,100,0]),([w78,w0,w2,w1,w4],[1,2,3,4,5,7,9,10,11,16,27,86,89,90,0]),([w71,w0,w2,w1,w3,w4],[1,2,4,7,8,10,12,14,16,18,19,86,87,88,89,90,91,92,0]),([w95,w0,w2,w1,w3,w4],[1,2,4,5,6,7,8,9,10,19,86,87,88,89,90,91,92,0]),([w0,w68,w2,w1,w3,w4],[1,2,3,4,5,7,9,10,13,15,16,19,20,32,86,87,88,89,90,92,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x21_ok : K true s27_T s27_t 5 s27_D5 s27_G6x21 = true := by decide +kernel
noncomputable def s27_G6x22 : List StP := [([w0,w13,w2,w1,w3,w4,w54],[1,2,3,4,5,6,8,9,10,13,15,21,86,90,0]),([w0,w2,w1,w3,w4,w54],[1,2,3,4,5,6,8,9,10,13,15,18,86,87,88,89,90,92,0]),([w12,w9,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,12,14,16,24,31,88,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x22_ok : K true s27_T s27_t 5 s27_D5 s27_G6x22 = true := by decide +kernel
noncomputable def s27_G6x23 : List StP := [([w23,w0,w2,w1,w3,w4,w20],[1,4,5,8,9,11,12,14,15,16,17,18,43,64,88,89,90]),([w23,w0,w1,w3,w4,w20],[1,2,3,4,5,7,8,9,10,11,12,14,15,16,17,18,19,86,88,89,90,0]),([w16,w0,w1,w3,w4,w20],[1,2,4,5,7,8,9,10,11,12,13,15,16,18,19,33,49,86,87,88,89,0]),([w7,w0,w2,w3,w4,w20],[1,2,3,4,5,6,7,8,9,10,12,13,15,16,33,86,87,89,0]),([w22,w0,w2,w3,w4,w20],[1,2,3,4,5,6,7,8,10,12,14,15,16,33,66,86,87,89,92,0]),([w6,w0,w2,w1,w3,w4,w20],[1,2,3,4,5,7,8,9,12,13,16,18,30,33,86,88,89,0]),([w28,w0,w2,w1,w3,w4,w20],[1,2,3,4,5,7,8,12,13,14,16,18,33,37,88,91,0]),([w0,w13,w2,w1,w3,w4,w20],[1,2,3,4,5,7,8,12,13,14,15,16,18,21,33,86,87,88,90,0]),([w0,w13,w1,w3,w4,w20],[1,2,3,4,5,7,8,10,11,12,13,14,15,16,18,86,88,90,91,94,0]),([w26,w0,w2,w1,w3,w4,w20],[1,2,5,7,8,11,12,14,15,16,18,26,43,88,0]),([w8,w0,w2,w48,w1,w3],[1,3,4,5,6,7,9,10,11,14,15,17,20,86,87,88,89,0]),([w0,w2,w48,w1,w3],[1,3,4,5,6,7,9,10,11,13,15,17,86,88,89,0]),([w8,w0,w1,w3,w4,w20],[1,2,3,4,5,7,8,10,12,14,16,17,18,20,43,86,87,88,91,0]),([w0,w2,w1,w69,w3,w4],[1,2,3,4,5,6,8,10,13,14,15,86,87,88,89,90,0]),([w0,w2,w1,w3,w4,w20],[1,2,3,5,7,8,10,12,14,15,16,18,26,33,86,87,88,89,91,0]),([w12,w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,13,38,47,86,88,90,91,0]),([w0,w2,w1,w112,w3,w4],[1,2,3,4,7,9,12,13,18,22,86,87,88,89,91,0]),([w0,w1,w112,w3,w4],[1,2,3,4,7,8,9,11,12,13,18,22,86,88,89,0]),([w98,w9,w0,w2,w1,w3,w4],[1,2,3,5,8,10,11,12,14,15,24,26,86,88,89,90,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G6x23_ok : K true s27_T s27_t 5 s27_D5 s27_G6x23 = true := by decide +kernel
noncomputable def s27_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL ((s27_G6x0 ++ (s27_G6x1 ++ s27_G6x2)) ++ ((s27_G6x3 ++ s27_G6x4) ++ (s27_G6x5 ++ s27_G6x6)))) (BL s27_G6x7)) (BL s27_G6x8)) (BN (BL s27_G6x9) (BN (BL (s27_G6x10 ++ (s27_G6x11 ++ s27_G6x12))) (BL s27_G6x13)))) (BL [])) (BL s27_G6x14)) (BN (BN (BL s27_G6x15) (BN (BL s27_G6x16) (BL s27_G6x17))) (BN (BL s27_G6x18) (BN (BN (BL s27_G6x19) (BL s27_G6x20)) (BN (BL s27_G6x21) (BN (BL s27_G6x22) (BL s27_G6x23)))))))
theorem s27_I6 : LevelNT true s27_T 6 s27_D6 := (LN (LN (LN (LN (LN (LN (LA (LA (LL s27_B s27_W s27_I5 s27_G6x0_ok) (LA (LL s27_B s27_W s27_I5 s27_G6x1_ok) (LL s27_B s27_W s27_I5 s27_G6x2_ok))) (LA (LA (LL s27_B s27_W s27_I5 s27_G6x3_ok) (LL s27_B s27_W s27_I5 s27_G6x4_ok)) (LA (LL s27_B s27_W s27_I5 s27_G6x5_ok) (LL s27_B s27_W s27_I5 s27_G6x6_ok)))) (LL s27_B s27_W s27_I5 s27_G6x7_ok)) (LL s27_B s27_W s27_I5 s27_G6x8_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x9_ok) (LN (LA (LL s27_B s27_W s27_I5 s27_G6x10_ok) (LA (LL s27_B s27_W s27_I5 s27_G6x11_ok) (LL s27_B s27_W s27_I5 s27_G6x12_ok))) (LL s27_B s27_W s27_I5 s27_G6x13_ok)))) levelEmpty) (LL s27_B s27_W s27_I5 s27_G6x14_ok)) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x15_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x16_ok) (LL s27_B s27_W s27_I5 s27_G6x17_ok))) (LN (LL s27_B s27_W s27_I5 s27_G6x18_ok) (LN (LN (LL s27_B s27_W s27_I5 s27_G6x19_ok) (LL s27_B s27_W s27_I5 s27_G6x20_ok)) (LN (LL s27_B s27_W s27_I5 s27_G6x21_ok) (LN (LL s27_B s27_W s27_I5 s27_G6x22_ok) (LL s27_B s27_W s27_I5 s27_G6x23_ok)))))))
noncomputable def s27_G7x0 : List StP := [([w23,w0,w2,w1,w3,w4],[1,2,3,4,5,7,9,10,11,14,16,17,18,19,34,86,89,90,92,93,108,113,0]),([w16,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,9,10,11,13,19,49,86,87,88,89,92,93,108,121,0]),([w7,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,11,13,15,51,86,87,89,93,98,108,0]),([w7,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,15,89,93,98,108,0]),([w22,w0,w2,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,16,27,86,89,98,108,0]),([w6,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,23,30,86,89,93,107,108,0]),([w28,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,10,11,13,14,23,37,86,89,91,93,108,115,0]),([w19,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,14,18,35,86,89,0]),([w37,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,15,18,29,39,86,89,93,0]),([w0,w39,w2,w1,w3,w4],[1,2,3,4,7,8,9,10,11,12,13,18,22,41,86,87,89,90,92,93,98,0]),([w30,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,14,15,46,86,87,88,89,93,95,98,0]),([w0,w13,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,15,21,86,89,90,92,93,98,102,0]),([w0,w2,w1,w3,w18,w4],[1,2,3,4,5,6,7,8,9,10,13,17,19,21,86,87,88,89,91,93,98,103,105,0]),([w26,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,13,15,16,18,19,20,86,89,90,91,92,93,109,0]),([w8,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,17,20,27,86,87,88,89,93,97,100,0]),([w0,w2,w45,w1,w3,w4],[1,2,3,4,7,8,9,10,14,18,19,22,23,40,86,87,89,93,95,98,0]),([w85,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,13,23,36,86,87,89,91,93,95,98,0]),([w0,w2,w1,w63,w3,w4],[1,2,3,4,5,6,8,9,10,11,13,15,16,23,25,86,89,0]),([w0,w2,w1,w3,w4,w10],[1,2,3,4,5,6,7,8,9,10,11,13,18,25,86,89,91,93,101,0]),([w9,w0,w2,w1,w3,w4],[1,2,3,5,6,7,8,10,11,12,14,16,24,26,86,89,93,0]),([w41,w0,w2,w1,w3,w4],[1,2,3,4,5,6,8,9,10,11,13,15,18,23,24,86,89,91,98,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G7x0_ok : K true s27_T s27_t 6 s27_D6 s27_G7x0 = true := by decide +kernel
noncomputable def s27_G7x1 : List StP := [([w0,w51,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,22,33,86,89,90,98,0]),([w0,w2,w1,w3,w4,w20],[1,2,3,5,7,8,10,12,14,15,16,18,26,33,86,87,88,89,93,0]),([w12,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,13,22,31,86,89,90,92,93,0]),([w104,w0,w2,w1,w3,w4],[1,2,3,4,5,7,8,9,10,11,13,16,18,31,86,88,89,0]),([w0,w2,w24,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,12,22,27,48,86,87,89,0]),([w14,w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,22,52,86,87,89,93,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G7x1_ok : K true s27_T s27_t 6 s27_D6 s27_G7x1 = true := by decide +kernel
noncomputable def s27_D7 : BTree StP := (BN (BL s27_G7x0) (BL s27_G7x1))
theorem s27_I7 : LevelNT true s27_T 7 s27_D7 := (LN (LL s27_B s27_W s27_I6 s27_G7x0_ok) (LL s27_B s27_W s27_I6 s27_G7x1_ok))
noncomputable def s27_G8x0 : List StP := [([w0,w2,w1,w3,w4],[1,2,3,4,5,6,7,8,9,10,11,13,98,108,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem s27_G8x0_ok : K true s27_T s27_t 7 s27_D7 s27_G8x0 = true := by decide +kernel
noncomputable def s27_D8 : BTree StP := (BL s27_G8x0)
theorem s27_I8 : LevelNT true s27_T 8 s27_D8 := (LL s27_B s27_W s27_I7 s27_G8x0_ok)
theorem s27_L : LowN true s27_R s27_T 9 := lowSearchT s27_B s27_I8 0 rfl
def stop_T : Nat := 0xf4fce4cce0e22022
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,9,13),(3,1,9),(4,6,22),(5,1,33)]
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
def stop_Z : List SliceD := [(0x30003000300030,3,[4,0,5]),(0x50005000500050,4,[1,4,5]),(0x33000000330000,3,[2,0,5]),(0xffff0000,4,[2,0,1,3]),(0x8888888888888888,4,[2,5,4,3]),(0xcc00cc00cc00cc00,4,[2,5,4,0]),(0xff00ff0000000000,4,[2,1,4,0]),(0xaaaaaaaa,4,[1,3,4,2]),(0xaaaa00000000,3,[2,1,3]),(0xff0000000000,3,[2,1,0]),(0x5500000055000000,4,[1,2,5]),(0x55000000550000,4,[1,2,5]),(0x222200002222,3,[5,3,2]),(0xa0000000a,3,[1,5]),(0xff00ff00,4,[2,4,0,1]),(0xf000f0,3,[4,0,1]),(0xf000f000,3,[4,0,1]),(0xff0000,3,[2,0,1]),(0x5000500050005000,4,[1,4,5]),(0xf0000000f000,3,[5,0,1]),(0xa000a000a000a0,4,[1,5,4]),(0xaa000000aa0000,4,[1,5,2]),(0xf0000000f0000,4,[1,5,0]),(0xa0a00000a0a0,4,[1,3,5]),(0xf0000000f0,4,[1,5,0]),(0xff000000ff00,5,[2,5,1,0]),(0xff000000ff000000,6,[2,1,5,0]),(0xf000f000f000f000,6,[4,5,0,1]),(0xaaaa0000aaaa,6,[1,3,5,2]),(0xffffffff,6,[2,4,0,3,1]),(0xf0f00000f0f,6,[1,5,0,3]),(0xf0f00000f0f0000,6,[1,5,0,3]),(0xff000000ff0000,6,[2,1,5,0]),(0xf000f000f000f0,6,[4,1,5,0]),(0x3333333333333333,7,[2,0,4,5,3]),(0xaaaaaaaaaaaaaaaa,8,[1,3,5,4,2]),(0xffff0000ffff,8,[5,2,0,3,1]),(0xf0f0f0f0f0f0f0f0,8,[4,5,0,3,1]),(0xffff0000ffff0000,8,[2,1,5,0,3]),(0xff00ff00ff00ff00,9,[2,5,4,1,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_Y : ∀ q ∈ stop_Z, SliceN true stop_R stop_T q := by
  unfold stop_Z
  simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w := 4) stop_B s0_B s0_L rfl,mkSlice (w := 4) stop_B s1_B s1_L rfl,mkSlice (w := 16) stop_B s0_B s0_L rfl,mkSlice (w := 16) stop_B s2_B s2_L rfl,mkSlice (w := 3) stop_B s3_B s3_L rfl,mkSlice (w := 10) stop_B s3_B s3_L rfl,mkSlice (w := 40) stop_B s4_B s4_L rfl,phaseSlice (w := 1) (flip := true) s5_B s5_L rfl,mkSlice (w := 33) stop_B s0_B s0_L rfl,mkSlice (w := 40) stop_B s0_B s0_L rfl,mkSlice (w := 24) stop_B s1_B s1_L rfl,mkSlice (w := 16) stop_B s1_B s1_L rfl,phaseSlice (w := 1) (flip := true) s6_B s6_L rfl,phaseSlice (w := 1) (flip := true) s7_B s7_L rfl,mkSlice (w := 8) stop_B s8_B s8_L rfl,mkSlice (w := 4) stop_B s0_B s0_L rfl,mkSlice (w := 12) stop_B s0_B s0_L rfl,mkSlice (w := 16) stop_B s0_B s0_L rfl,mkSlice (w := 12) stop_B s1_B s1_L rfl,mkSlice (w := 12) stop_B s0_B s0_L rfl,phaseSlice (w := 5) (flip := true) s9_B s9_L rfl,phaseSlice (w := 17) (flip := true) s9_B s9_L rfl,mkSlice (w := 16) stop_B s10_B s10_L rfl,phaseSlice (w := 5) (flip := true) s11_B s11_L rfl,mkSlice (w := 4) stop_B s10_B s10_L rfl,mkSlice (w := 8) stop_B s12_B s12_L rfl,mkSlice (w := 24) stop_B s13_B s13_L rfl,mkSlice (w := 12) stop_B s14_B s14_L rfl,phaseSlice (w := 1) (flip := true) s15_B s15_L rfl,mkSlice (w := 0) stop_B s16_B s16_L rfl,mkSlice (w := 0) stop_B s18_B s18_L rfl,mkSlice (w := 16) stop_B s18_B s18_L rfl,mkSlice (w := 16) stop_B s19_B s19_L rfl,mkSlice (w := 4) stop_B s19_B s19_L rfl,mkSlice (w := 0) stop_B s22_B s22_L rfl,phaseSlice (w := 1) (flip := true) s23_B s23_L rfl,mkSlice (w := 0) stop_B s24_B s24_L rfl,mkSlice (w := 4) stop_B s25_B s25_L rfl,mkSlice (w := 16) stop_B s26_B s26_L rfl,mkSlice (w := 8) stop_B s27_B s27_L rfl,by simp⟩
def stop_C : RTree (Nat × List (Nat × Nat × Nat)) := (RN (RN (RN (RN (RN (RN (RN (RN (RL (1,[])) (RL (36,[(3,0,4),(2,2,5)]))) (RL (27,[(1,1,3),(3,0,4)]))) (RN (RN (RL (34,[(0,1,4),(2,1,3)])) (RL (39,[(1,1,3),(0,2,5)]))) (RL (35,[(2,0,2),(3,1,2)])))) (RN (RN (RN (RL (32,[])) (RL (39,[(3,1,4),(1,3,5)]))) (RL (32,[(1,1,2),(3,0,4)]))) (RN (RL (35,[])) (RL (34,[(0,2,3)]))))) (RN (RN (RN (RN (RL (7,[])) (RL (39,[(2,1,4)]))) (RL (39,[(1,1,4)]))) (RN (RN (RL (34,[(0,0,2)])) (RL (39,[(2,1,3),(0,0,2)]))) (RL (38,[(0,1,2)])))) (RN (RN (RN (RL (22,[])) (RL (39,[(0,1,3),(1,1,3)]))) (RL (39,[(0,1,3)]))) (RN (RL (38,[(1,1,2)])) (RL (35,[(2,0,1),(1,0,2)])))))) (RN (RN (RN (RN (RN (RL (0,[])) (RL (39,[(3,3,4),(1,1,5)]))) (RL (35,[(3,3,4),(1,0,2)]))) (RN (RN (RL (27,[(1,1,3)])) (RL (39,[(3,1,3),(0,0,2)]))) (RL (35,[(3,3,4),(0,0,2)])))) (RN (RN (RN (RL (30,[(1,0,1)])) (RL (39,[(0,0,3),(2,1,5)]))) (RL (37,[(1,1,4),(3,0,5)]))) (RN (RL (34,[(2,0,3)])) (RL (35,[(1,0,1)]))))) (RN (RN (RN (RN (RL (28,[])) (RL (39,[(2,3,4)]))) (RL (37,[]))) (RN (RN (RL (30,[(0,0,1)])) (RL (39,[(0,0,1)]))) (RL (39,[(0,0,3),(2,4,5)])))) (RN (RN (RN (RL (26,[(1,1,2)])) (RL (39,[(0,0,2),(1,1,3)]))) (RL (31,[]))) (RN (RL (35,[(0,0,2)])) (RL (35,[(0,0,2),(1,1,5)]))))))) (RN (RN (RN (RN (RN (RN (RL (13,[])) (RL (37,[(0,1,4),(1,0,5)]))) (RL (34,[(0,0,1)]))) (RN (RN (RL (35,[(3,0,2)])) (RL (39,[(3,1,3)]))) (RL (35,[(2,0,2),(1,1,5)])))) (RN (RN (RN (RL (27,[])) (RL (39,[(0,0,3)]))) (RL (36,[(3,0,4)]))) (RN (RL (17,[])) (RL (34,[(3,2,3),(2,0,5)]))))) (RN (RN (RN (RN (RL (3,[])) (RL (39,[(2,1,4),(2,3,5)]))) (RL (35,[(3,3,4),(3,0,2)]))) (RN (RN (RL (36,[(1,0,4)])) (RL (39,[(0,0,2)]))) (RL (39,[(3,3,4),(2,1,4)])))) (RN (RN (RN (RL (20,[])) (RL (39,[(2,0,2),(0,1,3)]))) (RL (26,[(2,1,2)]))) (RN (RL (31,[(1,0,1)])) (RL (35,[(0,0,2),(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (6,[])) (RL (39,[(2,1,4),(2,3,5),(1,3,4)]))) (RL (37,[(2,1,4)]))) (RN (RN (RL (18,[])) (RL (39,[(3,1,3),(0,0,1)]))) (RL (37,[(2,2,4),(1,1,4)])))) (RN (RN (RN (RL (32,[(1,1,2)])) (RL (39,[(2,0,3),(2,1,5)]))) (RL (37,[(3,1,4)]))) (RN (RL (11,[])) (RL (35,[(2,0,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (34,[])) (RL (39,[(3,1,3),(2,3,4)]))) (RL (38,[(3,1,2)]))) (RN (RN (RL (39,[(3,1,3),(1,4,5)])) (RL (39,[(2,0,1),(1,3,5)]))) (RL (27,[(3,1,3)])))) (RN (RN (RN (RL (34,[(2,0,2)])) (RL (39,[(0,0,1),(1,1,3)]))) (RL (34,[(2,0,2),(2,3,5)]))) (RN (RL (39,[(2,1,3)])) (RL (35,[(3,0,2),(1,1,5)])))))))) (RN (RN (RN (RN (RN (RN (RN (RL (8,[])) (RL (37,[(1,1,4),(3,0,5),(2,2,4)]))) (RL (34,[(0,1,3)]))) (RN (RN (RL (35,[(1,0,2)])) (RL (39,[(1,1,3),(3,2,5)]))) (RL (35,[(1,0,2),(3,1,5)])))) (RN (RN (RN (RL (26,[])) (RL (39,[(3,1,4)]))) (RL (33,[(1,1,2),(3,0,4)]))) (RN (RL (39,[])) (RL (34,[(0,2,3),(2,0,5)]))))) (RN (RN (RN (RN (RL (15,[])) (RL (39,[(2,1,4),(1,3,5)]))) (RL (35,[(2,0,2),(3,3,4)]))) (RN (RN (RL (34,[(2,1,3)])) (RL (39,[(2,0,2),(2,1,3)]))) (RL (38,[(2,1,2)])))) (RN (RN (RN (RL (23,[])) (RL (39,[(0,1,3),(0,0,2)]))) (RL (24,[]))) (RN (RL (29,[(2,2,4)])) (RL (35,[(1,1,2)])))))) (RN (RN (RN (RN (RN (RL (4,[])) (RL (39,[(3,3,4)]))) (RL (36,[]))) (RN (RN (RL (14,[])) (RL (39,[(3,1,3),(2,0,2)]))) (RL (37,[(2,2,4)])))) (RN (RN (RN (RL (30,[])) (RL (39,[(2,0,3),(1,1,5)]))) (RL (37,[(1,1,4),(0,0,5)]))) (RN (RL (37,[(1,1,4)])) (RL (35,[(3,1,2),(1,0,1)]))))) (RN (RN (RN (RN (RL (5,[])) (RL (39,[(1,1,3),(2,3,4)]))) (RL (38,[]))) (RN (RN (RL (30,[(2,0,1)])) (RL (39,[(0,0,1),(1,3,5)]))) (RL (39,[(3,1,3),(2,4,5)])))) (RN (RN (RN (RL (9,[])) (RL (39,[(2,0,2),(1,1,3)]))) (RL (34,[(0,0,2),(2,3,5)]))) (RN (RL (35,[(3,3,4)])) (RL (35,[(3,3,4),(2,0,2),(1,1,6)]))))))) (RN (RN (RN (RN (RN (RN (RL (10,[])) (RL (38,[(0,1,2),(1,1,2)]))) (RL (34,[(0,0,3)]))) (RN (RN (RL (33,[])) (RL (39,[(3,1,3),(2,1,3)]))) (RL (35,[(2,0,2),(3,0,2)])))) (RN (RN (RN (RL (34,[(0,1,4)])) (RL (39,[(0,0,3),(1,1,5)]))) (RL (37,[(0,1,4)]))) (RN (RL (33,[(1,1,2)])) (RL (34,[(3,2,3)]))))) (RN (RN (RN (RN (RL (12,[])) (RL (39,[(3,1,3),(2,1,4)]))) (RL (36,[(0,0,4)]))) (RN (RN (RL (19,[])) (RL (39,[(2,0,2)]))) (RL (39,[(3,1,3),(1,3,4)])))) (RN (RN (RN (RL (16,[])) (RL (39,[(2,1,3),(1,1,3)]))) (RL (29,[(0,1,4)]))) (RN (RL (34,[(2,1,4)])) (RL (35,[(3,1,2)])))))) (RN (RN (RN (RN (RN (RL (2,[])) (RL (39,[(3,1,3),(2,1,4),(1,3,4)]))) (RL (39,[(1,3,4),(2,1,4)]))) (RN (RN (RL (35,[(2,0,2)])) (RL (39,[(2,0,1),(3,3,5)]))) (RL (37,[(2,2,4),(2,1,4)])))) (RN (RN (RN (RL (28,[(3,0,2)])) (RL (39,[(2,0,3)]))) (RL (39,[(3,3,4),(1,1,5),(2,1,4)]))) (RN (RL (36,[(2,0,4)])) (RL (35,[(2,0,1)]))))) (RN (RN (RN (RN (RL (29,[])) (RL (39,[(1,1,3),(3,4,5)]))) (RL (25,[]))) (RN (RN (RL (39,[(1,1,3)])) (RL (39,[(2,0,1)]))) (RL (31,[(0,0,1)])))) (RN (RN (RN (RL (30,[(3,0,1)])) (RL (39,[(1,1,3),(0,0,5)]))) (RL (35,[(2,0,2),(3,1,2),(1,0,1)]))) (RN (RL (21,[])) (RL (35,[(2,0,2),(3,3,4),(3,0,2)])))))))))
def stop_t : Tabs := (176,121,stop_C.map (mkCut true stop_Z),(RN (RN (RN (RN (RN (RN (RN (RL (13,9)) (RL (58,56))) (RN (RL (58,59)) (RL (29,20)))) (RN (RN (RL (45,44)) (RL (13,37))) (RN (RL (47,6)) (RL (35,49))))) (RN (RN (RN (RL (1,9)) (RL (13,7))) (RN (RL (63,59)) (RL (13,6)))) (RN (RN (RL (35,33)) (RL (58,24))) (RN (RL (17,48)) (RL (62,28)))))) (RN (RN (RN (RN (RL (45,37)) (RL (38,4))) (RN (RL (22,6)) (RL (47,7)))) (RN (RN (RL (47,43)) (RL (31,59))) (RN (RL (39,37)) (RL (51,57))))) (RN (RN (RN (RL (13,15)) (RL (31,11))) (RN (RL (30,14)) (RL (31,27)))) (RN (RN (RL (1,3)) (RL (35,41))) (RL (17,18)))))) (RN (RN (RN (RN (RN (RL (17,16)) (RL (22,16))) (RN (RL (21,20)) (RL (34,6)))) (RN (RN (RL (42,43)) (RL (63,43))) (RN (RL (38,6)) (RL (46,12))))) (RN (RN (RN (RL (52,20)) (RL (5,3))) (RN (RL (13,4)) (RL (23,4)))) (RN (RN (RL (42,40)) (RL (30,12))) (RL (42,10))))) (RN (RN (RN (RN (RL (52,48)) (RL (5,33))) (RN (RL (45,41)) (RL (1,43)))) (RN (RN (RL (45,15)) (RL (34,33))) (RN (RL (5,6)) (RL (53,20))))) (RN (RN (RN (RL (34,32)) (RL (60,56))) (RN (RL (35,3)) (RL (34,11)))) (RN (RN (RL (5,37)) (RL (54,20))) (RL (38,2))))))) (RN (RN (RN (RN (RN (RN (RL (31,15)) (RL (1,4))) (RN (RL (5,36)) (RL (29,28)))) (RN (RN (RL (5,4)) (RL (51,19))) (RN (RL (58,26)) (RL (38,32))))) (RN (RN (RN (RL (22,18)) (RL (35,2))) (RN (RL (51,59)) (RL (13,44)))) (RN (RN (RL (50,16)) (RL (1,37))) (RL (29,9))))) (RN (RN (RN (RN (RL (47,15)) (RL (60,44))) (RN (RL (50,59)) (RL (53,33)))) (RN (RN (RL (38,36)) (RL (34,3))) (RN (RL (13,12)) (RL (52,49))))) (RN (RN (RN (RL (17,25)) (RL (53,49))) (RN (RL (60,28)) (RL (34,0)))) (RN (RN (RL (50,48)) (RL (45,4))) (RL (35,32)))))) (RN (RN (RN (RN (RN (RL (52,36)) (RL (29,25))) (RN (RL (34,43)) (RL (39,7)))) (RN (RN (RL (17,49)) (RL (23,20))) (RN (RL (23,19)) (RL (50,25))))) (RN (RN (RN (RL (35,43)) (RL (1,33))) (RN (RL (17,19)) (RL (30,8)))) (RN (RN (RL (53,37)) (RL (31,20))) (RL (45,12))))) (RN (RN (RN (RN (RL (22,20)) (RL (1,41))) (RN (RL (51,49)) (RL (5,32)))) (RN (RN (RL (45,36)) (RL (34,41))) (RN (RL (46,44)) (RL (61,20))))) (RN (RN (RN (RL (34,2)) (RL (61,41))) (RN (RL (30,28)) (RL (35,11)))) (RN (RN (RL (50,18)) (RL (1,11))) (RL (46,14)))))))),RE)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_W : TabsP true stop_R stop_T stop_t := ⟨cutsGoodT stop_Y rfl,RTree.allB_ok rfl,RTree.allB_ok rfl⟩
noncomputable def stop_D4 : BTree StP := BL []
theorem stop_I4 : LevelNT true stop_T 4 stop_D4 := levelEmpty
noncomputable def stop_G5x0 : List StP := [([w31,w2,w32,w1,w4,w27],[3,4,7,16,21,34,36,37,49,103]),([w31,w32,w1,w4,w27],[1,3,4,7,8,10,15,16,34,37,49,116,122]),([w114,w2,w152,w1,w4,w5],[3,4,7,8,10,15,22,24,34,37,57,123]),([w86,w6,w2,w1,w4,w27],[1,2,3,4,6,8,9,10,15,16,34,36,127]),([w6,w153,w2,w1,w4,w27],[1,2,3,4,6,8,9,10,15,24,34,57,127]),([0x44cc44cc66ee66ee,w6,w1,w4,w5,w11],[1,2,3,4,7,9,11,22,24,55,61]),([w15,w65,w2,w40,w1,w4],[1,3,4,7,9,10,18,22,24,34,37,73]),([w34,0x8888888822222222,w6,w1,w4,w5],[1,3,7,8,14,15,18,23,24,26,55,128]),([w43,w73,w6,w2,w1,w5],[1,3,6,9,15,16,18,22,23,24,34,36,55]),([w34,w0,w1,w3,w66,w5],[1,2,4,7,9,18,19,22,23,27,55,69]),([w34,w0,0xc0c0f0f03030f0f0,w1,w3,w5],[1,3,5,9,17,22,23,26,29]),([w34,w0,0xf0f0c0c0f0f03030,w1,w3,w5],[1,2,3,4,5,8,9,15,17,23,26])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x0_ok : K true stop_T stop_t 4 stop_D4 stop_G5x0 = true := by decide +kernel
noncomputable def stop_G5x1 : List StP := [([w31,w32,w1,w4,w5,w27],[1,3,4,7,9,15,34,37,49,105,122]),([w114,w32,w1,w4,w5,w27],[1,3,4,7,8,10,15,34,36,37,49,122]),([w31,w154,w32,w1,w4,w5],[1,3,4,7,8,10,15,34,36,37,49,122]),([w70,w16,w6,w2,w1,w5],[1,2,3,5,6,11,21,28,36,87,123]),([w15,w29,w31,w32,w1,w4],[1,2,4,7,8,9,10,15,16,34,49,73]),([w2,w36,0xeac0eac0eae0eae0,w1,w4,w5],[1,4,6,7,11,15,21,24,37,38]),([w135,w2,w36,w1,w4,w5],[1,4,7,15,24,32,37,38,55,61,94]),([w43,w6,w2,w1,w66,w5],[1,4,7,9,23,34,36,37,55,69,83,124]),([w87,w65,w2,w1,w4,w5],[1,3,4,7,9,15,18,20,24,37,49,73]),([w73,w34,w0,w1,w3,w5],[1,3,5,9,15,17,22,23,26]),([w155,w28,w34,w0,w1,w5],[1,3,5,9,15,23,24,26,36,39]),([0x30333330c0ccccc,w34,w0,w1,w3,w5],[1,3,5,9,15,17,23,26,39]),([0x33330303cccc0c0c,w34,w0,w1,w3,w5],[1,2,3,4,5,6,7,9,15,17,22,23])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x1_ok : K true stop_T stop_t 4 stop_D4 stop_G5x1 = true := by decide +kernel
noncomputable def stop_G5x2 : List StP := [([w14,w114,w2,w1,w5,w27],[1,3,4,7,8,9,10,15,24,34,37,49]),([w14,w6,w2,w1,w27,w11],[1,3,6,8,9,15,22,24,34,36,57]),([w14,w17,w6,w2,w1,w27],[1,2,3,4,6,7,10,11,15,24,36]),([w43,w50,w6,w1,w64,w5],[1,2,6,9,10,24,32,34,36,37,55,185]),([w14,w6,w36,w1,w5,w11],[1,3,6,9,11,16,22,24,55,61]),([w29,w14,w6,w36,w1,w5],[1,3,4,6,7,8,9,10,13,15,24,37,61]),([w15,w14,w65,w2,w1,w5],[1,3,4,7,9,10,11,15,18,24,34,37,73])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G5x2_ok : K true stop_T stop_t 4 stop_D4 stop_G5x2 = true := by decide +kernel
noncomputable def stop_D5 : BTree StP := (BN (BN (BN (BN (BL stop_G5x0) (BL stop_G5x1)) (BL [])) (BL [])) (BL stop_G5x2))
theorem stop_I5 : LevelNT true stop_T 5 stop_D5 := (LN (LN (LN (LN (LL stop_B stop_W stop_I4 stop_G5x0_ok) (LL stop_B stop_W stop_I4 stop_G5x1_ok)) levelEmpty) levelEmpty) (LL stop_B stop_W stop_I4 stop_G5x2_ok))
noncomputable def stop_G6x0 : List StP := [([w6,w2,w32,w1,w4,w5,w27],[1,2,3,4,6,7,9,10,13,15,34,36,88,127,133,193,0]),([w6,w32,w1,w4,w5,w27],[1,2,3,4,6,7,8,9,10,13,15,34,36,38,57,122,127,133,0]),([w50,w6,w1,w4,w5,w27],[1,2,3,4,6,7,8,9,10,13,15,24,34,36,37,57,92,122,133]),([w6,w2,w1,w4,w27,w67],[1,2,3,4,6,8,9,10,15,24,34,37,38,57,122,127,128]),([w31,w6,w2,w1,w4,w27],[1,2,3,4,6,7,8,9,10,14,15,16,24,34,57,122,127,128,209,0]),([0xaa00aa0022002200,w2,w1,w4,w5,w27],[1,3,4,8,9,10,15,16,18,24,34,37,38,41,43,57,122,128,133]),([w30,w6,w2,w1,w4,w5,w27],[1,3,4,6,8,10,14,15,18,21,24,34,36,37,43,57,67,127]),([w6,w2,w40,w1,w4,w5,w27],[1,3,4,7,8,10,14,16,22,24,34,36,37,43,57,104,122]),([w6,w2,w152,w1,w4,w5,w27],[1,3,4,8,10,14,15,16,18,22,24,34,36,37,57,66,123,0]),([w16,w31,w32,w1,w4,w5],[1,3,6,7,8,9,15,16,28,36,37,38,73,88,122,126,129,0]),([w154,w6,w2,w1,w4,w5],[1,2,3,4,6,7,8,10,14,15,18,24,43,57,88,122,127,133]),([w34,w7,w0,w1,w3,w4,w5],[1,2,3,4,5,7,13,14,18,19,23,26,30,66,123]),([w15,w6,w32,w1,w4,w5,w11],[1,2,3,4,6,7,9,11,13,15,16,36,49,73,122,125,127,130,135]),([w15,w50,w6,w1,w4,w5,w11],[1,2,3,4,6,7,8,9,10,11,13,15,16,24,36,37,122,125,130]),([w43,w50,w6,w1,w4,w5,w11],[1,2,3,6,8,9,10,11,13,18,24,32,36,37,125,133,0]),([w15,w31,w6,w2,w99,w1,w4],[1,2,3,4,6,7,8,10,11,14,15,16,36,49,86,124,125,130]),([w15,w6,w2,w99,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,15,16,38,122,123,125,127,130]),([w15,w31,w6,w2,w1,w4,w11],[1,2,3,4,6,7,8,9,10,11,15,16,24,49,86,124,125,130])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x0_ok : K true stop_T stop_t 5 stop_D5 stop_G6x0 = true := by decide +kernel
noncomputable def stop_G6x1 : List StP := [([w6,w36,w1,w4,w5,w11],[1,2,3,4,6,7,9,11,13,22,24,32,38,61,122,123,127,128,263,0]),([w15,w86,w6,w2,w1,w4,w5],[1,2,3,4,6,7,9,11,13,15,16,24,43,122,128,130]),([w43,w86,w6,w2,w1,w4,w5],[1,2,3,4,6,8,9,10,13,15,16,18,23,24,43,122,124,127,0]),([w34,w0,w80,w1,w3,w4,w5],[1,3,4,5,7,14,17,22,23,26,30,68,123,132]),([w34,w0,0xc0c0c0c030303030,w1,w3,w4,w5],[1,2,4,7,8,9,18,29,33,39,65,67,69,89,123,128,131,132]),([0x33330000cccc0000,w34,w0,w1,w3,w5],[1,2,3,4,5,7,8,9,13,15,17,23,26,123,132,0]),([w28,w34,w0,w1,w4,w5],[3,5,7,8,14,21,23,24,25,26,28,36,37,52,97,123,128,130,149,0]),([w17,w0,w2,w1,w3,w66,w5],[1,2,3,4,5,6,7,9,10,12,13,15,17,19,31,69]),([w73,w17,w0,w1,w3,w5,w11],[1,2,3,4,5,7,9,10,13,17,23,26,29,124])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x1_ok : K true stop_T stop_t 5 stop_D5 stop_G6x1 = true := by decide +kernel
noncomputable def stop_G6x2 : List StP := [([w6,w2,w1,w4,w27,w11],[1,2,3,4,6,8,9,10,22,24,30,34,38,57,122,123,127,128,133,0]),([w17,w6,w2,w1,w4,w27],[1,2,3,4,6,7,8,10,11,15,24,34,38,57,123,127,128,133,0]),([w16,w6,w153,w2,w1,w4,w5],[1,2,3,5,6,8,9,10,15,16,24,26,28,37,55,122,126,127,133,0]),([w31,w156,w0,w32,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,12,13,15,49,93,122,126,256]),([w31,w65,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,11,13,15,43,49,72,128,168]),([w15,w31,w2,w32,w1,w4,w5],[1,2,3,4,6,7,9,10,13,15,16,36,43,49,88,94,122,124,128,0]),([w6,w2,w36,w1,w4,w5,w67],[1,3,4,6,7,9,10,13,15,16,24,37,38,61,111,127,128]),([w155,w34,w0,w1,w3,w5,w11],[1,2,3,4,5,8,9,15,17,23,26,30,32,39,213]),([0x2222222288888888,w34,w0,w1,w3,w4,w5],[2,3,4,5,7,8,13,14,15,17,19,23,26,39,55]),([w43,w73,w0,w2,w1,w3,w5],[1,3,4,5,6,7,9,13,16,17,19,20,22,23,27,124,165,0]),([w17,0x80aa80aaa0aaa0aa,w0,w2,w1,w4,w5],[2,3,4,5,6,8,10,11,13,14,15,16,24,26,38,39])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x2_ok : K true stop_T stop_t 5 stop_D5 stop_G6x2 = true := by decide +kernel
noncomputable def stop_G6x3 : List StP := [([w16,w31,w2,w32,w1,w4,w5],[1,3,4,6,7,9,10,15,16,18,36,37,43,72,73,126,133,0]),([w16,w86,w6,w2,w1,w4,w5],[1,2,3,6,8,9,10,13,15,16,28,36,43,122,126,127,133,0]),([w29,w31,w0,w32,w1,w4,w5],[1,2,3,4,6,7,8,9,11,12,13,15,52,122,144,217,229,0]),([w15,w31,w2,w1,w4,w67],[1,2,3,4,6,7,8,9,10,13,14,15,16,24,37,38,49,81,122,130]),([w15,w29,w6,w2,w40,w1,w4],[1,2,3,4,7,8,10,14,15,16,22,24,34,36,51,130,0]),([w34,w6,w0,w1,w4,w5],[1,2,3,4,5,7,13,14,18,23,24,26,30,123,128,130,131,172,0]),([w6,w0,w2,w1,w66,w5,w11],[1,2,3,4,6,9,10,12,13,15,16,23,24,25,31,129,147,0]),([w87,w6,w2,w1,w4,w5,w11],[1,2,3,4,7,8,9,11,22,24,25,32,42,47,122,124,125,127,130]),([0xa0a0a0a2a2a2a2a,w6,w2,w1,w4,w5,w11],[1,2,3,4,6,7,8,9,11,18,22,23,24,25,42,47,122,124,125,127]),([w34,0x8888888822222222,w0,w1,w3,w4,w5],[1,2,3,4,5,7,8,13,14,15,17,23,26,87,123,128,132,0]),([0x30303030c0c0c0c0,w34,w0,w1,w3,w4,w5],[1,3,4,5,7,8,14,15,17,23,26,41,44,75,123,132]),([w0,w33,w1,w3,w66,w5,w11],[1,2,3,4,6,7,8,9,12,17,22,25,31,0]),([w73,w89,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,9,16,17,23,25,41,54,56]),([w70,w17,w0,w2,w1,w3,w5],[1,2,3,4,5,6,8,9,11,12,15,17,19,21,39,95]),([w28,w0,w2,w1,w66,w5,w11],[1,2,3,4,6,7,9,12,13,15,23,31,36,43,52,125]),([w158,w17,w0,w2,w1,w4,w5],[2,3,4,5,7,8,11,13,14,15,21,24,26,38,47,51])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x3_ok : K true stop_T stop_t 5 stop_D5 stop_G6x3 = true := by decide +kernel
noncomputable def stop_G6x4 : List StP := [([w114,w6,w2,w1,w4,w5,w27],[1,2,3,4,6,7,8,9,10,15,34,43,92,122,128,209,0]),([w31,w0,w32,w1,w4,w5,w11],[1,2,3,4,6,7,9,12,13,15,16,49,122,125,126,135]),([w29,w6,w36,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,13,22,24,38,61,123,127,128,130,264,0]),([w6,0xc0c0c0c0eaeaeaea,w2,w1,w4,w5],[1,2,3,4,6,7,9,11,13,16,18,24,30,38,52,122,127,128]),([w15,w65,w2,w1,w4,w5],[1,2,3,4,6,7,9,10,11,13,18,24,30,38,49,123,128,154,168,0]),([w15,w6,w2,w1,w136,w4,w5],[1,2,3,4,6,9,11,15,16,22,24,38,41,122,123,125,127,130]),([w43,w6,w2,w80,w1,w4,w5],[1,2,3,6,7,9,18,22,23,24,30,32,38,57,61,68,123,125,148]),([w73,w6,w0,w2,w1,w5,w11],[1,2,3,4,5,6,9,10,12,13,15,16,20,23,24,25,102,124,129,147,0]),([w155,w34,w0,w1,w3,w5],[1,2,3,4,5,8,9,10,15,17,23,26,39,91,113,123,132,172,0]),([w17,w0,w1,w3,w66,w5,w11],[1,2,3,4,5,7,8,9,17,23,69,165]),([w73,w28,w0,w2,w1,w5,w11],[1,3,5,6,7,9,13,16,20,22,23,25,28,36,43,124,125,165])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x4_ok : K true stop_T stop_t 5 stop_D5 stop_G6x4 = true := by decide +kernel
noncomputable def stop_G6x5 : List StP := [([w15,w29,w6,w32,w1,w4,w5],[1,2,3,4,7,8,9,10,11,13,15,16,26,34,36,122,130,229,0]),([0x44cc44cceeeeeeee,w6,w2,w1,w4,w5],[1,2,3,4,7,11,13,14,15,16,18,24,41,61,122,127,128,130,154]),([w15,w29,w31,w6,w2,w1,w4],[1,2,3,4,6,7,8,9,10,11,15,16,24,26,34,49,120,122,130,0]),([w6,0xc0c0c0c0e0e0e0e0,w2,w36,w1,w4,w5],[1,2,3,4,6,7,11,13,14,15,16,18,24,39,61,66,122,0]),([w44,w6,w2,w36,w1,w4,w5],[1,2,3,4,6,7,9,13,15,16,18,21,24,61,63,122,128,0]),([w15,w2,w157,w1,w4,w5],[1,2,3,4,6,7,9,11,13,16,18,21,24,30,38,49,122,124,133,154]),([w15,w6,w33,w1,w4,w11],[1,2,3,4,6,7,8,9,13,22,23,24,26,32,38,41,44,123,127,128,130,131]),([w15,w6,w65,w2,w1,w4,w5],[1,2,3,4,6,7,9,11,13,15,16,49,122,128,130,168]),([w15,w135,w2,w1,w4,w5],[1,2,3,4,6,7,9,13,18,24,30,32,38,41,94,122,128,0]),([w73,w0,w33,w1,w3,w5,w11],[1,2,3,4,5,6,7,9,10,12,13,17,20,22,23,25,29,0]),([w89,w0,w2,w1,w3,w66,w5],[1,2,3,4,5,6,9,16,17,23,25,41,54,56]),([w43,w0,w2,w1,w3,w66,w5],[1,2,3,4,6,9,10,12,13,15,16,17,19,23,31,124,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x5_ok : K true stop_T stop_t 5 stop_D5 stop_G6x5 = true := by decide +kernel
noncomputable def stop_G6x6 : List StP := [([w17,w6,w2,w1,w4,w5,w27],[1,3,4,6,7,8,9,10,15,24,34,37,38,43,55,127,128,154]),([w16,w31,w2,w1,w4,w5,w67],[1,3,4,5,6,7,8,9,10,15,18,37,38,43,49,55,81,126,128]),([w31,w154,w6,w2,w1,w4,w5],[1,2,3,4,6,7,8,9,10,15,24,34,43,49,122,0]),([w6,w2,w1,0xf2f2f2f222222222,w4,w5],[1,2,3,4,8,9,10,15,18,22,24,32,34,38,118,122,127]),([w16,w135,w2,w1,w4,w5],[1,2,3,5,6,7,8,14,15,18,20,21,28,36,55,122,123,128]),([w6,w0,0xeecceecc00000000,w1,w4,w11],[1,2,3,4,6,7,8,9,13,18,20,26,32,36,41,117,126,127,129]),([w6,w0,w33,w99,w1,w4],[2,3,4,6,7,8,12,13,14,18,20,21,26,32,36,68,126,127,129]),([w15,w31,w156,w6,w2,w1,w4],[1,2,3,4,6,7,8,10,11,14,15,16,24,26,34,49]),([w0,w33,w1,w100,w4,w11],[2,5,7,8,9,13,19,20,21,22,26,27,35,42,70,82,126,128,129])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x6_ok : K true stop_T stop_t 5 stop_D5 stop_G6x6 = true := by decide +kernel
noncomputable def stop_G6x7 : List StP := [([w31,w6,w2,w1,w4,w5,w27],[1,2,3,4,6,7,8,9,10,15,24,34,43,72,122,128,0]),([w114,w2,w1,w4,w5,w27],[1,3,4,6,7,8,9,10,15,24,34,37,38,43,57,97,122,123,128,133,209,0]),([w70,w16,w0,w2,w1,w3,w5],[1,3,5,6,11,12,15,19,21,25,28,45,107,123,133,251,0]),([w70,w7,w0,w2,w3,w5],[1,2,3,4,5,6,9,11,12,18,19,21,53,108,123,142,186,202]),([w31,w0,w99,w32,w1,w4,w5],[1,2,3,4,6,7,9,12,13,15,16,49,93,122,125,126,135]),([w29,w31,w0,w32,w1,w4],[1,2,3,4,6,7,8,11,12,14,16,18,22,52,122,126,129,144,217,257]),([0x44cc44cc44ee44ee,w6,w2,w36,w1,w4,w5],[1,2,3,4,6,7,9,10,11,13,16,24,37,43,61,122,127]),([w70,w6,w0,w2,w1,w5],[1,2,3,4,5,6,8,9,11,12,16,18,21,24,25,123,129,151,202,203,0]),([w65,w0,w2,w40,w1,w4,w5],[1,2,3,4,5,6,7,10,13,14,20,22,24,71,123,0]),([w29,w87,w6,w2,w1,w4,w5],[1,2,3,4,8,9,10,11,15,16,24,25,26,42,76,122,130,0]),([w158,w0,w33,w2,w1,w4,w5],[2,3,4,8,11,12,14,15,16,21,24,38,76,78,123,125,128]),([0xf0f02222f2f2,w0,w2,w1,w3,w5,w11],[1,2,4,6,7,8,9,11,12,15,18,19,23,41,129,165]),([w28,w70,w0,w2,w1,w5],[1,3,5,8,9,11,12,21,25,28,36,37,43,47,123,125,151]),([w70,w0,w2,w45,w3,w5],[1,2,3,4,5,6,9,11,12,19,21,25,54,91,142,151,186,202])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x7_ok : K true stop_T stop_t 5 stop_D5 stop_G6x7 = true := by decide +kernel
noncomputable def stop_G6x8 : List StP := [([0x303333300000000,w70,w0,w2,w1,w3,w5],[1,2,3,4,5,6,8,9,11,12,13,15,17,19,21,39,133])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x8_ok : K true stop_T stop_t 5 stop_D5 stop_G6x8 = true := by decide +kernel
noncomputable def stop_G6x9 : List StP := [([w14,w0,w2,w1,w3,w27,w11],[1,5,6,8,9,16,17,19,20,22,23,27,31,34,126,0]),([w14,w17,w0,w2,w1,w3,w27],[1,2,4,5,6,7,8,10,11,12,15,16,17,19,26,0]),([w14,w0,w2,w79,w1,w3,w11],[1,5,6,8,9,11,15,16,18,19,20,23,31]),([w14,w16,w6,w2,w1,w5,w11],[1,2,3,6,7,8,9,11,15,28,36,58,83,87,122,124,126,129,147,0]),([w16,w17,w6,w2,w24,w1,w5],[1,2,3,5,6,7,8,9,11,15,21,26,28,36,39,55,122,133]),([w14,w16,w17,w6,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,15,18,26,36,55,122,124,0]),([w7,w0,w2,w88,w3,w5],[1,2,3,4,5,8,9,12,13,18,19,21,23,31,46,123,126,133]),([w17,w74,w7,w2,w24,w3,w5],[1,2,4,5,6,8,9,11,13,15,16,17,26,123]),([w50,w6,w0,w1,w64,w5,w11],[1,2,3,4,5,6,9,10,12,13,16,24,25,29,30,31,129,0]),([w6,w2,w36,w24,w1,w5],[1,2,3,4,6,7,9,11,13,15,16,21,24,35,36,39,61,122,123,125,145]),([w15,w29,w14,w6,w2,w1,w5],[1,2,3,4,7,8,9,10,11,15,16,26,34,36,58,122,124,0]),([w65,w0,w2,w24,w1,w5],[1,3,5,6,7,9,11,12,13,15,20,21,24,28,35,37,122,123,126,129]),([w14,w0,w36,w1,w3,w5,w11],[1,5,6,9,11,13,15,16,17,19,22,23,29,55,126,0]),([w15,w0,w2,w1,w88,w3,w5],[1,2,3,4,5,8,9,11,13,17,19,20,21,60,123,131]),([w14,w34,w0,w1,w3,w5,w11],[1,2,3,4,5,6,7,8,9,15,17,22,23,26,58,132,0]),([w0,w2,w45,w88,w3,w5],[1,2,3,4,5,8,9,12,13,17,19,20,21,23,46,126,149,151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x9_ok : K true stop_T stop_t 5 stop_D5 stop_G6x9 = true := by decide +kernel
noncomputable def stop_G6x10 : List StP := [([w6,w2,w24,w1,w5,w27],[1,2,3,4,6,7,8,9,15,21,24,34,35,36,43,57,122,123,133]),([w14,w6,w2,w1,w5,w27],[1,2,3,4,6,7,8,9,10,15,18,22,24,34,36,43,57,83,122,123,124,0]),([w16,w6,w2,w24,w1,w5,w11],[1,2,3,5,6,7,8,9,11,15,21,28,36,87,122,123,126,133,0]),([w14,w6,w2,w36,w1,w5],[1,2,3,4,6,7,9,10,11,13,15,16,18,24,36,61,83,122,124,125,0]),([w15,w14,w6,w2,w1,w5,w11],[1,2,3,4,6,8,9,11,15,16,24,36,58,83,122,124,125,131,147,0]),([w6,w0,w2,w1,w88,w5],[1,2,3,4,5,8,9,11,12,13,20,21,23,24,29,35,123,126,131,133]),([w86,w6,w0,w2,w1,w64,w5],[1,2,3,4,5,6,7,13,15,16,43,127,201]),([w43,w14,w6,w2,w1,w5,w11],[1,2,3,4,6,8,9,11,15,18,23,24,36,41,58,124,125,0]),([w43,w6,w2,w1,w64,w5],[1,2,3,4,6,7,9,10,13,18,22,23,24,30,32,34,38,123,127,128,185,201,0]),([w14,w65,w0,w2,w1,w5],[1,2,3,4,5,6,7,9,11,12,13,15,18,20,24,52,122,126,129,247,0]),([w29,w14,w0,w36,w1,w3,w5],[1,2,4,5,6,8,9,10,11,13,15,17,19,26,29,60,102,122,0]),([w15,w14,w0,w33,w1,w3,w11],[1,2,3,4,5,6,8,9,13,17,19,22,26,27,41,58,131]),([w34,w0,w1,w3,w64,w5],[1,2,3,4,5,7,9,13,17,23,30,33,42,110,123,128,132,0]),([w115,w34,w0,w1,w3,w5],[2,3,4,5,9,10,17,21,23,25,26,91,123,128,132]),([w34,w0,w24,w1,w3,w5],[1,2,3,4,5,7,8,9,13,17,23,26,27,35,39,95,123,132,151,0]),([w14,w34,w0,w1,w3,w5],[1,2,3,4,5,9,10,13,15,17,23,26,41,123,131,132,149,0]),([w0,w1,w88,w3,w5,w11],[1,2,3,5,8,9,11,12,13,15,17,19,21,23,29,123,126,131,151]),([w28,w0,w2,w1,w88,w5],[1,3,5,8,9,11,12,20,21,23,28,29,36,37,43,123,125,126,133,149])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G6x10_ok : K true stop_T stop_t 5 stop_D5 stop_G6x10 = true := by decide +kernel
noncomputable def stop_D6 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (stop_G6x0 ++ stop_G6x1)) (BL stop_G6x2)) (BL stop_G6x3)) (BN (BN (BL stop_G6x4) (BL stop_G6x5)) (BN (BL stop_G6x6) (BL stop_G6x7)))) (BL [])) (BL stop_G6x8)) (BN (BL stop_G6x9) (BL stop_G6x10)))
theorem stop_I6 : LevelNT true stop_T 6 stop_D6 := (LN (LN (LN (LN (LN (LN (LA (LL stop_B stop_W stop_I5 stop_G6x0_ok) (LL stop_B stop_W stop_I5 stop_G6x1_ok)) (LL stop_B stop_W stop_I5 stop_G6x2_ok)) (LL stop_B stop_W stop_I5 stop_G6x3_ok)) (LN (LN (LL stop_B stop_W stop_I5 stop_G6x4_ok) (LL stop_B stop_W stop_I5 stop_G6x5_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x6_ok) (LL stop_B stop_W stop_I5 stop_G6x7_ok)))) levelEmpty) (LL stop_B stop_W stop_I5 stop_G6x8_ok)) (LN (LL stop_B stop_W stop_I5 stop_G6x9_ok) (LL stop_B stop_W stop_I5 stop_G6x10_ok)))
noncomputable def stop_G7x0 : List StP := [([w16,w6,w2,w1,w4,w5,w27],[1,2,3,5,6,8,10,14,15,20,25,28,31,34,36,41,122,123,125,126,127,129,133,228]),([w6,w2,w1,w4,w5,w27],[1,2,3,4,6,7,8,9,10,15,18,20,24,34,38,43,122,123,124,125,128,133,134,194,228,0]),([w75,w2,w1,w3,w4,w5,w27],[1,2,3,5,7,10,11,12,14,17,20,25,28,31,33,34,48,122,123,125,126,128,129,133,0]),([w30,w0,w2,w1,w3,w4,w5,w27],[1,2,3,4,5,6,8,10,12,14,15,17,20,21,29,31,33,34,67,126,127,135,0]),([w0,w2,w40,w1,w3,w4,w5,w27],[1,2,3,4,5,7,8,10,14,16,17,20,31,33,56,57,71,122,159,0]),([w0,w2,w152,w1,w3,w4,w5,w27],[1,2,3,4,5,8,10,14,15,16,17,20,31,33,34,56,122,123,126,128,160,0]),([w0,w2,w1,0xff00ff0022002200,w4,w5,w27],[1,2,3,5,7,8,10,11,12,14,17,20,25,31,33,34,56,70,122,123,125,126,128,129,133,0]),([w16,w6,w2,w79,w1,w4,w5],[1,2,3,4,5,6,7,8,13,14,15,18,20,28,31,36,41,119,122,125,126,127,129,130,133,161]),([w16,w46,w2,w1,w3,w4,w5,w11],[1,2,3,6,7,8,9,11,15,16,19,25,28,41,42,62,122,125,128,133,134,179]),([w16,w0,w2,w137,w1,w3,w4,w5],[1,3,5,6,8,10,12,13,15,19,28,31,41,45,46,62,122,123,125,126,133]),([w29,w17,w7,w0,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,10,11,13,14,15,18,19,26,53,66,123,128,132,0]),([w31,w0,w2,w32,w1,w4,w5],[1,2,3,4,6,7,9,10,11,12,13,14,15,18,42,43,49,72,93,122,123,124,125,126,129,138,141,157,193,239,0]),([w15,w6,w2,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,9,10,11,18,22,30,32,38,51,122,123,124,125,127,128,130,134,135,154,169,0]),([w15,w17,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,13,15,18,26,32,38,44,51,122,123,124,125,127,128,130,131,135,154,182])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x0_ok : K true stop_T stop_t 6 stop_D6 stop_G7x0 = true := by decide +kernel
noncomputable def stop_G7x1 : List StP := [([0x3f3f3f3f00000000,w6,w0,w2,w1,w4,w5],[2,3,4,5,6,10,11,12,13,14,18,24,30,39,51,122,123,124,126,127,129,130,141]),([w43,w6,w2,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,9,10,11,18,22,23,30,32,38,122,123,124,125,127,128,169,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x1_ok : K true stop_T stop_t 6 stop_D6 stop_G7x1 = true := by decide +kernel
noncomputable def stop_G7x2 : List StP := [([w0,w2,w1,w3,w4,w27,w11],[1,2,4,5,6,8,10,12,14,17,20,22,23,27,31,32,33,34,40,122,123,126,127,128,135,0]),([0x3333333320202020,w0,w2,w1,w3,w4,w5],[2,3,4,5,7,10,12,14,15,17,19,21,29,31,48,50,122,123,126,127,128,129,132,133,135,148]),([w0,w2,0xdfdfdfdfcccccccc,w1,w3,w4,w5],[1,5,7,8,10,12,14,19,22,27,28,31,35,40,45,50,122,123,126,127,129,132,133,135,148]),([w17,w74,w7,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,13,15,16,17,26,66,122,124,132,0]),([0x1133113300000000,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,13,15,18,26,32,36,42,44,122,123,124,126,127,129,130,131,135]),([w6,w0,0xbb33bb3300000000,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,13,14,15,18,24,26,32,44,47,51,122,123,124,126,127,129,130,131,141,159]),([w15,w6,w2,w1,w4,w5,w67],[1,2,3,4,5,6,7,8,9,10,11,13,15,18,37,38,122,123,124,128,131,194,0]),([0x3333333322002200,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,15,18,24,26,29,32,42,122,123,124,126,127,129,131,135]),([w15,w31,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,10,11,13,14,18,30,43,49,122,123,124,125,128,130,154,0]),([w29,w31,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,11,15,25,43,72,109,122,123,126,128,130,144,168,218,0]),([w86,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,10,13,14,18,30,32,43,122,123,124,126,127,129,144,173,219,265,0]),([w6,w0,w153,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,13,18,24,26,32,37,44,122,123,124,126,127,129,130,131,172,248,0]),([w0,w36,w1,w3,w4,w5,w11],[1,2,4,5,6,7,11,13,14,17,22,23,27,32,33,40,44,55,122,123,127,128,132,135,0]),([w17,w0,w2,w1,w3,w4,w101],[2,3,4,5,6,7,10,12,14,15,17,19,20,21,29,31,32,46,121,126,127]),([w0,w2,w137,w1,w3,w4,w11],[1,2,4,5,6,8,10,12,14,19,20,21,23,30,31,32,35,46,126,127,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x2_ok : K true stop_T stop_t 6 stop_D6 stop_G7x2 = true := by decide +kernel
noncomputable def stop_G7x3 : List StP := [([w17,0x3f003f000f000f00,w0,w2,w1,w4,w5],[2,3,5,6,8,10,11,12,14,15,17,26,29,33,39,50,70,122,124,126,129,131,142,0]),([w17,w0,w2,w1,w100,w4,w5],[2,3,5,7,8,10,11,12,14,15,17,21,26,29,33,50,70,100,122,123,124,126,128,129,131,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x3_ok : K true stop_T stop_t 6 stop_D6 stop_G7x3 = true := by decide +kernel
noncomputable def stop_G7x4 : List StP := [([w0,w2,w40,w1,w3,w4,w5,w116],[1,3,5,6,7,8,14,16,17,19,28,37,47,52,56,85,126]),([w0,w2,0xf0f0f0f080808080,w1,w3,w4,w5,w116],[1,2,3,5,6,7,8,10,14,16,17,19,37,56,82,122,126,127]),([w30,w0,w2,w79,w1,w3,w4,w5],[1,2,4,5,6,8,9,10,15,19,20,21,29,31,35,42,67,126,127,132]),([w16,w6,w2,w1,w4,w5,w67],[1,2,3,5,6,7,8,9,10,11,13,15,18,28,37,38,81,122,123,125,126,127,128,129,194,0]),([w16,w31,w6,w2,w1,w4,w5],[1,2,3,5,6,7,8,9,10,11,13,14,15,18,28,43,49,122,125,126,127,129,130,0]),([w16,w0,w2,w1,w3,w4,w5,w101],[3,6,8,9,10,11,15,19,25,28,31,37,39,42,62,69,122,126,127,130]),([w7,w0,w33,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,10,11,13,14,18,19,23,44,53,65,66,123,128,132,0]),([w6,w0,w2,w1,w4,w5,0xffffffffc0c0c0c0],[1,2,3,4,5,6,7,11,12,14,18,22,24,29,30,41,51,122,123,124,125,126,127,128,129,141]),([w6,w0,w2,w1,w4,w5,w101],[2,3,4,5,6,7,10,11,12,14,18,21,22,24,29,30,31,122,123,126,127,128,129]),([w6,w0,w2,w137,w1,w4,w5],[1,2,3,4,5,6,10,11,12,13,14,18,24,30,31,41,122,123,124,125,126,127,129,130]),([w6,w0,w33,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,11,12,13,14,18,22,23,24,25,30,41,44,123,126,127,128,129,130,131,0]),([w29,w17,w6,w0,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,13,14,18,22,24,25,26,30,44,69,123,126,127,128,130,131,221,0]),([w15,w44,w0,w33,w2,w1,w3,w4],[1,2,3,4,5,7,11,14,15,16,17,19,20,21,29,46,47,48,50,51,60,90,126,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x4_ok : K true stop_T stop_t 6 stop_D6 stop_G7x4 = true := by decide +kernel
noncomputable def stop_G7x5 : List StP := [([w15,w29,w0,w2,w40,w1,w3,w4],[1,2,3,4,5,7,8,10,14,16,17,20,22,27,31,33,50,51,74,130,0]),([w34,w0,w1,w3,w4,w5],[1,2,3,4,5,7,13,14,17,23,26,30,123,128,130,131,132,0]),([w0,w33,w80,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,12,14,17,20,22,23,29,40,44,68,75,123,126,128,132,0]),([w70,w0,w2,w1,w3,w5,w11],[1,2,4,5,6,8,9,11,12,16,18,19,21,22,23,25,27,123,124,142,150,151,186,215,0]),([w0,w2,w1,w3,w66,w5,w11],[1,2,4,5,6,7,9,10,12,13,16,18,19,22,23,25,27,31,123,125,142,147,150,165,211,216,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x5_ok : K true stop_T stop_t 6 stop_D6 stop_G7x5 = true := by decide +kernel
noncomputable def stop_G7x6 : List StP := [([w46,w2,w1,w3,w4,w5,w27],[1,2,3,5,10,11,12,14,17,20,25,28,33,41,48,54,57,106,122,128,134,155,179]),([w17,w0,w2,w1,w3,w4,w27],[1,2,4,5,6,7,8,10,11,15,17,20,26,31,32,33,42,48,122,123,126,127,128,133,135,0]),([w0,w2,w79,w1,w3,w4,w11],[1,2,4,5,6,7,8,10,11,12,14,19,20,23,30,31,32,35,122,126,127,132,133,135,0]),([w16,w6,w2,w1,w4,w5,w11],[1,2,3,5,6,7,8,10,11,14,18,22,25,28,30,32,36,122,124,125,126,127,128,129,133,134,141,0]),([w16,w17,w6,w2,w1,w4,w5],[2,3,5,6,7,8,11,13,14,15,18,21,26,28,32,36,68,122,124,126,127,129,133,134,141,145,0]),([w0,w33,w2,w1,w3,w4,w5,w160],[3,4,6,9,10,11,13,15,19,21,23,31,37,42,44,123,125,153]),([w6,w0,w32,w1,w4,w5,w11],[1,2,3,4,6,7,9,11,12,13,18,22,25,30,32,36,42,73,122,124,125,126,127,129,130,135,144,173,0]),([w6,w0,w2,w1,w4,w5,0xffffffffeecceecc],[1,2,3,4,5,6,7,8,9,10,11,13,18,24,30,32,42,122,123,124,125,126,127,128,129,135,144]),([w6,w0,w2,w1,w4,w5,0xffffffff44cc44cc],[1,2,3,4,5,6,7,10,12,13,14,18,24,30,32,47,51,122,123,124,126,127,128,129,141,144]),([w50,w6,w0,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,10,11,12,13,14,18,22,24,25,30,32,37,122,124,125,126,127,129,130,131,141,144,173,181,242,0]),([w6,w0,w2,w99,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,18,22,25,30,32,36,42,122,123,124,125,126,127,129,130,135,144,173,0]),([w31,w156,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,11,15,21,25,43,72,122,126,127,130,133,260,0]),([w6,w0,w2,w40,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,10,12,14,16,20,22,24,25,47,85,122,124,126,127,130,172,0]),([w6,w0,w2,w80,w1,w4,w5,w11],[1,2,3,5,6,7,12,14,18,20,22,23,24,29,32,40,68,123,124,126,127,144,146,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x6_ok : K true stop_T stop_t 6 stop_D6 stop_G7x6 = true := by decide +kernel
noncomputable def stop_G7x7 : List StP := [([w17,w74,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,13,15,18,26,32,42,44,122,124,125,127,130,131,135,172]),([w0,w2,w1,w3,w4,w101,w11],[2,3,4,5,6,7,10,12,14,18,19,21,22,23,27,29,31,32,40,46,71,122,126,127]),([w87,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,7,8,11,14,16,17,25,47,56,122,124,125,126,127,130,0]),([w0,w117,w1,w3,w4,w5,w11],[2,3,4,5,6,7,8,10,12,13,14,17,18,20,21,22,23,27,32,40,75,122,123,124,127,128,131,132]),([w0,w2,w1,w100,w4,w5,w11],[2,5,7,8,10,11,12,14,19,21,22,27,35,40,50,70,100,122,123,124,126,128,129,131,142,176,0]),([0xa0a0a0a2a2a2a2a,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,7,8,11,14,17,23,25,32,47,56,122,123,124,125,126,127,150,0]),([w0,w2,w1,0xff00ff00cf00cf00,w4,w5,w11],[2,4,5,6,7,8,10,11,12,14,19,21,22,23,27,32,35,40,122,123,124,126,127,128,129,135,142,176])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x7_ok : K true stop_T stop_t 6 stop_D6 stop_G7x7 = true := by decide +kernel
noncomputable def stop_G7x8 : List StP := [([w15,w6,w2,w32,w1,w4,w5],[1,2,3,4,6,7,9,10,11,12,13,15,16,18,38,49,73,122,123,125,127,128,130,154,193,0]),([w15,w50,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,15,16,18,37,96,122,123,125,128,130,133,154,0]),([w15,w6,0xcccccccc44444444,w2,w1,w4,w5],[1,2,3,4,5,7,8,9,11,13,16,18,34,37,38,41,44,84,122,123,125,128,130,156]),([w15,w6,w39,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,16,18,29,30,38,51,75,122,123,124,125,128,130,133,154,0]),([w15,w30,w6,w2,w1,w4,w5],[1,2,3,4,5,6,8,9,11,16,18,21,29,30,38,52,67,122,123,124,125,127,128,130]),([w15,w6,w2,w40,w1,w4,w5],[1,2,3,4,5,7,9,10,11,13,16,18,20,22,30,32,38,99,122,123,125,128,130,148,154,0]),([w15,w44,w6,w2,w1,w4,w5],[1,2,3,4,5,7,9,11,13,16,18,20,21,30,32,38,63,122,123,128,131,0]),([w0,w2,0xe0e0e0e0c0c0c0c0,w118,w1,w3,w4,w5],[1,2,4,5,6,7,10,11,12,14,15,18,19,40,53,122,126,127]),([w0,w2,0xeaeaeaeac0c0c0c0,w1,w3,w4,w5],[1,2,3,4,5,6,7,11,12,14,16,17,21,27,44,53,54,78,122,123,124,126,128,129,132]),([w0,0xc0c0c0c0e0e0e0e0,w2,w36,w1,w3,w4,w5],[1,2,4,5,6,7,9,11,13,15,16,17,33,39,44,122,126,127,135,0]),([w44,w0,w2,w36,w1,w3,w4,w5],[1,2,4,5,6,7,8,9,13,16,17,20,21,33,44,47,63,122,126,127,128,135,0]),([0x30303030babababa,w0,w2,w1,w3,w4,w5],[1,2,5,10,12,13,14,18,21,28,30,31,33,37,50,122,123,126,128,129,132]),([w15,w0,w33,w1,w3,w4,w11],[1,2,3,4,5,6,7,12,14,17,23,25,26,29,30,33,41,46,56,123,126,127,128,129,130,132,0]),([w34,w0,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,14,17,22,23,26,27,40,123,127,128,130,131,132,137,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x8_ok : K true stop_T stop_t 6 stop_D6 stop_G7x8 = true := by decide +kernel
noncomputable def stop_G7x9 : List StP := [([w73,w0,w2,w1,w3,w5,w11],[1,2,4,5,6,9,10,12,13,16,18,19,20,22,23,25,27,80,123,124,125,142,147,150,153,165,167,207,235,0]),([w0,w2,0xf0f00000f0f03030,w1,w3,w5,w11],[1,2,4,5,6,8,9,11,12,16,18,19,21,22,23,25,27,39,123,124,150,151,153,164,186,206,236])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x9_ok : K true stop_T stop_t 6 stop_D6 stop_G7x9 = true := by decide +kernel
noncomputable def stop_G7x10 : List StP := [([w17,w0,w2,w1,w3,w4,w5,w27],[2,3,4,5,6,8,10,12,13,14,15,17,20,33,39,127,128,131,132,135,136,163,179,0]),([w43,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,9,11,13,15,16,18,34,38,41,122,123,125,127,128,154,156,161]),([w31,w0,w2,w1,w4,w5,w67],[1,2,3,4,5,6,7,8,9,10,14,18,25,37,42,43,72,81,122,123,128,130,131,194,0]),([w15,w6,w2,w1,w4,w67],[1,2,3,4,5,6,8,9,10,11,13,15,16,37,38,122,123,125,128,131,0]),([w15,w31,w6,w2,w1,w4],[1,2,3,4,5,6,7,9,10,11,13,14,16,30,34,49,122,124,125,130,0]),([w29,w31,w6,w0,w2,w1,w4],[1,2,3,4,5,6,7,8,9,10,11,14,16,18,20,22,25,26,30,31,43,122,123,126,129,130,144,218,261,0]),([w6,w2,w36,w1,w4,w5],[1,2,3,4,5,6,7,8,9,10,11,13,16,18,38,61,122,124,125,127,130,134,145,154,193,262,0]),([w15,w6,w33,w2,w1,w4,w5],[1,2,3,4,5,8,9,11,13,15,16,18,21,34,38,44,52,122,123,124,125,128,130,131,133,134,154,156,159,0]),([w15,w29,w6,w2,w1,w4,w5],[2,3,4,5,8,9,10,11,16,18,21,22,26,30,34,38,68,122,123,124,128,130,134,154,168,0]),([w17,w6,w0,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,13,14,18,22,23,24,25,26,30,32,44,122,123,127,128,130,131,135]),([w74,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,10,11,13,16,18,30,42,122,124,125,127,130,154,156]),([w0,0xbabababa30303030,w2,w1,w3,w4,w5],[2,3,4,5,10,12,14,17,27,31,39,44,50,53,122,123,126,127,129,132]),([w29,w0,w36,w1,w3,w4,w5],[1,5,6,7,8,10,11,13,14,17,22,26,27,28,33,40,44,45,46,60,122,123,126,127,128,130,132,0]),([w0,0xc0c0c0c0eaeaeaea,w2,w1,w3,w4,w5],[2,3,4,5,6,7,11,12,13,14,16,17,30,33,39,52,122,123,124,126,127,128,129,130,132,0]),([w15,w0,w2,w1,w136,w3,w4,w5],[1,2,3,4,6,8,9,10,11,16,17,21,22,33,42,74,122,123,125,126,127,130,0]),([w15,w0,w2,w117,w1,w3,w4,w5],[2,3,4,6,8,9,11,13,15,16,17,33,39,42,52,69,74,122,126,127,130,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x10_ok : K true stop_T stop_t 6 stop_D6 stop_G7x10 = true := by decide +kernel
noncomputable def stop_G7x11 : List StP := [([w89,w0,w2,w80,w1,w3,w4,w5],[1,2,3,4,5,6,7,14,16,17,23,27,53,54,68,122,123,125,126,127]),([w43,w0,w2,w80,w1,w3,w4,w5],[1,2,3,5,6,7,14,17,20,22,23,29,32,33,65,68,123,124,125,127,146,148,0]),([w74,w0,0xc0c0c0c0f0f0f0f0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,9,13,15,16,17,39,122,125,126,127,131])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x11_ok : K true stop_T stop_t 6 stop_D6 stop_G7x11 = true := by decide +kernel
noncomputable def stop_G7x12 : List StP := [([w0,w2,w1,0xf8f8f8f888888888,w3,w4,w5],[1,2,3,4,5,6,10,12,14,15,16,17,20,21,37,48,53,122,123,126,127,129,132]),([0x88888888f8f8f8f8,w0,w2,w1,w3,w4,w5],[2,3,4,5,6,7,12,13,14,16,17,18,20,30,39,52,122,123,126,127,129]),([w16,w6,w2,w32,w1,w4,w5],[1,2,3,6,7,9,10,13,15,18,20,28,36,38,122,124,126,127,129,141,0]),([w16,w6,w32,w1,w4,w5],[1,2,3,6,7,8,9,13,15,20,28,36,38,122,125,126,127,129,141,0]),([w16,w50,w6,w1,w4,w5],[1,2,3,5,6,7,8,9,10,13,15,16,20,25,28,36,37,92,122,124,125,126,129,141,0]),([w16,w30,w6,w2,w1,w4,w5],[1,2,3,5,6,8,10,11,14,15,18,20,21,25,28,30,36,67,122,126,127,129,0]),([w16,w6,w2,w40,w1,w4,w5],[1,2,3,5,6,7,8,10,13,14,15,16,18,20,22,28,36,71,122,124,126,127,129,130,133,0]),([w44,w16,w6,w2,w1,w4,w5],[1,2,3,5,6,8,13,14,15,16,18,20,21,28,36,63,78,122,123,124,126,127,128,129,133,0]),([w0,w2,w1,0xf2f2f2f222222222,w3,w4,w5],[2,4,5,10,12,14,15,17,31,33,39,48,50,53,122,123,126,127,129,133,0]),([0x22222222f2f2f2f2,w0,w2,w1,w3,w4,w5],[1,2,4,5,7,12,13,14,18,21,30,31,33,50,122,123,126,127,129]),([0x5f5f5f5f4c4c4c4c,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,6,7,9,13,15,16,19,23,31,42,53,122,147,180]),([w17,w7,w0,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,13,14,15,16,18,19,23,26,44,53,66,122,123]),([w17,w0,0xb3b3b3b3a0a0a0a0,w2,w1,w3,w4,w5],[3,5,6,8,10,13,14,16,17,26,28,31,37,39,53,122]),([w0,w2,w157,w1,w4,w5],[1,2,3,4,5,6,7,11,12,13,14,16,18,21,24,30,122,124,126,129,133,141,0]),([w102,w6,w2,w1,w4,w5],[1,2,3,5,6,7,8,10,12,14,18,20,24,25,28,122,124,125,126,129,141])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x12_ok : K true stop_T stop_t 6 stop_D6 stop_G7x12 = true := by decide +kernel
noncomputable def stop_G7x13 : List StP := [([0x22222222aaaaaaaa,w6,w2,w1,w4,w5],[1,2,3,4,5,7,12,13,14,18,20,30,41,51,122,124,125,126,129,130,141]),([w86,w6,w0,w2,w1,w4,w5,w11],[1,2,3,4,5,6,7,9,13,16,22,23,25,43,126,127,144,169,219,0]),([w6,w75,w2,w1,w4,w5],[1,2,3,5,7,8,10,12,14,18,20,24,25,28,51,122,123,124,126,129,141,161]),([w87,w6,w2,w1,w4,w5],[1,2,3,4,5,7,9,10,13,18,20,30,42,51,122,124,125,130,0]),([w6,w0,w2,w1,w136,w4,w5],[1,2,3,4,5,6,8,10,12,14,16,18,20,22,24,41,53,122,123,124,125,126,127,129,130,135,0]),([w135,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,12,14,16,18,20,21,25,122,123,124,131,0]),([w6,w0,w2,w117,w1,w4,w5],[2,3,4,5,6,8,10,12,13,14,15,16,18,20,24,39,122,123,124,126,127,129,131,135]),([w46,w2,w36,w1,w3,w4,w5],[1,2,3,5,6,8,10,11,12,13,14,17,28,33,44,54,59,78,122,127,128]),([0x2a002a002a002a00,w102,w2,w1,w4,w5],[1,2,3,5,6,7,8,10,12,14,18,20,24,25,28,122,124,125,126,129,141]),([0x80aa80aa80aa80aa,w0,w2,w1,w4,w5],[1,2,3,4,5,7,8,11,12,14,25,38,43,47,52,122,125,133,181]),([w44,w0,w33,w1,w3,w4,w11],[1,2,4,5,6,7,8,12,13,14,19,20,21,22,23,26,27,35,40,123,126,128,129,131,132,0]),([w17,w0,w80,w1,w3,w4,w5,w11],[1,2,3,5,6,7,8,14,17,22,23,26,29,32,40,44,68,75,123,124,132]),([0xf0f0f0fcccccccc,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,6,9,10,11,15,16,19,22,42,85,122,126,132,142,180]),([0xaa00aa0022002200,w75,w2,w1,w4,w5],[1,2,3,5,7,8,10,12,14,18,20,24,25,28,51,122,123,124,126,129,141,0]),([w75,w2,w40,w1,w3,w4,w5],[1,2,3,5,7,10,11,12,14,17,20,22,28,33,40,48,59,71,122,123,126,128,129,179,189]),([w44,w75,w2,w1,w3,w4,w5],[1,2,5,7,11,12,14,19,20,21,25,28,35,48,59,63,122,123,125,126,128,129,174])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x13_ok : K true stop_T stop_t 6 stop_D6 stop_G7x13 = true := by decide +kernel
noncomputable def stop_G7x14 : List StP := [([0xaa00aa88aa88aa,w0,w2,w1,w4,w5],[1,2,3,4,5,7,8,11,12,14,25,38,43,47,52,122,123,125,128,133,181]),([w158,w0,w2,w1,w4,w5],[2,3,4,5,7,12,13,14,20,21,24,30,38,51,52,122,123,124,125,128,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x14_ok : K true stop_T stop_t 6 stop_D6 stop_G7x14 = true := by decide +kernel
noncomputable def stop_G7x15 : List StP := [([0xecececec,w0,w2,w1,w3,w4,w5],[2,3,4,5,6,7,10,12,13,14,17,18,19,21,30,46,76,122,123,124,125,126,127,128,129,130,135,148]),([w17,w0,w2,w1,w3,w4,w5,w160],[3,4,5,6,8,10,13,14,15,16,17,31,37,39,128,166]),([w29,w6,w0,w32,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,12,13,18,20,22,25,26,30,31,36,42,122,126,127,129,130,240,0]),([w6,w0,w2,0xeecceecc00000000,w1,w4,w5],[1,2,3,4,6,7,8,9,11,13,15,18,20,31,36,41,42,44,122,124,125,126,127,129,130,0]),([0xeecceecc,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,10,11,13,18,20,24,30,31,42,72,122,123,124,126,127,128,129,141]),([w6,w0,w33,w2,w1,w4,w67],[1,2,3,4,5,6,8,9,10,11,13,15,16,18,20,21,24,29,31,37,42,122,125,126,129,130,131,244]),([w29,w6,w0,w2,w1,w4,w67],[1,2,3,4,5,6,8,9,10,11,18,20,22,24,25,26,30,31,37,42,112,122,123,126,128,129]),([w31,w6,w0,w2,w99,w1,w4,w5],[1,2,3,4,6,7,8,9,12,16,22,25,43,72,122,123,124,125,126,127,130,259,0]),([w31,w6,w0,w33,w2,w1,w4],[2,3,4,5,6,7,8,9,11,13,14,15,18,20,21,29,31,43,101,122,125,126,129,130,0]),([w31,w6,w0,w2,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,9,16,22,23,25,43,101,122,123,124,125,126,127,130,169,0]),([w15,w6,w2,w36,w1,w4,w5],[1,2,3,4,5,6,7,8,9,11,13,16,38,41,44,55,122,123,125,127,128,130]),([w6,w0,w2,0xeecceeccaa00aa00,w1,w4,w5],[1,2,3,4,6,7,8,9,10,11,12,13,18,20,36,42,44,122,124,126,127,129,130,131,246]),([w6,w65,w0,w2,w1,w4,w5],[1,2,3,4,6,7,9,10,11,13,18,20,30,122,123,124,126,127,129,168,220,0]),([w65,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,18,20,24,30,122,123,126,129,133,141,168,220,0]),([w29,w6,w0,w2,w40,w1,w4,w5],[1,2,3,4,5,7,8,10,11,12,14,16,20,22,24,25,26,71,122,123,130,173,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x15_ok : K true stop_T stop_t 6 stop_D6 stop_G7x15 = true := by decide +kernel
noncomputable def stop_G7x16 : List StP := [([w17,w0,w2,w1,w3,w4,w5,w101],[2,3,4,5,6,8,10,11,12,14,15,17,19,29,39,69,127,132,166]),([w0,w33,w2,w1,w100,w4,w5],[2,5,7,8,10,11,12,14,15,16,19,20,21,29,31,35,70,122,123,124,126,128,129,131,176,0]),([w70,w0,w2,w1,w3,w5],[1,2,4,5,6,8,9,11,12,16,18,19,21,25,27,123,124,125,142,151,186,203,206,215,0]),([w0,w2,w1,w3,w66,w5],[1,2,4,5,7,9,10,12,13,15,18,19,31,50,124,147,165,207,211,216,0]),([w29,w87,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,8,10,12,15,16,17,20,25,26,46,122,125,126,130,0]),([w29,w0,w117,w1,w3,w4,w5],[2,3,4,5,6,7,8,10,12,13,14,17,18,20,21,22,27,29,40,115,123,124,126,127,128,131,132]),([w29,w0,w2,w1,w100,w4,w5],[2,5,7,8,10,11,12,14,16,19,20,21,22,26,27,31,35,40,70,122,123,124,126,128,129,289])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x16_ok : K true stop_T stop_t 6 stop_D6 stop_G7x16 = true := by decide +kernel
noncomputable def stop_G7x17 : List StP := [([w14,w0,w2,w1,w3,w5,w27],[1,2,3,4,5,6,8,9,10,12,17,19,20,25,31,34,56,80,122,123,124,125,126,129,195,0]),([w15,w14,w6,w2,w1,w5],[1,2,3,4,5,6,9,11,12,13,15,16,18,51,52,80,122,124,125,131,0]),([w6,w0,w2,w1,w64,w5,w11],[1,2,3,4,5,6,7,9,10,13,18,22,23,24,25,30,31,32,42,123,124,125,127,128,135,147,0]),([w15,w14,w0,w2,w1,w3,w5,w11],[1,2,3,4,5,6,8,9,11,12,15,16,17,19,41,58,74,122,124,125,126,147,152,0]),([w15,w14,w17,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,13,15,16,17,19,26,29,52,74,131,222]),([w0,w33,w1,w3,w64,w5,w11],[1,2,4,5,6,7,8,9,13,18,21,22,23,27,29,31,33,40,42,123,127,128,132,213,0]),([w43,w14,w0,w2,w1,w3,w5,w11],[1,2,3,4,5,6,8,9,10,11,12,15,16,17,19,23,58,122,124,125,150,190,0]),([w17,w0,w2,w24,w1,w3,w5,w11],[1,2,3,4,5,7,9,12,17,19,21,39,123,126,131,145,0]),([w115,w17,w0,w1,w3,w5,w11],[1,2,3,4,5,6,7,9,13,17,21,22,23,26,27,32,40,44,48,123,125,127,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x17_ok : K true stop_T stop_t 6 stop_D6 stop_G7x17 = true := by decide +kernel
noncomputable def stop_G7x18 : List StP := [([w14,w0,w2,w1,w3,w5,w116],[1,2,4,5,6,8,9,10,11,12,18,19,25,37,47,56,80,122,123,125,126,129,132,150]),([w14,w159,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,9,11,12,13,15,17,47,77,122,126,129,132,150,152]),([w14,w0,w2,w79,w1,w3,w5],[1,2,4,5,6,7,9,12,13,18,19,20,22,29,31,77,122,124,126,129,132,0]),([w17,w7,w0,w2,w24,w3,w5],[1,2,3,4,5,6,8,9,11,12,13,15,16,18,19,21,26,39,122,123,124,125,131,132,133,145,148,0]),([w14,w6,w0,w2,w1,w5,w11],[1,2,3,4,5,6,7,8,9,10,11,12,16,18,22,23,24,25,58,122,123,124,125,126,129,131,144,147,150,190,0]),([w17,w6,w0,w2,w24,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,21,24,26,29,35,39,122,123,124,126,131,145,149,172,0]),([w14,w17,w6,w0,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,16,18,24,26,29,41,122,124,126,129,131,144,149,172,196,0]),([w14,w0,w33,w1,w3,w5,w11],[1,2,3,4,5,6,7,8,9,11,12,13,17,19,22,23,25,27,29,41,58,123,126,129,131,132,149,0]),([w0,w2,w1,w88,w3,w5],[1,2,4,5,8,9,12,13,18,19,20,21,23,29,46,124,125,126,131,133,149,162,166,197,252,0]),([w17,w0,w24,w1,w3,w5,w11],[1,2,3,4,5,6,7,8,9,13,16,17,22,23,25,26,27,29,35,39,122,123,131,132,151])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x18_ok : K true stop_T stop_t 6 stop_D6 stop_G7x18 = true := by decide +kernel
noncomputable def stop_G7x19 : List StP := [([w0,w2,w24,w1,w3,w5,w116],[1,2,4,5,6,7,8,9,11,12,19,21,25,27,35,37,47,122,123,126,131]),([w16,w0,w2,w24,w1,w3,w5,w11],[1,3,5,6,7,8,9,11,12,15,16,19,21,25,28,45,62,122,123,133,224,0]),([w15,w6,w2,w24,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,21,35,122,123,124,125,131,134,0]),([w14,w6,w0,w33,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,18,20,23,24,29,31,41,122,124,125,126,129,131,147,149]),([w0,w33,w24,w1,w3,w5,w11],[1,2,4,5,6,7,8,9,11,12,13,19,21,22,23,25,27,29,35,123,126,131,132,151,0]),([w14,w17,w0,w1,w3,w5,w11],[1,2,3,4,5,6,7,8,9,13,16,17,22,23,25,26,27,29,58,122,123,131,132,149,150,152,0]),([w17,w0,w1,w3,w64,w5,w11],[1,2,3,4,5,6,7,8,9,13,17,22,23,27,29,32,33,40,42,69,123,124,127,128,132,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x19_ok : K true stop_T stop_t 6 stop_D6 stop_G7x19 = true := by decide +kernel
noncomputable def stop_G7x20 : List StP := [([w0,w2,w24,w1,w3,w5,w27],[1,3,5,6,7,8,9,12,17,19,20,21,25,27,28,31,34,45,122,123,124,126,133,160,0]),([w16,w6,w2,w24,w1,w5],[1,2,3,5,6,7,8,9,11,13,15,20,21,28,35,36,122,124,125,126,133,134,0]),([w7,w0,w33,w2,w24,w3,w5],[1,2,3,4,5,6,8,9,12,13,15,18,19,21,23,31,46,122,123,124,125,126,129,133,145,148,0]),([w29,w7,w0,w2,w24,w3,w5],[1,3,5,6,8,9,12,18,19,21,26,27,28,31,45,46,53,122,123,124,125,126,129,133,148]),([w6,w0,w33,w2,w24,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,20,21,23,24,29,35,122,123,124,126,129,131,133,0]),([w115,w6,w0,w2,w1,w5,w11],[1,2,3,4,5,6,7,8,9,11,18,21,22,23,24,25,30,32,42,123,124,125,127,128,129,135,144,146,185,203]),([w29,w6,w0,w2,w24,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,20,21,22,24,25,26,35,122,123,124,126,129,0]),([w14,w0,w2,w118,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,16,18,19,25,53,77,122,123,125,126,129,132,150]),([w29,w14,w46,w0,w2,w1,w3,w5],[1,3,5,8,9,10,11,16,17,20,25,26,28,34,41,45,54,56,122,124,125,190]),([w14,w0,w2,w36,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,13,16,17,19,29,77,122,124,125,126,129,132,196,0]),([w15,w14,w0,w33,w2,w1,w3,w5],[1,2,3,4,8,9,11,12,15,16,17,19,20,29,41,52,60,125,131,147,196,0]),([w115,w0,w33,w1,w3,w5,w11],[1,2,3,4,5,6,7,9,11,13,17,21,22,23,27,33,40,42,44,48,123,128,129,132,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x20_ok : K true stop_T stop_t 6 stop_D6 stop_G7x20 = true := by decide +kernel
noncomputable def stop_G7x21 : List StP := [([w0,w2,w79,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,12,13,15,19,20,21,31,35,122,123,126,132,133]),([w14,w16,w6,w2,w1,w5],[1,2,3,5,6,7,8,9,13,15,18,20,22,28,36,41,58,122,124,125,126,129,0]),([w14,w16,w0,w2,w1,w3,w5,w11],[1,3,6,7,8,9,10,11,12,15,16,19,25,28,45,58,62,122,124,125,147,152,0]),([w14,w16,w17,w0,w2,w1,w3,w5],[1,3,5,6,7,8,10,11,12,13,15,16,19,26,28,45,58,84,122,124,132,0]),([w29,w14,w6,w0,w2,w1,w5],[1,2,3,4,5,6,7,8,9,10,11,12,18,20,22,24,25,26,31,41,122,124,126,129,131,144,195,212,0]),([w15,w17,w0,w2,w24,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,13,15,16,17,19,21,26,39,74,131,133]),([w0,w2,0xccccfcfc0000f0f0,w1,w3,w5],[2,4,5,7,9,10,12,19,20,21,29,35,56,64,124,126,129,131,132,147,149,152,165]),([w89,w0,w2,w1,w3,w64,w5],[1,2,3,4,5,7,9,17,21,23,42,53,54,64,65,82,123,124,127,128,135,165,0]),([w43,w0,w2,w1,w3,w64,w5],[1,2,3,4,5,6,7,9,10,13,17,22,23,27,31,32,33,40,42,123,124,127,128,135,165,185,0]),([w14,w75,w2,w1,w3,w5],[1,2,5,7,9,10,12,18,19,20,22,25,28,41,48,64,122,125,126,129,152]),([w29,w17,w0,w24,w1,w3,w5],[1,3,5,6,7,8,9,11,13,17,22,25,27,28,29,35,39,45,89,95,123,126,131,132,151,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x21_ok : K true stop_T stop_t 6 stop_D6 stop_G7x21 = true := by decide +kernel
noncomputable def stop_G7x22 : List StP := [([w159,w0,w2,w24,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,17,21,35,39,47,122,123,126,131,132,145,149]),([w16,w17,w0,w2,w24,w1,w3,w5],[3,5,6,7,8,11,12,13,15,16,19,21,26,28,39,45,84,122,123,133,225,0]),([w7,w0,w2,w24,w3,w5,w11],[1,2,3,4,5,6,8,9,11,12,16,18,19,21,23,27,53,122,123,124,125,133,142,144,145,148,158,0]),([w6,w0,w2,w24,w1,w5,w11],[1,2,3,4,5,6,7,8,9,11,12,16,21,22,23,24,25,35,122,123,124,126,131,144,151,173,0]),([w14,w46,w0,w2,w1,w3,w5,w11],[1,3,5,6,8,9,11,16,17,25,27,28,37,41,54,58,86,122,124,132,147,195]),([w15,w29,w14,w0,w2,w1,w3,w5],[1,2,3,4,5,7,8,9,11,12,15,16,17,20,25,26,52,60,122,124,125,126,0]),([w14,w89,w0,w2,w1,w3,w5,w11],[1,2,3,4,5,6,8,9,11,16,17,23,25,41,54,56,58,122,124,125,190,0]),([w17,w74,w0,w2,w24,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,13,15,16,17,21,26,39,122,123,131,0]),([w14,w17,w74,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,13,15,16,17,26,29,52,122,124,131,132])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x22_ok : K true stop_T stop_t 6 stop_D6 stop_G7x22 = true := by decide +kernel
noncomputable def stop_G7x23 : List StP := [([w0,w2,w118,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,16,19,21,25,35,53,122,123,126]),([w0,w2,w36,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,13,16,17,19,21,29,39,122,123,125,126,131,145,160,0]),([w15,w0,w33,w2,w24,w1,w3,w5],[1,2,3,4,5,7,8,9,11,12,13,15,16,17,19,20,21,60,123,131,145,0]),([w14,w17,w0,w2,w1,w3,w5,w11],[1,2,3,4,5,7,9,10,12,17,19,58,126,132,152,0]),([w75,w2,w24,w1,w3,w5],[1,2,5,7,8,9,11,12,19,20,21,25,27,28,35,50,122,123,125,126,133,160,162]),([w29,w14,w17,w0,w1,w3,w5],[1,2,3,4,5,6,8,9,10,11,13,17,22,25,27,29,69,80,89,123,126,131,132,149,152,249,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G7x23_ok : K true stop_T stop_t 6 stop_D6 stop_G7x23 = true := by decide +kernel
noncomputable def stop_D7 : BTree StP := (BN (BN (BN (BN (BN (BN (BL (stop_G7x0 ++ stop_G7x1)) (BL (stop_G7x2 ++ stop_G7x3))) (BN (BL (stop_G7x4 ++ stop_G7x5)) (BL (stop_G7x6 ++ stop_G7x7)))) (BN (BN (BL (stop_G7x8 ++ stop_G7x9)) (BL (stop_G7x10 ++ stop_G7x11))) (BN (BL (stop_G7x12 ++ (stop_G7x13 ++ stop_G7x14))) (BL (stop_G7x15 ++ stop_G7x16))))) (BL [])) (BL [])) (BN (BN (BN (BN (BL stop_G7x17) (BL stop_G7x18)) (BN (BL stop_G7x19) (BL stop_G7x20))) (BL [])) (BN (BN (BN (BL stop_G7x21) (BL stop_G7x22)) (BL stop_G7x23)) (BL []))))
theorem stop_I7 : LevelNT true stop_T 7 stop_D7 := (LN (LN (LN (LN (LN (LN (LA (LL stop_B stop_W stop_I6 stop_G7x0_ok) (LL stop_B stop_W stop_I6 stop_G7x1_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x2_ok) (LL stop_B stop_W stop_I6 stop_G7x3_ok))) (LN (LA (LL stop_B stop_W stop_I6 stop_G7x4_ok) (LL stop_B stop_W stop_I6 stop_G7x5_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x6_ok) (LL stop_B stop_W stop_I6 stop_G7x7_ok)))) (LN (LN (LA (LL stop_B stop_W stop_I6 stop_G7x8_ok) (LL stop_B stop_W stop_I6 stop_G7x9_ok)) (LA (LL stop_B stop_W stop_I6 stop_G7x10_ok) (LL stop_B stop_W stop_I6 stop_G7x11_ok))) (LN (LA (LL stop_B stop_W stop_I6 stop_G7x12_ok) (LA (LL stop_B stop_W stop_I6 stop_G7x13_ok) (LL stop_B stop_W stop_I6 stop_G7x14_ok))) (LA (LL stop_B stop_W stop_I6 stop_G7x15_ok) (LL stop_B stop_W stop_I6 stop_G7x16_ok))))) levelEmpty) levelEmpty) (LN (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x17_ok) (LL stop_B stop_W stop_I6 stop_G7x18_ok)) (LN (LL stop_B stop_W stop_I6 stop_G7x19_ok) (LL stop_B stop_W stop_I6 stop_G7x20_ok))) levelEmpty) (LN (LN (LN (LL stop_B stop_W stop_I6 stop_G7x21_ok) (LL stop_B stop_W stop_I6 stop_G7x22_ok)) (LL stop_B stop_W stop_I6 stop_G7x23_ok)) levelEmpty)))
noncomputable def stop_G8x0 : List StP := [([w159,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,17,30,82,122,124,125,127,131,132,134,136,137,145,156,0]),([w16,w0,w2,w1,w3,w4,w5,w27],[1,5,6,7,8,10,12,14,17,19,20,25,27,28,31,33,45,62,122,123,125,127,133,134,137,0]),([w0,w2,w1,w3,w4,w5,w27],[1,2,3,4,5,6,7,8,10,12,14,17,20,25,27,31,33,34,122,123,124,125,128,133,134,136,137,138,139,161,254,0]),([0x5f5f5f5f00000000,w0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,10,11,12,13,14,19,30,31,35,122,124,125,130,132,136,137,148,0]),([w31,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,10,11,13,14,18,30,43,72,122,124,125,130,131,134,138,141,157,171,245,258,0]),([0x3f3f3f3f00000000,w0,w2,w1,w3,w4,w5],[2,4,5,6,8,10,11,12,13,14,19,27,35,39,51,122,124,125,130,131,132,136,137,140,143,146,159,270,0]),([w0,w2,w137,w1,w3,w4,w5],[1,2,4,5,6,8,10,12,13,14,19,21,27,31,35,46,122,124,125,126,130,132,134,136,137,139,140,143,159,272,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x0_ok : K true stop_T stop_t 7 stop_D7 stop_G8x0 = true := by decide +kernel
noncomputable def stop_G8x1 : List StP := [([w16,w17,w0,w2,w1,w3,w4,w5],[1,3,5,6,7,8,11,12,13,14,15,19,21,26,28,32,33,45,48,84,122,124,125,127,131,132,133,134,135,136,137,145,153,179,225,0]),([w17,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,13,14,15,17,18,26,32,44,122,124,125,127,130,131,134,141,145,155,156,172,184,0]),([w46,w0,w2,w1,w3,w4,w5,w11],[1,3,5,6,7,8,11,12,14,17,21,22,27,28,40,45,50,51,54,86,122,123,124,125,127,128,130,132,134,135,137,161,0]),([w15,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,10,11,12,14,17,22,27,33,40,50,51,74,122,123,124,125,127,128,130,134,135,136,142,158,163,0]),([w30,w17,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,8,10,11,12,14,15,17,21,26,29,32,33,44,67,122,124,126,127,131,132,135,136,137,140,145,146,153,0]),([w89,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,11,12,14,17,21,22,23,27,32,40,54,122,123,124,125,127,128,135,142,144,155,158,0]),([w43,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,10,11,12,14,17,22,23,27,32,33,40,122,123,124,125,127,128,135,142,155,158,164,178,0]),([w17,w74,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,14,15,17,26,29,32,48,122,124,125,127,130,131,132,135,137,145,153,0]),([w44,w17,w0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,12,14,15,17,18,20,21,26,29,33,47,48,50,63,122,123,124,127,128,131,132,135,136,145,146,149,153,174,184,205,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x1_ok : K true stop_T stop_t 7 stop_D7 stop_G8x1 = true := by decide +kernel
noncomputable def stop_G8x2 : List StP := [([w0,w2,w1,w3,w4,w5,w116],[1,2,4,5,6,7,8,10,11,12,14,19,25,27,35,37,82,122,123,124,125,127,128,134,136,137,155,0]),([w16,w0,w2,w79,w1,w3,w4,w5],[1,2,3,5,6,7,8,10,12,13,14,19,20,27,28,31,33,62,70,122,125,127,130,132,133,134,161,0]),([w0,w2,w79,w1,w3,w4,w5],[1,2,4,5,6,7,10,12,13,14,19,20,30,31,35,122,124,125,130,131,132,133,134,136,137,182,0]),([w0,w2,w1,w3,w4,w5,w160],[2,3,5,6,8,10,11,12,13,14,17,19,27,28,31,37,39,122,123,124,125,128,136,148,0]),([w6,w0,w2,w1,w4,w5,w67],[1,2,3,4,5,6,7,8,9,10,11,13,15,17,18,37,42,81,122,123,124,125,131,134,138,139,141,157,194,243,0]),([w15,w17,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,14,15,17,26,29,33,48,50,51,74,122,123,124,125,127,128,130,131,132,135,136,145,153,163,182,0]),([w0,w2,w1,w3,w4,w5,0xffffffffc0c0c0c0],[1,2,4,5,6,7,11,12,14,19,21,29,30,35,51,56,122,123,124,125,128,134,136,137,139,140,143,146,151,214,269,0]),([w0,w2,w1,w3,w4,w5,w101],[2,3,4,5,6,7,10,12,14,18,19,21,29,30,31,46,56,122,123,124,125,126,128,136,137,140,143,146,271,0]),([w0,w33,w1,w3,w4,w5,w11],[1,2,4,5,6,7,11,12,14,19,22,23,27,29,35,40,41,48,123,128,130,131,132,136,137,159,253,274,0]),([w29,w17,w0,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,14,17,22,27,29,40,48,69,89,123,128,130,131,132,136,137,159,221,285,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x2_ok : K true stop_T stop_t 7 stop_D7 stop_G8x2 = true := by decide +kernel
noncomputable def stop_G8x3 : List StP := [([w16,w0,w2,w1,w3,w4,w5,w11],[1,3,5,6,7,8,10,11,12,14,19,22,25,28,32,33,45,62,65,122,123,124,125,127,128,133,134,135,136,137,142,150,158,224,0]),([w7,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,6,8,10,11,12,14,18,19,23,32,53,65,66,79,122,123,124,125,127,128,135,136,137,142,144,148,150,153,155,158,167,175,180,188,0]),([w17,w7,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,8,10,11,12,13,14,15,18,19,26,32,44,66,79,122,124,125,127,131,132,135,136,142,145,148,153,156,166,188,0]),([w6,w0,w2,w1,w4,w5,w11],[1,2,3,4,5,6,7,8,10,11,12,14,17,18,22,23,25,30,32,122,123,124,125,127,134,138,141,144,155,156,169,173,0]),([w30,w0,w2,w1,w3,w4,w5,w11],[1,2,4,5,6,10,11,12,14,19,21,22,25,29,32,35,65,114,122,123,124,126,127,128,135,136,137,140,142,146,150,0]),([w0,w2,w40,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,8,10,12,14,17,20,22,27,33,40,47,50,85,122,123,124,127,128,130,132,135,136,137,142,144,146,150,158,159,180,189,208,280,0]),([w44,w0,w2,w1,w3,w4,w5,w11],[1,2,4,5,6,7,8,12,14,19,20,21,22,27,35,40,47,50,63,122,123,124,127,128,131,135,136,137,140,142,146,158,169,174,0]),([w0,w2,w80,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,12,14,17,20,22,23,27,29,32,33,40,68,122,123,124,127,128,135,136,137,142,144,146,150,153,158,164,167,175,178,180,189,281,0]),([0x30303030,w0,w2,w1,w3,w4,w5,w11],[1,2,4,5,6,7,10,12,14,19,20,21,22,23,27,29,32,35,40,122,123,124,127,128,135,142,146,158,164,169,175,178,0]),([w17,w0,0xc0c0c0c0f0f0f0f0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,12,14,15,17,18,20,26,29,32,33,39,48,122,124,127,131,132,135,136,137,142,145,146,149,153,174,184,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x3_ok : K true stop_T stop_t 7 stop_D7 stop_G8x3 = true := by decide +kernel
noncomputable def stop_G8x4 : List StP := [([0x2222222200000000,w0,w2,w1,w3,w4,w5],[1,5,6,10,11,12,13,14,16,17,19,20,25,28,30,35,45,78,122,125,127,132,137,155]),([w43,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,13,14,17,20,25,27,33,47,122,123,125,127,128,134,139,155,156,161,163,0]),([w0,w2,w118,w1,w3,w4,w5],[1,2,4,5,6,7,8,10,11,12,14,19,35,40,47,53,122,123,124,125,127,134,135,136,137,155,187,0]),([0x44444444cccccccc,w46,w0,w2,w1,w3,w4,w5],[1,3,5,8,10,11,12,14,17,20,21,28,34,40,45,53,54,59,122,123,125,126,129,132,134,155]),([w30,w46,w0,w2,w1,w3,w4,w5],[1,3,5,6,8,10,11,12,14,17,21,27,28,29,34,40,45,54,59,67,122,123,124,126,127,132,0]),([w44,w46,w0,w2,w1,w3,w4,w5],[1,3,5,7,11,12,14,16,17,20,21,25,28,45,48,50,54,57,63,122,123,125,128,131,132,148]),([w0,w2,w36,w1,w3,w4,w5],[1,2,4,5,6,7,8,10,11,12,13,14,17,33,44,47,122,124,125,127,130,134,135,137,145,156,163,266,0]),([w15,w0,w33,w2,w1,w3,w4,w5],[2,3,4,5,7,11,12,14,15,16,17,20,21,29,33,46,48,52,60,122,123,124,125,126,128,129,130,131,132,133,134,156,159,163,166,0]),([w15,w29,w0,w2,w1,w3,w4,w5],[2,3,4,5,7,8,11,12,14,16,17,20,21,22,26,27,33,40,46,52,60,122,123,124,125,126,128,129,130,134,136,163,167,0]),([w89,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,11,12,14,17,21,25,27,47,54,122,123,124,125,127,136,155,187]),([w74,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,17,30,47,122,124,125,127,130,137,156,163,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x4_ok : K true stop_T stop_t 7 stop_D7 stop_G8x4 = true := by decide +kernel
noncomputable def stop_G8x5 : List StP := [([w16,w46,w2,w1,w3,w4,w5],[2,3,5,6,7,8,11,12,13,14,19,21,27,28,33,34,54,59,62,68,122,125,134,136,179,187,0]),([w15,w6,w2,w1,w4,w5],[1,2,3,4,5,6,7,9,11,13,16,18,30,38,41,122,125,134,139,171,0]),([w46,w0,w39,w2,w1,w3,w4,w5],[1,3,5,6,7,8,10,12,14,16,17,27,28,29,34,39,40,45,46,51,54,75,122,123,124,125,126,129,132,133,134,187,0]),([w29,w46,w0,w2,w1,w3,w4,w5],[1,3,5,8,10,11,12,14,16,17,20,21,22,26,27,28,34,40,45,46,54,122,123,124,125,126,128,129,130,132,134,137,155,187,0]),([w15,w0,0xcccccccc44444444,w2,w1,w3,w4,w5],[1,2,3,4,5,7,8,10,11,12,13,14,17,20,33,37,44,59,60,122,123,125,126,128,129,130,156,0]),([w15,w0,w39,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,10,12,14,16,17,29,33,46,51,60,65,75,122,123,124,125,126,128,129,130,133,134,163,0]),([w15,w30,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,8,10,11,12,14,17,21,29,33,52,59,60,65,67,122,123,124,125,126,127,128,130,0]),([w15,w0,w2,w40,w1,w3,w4,w5],[1,2,3,4,5,7,10,11,12,13,14,16,17,20,22,33,44,50,74,99,122,123,125,128,130,132,148,163,0]),([w15,w44,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,7,11,12,13,14,16,17,20,21,30,33,50,63,74,122,123,124,125,128,134,140,163,174,0]),([w17,w0,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,14,17,22,23,26,27,29,32,40,48,123,127,128,131,132,135,136,137,139,277,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x5_ok : K true stop_T stop_t 7 stop_D7 stop_G8x5 = true := by decide +kernel
noncomputable def stop_G8x6 : List StP := [([w23,w0,w2,w40,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,10,12,13,14,15,17,19,20,47,50,52,55,56,71,122,124,126,127,129,130,132,133,0]),([w44,w23,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,12,13,14,17,18,19,20,21,27,47,50,55,63,122,123,124,125,126,127,128,129,131,133,0]),([w16,w6,w2,w1,w4,w5],[1,2,3,5,6,7,8,12,13,14,15,18,20,28,41,122,125,134,139,141,171,0]),([w16,w30,w0,w2,w1,w3,w4,w5],[1,3,5,6,8,10,12,14,15,19,20,21,25,28,33,45,46,62,65,67,122,124,125,126,127,133,134,136,140,0]),([w16,w0,w2,w40,w1,w3,w4,w5],[1,3,5,6,7,8,10,12,13,14,15,19,20,28,33,45,56,59,62,71,122,124,125,127,130,132,133,134,0]),([w44,w16,w0,w2,w1,w3,w4,w5],[1,3,5,6,7,8,12,13,14,19,20,21,27,28,33,39,45,59,62,63,122,123,124,125,127,128,131,133,134,0]),([w0,w2,w55,w1,w3,w4,w5],[2,3,4,5,6,7,8,10,11,12,13,14,16,19,21,53,122,124,125,127,135,137,148,188,0]),([w6,w0,w2,w32,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,13,16,18,19,42,73,122,124,125,126,127,129,134,138,139,141,157,193,238,0]),([w50,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,13,14,16,17,18,37,96,122,124,125,126,129,133,134,138,141,157,171,181,241,0]),([w6,w0,w39,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,14,16,17,18,29,30,75,122,124,125,126,129,133,134,138,141,157,0]),([w30,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,8,10,11,12,14,16,17,18,21,29,30,67,122,124,125,126,127,157,0]),([w6,w0,w2,w40,w1,w4,w5],[1,2,3,4,5,6,7,10,12,13,14,16,17,18,20,22,30,71,122,124,125,130,134,141,157,0]),([w44,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,12,13,14,16,17,18,20,21,30,63,122,123,124,125,131,138,141,157,0]),([w102,w0,w2,w1,w3,w4,w5],[3,5,8,10,12,14,20,25,27,28,39,45,64,122,124,125,133,136,138,139,230,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x6_ok : K true stop_T stop_t 7 stop_D7 stop_G8x6 = true := by decide +kernel
noncomputable def stop_G8x7 : List StP := [([w102,w2,w1,w3,w4,w5],[1,2,5,6,7,10,12,14,19,20,25,28,35,48,122,124,125,136,143,230,0]),([w138,w0,w2,w1,w4,w5],[1,2,5,7,8,10,12,14,19,25,27,35,46,47,70,122,124,136,138,140,143,176,0]),([w139,w0,w2,w1,w3,w4,w5],[2,3,4,5,6,7,8,10,11,12,14,16,17,21,29,35,56,122,124,125,126,127]),([0x22222222aaaaaaaa,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,7,10,12,13,14,19,20,30,33,64,122,124,125,130,133,136,137,0]),([w17,w0,w2,w1,w3,w4,w5,w11],[1,2,3,4,5,6,7,10,12,14,17,32,33,123,127,128,131,132,135,136,137,142,145,150,153,158,177,200,0]),([w75,w0,w2,w1,w3,w4,w5],[1,3,5,7,8,10,12,14,20,25,27,28,45,64,122,123,124,125,133,136,138,139,161,231,0]),([w75,w2,w1,w3,w4,w5],[1,2,5,7,10,12,14,19,20,25,28,35,48,64,122,125,136,161,231,250,0]),([w0,w2,w1,0xff00ff0033003300,w4,w5],[1,2,5,7,8,10,12,14,19,25,27,35,46,47,70,122,124,136,138,157,176,0]),([w87,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,7,10,12,13,14,17,20,30,64,122,124,125,130,0]),([w0,w2,w1,w136,w3,w4,w5],[1,5,8,10,12,14,19,20,21,28,35,45,53,56,64,122,124,125,127,134,135,136,137,139,140,143,146,189,214,295,0]),([0xaaaaaaaa0a0a0a0a,w0,w2,w1,w3,w4,w5],[3,5,10,12,14,18,20,25,28,39,45,48,64,98,122,123,124,125,131,138,139]),([w0,w2,w117,w1,w3,w4,w5],[2,3,4,5,8,10,12,13,14,15,17,19,20,39,64,122,124,125,127,131,135,137,140,143,146,174,296,0]),([w0,w2,w1,w100,w4,w5],[2,5,7,8,10,12,13,14,19,21,27,31,35,50,70,122,124,138,140,143,176,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x7_ok : K true stop_T stop_t 7 stop_D7 stop_G8x7 = true := by decide +kernel
noncomputable def stop_G8x8 : List StP := [([w7,w0,w33,w2,w1,w3,w4,w5],[1,2,3,4,5,6,8,10,12,13,14,15,18,19,20,23,31,44,46,66,79,122,124,125,126,129,130,132,133,148,153,159,166,167,182,188,233,0]),([w29,w7,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,8,10,12,14,18,19,20,26,31,46,53,65,66,79,122,123,124,125,126,128,129,137,142,148,161,166,167,188,0]),([w6,w0,w33,w2,w1,w4,w5],[1,2,3,4,5,6,8,10,11,12,13,14,15,17,18,20,21,23,31,44,122,124,125,126,129,130,131,133,134,138,141,156,181,182,210,0]),([w29,w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,8,10,11,12,14,17,18,20,22,25,26,30,31,122,123,124,125,126,129,133,134,138,141,155,161,168,181,0]),([w15,w46,w2,w1,w3,w4,w5],[1,2,3,5,8,10,11,12,13,14,17,25,28,33,34,54,59,60,78,122,123,128,132,134,139,0]),([w46,w0,w2,w118,w1,w3,w4,w5],[1,2,3,5,6,8,10,11,12,14,19,21,28,34,40,53,54,59,70,122,123,127,132,134,136]),([w15,w0,w2,w36,w1,w3,w4,w5],[1,2,4,5,6,7,8,10,11,12,13,14,17,33,44,59,60,122,123,125,127,128,130,136,0]),([w44,w0,w33,w2,w1,w3,w4,w5],[1,2,4,5,7,11,12,14,15,16,19,20,21,29,35,48,76,90,122,123,124,126,128,129,130,131,132,133,146,149,159,166,174,192,210,0]),([w29,w0,w2,w40,w1,w3,w4,w5],[1,2,3,4,5,7,8,10,11,12,14,16,17,20,22,26,27,33,40,71,76,122,123,124,126,128,129,130,132,137,140,159,167,175,189,232,288,0]),([w29,w44,w0,w2,w1,w3,w4,w5],[1,2,4,5,7,8,11,12,14,16,19,20,21,22,26,27,35,40,76,90,122,123,124,126,128,129,131,136,137,140,167,168,174,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x8_ok : K true stop_T stop_t 7 stop_D7 stop_G8x8 = true := by decide +kernel
noncomputable def stop_G8x9 : List StP := [([w14,w23,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,8,9,10,11,12,13,15,17,19,20,41,55,56,122,124,125,126,129,152,0]),([w14,w16,w0,w2,w1,w3,w5],[1,3,5,7,8,9,10,12,13,15,19,20,28,45,56,58,62,64,122,124,125,152,183,0]),([w7,w0,w2,w24,w3,w5],[1,2,3,4,5,6,8,9,11,12,13,15,18,19,21,122,124,125,134,138,139,140,143,148,0]),([w6,w0,w2,w24,w1,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,17,21,35,122,124,134,138,140,157,0]),([w14,w46,w0,w2,w1,w3,w5],[1,3,5,6,7,8,9,10,12,13,16,17,18,25,28,34,41,45,46,51,98,122,124,125,132,152,183,0]),([w14,w0,w33,w2,w1,w3,w5],[1,2,4,5,6,7,8,9,10,12,13,15,18,19,20,23,29,31,41,46,122,124,125,126,129,131,132,139,147,149,152,162,166,192,197,222,226,276,0]),([w0,w2,w24,w1,w3,w5,w11],[1,2,4,5,6,7,8,9,11,12,16,19,21,22,23,25,27,35,122,123,124,134,142,151,158,160,162,164,173,175,177,278,0]),([w14,w0,w2,w1,w3,w5,w11],[1,2,4,5,6,7,8,9,10,11,12,16,18,19,22,23,25,27,58,122,124,125,139,142,144,147,150,152,158,164,178,190,192,279,0]),([w0,w2,w1,w3,w64,w5,w11],[1,2,4,5,6,7,9,10,13,18,22,23,27,31,32,33,40,42,123,124,127,128,135,139,142,147,151,164,177,178,201,207,234,282,0]),([w115,w0,w2,w1,w3,w5,w11],[1,2,3,4,5,6,7,8,9,11,17,21,22,23,27,32,33,40,42,123,125,127,128,134,135,144,146,150,151,164,176,178,180,185,200,206,237,283,0]),([w14,w17,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,16,17,19,26,29,77,122,124,125,131,132,147,149,152,153,175,177,196,200,291,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x9_ok : K true stop_T stop_t 7 stop_D7 stop_G8x9 = true := by decide +kernel
noncomputable def stop_G8x10 : List StP := [([w23,w0,w2,w24,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,12,13,16,17,19,21,27,35,55,122,124,125,126,133,134,160,162,0]),([w16,w0,w2,w24,w1,w3,w5],[1,3,5,6,7,8,9,11,12,13,19,20,21,27,28,45,62,122,124,125,133,134,160,223,0]),([w14,w6,w0,w2,w1,w5],[1,2,3,4,5,6,7,9,10,11,12,13,15,16,17,18,41,122,124,125,134,138,139,147,183,0]),([w46,w0,w2,w24,w1,w3,w5],[1,3,5,6,7,8,9,11,12,13,17,21,25,28,34,35,45,50,54,122,123,124,125,131,134,160,162,0]),([w15,w0,w2,w24,w1,w3,w5],[1,2,3,4,5,6,7,8,9,11,12,13,15,17,19,21,50,60,122,123,124,125,134,160,162,0]),([w15,w14,w0,w2,w1,w3,w5],[1,2,3,4,5,6,9,12,13,15,16,17,19,46,51,52,60,79,122,124,125,152,183,0]),([w0,w33,w2,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,12,13,15,19,20,21,23,29,35,46,122,124,126,131,133,134,149,152,160,162,166,177,197,205,275,0]),([w29,w0,w2,w24,w1,w3,w5],[1,5,6,7,8,9,12,19,20,21,22,25,26,27,28,35,45,46,122,123,124,126,133,134,140,143,151,152,157,160,162,164,167,204,208,286,0]),([w29,w14,w0,w2,w1,w3,w5],[1,2,4,5,6,8,9,10,12,18,19,20,22,25,26,27,31,46,80,122,124,125,126,129,138,139,147,152,162,167,175,183,195,204,212,227,287,0]),([w17,w0,w2,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,13,15,16,17,19,21,26,29,35,39,122,124,131,145,149,153,160,162,164,177,192,290,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G8x10_ok : K true stop_T stop_t 7 stop_D7 stop_G8x10 = true := by decide +kernel
noncomputable def stop_D8 : BTree StP := (BN (BN (BN (BN (BN (BN (BL stop_G8x0) (BL stop_G8x1)) (BN (BL stop_G8x2) (BL stop_G8x3))) (BN (BN (BL stop_G8x4) (BL stop_G8x5)) (BN (BL (stop_G8x6 ++ stop_G8x7)) (BL stop_G8x8)))) (BL [])) (BL [])) (BN (BL stop_G8x9) (BL stop_G8x10)))
theorem stop_I8 : LevelNT true stop_T 8 stop_D8 := (LN (LN (LN (LN (LN (LN (LL stop_B stop_W stop_I7 stop_G8x0_ok) (LL stop_B stop_W stop_I7 stop_G8x1_ok)) (LN (LL stop_B stop_W stop_I7 stop_G8x2_ok) (LL stop_B stop_W stop_I7 stop_G8x3_ok))) (LN (LN (LL stop_B stop_W stop_I7 stop_G8x4_ok) (LL stop_B stop_W stop_I7 stop_G8x5_ok)) (LN (LA (LL stop_B stop_W stop_I7 stop_G8x6_ok) (LL stop_B stop_W stop_I7 stop_G8x7_ok)) (LL stop_B stop_W stop_I7 stop_G8x8_ok)))) levelEmpty) levelEmpty) (LN (LL stop_B stop_W stop_I7 stop_G8x9_ok) (LL stop_B stop_W stop_I7 stop_G8x10_ok)))
noncomputable def stop_G9x0 : List StP := [([w23,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,8,11,12,13,14,16,17,19,21,27,55,122,125,134,136,138,139,140,143,170,0]),([w16,w0,w2,w1,w3,w4,w5],[1,3,5,7,8,10,12,13,14,19,20,27,28,33,45,62,64,122,125,134,136,138,139,140,143,170,223,255,0]),([w7,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,10,11,12,13,14,16,17,19,30,66,79,122,124,125,134,136,138,139,140,143,148,170,0]),([w6,w0,w2,w1,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,16,17,18,30,134,138,157,170,171,0]),([w46,w0,w2,w1,w3,w4,w5],[1,3,5,6,10,11,12,14,17,21,25,28,34,45,48,54,59,122,125,134,136,137,138,139,140,143,170,0]),([w15,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,13,14,17,30,33,59,60,122,125,134,136,138,139,140,143,170,267,0]),([w0,w39,w2,w1,w3,w4,w5],[1,2,4,5,6,7,8,10,11,12,14,16,19,29,35,65,75,124,134,136,138,139,140,143,146,170,171,268,0]),([w30,w0,w2,w1,w3,w4,w5],[1,2,4,5,6,8,10,11,12,14,16,19,21,29,35,65,67,124,134,136,138,139,140,143,146,273,0]),([w0,w33,w2,w1,w3,w4,w5],[1,2,4,5,6,7,12,14,15,19,21,23,29,35,46,48,76,134,136,137,138,139,140,143,182,184,191,197,199,205,210,226,0]),([w0,w2,w1,w3,w4,w5,w11],[1,2,4,5,6,7,8,10,11,12,14,19,22,23,27,32,35,40,134,136,138,139,140,143,155,164,169,175,178,184,191,199,0]),([w29,w0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,8,10,12,14,19,22,26,27,35,40,46,76,134,136,138,139,140,143,161,168,169,170,171,204,208,227,284,0]),([w17,w0,w2,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,11,12,14,15,17,26,29,32,33,48,134,136,137,138,139,140,143,156,169,177,184,192,200,0]),([w0,w2,w24,w1,w3,w5],[1,2,4,5,6,7,8,9,11,12,13,16,19,21,27,35,134,140,143,157,191,198,292,0]),([w14,w0,w2,w1,w3,w5],[1,2,3,4,5,6,7,9,11,12,13,15,17,19,20,77,138,139,140,143,183,191,199,293,0]),([w0,w2,w40,w1,w3,w4,w5],[1,2,3,4,5,6,7,10,12,13,14,17,20,22,30,33,59,71,124,134,136,137,138,139,140,143,146,198,294,0]),([w44,w0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,8,12,13,14,19,20,21,27,35,59,63,124,134,136,138,139,140,143,146,171,198,297,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G9x0_ok : K true stop_T stop_t 8 stop_D8 stop_G9x0 = true := by decide +kernel
noncomputable def stop_D9 : BTree StP := (BL stop_G9x0)
theorem stop_I9 : LevelNT true stop_T 9 stop_D9 := (LL stop_B stop_W stop_I8 stop_G9x0_ok)
noncomputable def stop_G10x0 : List StP := [([w0,w2,w1,w3,w4,w5],[1,2,4,5,6,7,10,11,12,13,14,16,19,30,35,170,171,191,198,199,0])]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem stop_G10x0_ok : K true stop_T stop_t 9 stop_D9 stop_G10x0 = true := by decide +kernel
noncomputable def stop_D10 : BTree StP := (BL stop_G10x0)
theorem stop_I10 : LevelNT true stop_T 10 stop_D10 := (LL stop_B stop_W stop_I9 stop_G10x0_ok)
theorem stop_L : LowN true stop_R stop_T 11 := lowSearchT stop_B stop_I10 24 rfl

def target (x : Fin 6 → Bool) : Bool :=
  (17653236207982878754 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)

def inputWords : List Sig := rootsW [0,1,2,3,4,5]
def raw : Sig := W 0xf4fce4cce0e22022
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
    let r1 : Row := ⟨3, by decide⟩
    let r2 : Row := ⟨35, by decide⟩
    let r3 : Row := ⟨43, by decide⟩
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

def witness : Circuit := ⟨[⟨.and, [0,3]⟩,⟨.or, [6,1]⟩,⟨.not, [6]⟩,⟨.or, [8,2]⟩,⟨.or, [1,5]⟩,⟨.or, [0,10]⟩,⟨.and, [9,11]⟩,⟨.and, [7,5]⟩,⟨.not, [10]⟩,⟨.or, [13,14]⟩,⟨.and, [2,4]⟩,⟨.or, [15,16]⟩,⟨.and, [17,12]⟩], 18⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 13 := by
  refine ⟨witness, by simp [PEqualNP.MetaComplexity.FanInTwo, witness], by decide, ?_⟩
  decide +kernel

end LB
end PEqualNP.Outside.V_meta_132949__k13

theorem PEqualNP.Outside.V_meta_132949__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17653236207982878754 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132949__k13.LB.upper, PEqualNP.Outside.V_meta_132949__k13.LB.lower⟩
