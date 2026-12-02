import PEqualNP.Defs

-- Adapted from MiguelTorresPerez, open-goat/pequalnp-proofs revision 8cfd0638e1.
-- SPDX-License-Identifier: Apache-2.0

namespace PEqualNP.Outside.V_meta_127047__k12

open PEqualNP.CircuitLowerBounds

abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d

theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))

theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp [bin, flipOp, BitVec.and_comm, BitVec.or_comm]

theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  all_goals simp_all [flipOp, allowed]

def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)

theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩

theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩

theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)

private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩

private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega

def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit, zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit, neg, i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩

def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm, h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm, h, bit_neg, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by simp [neg, zero, one])
  · rintro rfl; exact h.1 (by simp [neg, zero, one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h

def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime, bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.false_or,
        Bool.or_false, Bool.true_or, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx, hy, bit_neg, bit_prime]

def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero

def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])

def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)

private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin, bit_zero, bit_one]

private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg, zero, one]

private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)

def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b

private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩

theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this

theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)

theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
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
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime, bit_zero, bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)

private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U, Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, by simp, Live.stop hp, by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega

private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl

private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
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
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _

private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (by simp))]

abbrev Wire (R : Type) := R → Bool

def inv {R} (a : Wire R) : Wire R := fun r => !(a r)

def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b

def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0

noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum

def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)

def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a

def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)

def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs

def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))

theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by cases k <;> simp [kept, mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, if_pos h, if_pos (this.mpr h)]
  · simp only [cost, if_neg h, if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost, ca, cb, both_constant op ca cb]
    · simp [cost, ca, cb]
    · simp [cost, ca, cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (by simp), fun _ h => available_cons _ h, by simp [cost, ca, cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy

theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by cases k <;> simp_all [kept]

theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (by simp), by simp [mass, cost, nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega

def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih

theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega

def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept, hn, ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k <;> simp [kept]

theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv; simpa [eqv]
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
    have am : a ∉ mid := by cases h : kb <;> simp [mid, kept, h, hab, ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j = a <;> by_cases bj : j = b <;> simp_all [ka, kb]
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) hv
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)

theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)

theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩

def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map, Function.comp_def, table_observe]
  rw [e, nrm_map nR] at hs
  exact hs

theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, by simp, ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, by simp, aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩

theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))

def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) : observe (rename f a) = restrictRows f (observe a) := by
  funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih

theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, by simp, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩

def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v

theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)

theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left (by simp)) hv

def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [h.mem_erase_iff]

theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)

def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = Nat.testBit r 0 := by
  rw [Nat.testBit_zero]
  show (r % 2 == 1) = decide (r % 2 = 1)
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2, if_neg h0, if_neg h1, if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin, h0, h1, h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this

def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R

def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))

abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)

theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; simpa using h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp [plainWord, this]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi); simp [plainWord, this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl

theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h

theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega

def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)

def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && ((T.testBit q ^^ flip) == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))

theorem mkSlice {u R T E R' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', List.any_eq_true, Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hfu, hv⟩, hr⟩, hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, (hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1.2
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j, hj, h⟩
    · exact Or.inr (Or.inl ⟨false, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · exact Or.inr (Or.inl ⟨true, funext fun r => (fe r _).trans (h r.val r.isLt)⟩)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r; exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, hv⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        exact (by simpa using (hr r.val r.isLt).2 : T.testBit (rowOf vs w r.val) = G.testBit r.val)
      rw [obs]; exact hL
    · have hu : u = true := by simpa using hfu
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2
        cases ht : T.testBit (rowOf vs w r.val) <;> cases hg : G.testBit r.val <;> simp_all
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d

abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩

def bl (b : Bool) : Nat := bif b then 1 else 0
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)

def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC, kept]
  · simp only [kept, ite_true, mass_cons]; exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW, kept, List.map_map, Function.comp_def, RF]

def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p

theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka with | false => rfl | true => simp [hka rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; simp at h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb with | false => rfl | true => simp [hkb rfl], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega

theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        simp at hb ⊢
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha

theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega

theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp [hi]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hi, hv0]

theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp [hi]

theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne

def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))

theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp [mkRep]
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _

theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp [hj]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj

def packU (blkM N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => Nat.lor (bif tbF w p then blkM else 0) (Nat.mul (packU blkM N w ps) (Nat.pow 2 N))

theorem packU_lt (N w : Nat) : ∀ P : List Nat, packU (Nat.sub (Nat.pow 2 N) 1) N w P < 2 ^ (P.length * N)
  | [] => by simp [packU]
  | p :: ps => by
    have ih := packU_lt N w ps
    unfold packU
    rw [List.length_cons, Nat.succ_mul, tbF_eq]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)

theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) N w P).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp at hi
  | p :: ps, i, j, hi, hj => by
    unfold packU
    rw [tb_lor, tbF_eq]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) N w ps) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp [show ¬(j ≥ N) by omega]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp [Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp [hj]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) N w ps * 2 ^ N = packU (Nat.sub (Nat.pow 2 N) 1) N w ps <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp at hi; exact hi) hj

def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | q :: qs => Nat.lor (bif tbF w q then 1 else 0) (Nat.mul (packVraw w qs) 2)

theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w Q < 2 ^ Q.length
  | [] => by simp [packVraw]
  | q :: qs => by
    have ih := packVraw_lt w qs
    unfold packVraw; rw [List.length_cons, Nat.pow_succ, tbF_eq]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w qs * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)

theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w Q).testBit j = w.testBit Q[j]
  | [], _, hj => by simp at hj
  | q :: qs, j, hj => by
    unfold packVraw; rw [tb_lor, tbF_eq]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w qs) 2).testBit 0 = false := by
        change (packVraw w qs * 2).testBit 0 = false
        rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]; simp
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w qs * 2).testBit (j' + 1) = _
      rw [show packVraw w qs * 2 = packVraw w qs <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp at hj; exact hj)

theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp [hvp, hvq] at hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; simp)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx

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
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · rw [if_pos h] at e2 ⊢; exact e2
      · rw [if_neg h] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H

def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))

theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv

theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp [Ne.symm h]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)

theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; simp
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; simp
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e

theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx

theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl

theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest

def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]; simp
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd, Bool.true_and] at h3; rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (by simp)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; simpa [show (permN [] : Nat → Nat) = id from rfl] using hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (by simp)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (by simp [hj])
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h

def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z

def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp [kidRaw, kidW, kept]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp [kidRaw] at hx <;> tauto
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]

def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)

def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)

def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0

def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws

def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)

def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse

def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []

def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2

def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false

def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs

def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx rest a b z ka kb h then some hs' else none
    | [] => none

def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a b z kaM kbM kRest kz : Nat) (rest hs : List Nat) : Option (List Nat) :=
  if Nat.beq z 0 || Nat.beq z full || mem1 z s then some hs
  else
    let m0 := Nat.lor kRest kz
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => none
    | some hs1 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
    | none => none
    | some hs2 =>
    match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
    | none => none
    | some hs3 =>
    chkBr u allM k rlen n0 n1 nl cuts kwms perms nx rest a b z false false m0 hs3

def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (rest hs : List Nat) : Option (List Nat) :=
  bif u then
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => none
    | some hs1 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
    | none => none
    | some hs2 =>
    match chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
    | none => none
    | some hs3 =>
    chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.xor b (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) rest hs3
  else
    match chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => none
    | some hs1 =>
    chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx s a b (Nat.lor a b) kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) rest hs1

def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest (prefWs ++ bsWs) hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs

def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs

def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; simpa using h
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩

def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM _M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat))) (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map fun w =>
      let uw := packU blkM N w P
      let vw := Nat.mul (packVraw w Q) repM
      let vw' := bif u then vw else Nat.sub allM vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let sfs := suffOr winfo
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s sfs 0 hs

def levelLoop (u : Bool) (T k n0 n1 nl blkM M N repM allM : Nat) (P Q : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM M N repM allM P Q cuts kwms perms nx ss hs'

abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  refine ⟨f, roots, bank, dom, nc, ?_, b2, lo⟩
  simpa [mkCut] using b1

theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => simp at hel
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; simp
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · rw [if_pos hkwu] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]; simp only [kidW, kept, List.length_cons]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp [bl] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · rw [if_neg hkwu] at hi; exact Bool.noConfusion hi
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi

def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))

def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true

theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩

theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2

theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp [hu] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;> simp_all
  · exact htb

theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w Q) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P,
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) Q.length w P) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) N w P
  set vw := Nat.mul (packVraw w Q) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w Q) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w Q) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]

theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa [List.map_cons] using kmCov_lor hx ih

theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp [h1, h2] at eb ⊢

theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;> simp_all

theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp [kidW, kept, or_left_comm]

theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {rest hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = rest.length) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m (rest ++ extra))
    (hefin : ((rest ++ extra).map W).toFinset = (kidW rest a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      rest a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2

theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {rest hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s)
    (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a b (nb o a b) kaM kbM kRest kz rest hs = some hs') :
    Impossible u (W T0) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: rest).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW rest a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) (rest.map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: rest).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; simp
      · rcases mem_kept h with h | h
        · rw [h]; simp
        · simp [h]
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw rest a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  cases hskip : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hchk
    have rlen_eq : s.length - 2 = rest.length := by
      have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
    set allM := 2 ^ (t.mts.length * t.xts.length) - 1
    set n0 := t.cuts.length
    set n1 := t.cuts.length + t.kws.length
    set nl := next.length
    set cuts := toC16 t.cuts
    set kwms := toC16 (t.kws.map mkKwM)
    set nx := toC16 next
    set m0 := Nat.lor kRest kz
    cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
    | none => rw [h1] at hchk; cases hchk
    | some hs1 =>
      rw [h1] at hchk; dsimp only at hchk
      cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z true false (Nat.lor m0 kaM) hs1 with
      | none => rw [h2] at hchk; cases hchk
      | some hs2 =>
        rw [h2] at hchk; dsimp only at hchk
        cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx rest a b z false true (Nat.lor m0 kbM) hs2 with
        | none => rw [h3] at hchk; cases hchk
        | some hs3 =>
          rw [h3] at hchk; dsimp only at hchk
          cases ja <;> cases jb
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin rest a b z false false) hchk
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z false true) h3
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true false) h2
          · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin rest a b z true true) h1
  · simp only [Bool.or_eq_true] at hskip
    rcases hskip with (hz0 | hzf) | hzs
    · exfalso; apply hnot0; rw [Nat.eq_of_beq_eq_true hz0]; rfl
    · exfalso; apply hnot1; rw [Nat.eq_of_beq_eq_true hzf]; exact W_full
    · exfalso; obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs; apply hfresh; rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy

theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {rest hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: rest).Perm s) (hfit : rest.length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest rest)
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest rest hs = some hs_out) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hnot0 hnot1 hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) rest hs with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) rest hs1 with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            s a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) rest hs2 with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk

theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest rest ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest rest hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simpa [hst] using hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) (prefWs ++ tlWs) hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs ++ tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨rest, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm

theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest rest hs' = some hs_r) ∨
      (∃ (rest : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: rest).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest rest ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest rest hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          (cases l <;> simp [suffOr]; cases suffOr _ <;> simp)
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨rest, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨rest, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨rest, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨rest, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩

theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    let mkInfo : Nat → Nat × Nat × Nat × Nat := fun w =>
      let uw := packU (Nat.sub (Nat.pow 2 t.xts.length) 1) t.xts.length w t.mts
      let vw := Nat.mul (packVraw w t.xts) (mkRep t.xts.length t.mts.length)
      let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) vw
      (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
    let winfo := s.map mkInfo
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hfst : winfo.map Prod.fst = s := by simp [winfo, List.map_map, Function.comp_def, mkInfo]
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' (mkInfo a) (List.mem_map_of_mem ham) (mkInfo c) (List.mem_map_of_mem hcm) hac
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: rest).Perm s →
        KMaskCov u t.mts t.xts kRest rest →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest rest hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        (rest.length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW rest p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 rest kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨rest, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have r := runPair (hwinfo _ (List.mem_map_of_mem ham)) (hwinfo _ (List.mem_map_of_mem hcm)) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append] at hperm
      dsimp only [mkInfo] at hperm hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm (rest.map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = rest.length := by rw [rp.length_eq, List.length_map]
      have fits : rest.length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp [kept, lenr] at h <;> simp [bl] <;> omega
      have hfl := flip_flip hd
      have r := runPair (hwinfo _ (List.mem_map_of_mem hcm)) (hwinfo _ (List.mem_map_of_mem ham)) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW rest c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp [kept, rp.mem_iff, or_left_comm]
      rw [e]; exact r

theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) t.mts.length t.xts.length
        (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
        t.mts t.xts (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst

def cfgChk (t : Tabs) (n0 n1 blkM M N repM allM : Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)

def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N repM allM : Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)

theorem mkDagCfg {u R T E t n0 n1 blkM M N repM allM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N repM allM = true) :
    DagCfg u R T E t n0 n1 blkM M N repM allM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true] at hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.1, Nat.eq_of_beq_eq_true hc.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.1.1.2, Nat.eq_of_beq_eq_true hc.1.1.1.2,
    Nat.eq_of_beq_eq_true hc.1.1.2, Nat.eq_of_beq_eq_true hc.1.2,
    Nat.eq_of_beq_eq_true hc.2, rfl, rfl⟩

theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N repM allM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N repM allM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM M N repM allM t.mts t.xts cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, eM, eN, eblk, erep, eall, ecuts, ekwms⟩ := hC
  subst e0 e1 eM eN eblk erep eall ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h

theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this

def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
set_option maxHeartbeats 8000000 in
theorem sample_ti : ∀ r : Row, PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by decide +kernel
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl

theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by simp [hb0])
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp [Tp, hb0]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩

theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega

theorem tooSmall_mono {T V : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] T V) (hf : LowN true [0, 1, 2, 3, 4, 5] T (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hbt0 : T.testBit 0 = false := by
    have := (baseOK_ok hB).2.1
    unfold plainWord at this; rw [bit_W] at this; simpa using this
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := by simpa [hbt0] using hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => mono) (Or.inl hbt0) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    have run' : Live false (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hm k (by omega) run'
  · push Not at mono
    obtain ⟨g, hg, hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
    have run' : Live true (W T) k theInputs.toFinset := by simpa [hbt0] using run
    exact excludes hB hf k (by omega) run'

theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩

theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp [hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj

set_option maxHeartbeats 8000000 in
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by decide +kernel

def nmOK (T p q : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && Nat.beq (Nat.land p q) p && T.testBit p && !(T.testBit q)

theorem tooSmall_nonmono {T Tp V p q : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nmOK T p q = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nmOK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp, hq⟩, hle'⟩, htp⟩, htq⟩ := hnm
  have hle : p &&& q = p := Nat.eq_of_beq_eq_true hle'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hasNot : ∃ g ∈ C.gates, isNot g = true := by
    by_contra hm
    push Not at hm
    have hgs : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
      intro g hg
      have h1 := (legal g hg).1
      rcases h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · simp only [Set.mem_singleton_iff] at h; have := hm g hg; simp [isNot, h] at this
    have hp0 : C.eval (List.ofFn fun i : Fin 6 => p.testBit i) = true := by
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only [Fin.val_mk] at this; rw [this, htp]
    have hq0 : C.eval (List.ofFn fun i : Fin 6 => q.testBit i) = false := by
      rw [correct]; unfold fOf; have := ti_row ⟨q, hq⟩; simp only [Fin.val_mk] at this; rw [this, htq]
    have hw : (C.wires (List.ofFn fun i : Fin 6 => q.testBit i)).getD C.output false = true :=
      wires_mono C.gates hgs _ _ (by simp) (fun i hi => by
        have hi6 : i < 6 := by by_contra hge; rw [List.getD_eq_default _ _ (by simp; omega)] at hi; exact Bool.false_ne_true hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
        rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
        have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
        rw [Nat.testBit_and, hi, Bool.true_and] at he; exact he) C.output hp0
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  obtain ⟨g, hg, hop⟩ := hasNot
  have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
    rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
    · exact h
    · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)

private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp [isNot, h] at this

private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by simp [eq], hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, by simp, ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)

private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega

private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp [hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he

private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp; omega)] at hi
      exact Bool.noConfusion hi

private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp [GateOp.eval]
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false <;> simp_all
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv

private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp <;> omega

def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => by
        by_contra hnt
        have := List.countP_eq_zero.mp h0 g hg
        exact hnt (by cases hq : isNot g <;> simp_all)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp_all [isNot]
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp [x]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2 <;> simp_all
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3 <;> simp_all
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp [l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp [l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (by simp) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)


theorem levelZero {u T ws}
    (h : ws.all (fun s => !((s.map W).contains (W T))) = true) : LevelN u T 0 ws := by
  intro s hs k hk live
  have hz : k = 0 := by omega
  subst k
  obtain ⟨he, _⟩ := live
  have hm : W T ∈ (s.map W).toFinset := he.symm ▸ Finset.mem_singleton_self _
  have hn := List.all_eq_true.mp h s hs
  simpa [List.mem_toFinset.mp hm] using hn

def sig0 : Nat := 17361641481138401520
def sig1 : Nat := 18446462603027742720
def sig2 : Nat := 14757395258967641292
def sig3 : Nat := 12297829382473034410
def sig4 : Nat := 18374966859414961920
def sig5 : Nat := 12249977906276641280
def sig6 : Nat := 280375465148160
def sig7 : Nat := 14757451334060670924
def sig8 : Nat := 14974412466062085324
def sig9 : Nat := 6124988953138320640
def sig10 : Nat := 18374910784321932288
def sig11 : Nat := 264913582878960
def sig12 : Nat := 17361376567555522560
def sig13 : Nat := 1080880403494997760
def sig14 : Nat := 14973571339666640844
def sig15 : Nat := 3689292520605548544
def sig16 : Nat := 18446687779573189836
def sig17 : Nat := 18229723555195321596
def sig18 : Nat := 14757170958595522764
def sig19 : Nat := 723401728380766730
def sig20 : Nat := 18446727516610621680
def sig21 : Nat := 3674993371882992384
def sig22 : Nat := 12297818344407081120
def sig23 : Nat := 1085086035472220160
def sig24 : Nat := 11574427654092267680
def sig25 : Nat := 14757170082422194176
def sig26 : Nat := 71776995251257548
def sig27 : Nat := 3472328296227680304
def sig28 : Nat := 18081952508102574080
def sig29 : Nat := 18374686483949813760
def sig30 : Nat := 187647121205930
def sig31 : Nat := 275908699159280
def sig32 : Nat := 14916146269696084992
def sig33 : Nat := 17294086455919964160
def sig34 : Nat := 2459565876494606882
def sig35 : Nat := 18082228416801733360
def sig36 : Nat := 18446479095702163200
def sig37 : Nat := 278159262022908
def sig38 : Nat := 13892690936171643084
def sig39 : Nat := 225176545447116
def sig40 : Nat := 14699973487531969536
def sig41 : Nat := 18446649520004508160
def sig42 : Nat := 17365598692207165440
def sig43 : Nat := 17207390840222969548
def sig44 : Nat := 18374950366740541440
def sig45 : Nat := 14700029562624999168
def sig46 : Nat := 14757183328101338124
def sig47 : Nat := 58266196366000332
def sig48 : Nat := 13889326430589865164
def sig49 : Nat := 3689345503322124336
def sig50 : Nat := 17294102948594384640
def sig51 : Nat := 12297641735351828480
def sig52 : Nat := 17361377598347673840
def sig53 : Nat := 57421771435671756
def sig54 : Nat := 18082139425079339520
def sig55 : Nat := 18446500132451983906
def sig56 : Nat := 18446473641093696010
def sig57 : Nat := 18229445395933298688
def sig58 : Nat := 17207315197258934784
def sig59 : Nat := 6124999948254600960
def sig60 : Nat := 6196671613727866880
def sig61 : Nat := 56075093029632
def sig62 : Nat := 14973343740759638220
def sig63 : Nat := 17149931685391944704
def sig64 : Nat := 14902075604643794638
def sig65 : Nat := 17361657973812822000
def sig66 : Nat := 18374779942438196480
def sig67 : Nat := 14757186626636222220
def sig68 : Nat := 5787213827046133840
def sig69 : Nat := 18446650250148948650
def sig70 : Nat := 18446742978492890880
def sig71 : Nat := 12321744061030441200
def sig72 : Nat := 14757432788391882478
def sig73 : Nat := 1085099281151364108
def sig74 : Nat := 14844090874664635904
def sig75 : Nat := 216453157629263616
def sig76 : Nat := 5832250510525092080
def sig77 : Nat := 6196760605450260720
def sig78 : Nat := 268212117763056
def sig79 : Nat := 6148909172203540560
def sig80 : Nat := 14973568041131756748
def sig81 : Nat := 18432388630850633676
def sig82 : Nat := 18158790778715962368
def sig83 : Nat := 18446740762289765628
def sig84 : Nat := 18082140455871490800
def sig85 : Nat := 3616445683360346672
def sig86 : Nat := 723578337436019370
def sig87 : Nat := 267121196069618
def sig88 : Nat := 281251638476748
def sig89 : Nat := 6125175870115086080
def sig90 : Nat := 17577549349719638016
def sig91 : Nat := 14771525306237779968
def sig92 : Nat := 18442505391958978800
def sig93 : Nat := 17216923606038006988
def sig94 : Nat := 18432332555757604044
def sig95 : Nat := 3472540227093983472
def sig96 : Nat := 2450238573325123328
def sig97 : Nat := 3689294728218739202
def sig98 : Nat := 17723071912712929280
def sig99 : Nat := 720856316012199680
def sig100 : Nat := 67555025218437360
def sig101 : Nat := 3472330503840870962
def sig102 : Nat := 17361588498421825728
def sig103 : Nat := 11577242446809702570
def sig104 : Nat := 47851476196393130
def sig105 : Nat := 17578658688232845552
def sig106 : Nat := 3674937296789962752
def sig107 : Nat := 18446518678120772352
def sig108 : Nat := 17216961135462248174
def sig109 : Nat := 12295003594639319200
def sig110 : Nat := 11596945995831746800
def sig111 : Nat := 17361553176610775200
def sig112 : Nat := 14757174532008313868
def sig113 : Nat := 14973359357260730112
def sig114 : Nat := 17365810674613076172
def sig115 : Nat := 720763587668257450
def sig116 : Nat := 15986934255957377024
def sig117 : Nat := 1085097073538173450
def sig118 : Nat := 14757450440707473148
def sig119 : Nat := 12250071364765024000
def sig120 : Nat := 12297642465496268970
def sig121 : Nat := 18379188984066604800
def sig122 : Nat := 13889313184910721216
def sig123 : Nat := 12297827174859843752
def sig124 : Nat := 18084954904991541930
def sig125 : Nat := 6148820867675914240
def sig126 : Nat := 71777149870080240
def sig127 : Nat := 12297818387356754090
def sig128 : Nat := 4919131752989213764
def sig129 : Nat := 17506054705618485248
def sig130 : Nat := 18081953538894725360
def sig131 : Nat := 17207316073432263372
def sig132 : Nat := 18229710361055785212
def sig133 : Nat := 14757450457887342336
def sig134 : Nat := 18229710309516177648
def sig135 : Nat := 12317251447928367854
def sig136 : Nat := 12258985251562367522
def sig137 : Nat := 18442520853841248000
def sig138 : Nat := 17721757996317431040
def sig139 : Nat := 14974187289516638208
def sig140 : Nat := 17207128280282169344
def sig141 : Nat := 18014673391583296000
def sig142 : Nat := 14757448241684217084
def sig143 : Nat := 17149969068787297792
def sig144 : Nat := 12288259087233755784
def sig145 : Nat := 13889365961468866752
def sig146 : Nat := 15924971278159633664
def sig147 : Nat := 18374963560880077824
def sig148 : Nat := 17577817561837401072
def sig149 : Nat := 12297791853048793224
def sig150 : Nat := 18085043209519168250
def sig151 : Nat := 14757398557502525388
def sig152 : Nat := 11574438692158220970
def sig153 : Nat := 18422818335611355050
def cert0_T : Nat := 4774451407313060418
def cert0_R : List Nat := [0,1,2]
def cert0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
theorem cert0_B : baseOK cert0_T cert0_R cert0_E = true := by decide +kernel
def cert0_Z : List SliceD := []
theorem cert0_Z_ok : ∀ s ∈ cert0_Z, SliceProp true cert0_R cert0_T s := by
  intro s hs; simp [cert0_Z] at hs
def cert0_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert0_t : Tabs := (cert0_C.map (mkCut true cert0_Z),[],[[]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_tp : TabsP true cert0_R cert0_T cert0_t := mkTabsP (cutsGood cert0_Z_ok (by decide +kernel)) (by decide +kernel)
def cert0_C16 := toC16 cert0_t.cuts
def cert0_K16 := toC16 (cert0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_cfg : DagCfg true cert0_R cert0_T cert0_E cert0_t 0 0 63 2 6 65 4095 cert0_C16 cert0_K16 := mkDagCfg cert0_B cert0_tp (by decide +kernel)
def cert0_d0 : List (List Nat) := []
theorem cert0_l0 : LevelN true cert0_T 0 cert0_d0 := LevelN_nil true cert0_T 0
def cert0_d1 : List (List Nat) := []
theorem cert0_l1 : LevelN true cert0_T 1 cert0_d1 := LevelN_nil true cert0_T 1
set_option maxRecDepth 16384 in
def cert0_d1_blocks := toC16 cert0_d1
set_option maxRecDepth 16384 in
theorem cert0_d1_len : 0 = cert0_d1.length := rfl
set_option maxRecDepth 16384 in
def cert0_d2 : List (List Nat) := [[sig3,sig2,17940362863843014904],[8102099357864587376,sig3,sig2],[sig3,sig2,16204198715729174752],[1012762419733073422,sig3,sig2],[sig34,sig128,sig0],[sig3,17072280789786094828,sig0],[5497853135693827148,sig3,sig0],[sig3,14468034567615334600,sig0],[3617008641903833650,sig3,sig0],[sig19,sig68,sig2],[sig3,sig122,sig17],[12587190073825341102,sig2,sig0],[11719107999768421026,sig2,sig0],[13455272147882261178,sig2,sig0],[9982943851654580874,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_l2 : LevelN true cert0_T 2 cert0_d2 := levelStep_fast (nl := 0) (nx := cert0_d1_blocks) [] cert0_cfg cert0_l1 cert0_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert0_d2_blocks := toC16 cert0_d2
set_option maxRecDepth 16384 in
theorem cert0_d2_len : 15 = cert0_d2.length := rfl
set_option maxRecDepth 16384 in
def cert0_d3 : List (List Nat) := [[9838263505978427528,sig3,sig2,sig0],[sig3,sig2,sig108,sig0],[sig34,sig3,sig2,sig0],[sig128,sig3,sig2,sig0],[sig24,sig3,sig2,sig0],[sig3,sig2,sig0,sig150],[sig19,sig3,sig2,sig0],[sig68,sig3,sig2,sig0],[sig3,sig122,sig2,sig0],[sig3,sig2,sig0,sig17],[868082074056920076,sig3,sig2,sig0],[sig27,sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_l3 : LevelN true cert0_T 3 cert0_d3 := levelStep_fast (nl := 15) (nx := cert0_d2_blocks) [0,1,2,3,4,4,5,6,7,8,9,9,10,10,11,12,13,14] cert0_cfg cert0_l2 cert0_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert0_d3_blocks := toC16 cert0_d3
set_option maxRecDepth 16384 in
theorem cert0_d3_len : 12 = cert0_d3.length := rfl
set_option maxRecDepth 16384 in
def cert0_d4 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_l4 : LevelN true cert0_T 4 cert0_d4 := levelStep_fast (nl := 12) (nx := cert0_d3_blocks) [0,1,2,3,4,5,6,7,8,9,10,11] cert0_cfg cert0_l3 cert0_d3_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert0_L : LowN true cert0_R cert0_T 5 := lowSearch cert0_B cert0_l4 (by decide +kernel)
def cert1_T : Nat := 6110914989551146190
def cert1_R : List Nat := [0,1,2,3]
def cert1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem cert1_B : baseOK cert1_T cert1_R cert1_E = true := by decide +kernel
def cert1_Z : List SliceD := [(3689348814741910323,5,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert1_s0 : SliceProp true cert1_R cert1_T (3689348814741910323,5,[0,2,3],false) := mkSlice (w := 0) cert1_B cert0_B cert0_L (by decide +kernel)
theorem cert1_Z_ok : ∀ s ∈ cert1_Z, SliceProp true cert1_R cert1_T s := by
  intro s hs; simp only [cert1_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact cert1_s0
def cert1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def cert1_t : Tabs := (cert1_C.map (mkCut true cert1_Z),[],[[]],[1,2,3,6,7,10,12,14],[0,4,5,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert1_tp : TabsP true cert1_R cert1_T cert1_t := mkTabsP (cutsGood cert1_Z_ok (by decide +kernel)) (by decide +kernel)
def cert1_C16 := toC16 cert1_t.cuts
def cert1_K16 := toC16 (cert1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert1_cfg : DagCfg true cert1_R cert1_T cert1_E cert1_t 1 1 255 8 8 72340172838076673 18446744073709551615 cert1_C16 cert1_K16 := mkDagCfg cert1_B cert1_tp (by decide +kernel)
def cert1_d0 : List (List Nat) := []
theorem cert1_l0 : LevelN true cert1_T 0 cert1_d0 := LevelN_nil true cert1_T 0
def cert1_d1 : List (List Nat) := []
theorem cert1_l1 : LevelN true cert1_T 1 cert1_d1 := LevelN_nil true cert1_T 1
def cert1_d2 : List (List Nat) := []
theorem cert1_l2 : LevelN true cert1_T 2 cert1_d2 := LevelN_nil true cert1_T 2
def cert1_d3 : List (List Nat) := []
theorem cert1_l3 : LevelN true cert1_T 3 cert1_d3 := LevelN_nil true cert1_T 3
def cert1_d4 : List (List Nat) := []
theorem cert1_l4 : LevelN true cert1_T 4 cert1_d4 := LevelN_nil true cert1_T 4
set_option maxRecDepth 16384 in
def cert1_d4_blocks := toC16 cert1_d4
set_option maxRecDepth 16384 in
theorem cert1_d4_len : 0 = cert1_d4.length := rfl
set_option maxRecDepth 16384 in
def cert1_d5 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert1_l5 : LevelN true cert1_T 5 cert1_d5 := levelStep_fast (nl := 0) (nx := cert1_d4_blocks) (decHints [[0]] 2 [36832]) cert1_cfg cert1_l4 cert1_d4_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert1_L : LowN true cert1_R cert1_T 6 := lowSearch cert1_B cert1_l5 (by decide +kernel)
def cert2_T : Nat := 16782920098433788136
def cert2_R : List Nat := [0,1,2]
def cert2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem cert2_B : baseOK cert2_T cert2_R cert2_E = true := by decide +kernel
def cert2_Z : List SliceD := []
theorem cert2_Z_ok : ∀ s ∈ cert2_Z, SliceProp true cert2_R cert2_T s := by
  intro s hs; simp [cert2_Z] at hs
def cert2_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert2_t : Tabs := (cert2_C.map (mkCut true cert2_Z),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert2_tp : TabsP true cert2_R cert2_T cert2_t := mkTabsP (cutsGood cert2_Z_ok (by decide +kernel)) (by decide +kernel)
def cert2_C16 := toC16 cert2_t.cuts
def cert2_K16 := toC16 (cert2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert2_cfg : DagCfg true cert2_R cert2_T cert2_E cert2_t 0 0 15 4 4 4369 65535 cert2_C16 cert2_K16 := mkDagCfg cert2_B cert2_tp (by decide +kernel)
def cert2_d0 : List (List Nat) := []
theorem cert2_l0 : LevelN true cert2_T 0 cert2_d0 := LevelN_nil true cert2_T 0
def cert2_d1 : List (List Nat) := []
theorem cert2_l1 : LevelN true cert2_T 1 cert2_d1 := LevelN_nil true cert2_T 1
def cert2_d2 : List (List Nat) := []
theorem cert2_l2 : LevelN true cert2_T 2 cert2_d2 := LevelN_nil true cert2_T 2
set_option maxRecDepth 16384 in
def cert2_d2_blocks := toC16 cert2_d2
set_option maxRecDepth 16384 in
theorem cert2_d2_len : 0 = cert2_d2.length := rfl
set_option maxRecDepth 16384 in
def cert2_d3 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert2_l3 : LevelN true cert2_T 3 cert2_d3 := levelStep_fast (nl := 0) (nx := cert2_d2_blocks) [] cert2_cfg cert2_l2 cert2_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert2_L : LowN true cert2_R cert2_T 4 := lowSearch cert2_B cert2_l3 (by decide +kernel)
def cert3_T : Nat := 17045258779698719884
def cert3_R : List Nat := [0,1,2,3]
def cert3_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,5,13)]
theorem cert3_B : baseOK cert3_T cert3_R cert3_E = true := by decide +kernel
def cert3_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_s0 : SliceProp true cert3_R cert3_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) cert3_B cert2_B cert2_L (by decide +kernel)
theorem cert3_Z_ok : ∀ s ∈ cert3_Z, SliceProp true cert3_R cert3_T s := by
  intro s hs; simp only [cert3_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact cert3_s0
def cert3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def cert3_t : Tabs := (cert3_C.map (mkCut true cert3_Z),[],[[]],[2,3,7,10,11,13,14,15],[0,1,4,5,6,8,9,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_tp : TabsP true cert3_R cert3_T cert3_t := mkTabsP (cutsGood cert3_Z_ok (by decide +kernel)) (by decide +kernel)
def cert3_C16 := toC16 cert3_t.cuts
def cert3_K16 := toC16 (cert3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_cfg : DagCfg true cert3_R cert3_T cert3_E cert3_t 1 1 255 8 8 72340172838076673 18446744073709551615 cert3_C16 cert3_K16 := mkDagCfg cert3_B cert3_tp (by decide +kernel)
def cert3_d0 : List (List Nat) := []
theorem cert3_l0 : LevelN true cert3_T 0 cert3_d0 := LevelN_nil true cert3_T 0
def cert3_d1 : List (List Nat) := []
theorem cert3_l1 : LevelN true cert3_T 1 cert3_d1 := LevelN_nil true cert3_T 1
def cert3_d2 : List (List Nat) := []
theorem cert3_l2 : LevelN true cert3_T 2 cert3_d2 := LevelN_nil true cert3_T 2
set_option maxRecDepth 16384 in
def cert3_d2_blocks := toC16 cert3_d2
set_option maxRecDepth 16384 in
theorem cert3_d2_len : 0 = cert3_d2.length := rfl
set_option maxRecDepth 16384 in
def cert3_d3 : List (List Nat) := [[8102099357864587376,sig3,sig2,sig4],[sig3,sig2,sig0,18413248040372076424],[8574984534393648896,sig3,sig2,sig0],[sig3,sig2,16204198715729174752,sig4],[sig3,sig2,sig143,sig0],[66992066674950382,sig3,sig2,sig0],[sig5,sig2,sig0,sig153],[sig3,sig2,17316604797659443280,sig4],[sig110,sig3,sig2,sig4],[sig2,17197820544983690922,sig0,sig4],[2497847057451721386,sig2,sig0,sig4],[3526372316402430192,sig3,sig2,sig4],[sig144,sig2,sig0,sig4],[6144129543616877892,sig2,sig0,sig4],[sig3,sig2,17348130476094714048,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_l3 : LevelN true cert3_T 3 cert3_d3 := levelStep_fast (nl := 0) (nx := cert3_d2_blocks) [] cert3_cfg cert3_l2 cert3_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert3_d3_blocks := toC16 cert3_d3
set_option maxRecDepth 16384 in
theorem cert3_d3_len : 15 = cert3_d3.length := rfl
set_option maxRecDepth 16384 in
def cert3_d4 : List (List Nat) := [[9838263505978427528,sig3,sig2,sig0,sig4],[sig3,sig2,sig108,sig0,sig4],[sig34,sig3,sig2,sig0,sig4],[sig128,sig3,sig2,sig0,sig4],[sig5,sig3,sig2,sig0,sig4],[sig3,sig2,sig0,sig4,sig153],[sig104,sig3,sig2,sig0,sig4],[sig9,sig3,sig2,sig0,sig4],[sig3,sig40,sig2,sig0,sig4],[sig3,sig2,sig0,sig4,sig81],[sig53,sig3,sig2,sig0,sig4],[sig21,sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_l4 : LevelN true cert3_T 4 cert3_d4 := levelStep_fast (nl := 15) (nx := cert3_d3_blocks) [0,1,2,3,4,0,5,6,7,7,0,8,0,9,10,11,0,12,13,14,15,0] cert3_cfg cert3_l3 cert3_d3_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert3_d4_blocks := toC16 cert3_d4
set_option maxRecDepth 16384 in
theorem cert3_d4_len : 12 = cert3_d4.length := rfl
set_option maxRecDepth 16384 in
def cert3_d5 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_l5 : LevelN true cert3_T 5 cert3_d5 := levelStep_fast (nl := 12) (nx := cert3_d4_blocks) [1,2,3,4,0,0,0,0,0,0,5,6,7,8,0,0,0,0,9,10,11,12,0,0,0,0,0,0] cert3_cfg cert3_l4 cert3_d4_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert3_L : LowN true cert3_R cert3_T 6 := lowSearch cert3_B cert3_l5 (by decide +kernel)
def cert4_T : Nat := 2309255945383583756
def cert4_R : List Nat := [0,1,2,3]
def cert4_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,2,10)]
theorem cert4_B : baseOK cert4_T cert4_R cert4_E = true := by decide +kernel
def cert4_Z : List SliceD := [(12297829382473034410,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert4_s0 : SliceProp true cert4_R cert4_T (12297829382473034410,5,[1,2,3],false) := mkSlice (w := 1) cert4_B cert0_B cert0_L (by decide +kernel)
theorem cert4_Z_ok : ∀ s ∈ cert4_Z, SliceProp true cert4_R cert4_T s := by
  intro s hs; simp only [cert4_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact cert4_s0
def cert4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def cert4_t : Tabs := (cert4_C.map (mkCut true cert4_Z),[],[[]],[2,3,13],[0,1,4,5,6,7,8,9,10,11,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert4_tp : TabsP true cert4_R cert4_T cert4_t := mkTabsP (cutsGood cert4_Z_ok (by decide +kernel)) (by decide +kernel)
def cert4_C16 := toC16 cert4_t.cuts
def cert4_K16 := toC16 (cert4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert4_cfg : DagCfg true cert4_R cert4_T cert4_E cert4_t 1 1 8191 3 13 67117057 549755813887 cert4_C16 cert4_K16 := mkDagCfg cert4_B cert4_tp (by decide +kernel)
def cert4_d0 : List (List Nat) := []
theorem cert4_l0 : LevelN true cert4_T 0 cert4_d0 := LevelN_nil true cert4_T 0
def cert4_d1 : List (List Nat) := []
theorem cert4_l1 : LevelN true cert4_T 1 cert4_d1 := LevelN_nil true cert4_T 1
def cert4_d2 : List (List Nat) := []
theorem cert4_l2 : LevelN true cert4_T 2 cert4_d2 := LevelN_nil true cert4_T 2
def cert4_d3 : List (List Nat) := []
theorem cert4_l3 : LevelN true cert4_T 3 cert4_d3 := LevelN_nil true cert4_T 3
def cert4_d4 : List (List Nat) := []
theorem cert4_l4 : LevelN true cert4_T 4 cert4_d4 := LevelN_nil true cert4_T 4
set_option maxRecDepth 16384 in
def cert4_d4_blocks := toC16 cert4_d4
set_option maxRecDepth 16384 in
theorem cert4_d4_len : 0 = cert4_d4.length := rfl
set_option maxRecDepth 16384 in
def cert4_d5 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert4_l5 : LevelN true cert4_T 5 cert4_d5 := levelStep_fast (nl := 0) (nx := cert4_d4_blocks) (decHints [[0]] 2 [53216]) cert4_cfg cert4_l4 cert4_d4_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert4_L : LowN true cert4_R cert4_T 6 := lowSearch cert4_B cert4_l5 (by decide +kernel)
def cert5_T : Nat := 6655295901103053916
def cert5_R : List Nat := [0,1,2]
def cert5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4)]
theorem cert5_B : baseOK cert5_T cert5_R cert5_E = true := by decide +kernel
def cert5_Z : List SliceD := []
theorem cert5_Z_ok : ∀ s ∈ cert5_Z, SliceProp true cert5_R cert5_T s := by
  intro s hs; simp [cert5_Z] at hs
def cert5_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert5_t : Tabs := (cert5_C.map (mkCut true cert5_Z),[],[[]],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert5_tp : TabsP true cert5_R cert5_T cert5_t := mkTabsP (cutsGood cert5_Z_ok (by decide +kernel)) (by decide +kernel)
def cert5_C16 := toC16 cert5_t.cuts
def cert5_K16 := toC16 (cert5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert5_cfg : DagCfg true cert5_R cert5_T cert5_E cert5_t 0 0 15 4 4 4369 65535 cert5_C16 cert5_K16 := mkDagCfg cert5_B cert5_tp (by decide +kernel)
def cert5_d0 : List (List Nat) := []
theorem cert5_l0 : LevelN true cert5_T 0 cert5_d0 := LevelN_nil true cert5_T 0
def cert5_d1 : List (List Nat) := []
theorem cert5_l1 : LevelN true cert5_T 1 cert5_d1 := LevelN_nil true cert5_T 1
set_option maxRecDepth 16384 in
def cert5_d1_blocks := toC16 cert5_d1
set_option maxRecDepth 16384 in
theorem cert5_d1_len : 0 = cert5_d1.length := rfl
set_option maxRecDepth 16384 in
def cert5_d2 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert5_l2 : LevelN true cert5_T 2 cert5_d2 := levelStep_fast (nl := 0) (nx := cert5_d1_blocks) [] cert5_cfg cert5_l1 cert5_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert5_L : LowN true cert5_R cert5_T 3 := lowSearch cert5_B cert5_l2 (by decide +kernel)
def cert6_T : Nat := 4195730024608447034
def cert6_R : List Nat := [0,1,2]
def cert6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem cert6_B : baseOK cert6_T cert6_R cert6_E = true := by decide +kernel
def cert6_Z : List SliceD := []
theorem cert6_Z_ok : ∀ s ∈ cert6_Z, SliceProp true cert6_R cert6_T s := by
  intro s hs; simp [cert6_Z] at hs
def cert6_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert6_t : Tabs := (cert6_C.map (mkCut true cert6_Z),[],[[]],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert6_tp : TabsP true cert6_R cert6_T cert6_t := mkTabsP (cutsGood cert6_Z_ok (by decide +kernel)) (by decide +kernel)
def cert6_C16 := toC16 cert6_t.cuts
def cert6_K16 := toC16 (cert6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert6_cfg : DagCfg true cert6_R cert6_T cert6_E cert6_t 0 0 15 4 4 4369 65535 cert6_C16 cert6_K16 := mkDagCfg cert6_B cert6_tp (by decide +kernel)
def cert6_d0 : List (List Nat) := []
theorem cert6_l0 : LevelN true cert6_T 0 cert6_d0 := LevelN_nil true cert6_T 0
def cert6_d1 : List (List Nat) := []
theorem cert6_l1 : LevelN true cert6_T 1 cert6_d1 := LevelN_nil true cert6_T 1
set_option maxRecDepth 16384 in
def cert6_d1_blocks := toC16 cert6_d1
set_option maxRecDepth 16384 in
theorem cert6_d1_len : 0 = cert6_d1.length := rfl
set_option maxRecDepth 16384 in
def cert6_d2 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert6_l2 : LevelN true cert6_T 2 cert6_d2 := levelStep_fast (nl := 0) (nx := cert6_d1_blocks) [] cert6_cfg cert6_l1 cert6_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert6_L : LowN true cert6_R cert6_T 3 := lowSearch cert6_B cert6_l2 (by decide +kernel)
def cert7_T : Nat := 3647971361795617440
def cert7_R : List Nat := [0,1,2,3]
def cert7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,1,9)]
theorem cert7_B : baseOK cert7_T cert7_R cert7_E = true := by decide +kernel
def cert7_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_s0 : SliceProp true cert7_R cert7_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) cert7_B cert2_B cert2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_s1 : SliceProp true cert7_R cert7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) cert7_B cert5_B cert5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_s2 : SliceProp true cert7_R cert7_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) cert7_B cert6_B cert6_L (by decide +kernel)
theorem cert7_Z_ok : ∀ s ∈ cert7_Z, SliceProp true cert7_R cert7_T s := by
  intro s hs; simp only [cert7_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> first | exact cert7_s0 | exact cert7_s1 | exact cert7_s2
def cert7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def cert7_t : Tabs := (cert7_C.map (mkCut true cert7_Z),[],[[]],[5,7,9,12,13],[0,1,2,3,4,6,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_tp : TabsP true cert7_R cert7_T cert7_t := mkTabsP (cutsGood cert7_Z_ok (by decide +kernel)) (by decide +kernel)
def cert7_C16 := toC16 cert7_t.cuts
def cert7_K16 := toC16 (cert7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_cfg : DagCfg true cert7_R cert7_T cert7_E cert7_t 3 3 2047 5 11 17600780175361 36028797018963967 cert7_C16 cert7_K16 := mkDagCfg cert7_B cert7_tp (by decide +kernel)
def cert7_d0 : List (List Nat) := []
theorem cert7_l0 : LevelN true cert7_T 0 cert7_d0 := LevelN_nil true cert7_T 0
def cert7_d1 : List (List Nat) := []
theorem cert7_l1 : LevelN true cert7_T 1 cert7_d1 := LevelN_nil true cert7_T 1
set_option maxRecDepth 16384 in
def cert7_d1_blocks := toC16 cert7_d1
set_option maxRecDepth 16384 in
theorem cert7_d1_len : 0 = cert7_d1.length := rfl
set_option maxRecDepth 16384 in
def cert7_d2 : List (List Nat) := [[sig21,sig76,sig3],[768438411859724970,sig21,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_l2 : LevelN true cert7_T 2 cert7_d2 := levelStep_fast (nl := 0) (nx := cert7_d1_blocks) [] cert7_cfg cert7_l1 cert7_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert7_d2_blocks := toC16 cert7_d2
set_option maxRecDepth 16384 in
theorem cert7_d2_len : 2 = cert7_d2.length := rfl
set_option maxRecDepth 16384 in
def cert7_d3 : List (List Nat) := [[sig76,sig3,sig2,sig4],[sig21,sig5,sig3,sig0],[sig3,14766965554206919918,sig0,sig4],[sig104,sig21,sig3,sig0],[sig21,sig3,sig33,sig0],[sig100,sig21,sig3,sig0],[768438411859724970,sig2,sig0,sig4],[sig3,14770906264011328764,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_l3 : LevelN true cert7_T 3 cert7_d3 := levelStep_fast (nl := 2) (nx := cert7_d2_blocks) [3,3,4,4] cert7_cfg cert7_l2 cert7_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert7_d3_blocks := toC16 cert7_d3
set_option maxRecDepth 16384 in
theorem cert7_d3_len : 8 = cert7_d3.length := rfl
set_option maxRecDepth 16384 in
def cert7_d4 : List (List Nat) := [[sig24,sig3,sig2,sig0,sig4],[sig5,sig3,sig2,sig0,sig4],[sig104,sig3,sig2,sig0,sig4],[sig21,sig3,sig0,sig4],[sig3,sig2,sig33,sig0,sig4],[sig100,sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_l4 : LevelN true cert7_T 4 cert7_d4 := levelStep_fast (nl := 8) (nx := cert7_d3_blocks) [1,2,3,4,5,0,6,0,0,4,6,7,8,1,9,7,10,0,8] cert7_cfg cert7_l3 cert7_d3_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert7_d4_blocks := toC16 cert7_d4
set_option maxRecDepth 16384 in
theorem cert7_d4_len : 6 = cert7_d4.length := rfl
set_option maxRecDepth 16384 in
def cert7_d5 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_l5 : LevelN true cert7_T 5 cert7_d5 := levelStep_fast (nl := 6) (nx := cert7_d4_blocks) [0,0,0,0,3,1,2,1,4,1,5,1,0,0,0,0,0,0,0,0,0,6,7,2,8,2] cert7_cfg cert7_l4 cert7_d4_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert7_L : LowN true cert7_R cert7_T 6 := lowSearch cert7_B cert7_l5 (by decide +kernel)
def cert8_T : Nat := 12442509728149187756
def cert8_R : List Nat := [0,1,2]
def cert8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem cert8_B : baseOK cert8_T cert8_R cert8_E = true := by decide +kernel
def cert8_Z : List SliceD := []
theorem cert8_Z_ok : ∀ s ∈ cert8_Z, SliceProp true cert8_R cert8_T s := by
  intro s hs; simp [cert8_Z] at hs
def cert8_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert8_t : Tabs := (cert8_C.map (mkCut true cert8_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert8_tp : TabsP true cert8_R cert8_T cert8_t := mkTabsP (cutsGood cert8_Z_ok (by decide +kernel)) (by decide +kernel)
def cert8_C16 := toC16 cert8_t.cuts
def cert8_K16 := toC16 (cert8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert8_cfg : DagCfg true cert8_R cert8_T cert8_E cert8_t 0 0 15 4 4 4369 65535 cert8_C16 cert8_K16 := mkDagCfg cert8_B cert8_tp (by decide +kernel)
def cert8_d0 : List (List Nat) := []
theorem cert8_l0 : LevelN true cert8_T 0 cert8_d0 := LevelN_nil true cert8_T 0
def cert8_d1 : List (List Nat) := []
theorem cert8_l1 : LevelN true cert8_T 1 cert8_d1 := LevelN_nil true cert8_T 1
set_option maxRecDepth 16384 in
def cert8_d1_blocks := toC16 cert8_d1
set_option maxRecDepth 16384 in
theorem cert8_d1_len : 0 = cert8_d1.length := rfl
set_option maxRecDepth 16384 in
def cert8_d2 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert8_l2 : LevelN true cert8_T 2 cert8_d2 := levelStep_fast (nl := 0) (nx := cert8_d1_blocks) [] cert8_cfg cert8_l1 cert8_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert8_L : LowN true cert8_R cert8_T 3 := lowSearch cert8_B cert8_l2 (by decide +kernel)
def cert9_T : Nat := 5642533481369980494
def cert9_R : List Nat := [0,1,2]
def cert9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem cert9_B : baseOK cert9_T cert9_R cert9_E = true := by decide +kernel
def cert9_Z : List SliceD := []
theorem cert9_Z_ok : ∀ s ∈ cert9_Z, SliceProp true cert9_R cert9_T s := by
  intro s hs; simp [cert9_Z] at hs
def cert9_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert9_t : Tabs := (cert9_C.map (mkCut true cert9_Z),[],[[]],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert9_tp : TabsP true cert9_R cert9_T cert9_t := mkTabsP (cutsGood cert9_Z_ok (by decide +kernel)) (by decide +kernel)
def cert9_C16 := toC16 cert9_t.cuts
def cert9_K16 := toC16 (cert9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert9_cfg : DagCfg true cert9_R cert9_T cert9_E cert9_t 0 0 15 4 4 4369 65535 cert9_C16 cert9_K16 := mkDagCfg cert9_B cert9_tp (by decide +kernel)
def cert9_d0 : List (List Nat) := []
theorem cert9_l0 : LevelN true cert9_T 0 cert9_d0 := LevelN_nil true cert9_T 0
def cert9_d1 : List (List Nat) := []
theorem cert9_l1 : LevelN true cert9_T 1 cert9_d1 := LevelN_nil true cert9_T 1
set_option maxRecDepth 16384 in
def cert9_d1_blocks := toC16 cert9_d1
set_option maxRecDepth 16384 in
theorem cert9_d1_len : 0 = cert9_d1.length := rfl
set_option maxRecDepth 16384 in
def cert9_d2 : List (List Nat) := [[sig3,sig2,sig0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert9_l2 : LevelN true cert9_T 2 cert9_d2 := levelStep_fast (nl := 0) (nx := cert9_d1_blocks) [] cert9_cfg cert9_l1 cert9_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert9_L : LowN true cert9_R cert9_T 3 := lowSearch cert9_B cert9_l2 (by decide +kernel)
def cert10_T : Nat := 4903931872315065358
def cert10_R : List Nat := [0,1,2,3]
def cert10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem cert10_B : baseOK cert10_T cert10_R cert10_E = true := by decide +kernel
def cert10_Z : List SliceD := [(14757395258967641292,3,[0,2,3],true),(1085102592571150095,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_s0 : SliceProp true cert10_R cert10_T (14757395258967641292,3,[0,2,3],true) := mkSlice (w := 2) cert10_B cert8_B cert8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_s1 : SliceProp true cert10_R cert10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) cert10_B cert9_B cert9_L (by decide +kernel)
theorem cert10_Z_ok : ∀ s ∈ cert10_Z, SliceProp true cert10_R cert10_T s := by
  intro s hs; simp only [cert10_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> first | exact cert10_s0 | exact cert10_s1
def cert10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def cert10_t : Tabs := (cert10_C.map (mkCut true cert10_Z),[],[[]],[1,2,3,10,14],[0,4,5,6,7,8,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_tp : TabsP true cert10_R cert10_T cert10_t := mkTabsP (cutsGood cert10_Z_ok (by decide +kernel)) (by decide +kernel)
def cert10_C16 := toC16 cert10_t.cuts
def cert10_K16 := toC16 (cert10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_cfg : DagCfg true cert10_R cert10_T cert10_E cert10_t 2 2 2047 5 11 17600780175361 36028797018963967 cert10_C16 cert10_K16 := mkDagCfg cert10_B cert10_tp (by decide +kernel)
def cert10_d0 : List (List Nat) := []
theorem cert10_l0 : LevelN true cert10_T 0 cert10_d0 := LevelN_nil true cert10_T 0
def cert10_d1 : List (List Nat) := []
theorem cert10_l1 : LevelN true cert10_T 1 cert10_d1 := LevelN_nil true cert10_T 1
def cert10_d2 : List (List Nat) := []
theorem cert10_l2 : LevelN true cert10_T 2 cert10_d2 := LevelN_nil true cert10_T 2
set_option maxRecDepth 16384 in
def cert10_d2_blocks := toC16 cert10_d2
set_option maxRecDepth 16384 in
theorem cert10_d2_len : 0 = cert10_d2.length := rfl
set_option maxRecDepth 16384 in
def cert10_d3 : List (List Nat) := [[sig128,sig3,sig0,sig4],[sig3,sig2,sig4,18442521884633399280]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_l3 : LevelN true cert10_T 3 cert10_d3 := levelStep_fast (nl := 0) (nx := cert10_d2_blocks) [] cert10_cfg cert10_l2 cert10_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert10_d3_blocks := toC16 cert10_d3
set_option maxRecDepth 16384 in
theorem cert10_d3_len : 2 = cert10_d3.length := rfl
set_option maxRecDepth 16384 in
def cert10_d4 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_l4 : LevelN true cert10_T 4 cert10_d4 := levelStep_fast (nl := 2) (nx := cert10_d3_blocks) [0,2,3,1] cert10_cfg cert10_l3 cert10_d3_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert10_L : LowN true cert10_R cert10_T 5 := lowSearch cert10_B cert10_l4 (by decide +kernel)
def cert11_T : Nat := 14722491829271448656
def cert11_R : List Nat := [0,1,2,3]
def cert11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,0,4),(3,2,10)]
theorem cert11_B : baseOK cert11_T cert11_R cert11_E = true := by decide +kernel
def cert11_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert11_s0 : SliceProp true cert11_R cert11_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) cert11_B cert8_B cert8_L (by decide +kernel)
theorem cert11_Z_ok : ∀ s ∈ cert11_Z, SliceProp true cert11_R cert11_T s := by
  intro s hs; simp only [cert11_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact cert11_s0
def cert11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def cert11_t : Tabs := (cert11_C.map (mkCut true cert11_Z),[],[[]],[4,6,10,11,14,15],[0,1,2,3,5,7,8,9,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert11_tp : TabsP true cert11_R cert11_T cert11_t := mkTabsP (cutsGood cert11_Z_ok (by decide +kernel)) (by decide +kernel)
def cert11_C16 := toC16 cert11_t.cuts
def cert11_K16 := toC16 (cert11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert11_cfg : DagCfg true cert11_R cert11_T cert11_E cert11_t 1 1 1023 6 10 1127000493261825 1152921504606846975 cert11_C16 cert11_K16 := mkDagCfg cert11_B cert11_tp (by decide +kernel)
def cert11_d0 : List (List Nat) := []
theorem cert11_l0 : LevelN true cert11_T 0 cert11_d0 := LevelN_nil true cert11_T 0
def cert11_d1 : List (List Nat) := []
theorem cert11_l1 : LevelN true cert11_T 1 cert11_d1 := LevelN_nil true cert11_T 1
def cert11_d2 : List (List Nat) := []
theorem cert11_l2 : LevelN true cert11_T 2 cert11_d2 := LevelN_nil true cert11_T 2
set_option maxRecDepth 16384 in
def cert11_d2_blocks := toC16 cert11_d2
set_option maxRecDepth 16384 in
theorem cert11_d2_len : 0 = cert11_d2.length := rfl
set_option maxRecDepth 16384 in
def cert11_d3 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert11_l3 : LevelN true cert11_T 3 cert11_d3 := levelStep_fast (nl := 0) (nx := cert11_d2_blocks) [0] cert11_cfg cert11_l2 cert11_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert11_L : LowN true cert11_R cert11_T 4 := lowSearch cert11_B cert11_l3 (by decide +kernel)
def cert12_T : Nat := 11600323747092668668
def cert12_R : List Nat := [0,1,2,3]
def cert12_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10)]
theorem cert12_B : baseOK cert12_T cert12_R cert12_E = true := by decide +kernel
def cert12_Z : List SliceD := []
theorem cert12_Z_ok : ∀ s ∈ cert12_Z, SliceProp true cert12_R cert12_T s := by
  intro s hs; simp [cert12_Z] at hs
def cert12_C : List (Nat × List (Nat × Nat × Nat)) := []
def cert12_t : Tabs := (cert12_C.map (mkCut true cert12_Z),[],[[]],[2,3,4,5,6,7,13,15],[0,1,8,9,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert12_tp : TabsP true cert12_R cert12_T cert12_t := mkTabsP (cutsGood cert12_Z_ok (by decide +kernel)) (by decide +kernel)
def cert12_C16 := toC16 cert12_t.cuts
def cert12_K16 := toC16 (cert12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert12_cfg : DagCfg true cert12_R cert12_T cert12_E cert12_t 0 0 255 8 8 72340172838076673 18446744073709551615 cert12_C16 cert12_K16 := mkDagCfg cert12_B cert12_tp (by decide +kernel)
def cert12_d0 : List (List Nat) := []
theorem cert12_l0 : LevelN true cert12_T 0 cert12_d0 := LevelN_nil true cert12_T 0
def cert12_d1 : List (List Nat) := []
theorem cert12_l1 : LevelN true cert12_T 1 cert12_d1 := LevelN_nil true cert12_T 1
def cert12_d2 : List (List Nat) := []
theorem cert12_l2 : LevelN true cert12_T 2 cert12_d2 := LevelN_nil true cert12_T 2
set_option maxRecDepth 16384 in
def cert12_d2_blocks := toC16 cert12_d2
set_option maxRecDepth 16384 in
theorem cert12_d2_len : 0 = cert12_d2.length := rfl
set_option maxRecDepth 16384 in
def cert12_d3 : List (List Nat) := [[sig3,sig2,sig0,sig4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert12_l3 : LevelN true cert12_T 3 cert12_d3 := levelStep_fast (nl := 0) (nx := cert12_d2_blocks) [] cert12_cfg cert12_l2 cert12_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert12_L : LowN true cert12_R cert12_T 4 := lowSearch cert12_B cert12_l3 (by decide +kernel)
def cert13_T : Nat := 3616567505812758780
def cert13_R : List Nat := [0,1,2,3,4]
def cert13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
theorem cert13_B : baseOK cert13_T cert13_R cert13_E = true := by decide +kernel
def cert13_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false),(3689348814741910323,6,[0,2,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(18374966859414961920,6,[0,1,2,4],false),(6148914691236517205,5,[1,2,3,4],false),(17361641481138401520,4,[0,1,3,4],true),(281470681808895,4,[0,1,2,3],false),(71777214294589695,3,[1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s0 : SliceProp true cert13_R cert13_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) cert13_B cert1_B cert1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s1 : SliceProp true cert13_R cert13_T (3689348814741910323,6,[0,2,3,4],false) := mkSlice (w := 0) cert13_B cert3_B cert3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s2 : SliceProp true cert13_R cert13_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) cert13_B cert4_B cert4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s3 : SliceProp true cert13_R cert13_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) cert13_B cert7_B cert7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s4 : SliceProp true cert13_R cert13_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) cert13_B cert10_B cert10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s5 : SliceProp true cert13_R cert13_T (17361641481138401520,4,[0,1,3,4],true) := mkSlice (w := 4) cert13_B cert11_B cert11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s6 : SliceProp true cert13_R cert13_T (281470681808895,4,[0,1,2,3],false) := mkSlice (w := 0) cert13_B cert12_B cert12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_s7 : SliceProp true cert13_R cert13_T (71777214294589695,3,[1,2,4],false) := mkSlice (w := 0) cert13_B cert9_B cert9_L (by decide +kernel)
theorem cert13_Z_ok : ∀ s ∈ cert13_Z, SliceProp true cert13_R cert13_T s := by
  intro s hs; simp only [cert13_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact cert13_s0 | exact cert13_s1 | exact cert13_s2 | exact cert13_s3 | exact cert13_s4 | exact cert13_s5 | exact cert13_s6 | exact cert13_s7
def cert13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(0,0,2)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(3,0,3)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(1,[(2,2,3)]),(1,[(3,2,3)]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,0,3)]),(2,[(1,0,3)]),(2,[(2,0,3)]),(2,[(3,0,3)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(2,[(0,1,3)]),(2,[(1,1,3)]),(2,[(2,1,3)]),(2,[(3,1,3)]),(2,[(0,2,3)]),(2,[(1,2,3)]),(2,[(2,2,3)]),(2,[(3,2,3)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(1,0,2)]),(3,[(2,0,2)]),(3,[(0,0,3)]),(3,[(1,0,3)]),(3,[(2,0,3)]),(3,[(3,0,3)]),(3,[(0,1,2)]),(3,[(1,1,2)]),(3,[(2,1,2)]),(3,[(3,1,2)]),(3,[(0,1,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(3,1,3)]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(4,[(1,0,1)]),(4,[(3,0,1)]),(4,[(0,0,2)]),(4,[(0,0,3)]),(4,[(3,0,3)]),(4,[(3,1,2)]),(4,[(0,1,3)]),(4,[(2,1,3)]),(4,[(3,1,3)]),(4,[(1,2,3)]),(4,[(2,2,3)]),(5,[(3,0,2)]),(6,[(0,0,2)]),(6,[(2,1,3)])]
def cert13_t : Tabs := (cert13_C.map (mkCut true cert13_Z),[],[[]],[3,5,6,7,13,15,20,21,25,28,29],[1,9,11,12,14,17,22,23,24,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_tp : TabsP true cert13_R cert13_T cert13_t := mkTabsP (cutsGood cert13_Z_ok (by decide +kernel)) (by decide +kernel)
def cert13_C16 := toC16 cert13_t.cuts
def cert13_K16 := toC16 (cert13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_cfg : DagCfg true cert13_R cert13_T cert13_E cert13_t 106 106 2047 11 11 1298708349570020393652962442872833 2658455991569831745807614120560689151 cert13_C16 cert13_K16 := mkDagCfg cert13_B cert13_tp (by decide +kernel)
def cert13_d0 : List (List Nat) := []
theorem cert13_l0 : LevelN true cert13_T 0 cert13_d0 := LevelN_nil true cert13_T 0
set_option maxRecDepth 16384 in
def cert13_d0_blocks := toC16 cert13_d0
set_option maxRecDepth 16384 in
theorem cert13_d0_len : 0 = cert13_d0.length := rfl
set_option maxRecDepth 16384 in
def cert13_d1 : List (List Nat) := [[sig67,sig84]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l1 : LevelN true cert13_T 1 cert13_d1 := levelStep_fast (nl := 0) (nx := cert13_d0_blocks) [] cert13_cfg cert13_l0 cert13_d0_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d1_blocks := toC16 cert13_d1
set_option maxRecDepth 16384 in
theorem cert13_d1_len : 1 = cert13_d1.length := rfl
set_option maxRecDepth 16384 in
def cert13_d2 : List (List Nat) := [[sig85,11595820078744772844,sig1],[11595820078744772844,sig2,sig28],[sig24,sig18,sig28],[sig11,sig7,sig84],[sig5,sig67,sig52],[sig109,sig18,sig12]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l2 : LevelN true cert13_T 2 cert13_d2 := levelStep_fast (nl := 1) (nx := cert13_d1_blocks) [106,106] cert13_cfg cert13_l1 cert13_d1_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d2_blocks := toC16 cert13_d2
set_option maxRecDepth 16384 in
theorem cert13_d2_len : 6 = cert13_d2.length := rfl
set_option maxRecDepth 16384 in
def cert13_d3 : List (List Nat) := [[sig110,sig2,sig129,sig4],[sig2,sig74,sig111,sig1],[sig14,17723248521768181920,sig4,sig1],[sig19,sig3,sig62,sig1],[sig53,sig85,sig24,sig1],[sig24,sig40,sig2,sig28],[sig110,sig2,sig28,sig4],[sig53,sig24,sig2,sig28],[sig24,sig18,sig35,sig1],[sig6,sig24,sig2,sig54],[sig6,sig2,sig58,sig0],[sig2,sig0,sig130,sig41],[sig6,sig2,17361552489416007680,sig35],[sig6,sig2,sig0,sig54],[360568345738673920,sig2,sig0,sig54],[sig31,sig5,sig2,17361640450346250240],[sig6,sig5,sig112,sig0],[274877907008000,sig5,sig112,sig0],[sig31,12249978937068792560,sig2,sig0],[sig11,sig5,sig2,sig130],[sig6,sig5,sig2,17361570287760486448],[sig6,sig5,14757324065589726220,sig0],[4957617666447441664,sig5,sig2,sig0],[sig6,sig2,sig0,18373747501019474432],[sig6,3472553472773127420,sig5,sig0],[sig5,sig45,sig46,sig0],[3472539402460262448,sig5,sig7,sig1],[sig6,sig7,sig58,sig0],[sig7,sig0,sig84,sig1],[sig11,sig5,sig7,sig52],[sig6,sig7,sig0,sig54],[sig6,sig5,sig67,sig0],[sig6,sig25,sig131,sig0],[sig6,sig5,sig25,sig132],[sig18,sig0,sig84,sig1],[sig6,sig18,sig0,sig54],[sig11,sig6,sig2,sig84],[sig6,sig5,sig25,17653254006664656124],[sig6,sig2,16915707121318799872,sig0],[sig6,sig5,sig46,sig0],[868349255382531852,sig5,sig25,sig0],[sig6,12541590431802895884,sig25,sig0],[2450145114836740608,sig2,sig133,sig0],[sig95,sig5,sig2,sig133],[sig6,sig2,sig58,sig134],[sig6,sig95,sig2,sig58],[sig6,sig18,sig58,sig0],[sig11,sig6,sig2,sig54],[sig11,sig5,14757450509426949900,sig0],[sig6,sig2,17207319646845054476,sig0],[sig5,sig46,14757450509426949900,sig0],[267181325611776,sig5,sig46,sig0],[sig6,sig46,17207319646845054476,sig0],[sig6,2450136318743716352,sig46,sig0],[sig9,sig113,sig17,sig1],[sig13,3472553472773127420,sig9,sig1],[sig27,sig9,sig114,sig1],[sig2,15982242639840564480,sig0,sig10],[sig38,sig0,17725980120969073920,sig1],[sig2,sig63,sig111,sig1],[sig24,sig2,sig63,sig12],[sig6,sig3,sig113,sig17],[sig6,sig13,3472553472773127420,sig3],[sig26,sig22,sig2,sig12],[sig86,sig2,sig0,18442464778748218368],[sig3,sig62,sig0,sig36],[sig24,sig3,sig62,sig1],[sig11,sig3,sig62,sig0],[sig6,sig3,14973359408800337676,sig0],[sig115,sig2,sig0,18446686903399861248],[sig59,sig2,sig0,18432107379212156928],[sig135,sig8,17365863657329651964,sig1],[sig136,sig8,17307597460963651632,sig1],[11596664503675101420,sig3,sig8,sig1],[sig109,sig18,sig0,sig1],[sig109,sig40,sig2,sig12],[sig3,sig67,sig52,sig4],[sig86,sig7,sig0,sig137],[sig7,sig0,sig138,sig4],[3617140583299197490,sig0,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l3 : LevelN true cert13_T 3 cert13_d3 := levelStep_fast (nl := 6) (nx := cert13_d2_blocks) [106,107,108,109,110,109,110,109,111,110] cert13_cfg cert13_l2 cert13_d2_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d3_blocks := toC16 cert13_d3
set_option maxRecDepth 16384 in
theorem cert13_d3_len : 80 = cert13_d3.length := rfl
set_option maxRecDepth 16384 in
def cert13_d4 : List (List Nat) := [[sig3,13889368375240487666,sig0,sig4,sig1],[sig87,sig15,sig3,sig0,sig4],[sig9,sig2,sig0,sig129,sig4],[sig87,sig3,14757450449297407742,sig0,sig4],[sig87,sig3,sig46,sig0,sig4],[sig87,sig9,sig2,sig0,sig4],[sig3,sig139,sig0,sig4,sig55],[sig3,14974189497129828866,sig0,sig4,sig1],[sig49,sig3,sig0,sig4,sig55],[sig3,sig8,sig0,sig4,sig55],[sig96,sig3,17207409531920646092,sig0,sig1],[sig96,sig3,sig18,sig0,sig1],[sig96,sig68,sig2,sig0,sig1],[sig3,sig7,sig116,sig0,sig4],[sig34,sig15,sig24,sig12,sig4],[2459795468266435314,sig15,sig3,sig0,sig4],[3396328892856938274,sig27,sig3,sig4,sig1],[sig34,sig24,sig14,sig4,sig1],[sig34,sig24,sig8,sig4,sig1],[sig88,sig3,sig64,sig0,sig4],[sig26,sig3,sig64,sig0,sig1],[sig53,sig3,sig74,sig0,sig1],[sig68,sig2,sig74,sig0,sig1],[sig2,sig74,sig0,sig1,sig69],[sig3,sig2,sig0,18374912983345188352,sig1],[sig13,sig9,sig2,sig64,sig1],[sig3,14757449135037414860,sig0,sig4,sig1],[sig3,sig2,sig0,sig10,sig56],[sig117,sig3,14757178912874956808,sig4,sig1],[sig117,sig97,sig3,sig4,sig1],[sig97,sig9,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,sig56],[sig3,sig2,sig0,sig98,sig10],[sig3,14901566522170081228,sig0,sig4,sig1],[sig99,sig3,14901566522170081228,sig0,sig1],[sig99,sig3,14180710206157881548,sig0,sig1],[sig99,sig68,sig2,sig0,sig1],[sig3,sig7,sig0,sig98,sig4],[4268016110923352586,sig3,sig17,sig4,sig1],[sig30,sig19,sig2,sig57,sig4],[sig75,sig19,sig3,sig2,sig1],[sig19,sig3,sig2,sig12,sig10],[sig53,sig19,sig3,sig14,sig1],[sig19,sig5,sig14,sig4,sig1],[sig19,sig9,sig14,sig4,sig1],[sig19,sig14,sig4,sig1,sig69],[sig30,sig19,sig14,sig4,sig1],[sig19,sig3,sig14,sig1,sig70],[sig6,sig19,sig3,sig14,sig1],[sig30,sig19,sig2,sig42,sig4],[sig13,sig3,sig2,14846905667382070794,sig1],[sig19,sig13,sig3,sig18,sig1],[sig19,sig3,sig2,sig32,sig1],[sig19,sig5,sig8,sig4,sig1],[sig19,sig9,sig8,sig4,sig1],[sig19,sig8,sig4,sig1,sig69],[sig30,sig19,sig8,sig4,sig1],[sig19,sig3,sig32,sig8,sig1],[sig47,sig19,sig3,sig8,sig1],[sig19,sig3,sig7,sig12,sig4],[sig3,sig2,17207129156455497932,sig0,sig1],[sig6,sig3,sig25,sig43,sig0],[sig53,sig85,sig3,sig0,sig1],[sig3,sig40,sig2,sig0,sig28],[sig9,sig2,sig0,sig28,sig4],[sig53,sig3,sig2,sig0,sig28],[sig3,sig118,sig0,sig4,sig1],[sig31,sig3,sig118,sig0,sig4],[sig31,sig3,sig112,sig0,sig4],[sig31,sig9,sig2,sig0,sig4],[sig3,sig18,sig0,sig35,sig1],[sig11,sig6,sig3,sig2,sig35],[sig3,sig2,15996728705539886080,sig0,sig1],[sig9,6196747256691901644,sig2,sig0,sig1],[sig24,sig5,sig8,sig4,sig1],[sig9,sig5,sig8,sig0,sig1],[sig119,sig3,sig7,sig0,sig1],[sig119,sig3,sig18,sig0,sig1],[sig5,sig120,sig18,sig0,sig1],[sig6,sig3,sig2,sig58,sig0],[sig6,9838263505978427528,sig5,sig25,sig0],[sig6,sig3,sig2,sig0,sig54],[sig6,sig24,sig5,sig2,sig12],[sig6,sig5,sig3,sig46,sig0],[sig2,sig140,sig0,sig4,sig41],[sig6,sig2,sig43,sig0,sig41],[sig27,sig5,sig43,sig33,sig1],[sig5,sig2,sig33,18373840942327987964,sig1],[sig5,sig2,sig0,18373560584042708992,sig4],[280358285278972,sig5,sig2,sig0,sig4],[sig5,sig2,18373825497625587952,sig4,sig1],[sig6,sig5,sig2,sig140,sig0],[262559940800204,sig6,sig5,sig2,sig0],[sig6,sig5,sig25,sig43,sig0],[sig2,sig33,sig35,sig1,sig41],[sig2,sig0,sig28,sig4,sig41],[sig6,sig2,sig0,sig35,sig41],[sig85,sig5,sig2,sig33,sig1],[sig76,sig2,sig0,sig28,sig4],[sig5,sig2,sig33,sig28,sig35],[sig5,sig2,sig0,sig141,sig28],[sig100,sig5,sig2,sig0,sig28],[sig11,sig5,sig2,sig28,sig4],[sig5,sig2,sig0,sig28,sig70],[sig6,sig5,sig2,sig0,sig28],[sig2,sig0,sig28,sig54,sig4],[sig5,sig2,sig33,sig0,sig28],[sig5,sig2,sig0,sig28,sig137],[360568345738673920,sig5,sig2,sig0,sig28],[sig77,sig2,sig0,sig4,sig1],[sig31,sig5,sig2,sig33,sig35],[sig31,sig5,sig2,sig0,sig141],[sig31,sig100,sig5,sig2,sig0],[sig5,sig118,sig0,sig4,sig1],[sig31,sig5,sig2,sig0,sig70],[sig31,sig6,sig5,sig2,sig0],[sig31,sig5,sig118,sig0,sig4],[sig31,sig5,sig112,sig0,sig4],[274877907008000,sig31,sig5,sig2,sig0],[1030792151280,sig31,sig5,sig2,sig0],[sig31,sig5,sig2,sig33,sig0],[sig5,14830297277952675020,sig0,sig4,sig1],[sig5,sig2,sig0,sig130,sig1],[sig11,sig6,sig5,sig2,sig35],[sig6,sig60,sig2,sig0,sig41],[sig5,14974414665085341388,sig0,sig4,sig1],[sig6,sig5,14757319616003606528,sig2,sig0],[75642964034764,sig6,sig5,sig2,sig0],[sig6,sig5,sig2,17361552489416007680,sig0],[88991722393840,sig6,sig5,sig2,sig0],[sig5,sig2,sig0,17726150545271418880,sig1],[sig6,4957337290982293504,sig5,sig2,sig0],[sig6,9800057967985347788,sig5,sig2,sig0],[sig6,5832161518802698240,sig5,sig2,sig0],[sig6,11529479962335703280,sig5,sig2,sig0],[6123863036051346684,sig5,sig2,sig33,sig1],[sig15,sig5,sig33,sig17,sig1],[sig37,sig15,sig5,sig0,sig4],[sig5,sig2,sig17,sig44,sig1],[sig5,sig2,sig0,sig1,18446739679958006784],[sig2,sig0,18373747501019474432,sig4,sig1],[sig6,sig5,sig2,sig0,sig57],[6196765055036380412,sig2,sig0,sig4,sig1],[sig37,sig6,sig5,sig2,sig0],[sig5,sig8,sig0,sig4,sig1],[sig5,sig2,sig0,18229446478265057532,sig1],[sig6,sig5,sig25,sig0,sig17],[sig27,sig5,sig33,sig1,sig16],[5905152529510125808,sig2,sig0,sig4,sig1],[sig5,sig45,sig25,sig2,sig0],[sig39,sig5,sig45,sig2,sig0],[sig5,sig45,sig2,sig12,sig0],[sig11,sig5,sig45,sig2,sig0],[sig5,sig2,sig0,17524614461899665408,sig1],[sig77,sig2,sig0,sig1,sig70],[sig6,sig77,sig2,sig0,sig1],[sig11,sig5,sig2,sig0,sig44],[sig27,sig5,sig2,sig44,sig1],[sig5,sig2,sig12,sig0,sig44],[sig5,sig8,sig0,sig121,sig1],[sig5,sig8,sig50,sig0,sig1],[sig9,sig8,sig0,sig4,sig1],[sig5,sig8,sig33,sig0,sig1],[sig100,sig5,sig8,sig0,sig1],[sig5,sig8,sig0,sig1,sig70],[sig6,sig5,sig8,sig0,sig1],[sig5,sig48,sig0,sig121,sig1],[sig5,sig48,sig50,sig0,sig1],[sig5,sig2,sig50,sig12,sig0],[sig11,sig5,sig2,sig50,sig0],[sig6,sig5,sig48,sig0,sig1],[sig5,sig18,sig7,sig0,sig1],[sig6,sig5,sig25,sig7,sig0],[sig39,sig6,sig5,sig7,sig0],[sig5,sig7,sig52,sig0,sig1],[sig6,sig5,sig7,sig12,sig0],[sig11,sig6,sig5,sig7,sig0],[sig6,sig2,sig131,sig0,sig1],[sig6,sig5,sig2,sig132,sig1],[sig6,3472539402460262448,sig5,sig2,sig1],[sig39,sig6,sig5,sig18,sig0],[sig5,sig18,sig52,sig0,sig1],[sig6,sig18,sig131,sig0,sig1],[sig6,sig5,sig18,sig132,sig1],[sig6,3472539402460262448,sig5,sig18,sig1],[sig6,sig5,sig18,sig12,sig0],[sig11,sig6,sig5,sig18,sig0],[sig11,sig6,sig5,sig2,sig65],[sig6,sig2,sig0,sig84,sig1],[sig11,sig6,sig5,sig2,sig52],[sig6,sig5,sig2,17653254006664656124,sig1],[sig6,sig5,12695841072718327856,sig2,sig1],[sig6,4957412933946328268,sig5,sig25,sig0],[sig11,sig6,sig76,sig5,sig2],[sig6,sig5,13889101254044418048,sig2,sig0],[211930866303168,sig6,sig5,sig2,sig0],[sig39,sig6,sig5,sig122,sig0],[868349255382531852,sig5,sig2,sig0,sig1],[sig6,12541590431802895884,sig2,sig0,sig1],[sig6,sig5,sig2,sig0,18446475848706886668],[sig6,sig5,sig2,sig0,17578393774649966592],[sig6,868082074056920076,sig5,sig25,sig0],[sig6,sig5,sig2,sig0,18446515585744318512],[sig6,sig5,sig2,sig139,sig0],[sig39,sig6,sig27,sig5,sig0],[sig6,sig2,sig58,sig0,sig1],[sig6,sig5,sig2,sig134,sig1],[sig6,sig95,sig5,sig2,sig1],[sig39,sig6,sig5,sig25,sig0],[sig5,sig25,sig2,sig133,sig0],[sig6,sig5,sig2,sig58,sig0],[sig6,sig25,sig2,sig58,sig0],[sig6,sig2,sig58,sig0],[sig6,2450145114836740608,sig25,sig2,sig0],[sig6,sig5,sig25,sig2,sig134],[sig6,sig95,sig5,sig25,sig2],[sig6,sig95,sig5,sig2,sig0],[sig6,sig5,12250053549240676044,sig2,sig0],[sig6,sig5,sig2,17361429550272098352,sig0],[sig6,sig2,sig0,sig54,sig1],[sig11,sig6,sig5,sig2,sig12],[sig5,sig2,sig12,sig0,17361656943020670720],[sig6,sig5,sig2,sig0,sig54],[sig6,sig2,sig12,sig0,sig54],[sig6,sig2,sig0,sig54],[sig6,720762857523816960,sig2,sig12,sig0],[sig6,868294004923223244,sig5,sig2,sig0],[sig6,sig5,sig142,sig0,sig1],[sig6,sig5,sig46,sig0,sig1],[sig6,sig5,12250066897999035120,sig2,sig0],[sig11,sig6,sig5,sig142,sig0],[sig11,sig6,sig5,sig46,sig0],[sig6,sig5,sig46,sig2,sig0],[sig6,sig5,sig46,sig0],[sig13,sig15,sig9,sig17,sig1],[sig37,sig15,sig9,sig0,sig4],[sig13,sig9,12176793295623334140,sig2,sig1],[sig13,sig9,sig25,sig17,sig1],[sig71,sig2,sig17,sig4,sig1],[sig2,sig0,18301596448476386560,sig4,sig1],[12321752908663073020,sig2,sig0,sig4,sig1],[sig13,sig27,sig9,sig1,sig16],[sig9,sig2,sig0,sig114,sig1],[sig2,sig0,sig138,sig4,sig16],[sig9,sig2,sig12,sig0,sig10],[sig11,sig9,sig2,sig0,sig10],[sig39,sig9,sig2,sig0,sig10],[sig9,sig25,sig2,sig0,sig10],[11741905608871485680,sig2,sig0,sig4,sig1],[sig15,sig2,sig0,sig138,sig4],[sig9,sig38,sig14,sig0,sig1],[sig9,sig14,sig0,sig1,sig36],[sig13,sig27,sig9,sig38,sig1],[sig9,sig38,sig0,sig42,sig1],[sig13,sig2,sig0,17725980120969073920,sig1],[sig9,sig2,sig113,sig0,sig1],[sig13,sig2,15982242639840564480,sig0,sig1],[sig39,sig13,sig27,sig9,sig1],[sig23,sig71,sig2,sig4,sig1],[sig11,sig71,sig2,sig0,sig4],[sig27,sig71,sig2,sig4,sig1],[sig71,sig2,sig12,sig0,sig4],[sig71,sig2,sig12,sig4,sig1],[sig9,sig8,17721934948970067440,sig4,sig1],[sig9,sig110,sig8,sig4,sig1],[sig9,sig32,sig8,sig0,sig1],[sig47,sig9,sig8,sig0,sig1],[sig68,sig2,sig63,sig0,sig1],[sig2,sig63,sig0,sig1,sig69],[sig3,sig2,sig63,sig12,sig0],[sig11,sig3,sig2,sig63,sig0],[sig89,sig3,sig14,sig0,sig1],[sig24,sig51,sig14,sig4,sig1],[sig37,sig3,sig72,sig0,sig4],[sig26,sig3,sig72,sig0,sig1],[sig3,sig2,14916147369207713024,sig0,sig1],[sig101,sig3,sig0,18388477873048583986,sig1],[sig101,sig3,14916147369207713024,sig0,sig1],[sig101,sig9,sig0,sig4,sig1],[sig3,sig38,sig0,sig66,sig1],[sig3,sig2,sig0,sig66,sig36],[sig3,sig18,sig0,sig66,sig1],[sig15,11719105792155230368,sig17,sig4,sig1],[4554000141936430848,sig3,sig17,sig4,sig1],[sig15,sig3,sig17,sig4,sig36],[sig15,sig22,sig17,sig4,sig1],[sig37,3689570679867571452,sig3,sig0,sig4],[sig13,12176793295623334140,sig3,sig2,sig1],[sig6,sig13,sig3,sig25,sig17],[sig59,sig2,sig17,sig4,sig1],[sig22,sig25,sig17,sig4,sig1],[sig75,sig3,14973624116224786380,sig0,sig1],[sig75,sig3,sig18,sig0,sig1],[sig75,sig24,sig3,sig2,sig1],[sig3,sig7,sig0,sig57,sig4],[sig37,sig3,sig7,sig0,sig4],[sig3,sig40,sig2,sig0,sig90],[sig5,sig2,sig0,sig90,sig4],[sig9,sig2,sig0,sig90,sig4],[sig53,sig3,sig2,sig0,sig90],[sig78,sig3,14757451540219101180,sig0,sig4],[sig78,sig3,sig46,sig0,sig4],[sig78,sig5,sig2,sig0,sig4],[sig78,sig9,sig2,sig0,sig4],[sig3,sig2,14771581381330809600,sig0,sig4],[sig3,sig7,sig91,sig0,sig4],[sig3,sig2,sig91,sig0,sig10],[sig3,sig7,sig12,sig0,sig4],[sig3,sig2,sig12,sig0,sig10],[sig11,sig3,sig7,sig0,sig4],[sig11,sig3,sig2,sig0,sig10],[sig3,sig2,sig32,sig0,sig1],[sig6,sig3,sig2,sig0,17577605424812667648],[sig6,3675205508907725808,sig3,sig2,sig0],[6148895926524396612,sig2,sig0,18374929476019608832,sig1],[sig3,sig2,sig0,18374948313746173474,sig1],[sig3,sig2,sig0,sig10,sig55],[71814524675498734,sig3,sig2,sig0,sig1],[sig11,sig73,sig15,sig3,sig4],[sig11,sig26,sig15,sig3,sig0],[sig3,sig2,sig0,sig10,sig36],[sig3,sig2,sig0,sig42,sig10],[sig27,sig3,sig114,sig4,sig1],[sig22,sig2,sig12,sig4,sig16],[sig22,sig2,sig0,sig10,sig1],[sig26,sig22,sig2,sig0,sig1],[sig26,sig49,sig3,sig0,sig1],[sig79,sig2,sig0,sig10,sig1],[sig3,sig8,sig0,sig10,sig1],[sig123,sig2,sig102,sig4,sig1],[sig123,sig2,sig0,sig10,sig1],[sig26,sig123,sig2,sig0,sig1],[6148913587429921876,sig2,sig0,sig10,sig1],[71829977967833340,sig3,sig2,sig0,sig1],[sig37,sig3,sig2,sig0,sig10],[sig3,sig2,sig0,18374963767038508080,sig1],[sig26,6148913587429921876,sig2,sig0,sig1],[sig26,sig3,sig8,sig0,sig1],[sig3,12321567108377804800,sig2,sig0,sig10],[sig3,sig2,17361623820232876256,sig10,sig1],[1085101488764554766,sig3,sig2,sig10,sig1],[sig11,sig3,sig2,sig102,sig10],[sig3,sig2,sig0,18419982652172987552,sig1],[6845554998080719872,sig3,sig2,sig0,sig1],[sig24,sig3,sig2,sig12,sig10],[3617008641903833650,sig3,sig0,sig10,sig1],[sig3,sig2,sig0,18014618416001894400,sig1],[70424793517273850,sig3,sig2,sig0,sig1],[sig3,sig2,sig0,18084767257870336000,sig10],[275951648832250,sig3,sig2,sig0,sig10],[sig3,sig2,17339105547212873888,sig10,sig1],[1083694096700804618,sig3,sig2,sig10,sig1],[47888859591746218,6124970261440644096,sig2,sig0,sig1],[sig3,sig2,sig111,sig10,sig1],[sig117,sig3,sig2,sig10,sig1],[12250015289671994368,sig3,sig2,sig0,sig1],[12295012390732343456,sig2,sig0,sig10,sig1],[6147506195366171728,sig2,sig0,sig10,sig1],[278107722415344,sig3,sig2,sig0,sig10],[sig3,sig80,sig0,sig10,sig1],[sig2,sig0,sig124,sig10,sig1],[sig86,sig2,sig0,sig10,sig1],[1081088211192695808,sig3,sig2,sig0,sig1],[sig11,sig3,sig2,sig12,sig10],[sig2,sig12,sig0,sig124,sig10],[sig86,sig2,sig12,sig0,sig10],[sig3,sig2,sig12,sig0,18442464778748218368],[1081088211192695808,sig3,sig2,sig12,sig0],[sig26,3689330050029789730,sig3,sig0,sig1],[sig26,sig3,sig2,17361623820232876256,sig1],[sig26,1085101488764554766,sig3,sig2,sig1],[sig26,sig27,sig3,sig102,sig1],[sig26,sig3,sig142,sig0,sig1],[sig3,sig45,sig14,sig0,sig1],[sig9,sig103,sig14,sig0,sig1],[sig9,sig103,sig38,sig0,sig1],[sig6,sig3,sig14,sig0,sig36],[sig14,sig0,18086362279875422890,sig4,sig1],[sig115,sig14,sig0,sig4,sig1],[sig6,sig3,sig14,sig0,sig42],[sig13,sig3,sig62,sig0,sig1],[sig3,sig14,sig143,sig0,sig1],[sig3,sig2,sig62,sig0,sig1],[sig6,sig3,sig25,sig14,sig0],[sig39,sig6,sig3,sig14,sig0],[sig3,sig14,sig0,sig4,18446497933428727842],[sig3,sig14,16131049444066787328,sig0,sig4],[sig3,14973495181306530440,sig0,sig4,sig1],[3473155068842418210,sig3,sig0,sig4,sig1],[sig119,sig3,sig14,sig0,sig1],[sig125,sig24,sig14,sig4,sig1],[3459044890090995456,sig3,sig14,sig0,sig1],[sig6,sig3,14973342864586309632,sig14,sig0],[227598907002624,sig3,sig14,sig0,sig1],[228475080331212,sig6,sig3,sig14,sig0],[13455535961953512106,sig14,sig0,sig4,sig1],[9982416223512079018,sig14,sig0,sig4,sig1],[sig6,sig3,14973624116224786380,sig0,sig1],[sig6,sig3,sig62,sig0,sig1],[sig3,sig62,sig14,sig0,sig1],[sig3,sig62,sig0,sig1],[sig6,sig24,sig3,sig14,sig1],[sig6,sig3,sig14,sig12,sig0],[sig11,sig6,sig3,sig14,sig0],[sig38,sig0,18086362279875422890,sig4,sig1],[sig115,sig38,sig0,sig4,sig1],[sig3,sig40,sig80,sig0,sig1],[sig53,sig3,sig80,sig0,sig1],[sig24,sig3,sig80,sig4,sig1],[sig3,sig32,sig80,sig0,sig1],[sig3,sig2,sig0,18230514121235745792,sig1],[sig3,sig2,sig0,sig42,18446686903399861248],[1081144286285725440,sig3,sig7,sig0,sig1],[sig13,sig3,sig7,sig52,sig1],[1081144286285725440,sig3,sig18,sig0,sig1],[sig13,sig3,sig18,sig65,sig1],[sig6,sig3,14973360233434058700,sig0,sig1],[sig6,sig3,sig2,sig113,sig0],[sig6,1081092385900908492,sig3,sig2,sig0],[sig39,sig6,sig13,sig27,sig3],[sig126,sig59,sig2,sig0,sig1],[sig11,sig59,sig2,sig0,sig4],[sig22,sig2,sig8,sig4,sig1],[sig27,sig59,sig2,sig4,sig1],[sig59,sig2,sig0,sig81,sig1],[sig59,sig2,sig12,sig0,sig4],[71776119077928960,sig59,sig2,sig0,sig1],[6144140573092896588,sig2,sig0,sig4,sig1],[sig22,sig2,sig0,sig4,18432107379212156928],[sig88,sig22,sig2,sig0,sig4],[12316958969245376748,sig2,sig0,sig4,sig1],[sig22,sig2,sig0,18432387754677305088,sig1],[3675217672255110912,sig22,sig2,sig0,sig1],[6148925321280577280,sig2,sig0,sig4,sig1],[sig22,sig2,sig12,sig4,sig70],[sig22,sig7,sig0,sig4,sig1],[sig22,sig18,sig0,sig4,sig1],[sig126,12249983403834781440,sig2,sig0,sig1],[sig49,sig144,sig0,sig4,sig1],[sig88,sig49,sig3,sig0,sig4],[sig79,sig7,sig0,sig4,sig1],[sig3,sig18,sig0,sig44,sig1],[sig3,sig32,sig8,sig0,sig1],[sig3,sig48,sig32,sig0,sig1],[sig3,sig2,sig32,sig12,sig0],[12252792656044403200,sig8,sig0,sig4,sig1],[6126396328022201600,sig8,sig0,sig4,sig1],[sig47,sig3,sig48,sig0,sig1],[sig3,sig8,sig143,sig0,sig1],[66992066674950382,sig3,sig8,sig0,sig1],[sig144,sig8,sig0,sig4,sig1],[6144129543616877892,sig8,sig0,sig4,sig1],[sig88,sig3,sig8,sig0,sig4],[sig53,sig3,sig32,sig0,sig1],[sig24,sig3,sig2,sig32,sig1],[sig11,sig3,sig2,sig32,sig0],[9982941644041390216,sig24,sig8,sig4,sig1],[sig3,sig8,17222026662842002944,sig0,sig1],[67273541651726574,sig3,sig8,sig0,sig1],[sig3,sig8,sig0,18383974204700688162,sig1],[sig3,sig8,16069086466269043968,sig0,sig1],[4991470822020695108,sig24,sig8,sig4,sig1],[sig104,sig9,sig8,sig0,sig1],[sig9,sig24,sig8,sig4,sig1],[3472312842935345698,sig3,sig0,sig4,sig1],[sig47,sig3,sig32,sig0,sig1],[sig24,sig3,sig32,sig8,sig1],[sig47,sig3,sig8,sig0,sig1],[12288822037187308168,sig8,sig0,sig4,sig1],[6144411018593654084,sig8,sig0,sig4,sig1],[sig135,sig8,sig0,sig4,sig1],[sig136,sig8,sig0,sig4,sig1],[sig47,sig135,sig8,sig0,sig1],[sig47,sig136,sig8,sig0,sig1],[sig47,sig3,sig8,17365863657329651964,sig1],[sig47,sig3,sig8,17307597460963651632,sig1],[sig47,sig24,sig3,sig8,sig1],[12297828652328593920,sig8,sig0,sig4,sig1],[6148914326164296960,sig8,sig0,sig4,sig1],[sig3,14974468541155114956,sig0,sig4,sig1],[12252792656044403200,sig48,sig0,sig4,sig1],[6126396328022201600,sig48,sig0,sig4,sig1],[sig3,sig18,sig0,sig92,sig1],[sig3,sig40,sig2,sig12,sig92],[sig53,3688501078391795760,sig3,sig0,sig1],[sig6,sig3,sig46,sig0,sig29],[sig11,sig3,sig18,sig0,sig29],[sig3,14757264417083905484,sig0,sig4,sig1],[sig3,14757357875572288204,sig0,sig4,sig1],[sig3,sig7,17361646978696541680,sig4,sig1],[sig3,sig7,17361553520208158960,sig4,sig1],[sig3,sig7,sig0,sig4,18446556061516125440],[sig3,14757187451269943244,sig0,sig4,sig1],[sig11,sig3,sig7,sig65,sig4],[12297834880031174570,sig7,sig0,sig4,sig1],[sig127,sig7,sig0,sig4,sig1],[sig3,14757434841386250444,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,sig36],[sig7,sig0,18084955248588925690,sig4,sig1],[723577650241251850,sig7,sig0,sig4,sig1],[sig11,sig3,sig7,sig52,sig4],[sig6,sig3,sig67,sig0,sig4],[sig3,sig7,17216698429492559872,sig0,sig4],[262705969688302,sig3,sig7,sig0,sig4],[sig3,sig7,sig139,sig0,sig4],[sig3,sig7,17149987760484974336,sig0,sig1],[sig3,sig7,17651003272002336244,sig4,sig1],[sig3,12731852827315445936,sig7,sig4,sig1],[6845575888801652480,sig3,sig7,sig0,sig1],[sig24,sig3,sig7,sig12,sig4],[sig3,14468089543196736200,sig0,sig4,sig1],[3616953666322432050,sig3,sig0,sig4,sig1],[sig3,sig7,sig0,sig141,sig1],[sig3,sig7,sig0,18084767257870336000,sig4],[275951648832250,sig3,sig7,sig0,sig4],[sig3,sig7,sig111,sig4,sig1],[sig117,sig3,sig7,sig4,sig1],[264707424448704,sig3,sig7,sig0,sig4],[sig3,sig145,18229726853730205692,sig4,sig1],[sig88,sig3,sig145,sig0,sig4],[12587191173336969134,sig7,sig0,sig4,sig1],[11719105800745164962,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,18446479147241770764],[13455254555696212666,sig7,sig0,sig4,sig1],[9982979036026677898,sig7,sig0,sig4,sig1],[sig3,sig7,14916202344789114624,sig0,sig1],[sig88,3472275519669534768,sig3,sig0,sig4],[sig7,sig0,sig124,sig4,sig1],[sig86,sig7,sig0,sig4,sig1],[sig11,sig3,sig7,sig12,sig4],[sig7,sig12,sig0,sig124,sig4],[sig86,sig7,sig12,sig0,sig4],[sig5,sig7,sig12,sig0,sig4],[sig9,sig7,sig12,sig0,sig4],[sig3,sig7,sig12,sig0,sig137],[1081144286285725440,sig3,sig7,sig12,sig0],[sig3,sig67,sig0,sig4,sig1],[sig11,sig3,14757451540219101180,sig0,sig4],[sig11,sig3,sig67,sig0,sig4],[sig3,sig67,sig7,sig0,sig4],[sig11,sig5,sig7,sig0,sig4],[sig11,sig9,sig7,sig0,sig4],[sig3,sig18,17361646978696541680,sig4,sig1],[sig3,sig18,17361553520208158960,sig4,sig1],[sig3,sig18,sig0,18374873400926579200,sig1],[sig3,sig18,sig0,18374702976624234240,sig1],[12297834880031174570,sig18,sig0,sig4,sig1],[sig127,sig18,sig0,sig4,sig1],[sig18,sig0,18084955248588925690,sig4,sig1],[723577650241251850,sig18,sig0,sig4,sig1],[sig127,sig2,sig52,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l4 : LevelN true cert13_T 4 cert13_d4 := levelStep_fast (nl := 80) (nx := cert13_d3_blocks) [106,107,108,109,104,84,110,111,112,113,114,84,105,84,115,115,116,116,117,118,119,103,119,120,120,103,121,122,123,123,124,121,19,117,125,125,116,126,119,118,127,128,116,119,129,129,130,131,103,132,84,133,134,135,136,137,135,138,139,132,84,140,138,139,132,141,84,134,140,142,135,142,143,143,144,145,146,147,145,146,147,145,130,148,149,150,151,133,152,148,116,150,149,151,145,153,153,153,136,141,119,84,87,145,154,155,87,156,157,84,158,159,160,161,162,162,163,83,164,164,160,161,103,103,165,166,167,168,162,169,169,170,170,171,105,171,105,108,105,105,105,172,109,105,173,172,105,174,173,175,105,167,168,176,103,101,176,56,177,178,177,178,179,180,105,84,181,7,182,135,182,137,183,184,183,7,185] cert13_cfg cert13_l3 cert13_d3_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d4_blocks := toC16 cert13_d4
set_option maxRecDepth 16384 in
theorem cert13_d4_len : 551 = cert13_d4.length := rfl
set_option maxRecDepth 16384 in
def cert13_d5 : List (List Nat) := [[sig15,sig3,sig0,17506321826814554866,sig4,sig1],[sig3,sig2,sig0,17438203843052630528,sig4,sig1],[sig3,sig2,sig0,sig129,sig4],[sig87,sig3,sig2,sig0,sig4,sig1],[sig87,sig3,sig2,sig0,sig4],[sig3,sig2,sig0,sig4,sig1,18446705595097537792],[242992069795072,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig146,sig0,sig1],[sig3,sig2,sig146,sig0,sig29,sig1],[sig27,sig3,sig0,sig4,sig1,sig55],[sig15,sig3,sig0,sig4,sig1,sig55],[sig3,sig2,sig0,sig4,sig55,sig20],[sig23,sig3,sig2,sig0,sig4,sig55],[sig3,sig2,sig0,sig29,sig4,sig55],[sig6,sig3,sig2,sig0,sig4,sig55],[sig3,sig2,sig0,18374723867345166848,sig4,sig1],[sig96,sig3,sig2,sig0,sig4,sig1],[sig96,sig3,sig2,sig0,sig1],[sig3,sig2,sig116,sig0,sig4,sig20],[sig6,sig3,sig2,sig116,sig0,sig4],[sig34,sig15,sig3,sig12,sig0,sig4],[sig11,sig34,sig15,sig3,sig0,sig4],[3396328892856938274,sig3,sig2,sig0,sig4,sig1],[sig34,sig3,sig14,sig0,sig4,sig1],[sig3,sig2,15987163847729205456,sig0,sig4,sig1],[sig34,sig49,sig3,sig0,sig4,sig1],[3399973773903864354,sig3,sig2,sig0,sig4,sig1],[sig34,sig3,sig8,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,18384294162584445474,sig1],[2459808868564401954,sig3,sig2,sig0,sig4,sig1],[sig34,sig3,sig7,sig0,sig4,sig1],[sig3,sig64,sig0,sig4,sig81,sig1],[sig3,sig64,sig0,sig4,sig1,sig16],[sig3,sig2,sig74,sig64,sig0,sig1],[sig3,sig2,sig74,sig0,sig4,sig1],[sig3,sig2,sig74,sig0,sig1],[57984729979158734,sig3,sig2,sig64,sig0,sig1],[3530875984750326016,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,18446689987186380494],[227384158637774,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig64,sig4,sig1],[sig3,sig2,17654379923751630080,sig17,sig4,sig1],[sig3,sig2,sig0,18288271243717967308,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,18446731983376610560],[269380348867840,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig17,sig4,sig1,sig56],[sig3,sig2,sig0,sig4,sig56,sig16],[sig15,sig3,sig2,sig0,sig4,sig56],[sig3,14757178912874956808,sig0,sig4,sig1,sig56],[sig97,sig3,sig2,sig0,sig4,sig1],[sig97,sig3,sig0,sig4,sig1,sig56],[sig97,sig3,sig0,sig4,sig1],[sig23,sig3,sig2,sig4,sig1,sig56],[sig3,sig2,sig0,sig29,sig4,sig56],[sig6,sig3,sig2,sig0,sig4,sig56],[sig3,sig2,sig0,18374697479066094080,sig4,sig1],[sig3,sig2,sig0,18302009641510227148,sig4,sig1],[sig3,sig2,sig0,sig98,sig4,sig16],[sig99,sig3,sig2,sig0,sig4,sig1],[sig99,sig3,sig2,sig0,sig1],[sig6,sig3,sig2,sig0,sig98,sig4],[sig19,sig15,sig3,sig17,sig4,sig1],[sig19,sig3,sig2,sig82,sig4,sig1],[sig19,sig3,sig2,sig57,sig4,sig1],[4254277713131092746,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,17723288258805613764,sig4,sig1],[sig19,sig3,sig2,sig0,sig10,sig1],[4268016110923352586,sig3,sig2,sig0,sig4,sig1],[sig19,sig3,sig2,sig14,sig4,sig1],[sig19,sig3,sig14,sig4,sig1],[sig19,sig3,sig2,sig42,sig4,sig1],[sig19,sig13,sig3,sig40,sig2,sig1],[sig6,sig19,sig13,sig3,sig2,sig1],[sig19,sig3,sig2,sig8,sig4,sig1],[sig19,sig3,sig8,sig4,sig1],[sig19,sig3,sig2,sig50,sig4,sig1],[sig3,sig2,sig0,sig4,18377512271783528970,sig1],[723671108729634570,sig3,sig2,sig0,sig4,sig1],[sig19,sig3,sig7,sig0,sig4,sig1],[sig27,sig3,sig43,sig0,sig4,sig1],[sig15,sig3,sig43,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,18446725162968542924],[262559940800204,sig3,sig2,sig0,sig4,sig1],[sig6,sig3,sig2,sig43,sig0,sig1],[sig85,sig3,sig2,sig0,sig4,sig1],[sig3,sig40,sig2,sig0,sig35,sig1],[sig3,sig2,sig0,sig28,sig4],[sig31,sig3,sig2,sig0,sig4,sig1],[sig31,sig3,sig2,sig0,sig4],[sig6,sig3,sig2,sig0,sig35,sig1],[3689329904000901632,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,15996729581713214668,sig0,sig4,sig1],[sig60,sig3,sig40,sig2,sig0,sig1],[6123863036051346684,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig82,sig1],[6196747256691901644,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig10,sig1],[sig3,13489312229022214656,sig2,sig0,sig4,sig1],[sig5,sig3,sig45,sig2,sig0,sig1],[sig77,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig44,sig1],[sig3,12614488001201809920,sig2,sig0,sig4,sig1],[sig5,sig3,sig8,sig0,sig4,sig1],[sig5,sig3,sig2,sig50,sig0,sig1],[sig6,sig5,sig3,sig7,sig0,sig1],[sig6,sig5,sig3,sig18,sig0,sig1],[sig6,sig5,sig3,sig25,sig2,sig0],[sig39,sig6,sig5,sig3,sig2,sig0],[sig6,sig5,sig3,sig2,sig12,sig0],[sig11,sig6,sig5,sig3,sig2,sig0],[sig76,sig2,sig43,sig0,sig4,sig1],[sig2,sig43,sig0,sig4,sig1,sig41],[sig27,sig5,sig43,sig0,sig4,sig1],[sig15,sig5,sig43,sig0,sig4,sig1],[sig5,sig2,sig0,18373840942327987964,sig4,sig1],[1012199461189586444,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig140,sig0,sig4,sig1],[sig5,sig2,sig0,sig4,sig1,18446725162968542924],[262559940800204,sig5,sig2,sig0,sig4,sig1],[1239334322745573376,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig43,sig33,sig0,sig1],[sig6,sig5,sig2,sig43,sig0,sig1],[sig2,sig0,sig35,sig4,sig1,sig41],[sig85,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig35,sig4,sig1,sig20],[sig5,sig2,sig0,sig28,sig35,sig4],[sig5,sig2,sig0,sig28,sig4,sig1],[sig5,sig2,sig0,sig28,sig4],[sig5,sig2,sig0,sig4,sig1,18446738511726902000],[sig31,sig5,sig2,sig0,sig35,sig4],[sig31,sig5,sig2,sig0,sig4,sig1],[sig31,sig5,sig2,sig0,sig4],[364510094925168640,sig5,sig2,sig0,sig4,sig1],[sig6,sig5,sig2,sig0,sig35,sig1],[sig60,sig2,sig0,sig4,sig1,sig41],[3689329904000901632,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig33,sig0,sig1,sig41],[1085097030588500480,sig5,sig2,sig0,sig4,sig1],[sig6,sig5,sig2,sig0,sig1,sig41],[sig6,sig5,sig2,sig0,sig41],[sig5,sig2,15996729581713214668,sig0,sig4,sig1],[sig5,sig2,sig0,17726151576063570160,sig4,sig1],[sig60,sig5,sig119,sig2,sig0,sig1],[sig76,sig60,sig2,sig0,sig4,sig1],[sig60,sig5,sig2,sig33,sig0,sig1],[sig6,sig60,sig5,sig2,sig0,sig1],[sig6,sig60,sig5,sig2,sig0],[6123863036051346684,sig5,sig2,sig0,sig4,sig1],[sig15,sig5,sig0,sig17,sig4,sig1],[sig5,sig2,sig17,sig4,sig1,sig20],[sig5,sig2,sig0,sig82,sig17,sig1],[sig5,sig2,sig0,sig82,sig1],[sig5,sig2,sig0,sig57,sig4,sig1],[sig5,sig2,sig0,sig4,sig1,sig83],[sig37,sig5,sig2,sig0,sig4,sig1],[217017207094444032,sig5,sig2,sig0,sig4,sig1],[sig6,sig5,sig2,sig0,sig17,sig1],[6196747256691901644,sig5,sig2,sig0,sig4,sig1],[sig27,sig5,sig0,sig4,sig1,sig16],[sig15,sig5,sig0,sig4,sig1,sig16],[sig5,sig2,sig33,sig0,sig1,sig16],[sig5,sig2,sig12,sig0,sig4,sig16],[sig11,sig5,sig2,sig0,sig4,sig16],[sig73,sig5,sig2,sig0,sig4,sig1],[sig6,sig5,sig2,sig0,sig1,sig16],[sig5,13489312229022214656,sig2,sig0,sig4,sig1],[sig5,sig2,sig0,sig105,sig4,sig1],[sig15,sig5,sig45,sig2,sig0,sig1],[sig5,sig45,sig2,sig0,sig1],[sig15,sig5,sig2,sig33,sig0,sig1],[sig15,sig5,sig2,sig12,sig0,sig4],[sig11,sig15,sig5,sig2,sig0,sig4],[sig6,sig15,sig5,sig2,sig0,sig1],[12249966911160360960,sig2,sig0,sig4,sig1,sig20],[sig77,sig5,sig2,sig0,sig4,sig1],[sig77,sig2,sig0,sig4,sig1,sig20],[sig77,sig2,sig0,sig4,sig1],[sig49,sig5,sig2,sig0,sig4,sig1],[sig23,sig5,sig2,sig4,sig1,sig20],[sig6,sig5,sig2,sig0,sig1,sig20],[sig5,sig2,sig0,sig44,sig1,sig20],[sig5,sig2,sig0,sig44,sig1],[sig5,12614488001201809920,sig2,sig0,sig4,sig1],[sig23,sig5,sig8,sig0,sig4,sig1],[sig5,sig2,sig8,sig0,sig4,sig1],[sig5,sig8,sig0,sig4,sig1],[sig23,sig5,sig48,sig0,sig4,sig1],[sig23,sig5,sig2,sig50,sig0,sig1],[sig5,sig2,sig50,sig0,sig1],[sig6,sig23,sig5,sig2,sig0,sig1],[sig6,sig5,sig2,sig7,sig0,sig1],[sig6,sig5,sig7,sig0,sig1],[sig6,sig5,sig18,sig2,sig0,sig1],[sig6,sig5,sig18,sig0,sig1],[sig6,sig5,sig2,sig0,sig65,sig1],[sig6,sig5,sig2,sig52,sig0,sig1],[sig6,4957412933946328268,sig5,sig2,sig0,sig1],[sig6,sig76,sig5,sig2,sig0,sig1],[sig6,sig5,sig122,sig2,sig0,sig1],[sig6,868082074056920076,sig5,sig2,sig0,sig1],[sig6,sig27,sig5,sig2,sig0,sig1],[sig6,sig5,sig25,sig2,sig0,sig1],[sig6,sig5,sig25,sig2,sig0],[sig39,sig6,sig5,sig2,sig0,sig1],[sig39,sig6,sig5,sig2,sig0],[sig6,sig5,sig2,sig12,sig0,sig1],[sig6,sig5,sig2,sig12,sig0],[sig11,sig6,sig5,sig2,sig0,sig1],[sig11,sig6,sig5,sig2,sig0],[sig15,sig9,sig0,sig17,sig4,sig1],[sig13,sig9,sig2,sig17,sig1],[sig9,sig2,sig17,sig4,sig1,sig20],[sig9,sig2,sig0,sig57,sig4,sig1],[sig9,sig2,sig0,sig4,sig1,sig83],[sig37,sig9,sig2,sig0,sig4,sig1],[217017207094444032,sig9,sig2,sig0,sig4,sig1],[sig27,sig9,sig0,sig4,sig1,sig16],[sig15,sig9,sig0,sig4,sig1,sig16],[sig13,sig9,sig2,sig0,sig1,sig16],[sig9,sig2,sig12,sig0,sig4,sig16],[sig11,sig9,sig2,sig0,sig4,sig16],[sig73,sig9,sig2,sig0,sig4,sig1],[sig9,sig2,sig0,sig10,sig1,sig16],[sig9,sig2,sig0,sig10,sig1],[sig9,sig2,sig0,sig105,sig4,sig1],[sig13,sig15,sig9,sig2,sig0,sig1],[sig15,sig9,sig2,sig12,sig0,sig4],[sig11,sig15,sig9,sig2,sig0,sig4],[sig13,sig9,sig2,sig14,sig0,sig1],[sig13,sig9,sig14,sig0,sig1],[sig13,sig9,sig38,sig2,sig0,sig1],[sig13,sig9,sig38,sig0,sig1],[sig13,sig9,sig2,sig0,sig1,sig36],[sig13,sig9,sig2,sig0,sig42,sig1],[sig13,sig9,sig25,sig2,sig0,sig1],[sig39,sig13,sig9,sig2,sig0,sig1],[sig71,sig2,sig0,sig4,sig1,sig20],[sig71,sig2,sig0,sig4,sig1],[sig49,sig9,sig2,sig0,sig4,sig1],[sig23,sig9,sig2,sig4,sig1,sig20],[sig23,sig9,sig8,sig0,sig4,sig1],[sig9,sig2,sig8,sig0,sig4,sig1],[sig9,sig8,sig0,sig4,sig1],[sig23,sig9,sig48,sig0,sig4,sig1],[sig27,sig3,sig93,sig0,sig4,sig1],[sig3,sig2,sig63,sig93,sig0,sig1],[sig3,sig2,sig63,sig0,sig4,sig1],[sig3,sig2,sig63,sig0,sig1],[66991920646062284,sig3,sig2,sig93,sig0,sig1],[1225035174023017216,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig93,sig12,sig0,sig4],[sig11,sig3,sig2,sig93,sig0,sig4],[3617006434290642992,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,18014662396467015680,sig4,sig1],[sig3,sig2,15982430432990658508,sig0,sig4,sig1],[sig21,sig89,sig3,sig2,sig0,sig1],[sig13,sig89,sig3,sig2,sig0,sig1],[sig89,sig3,sig2,sig12,sig0,sig4],[sig11,sig89,sig3,sig2,sig0,sig4],[6076759957906455804,sig3,sig2,sig0,sig4,sig1],[sig37,sig51,sig3,sig2,sig0,sig4],[sig3,13522676909374845696,sig2,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig10,sig1],[sig3,12657946198299774720,sig2,sig0,sig4,sig1],[sig51,sig3,sig14,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig4,sig36],[sig51,sig3,sig7,sig0,sig4,sig1],[sig3,sig72,sig0,sig17,sig4,sig1],[sig3,sig72,sig0,sig4,sig81,sig1],[sig3,sig72,sig0,sig4,sig1,sig16],[sig3,14700010870927322624,sig2,sig0,sig4,sig1],[3674955988487639296,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig72,sig12,sig0,sig4],[sig11,sig3,sig2,sig72,sig0,sig4],[sig101,sig3,sig2,sig0,sig4,sig1],[sig101,sig3,sig0,sig4,sig1],[sig3,sig2,17294097451036244480,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,18432351247455280588,sig1],[sig3,sig40,sig2,sig0,sig66,sig1],[sig13,sig3,sig2,sig0,sig66,sig1],[sig3,sig2,sig12,sig0,sig66,sig4],[sig11,sig3,sig2,sig0,sig66,sig4],[sig6,sig3,sig2,sig0,sig66,sig1],[sig3,sig2,sig0,18229538115687306324,sig4,sig1],[sig30,sig3,sig2,sig0,sig57,sig4],[sig30,sig37,sig3,sig2,sig0,sig4],[3675143635608845226,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig10,sig1],[1081057055499923370,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig14,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig4,sig36],[sig30,sig3,sig2,sig0,sig42,sig4],[sig30,sig3,sig8,sig0,sig4,sig1],[sig30,sig3,sig7,sig0,sig4,sig1],[sig15,sig3,sig105,sig17,sig4,sig1],[sig15,sig3,sig0,sig4,sig1,sig83],[sig13,sig15,sig3,sig17,sig4,sig1],[sig15,sig3,sig17,sig4,sig1,sig20],[sig15,sig3,sig0,sig57,sig17,sig4],[sig37,sig15,sig3,sig0,sig17,sig4],[sig37,sig15,sig3,sig0,sig4,sig1],[sig37,sig15,sig3,sig0,sig4],[sig3,sig2,sig17,sig4,sig1,sig36],[sig13,sig9,sig3,sig2,sig17,sig1],[sig6,sig13,sig3,sig2,sig17,sig1],[sig22,sig2,sig17,sig4,sig1],[sig3,sig2,sig17,sig44,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,18446739679958006784],[277076930264064,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig82,sig29,sig1],[sig3,sig2,sig0,sig4,sig1,18446465901562626816],[sig6,216176080698999552,sig3,sig2,sig0,sig1],[144865785184168618,sig2,sig0,sig17,sig4,sig1],[sig75,sig3,sig2,sig0,sig17,sig1],[sig75,sig3,sig2,sig0,sig4,sig1],[sig75,sig3,sig2,sig0,sig1],[sig6,sig3,sig2,sig0,sig57,sig4],[sig3,sig2,sig0,sig147,sig4,sig1],[sig3,sig2,sig0,sig147,sig1],[sig3,sig2,sig0,18374689782484697856,sig4,sig1],[sig37,sig3,sig2,sig0,sig29,sig4],[sig37,sig6,sig3,sig2,sig0,sig4],[sig3,sig2,sig0,18158794077250846464,sig4,sig1],[71209853409623292,sig3,sig2,sig0,sig4,sig1],[sig3,sig7,sig0,sig17,sig4,sig1],[sig3,sig2,sig0,18229446478265057532,sig4,sig1],[sig21,11718545041224934048,sig2,sig0,sig4,sig1],[sig21,sig3,sig2,sig0,sig90,sig4],[sig78,sig21,sig3,sig2,sig0,sig4],[sig3,sig2,sig0,sig90,sig4],[sig78,sig3,sig2,sig0,sig4,sig1],[sig78,sig3,sig2,sig0,sig4],[sig6,sig3,sig2,sig0,sig148,sig1],[sig106,sig3,sig2,sig0,sig4,sig107],[sig11,sig106,sig3,sig2,sig0,sig4],[sig61,sig3,sig2,sig0,sig4,sig107],[sig6,sig21,sig3,sig2,sig0,sig107],[sig61,sig3,sig2,sig91,sig0,sig4],[sig61,sig3,sig7,sig0,sig4,sig1],[sig61,sig3,sig2,sig0,sig10,sig1],[sig61,sig3,sig2,sig12,sig0,sig4],[sig61,sig11,sig3,sig2,sig0,sig4],[2450145844981181098,sig21,sig2,sig0,sig4,sig1],[sig6,sig21,sig3,sig2,sig91,sig0],[3674990073348108288,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,14771737443262513392,sig0,sig4,sig1],[sig21,sig22,sig2,sig0,sig4,sig1],[4543906625191097088,sig3,sig2,sig0,sig4,sig1],[3458820589718876928,sig3,sig2,sig0,sig4,sig1],[sig21,sig3,sig8,sig0,sig4,sig1],[sig21,sig3,sig2,sig50,sig0,sig1],[sig6,sig21,sig3,sig7,sig0,sig1],[sig6,sig21,sig3,sig2,sig12,sig0],[sig11,sig6,sig21,sig3,sig2,sig0],[sig149,sig3,sig2,sig0,sig10,sig1],[sig26,sig149,sig3,sig2,sig0,sig1],[sig3,sig2,sig0,18374929476019608832,sig1,sig16],[37529424241186,sig3,sig2,sig0,sig10,sig1],[37529424241186,sig26,sig3,sig2,sig0,sig1],[sig11,sig15,sig3,sig0,sig4,sig16],[sig73,sig15,sig3,sig0,sig4,sig1],[sig15,sig3,sig0,sig10,sig1,sig16],[sig26,sig15,sig3,sig0,sig1,sig16],[sig3,sig14,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig4,sig36,sig16],[sig3,sig2,sig0,sig42,sig4,sig16],[sig3,sig2,sig0,sig4,sig1,18446691078108073932],[sig3,sig2,sig0,sig114,sig4,sig1],[sig13,sig3,sig2,sig0,sig10,sig1],[sig22,sig2,sig0,sig4,sig1,sig16],[sig49,sig3,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig10,sig1,sig20],[sig23,sig3,sig2,sig0,sig10,sig1],[sig123,sig2,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig10,sig1,sig83],[sig26,sig3,sig2,sig0,sig1,sig83],[sig3,sig2,sig0,sig147,sig1,sig16],[sig73,sig3,sig2,sig0,sig10,sig1],[sig26,sig73,sig3,sig2,sig0,sig1],[sig3,sig2,17294089754454848256,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,sig1,sig16],[sig6,sig3,sig2,sig0,sig10,sig1],[sig9,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,sig33,sig0,sig10,sig1],[sig3,sig2,sig12,sig0,sig10,sig4],[sig11,sig3,sig2,sig0,sig10,sig4],[sig3,sig2,sig0,sig10,sig1,18446725308997431022],[6148895926524396612,sig3,sig2,sig0,sig10,sig1],[sig27,sig3,sig0,sig10,sig1,sig16],[sig3,sig2,sig12,sig0,sig10,sig16],[sig11,sig3,sig2,sig0,sig10,sig16],[sig3,sig2,sig102,sig0,sig10,sig1],[52982716575792,sig3,sig2,sig0,sig10,sig1],[sig24,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,sig0,sig150,sig10,sig1],[sig68,sig3,sig2,sig0,sig10,sig1],[12249940522881288192,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,sig0,sig10,18422799643913678506,sig1],[47888859591746218,sig3,sig2,sig0,sig10,sig1],[6124970261440644096,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,sig0,sig10,sig1,sig69],[sig125,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,17294033679361818624,sig0,sig10,sig1],[sig3,sig2,sig0,sig10,18442518586098515184,sig1],[67607801776582896,sig3,sig2,sig0,sig10,sig1],[1080877104960113664,sig3,sig2,sig0,sig10,sig1],[sig3,sig2,sig12,sig0,sig10,sig1],[sig3,sig2,sig12,sig0,sig10],[sig11,sig3,sig2,sig0,sig10,sig1],[sig11,sig3,sig2,sig0,sig10],[sig26,sig3,sig2,sig0,sig1,18446725308997431022],[sig26,6148895926524396612,sig3,sig2,sig0,sig1],[sig26,sig27,sig3,sig0,sig1,sig16],[sig26,sig3,sig2,sig12,sig0,sig16],[sig11,sig26,sig3,sig2,sig0,sig16],[sig26,sig3,sig2,sig102,sig0,sig1],[52982716575792,sig26,sig3,sig2,sig0,sig1],[sig15,11719105792155230368,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,17510259238084079616,sig4,sig1],[sig13,sig3,sig45,sig2,sig0,sig1],[sig3,sig45,sig2,sig12,sig0,sig4],[sig11,sig3,sig45,sig2,sig0,sig4],[4554000141936430848,sig3,sig2,sig0,sig4,sig1],[sig15,sig3,sig14,sig0,sig4,sig1],[sig15,sig3,sig2,sig0,sig4,sig36],[sig15,sig22,sig2,sig0,sig4,sig1],[sig103,sig3,sig14,sig0,sig4,sig1],[sig103,sig3,sig38,sig0,sig4,sig1],[sig3,12658122850304700330,sig14,sig0,sig4,sig1],[sig3,sig14,sig0,sig4,sig1,sig36],[sig3,sig14,sig0,sig42,sig4,sig1],[sig13,sig9,sig3,sig14,sig0,sig1],[sig6,sig13,sig3,sig14,sig0,sig1],[sig3,sig14,sig108,sig0,sig4,sig1],[228475080331212,sig3,sig2,sig0,sig4,sig1],[sig6,sig3,sig2,sig14,sig0,sig1],[9982380893111093896,sig3,sig14,sig0,sig4,sig1],[sig3,sig14,17289019829028581358,sig0,sig4,sig1],[2315448489361940514,sig3,sig14,sig0,sig4,sig1],[4991190446555546948,sig3,sig14,sig0,sig4,sig1],[sig3,sig14,sig0,sig4,sig1,sig69],[sig125,sig3,sig14,sig0,sig4,sig1],[sig3,14973342864586309632,sig14,sig0,sig4,sig1],[sig3,sig14,sig0,sig4,sig1,18446691078108073932],[228475080331212,sig3,sig14,sig0,sig4,sig1],[3473119738441433088,sig3,sig14,sig0,sig4,sig1],[sig6,sig3,sig14,sig0,sig1],[sig3,12658122850304700330,sig38,sig0,sig4,sig1],[sig3,sig38,sig0,sig4,sig1,sig36],[sig3,sig38,sig0,sig42,sig4,sig1],[sig13,sig9,sig3,sig38,sig0,sig1],[sig6,sig13,sig3,sig38,sig0,sig1],[sig3,sig2,sig80,sig0,sig4,sig1],[sig3,sig80,sig0,sig4,sig1],[1080863910820577280,sig3,sig40,sig2,sig0,sig1],[sig6,sig13,sig3,sig2,sig0,sig36],[3689295819140432640,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig151,sig0,sig4,sig1],[sig3,sig151,sig0,sig4,sig1],[sig115,sig13,sig2,sig0,sig4,sig1],[sig6,sig13,sig3,sig2,sig0,sig42],[sig3,sig2,sig0,18230514997409074380,sig4,sig1],[sig3,sig40,sig2,sig0,sig42,sig1],[sig6,sig13,sig3,sig7,sig0,sig1],[sig6,sig13,sig3,sig18,sig0,sig1],[sig6,sig13,sig3,sig2,sig65,sig1],[sig6,sig13,sig3,sig25,sig2,sig0],[sig39,sig6,sig13,sig3,sig2,sig0],[sig59,sig2,sig0,sig4,sig1,sig20],[sig22,14757382013288497344,sig2,sig0,sig4,sig1],[sig49,sig22,sig2,sig0,sig4,sig1],[sig23,sig22,sig2,sig4,sig1],[sig22,sig2,sig0,sig44,sig4,sig1],[sig126,sig22,sig2,sig0,sig4,sig1],[sig59,sig2,sig0,sig4,sig1],[sig22,sig40,sig2,sig0,sig4,sig1],[sig22,sig2,sig0,sig4,sig81,sig1],[sig53,sig22,sig2,sig0,sig4,sig1],[sig22,sig25,sig2,sig0,sig4,sig1],[sig39,sig22,sig2,sig0,sig4,sig1],[sig22,sig2,sig0,sig29,sig4,sig1],[sig22,sig2,sig0,sig4,sig1,sig70],[sig6,sig22,sig2,sig0,sig4,sig1],[71776119077928960,sig22,sig2,sig0,sig4,sig1],[12249983403834781440,sig2,sig0,sig4,sig1,sig20],[sig79,14757382013288497344,sig2,sig0,sig4,sig1],[sig49,sig79,sig2,sig0,sig4,sig1],[sig79,sig2,sig0,sig44,sig4,sig1],[sig126,sig79,sig2,sig0,sig4,sig1],[sig3,14699976786066853632,sig2,sig0,sig4,sig1],[sig49,sig3,sig0,sig4,sig81,sig1],[sig3,sig2,sig8,sig4,sig1,sig20],[sig3,sig7,sig0,sig4,sig1,sig20],[sig6,sig3,sig2,sig0,sig44,sig1],[sig3,sig2,sig0,sig4,18432385332315749580,sig1],[sig3,sig40,sig2,sig0,sig44,sig1],[sig152,sig3,sig8,sig0,sig4,sig1],[sig152,sig3,sig48,sig0,sig4,sig1],[sig23,sig3,sig2,sig32,sig0,sig1],[sig3,12659524727630441130,sig8,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig121,sig1],[sig3,sig8,sig50,sig0,sig4,sig1],[sig23,sig3,sig32,sig8,sig0,sig1],[sig47,sig23,sig3,sig8,sig0,sig1],[sig3,sig8,sig108,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig81,sig1],[sig3,sig2,sig32,sig8,sig0,sig1],[sig3,sig2,sig32,sig0,sig4,sig1],[sig3,sig2,sig32,sig0,sig1],[sig47,sig3,sig2,sig8,sig0,sig1],[9982941644041390216,sig3,sig8,sig0,sig4,sig1],[sig3,sig8,17289300204493729518,sig0,sig4,sig1],[2314887738431644194,sig3,sig8,sig0,sig4,sig1],[4991470822020695108,sig3,sig8,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig153,sig1],[sig104,sig3,sig8,sig0,sig4,sig1],[sig9,sig3,sig8,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig1,sig69],[sig3,sig32,sig8,sig0,sig4,sig1],[sig3,sig32,sig8,sig0,sig1],[sig3,sig8,sig0,sig4,18433233055780962252,sig1],[sig47,sig3,sig8,sig0,sig4,sig1],[sig47,sig3,sig8,sig0,sig1],[3458820589718876928,sig3,sig8,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig1,sig70],[sig6,sig3,sig8,sig0,sig4,sig1],[sig3,12659524727630441130,sig48,sig0,sig4,sig1],[sig3,sig48,sig0,sig4,sig121,sig1],[sig3,sig48,sig50,sig0,sig4,sig1],[sig3,sig2,sig0,18216215848686518220,sig4,sig1],[sig23,sig3,sig7,sig0,sig4,sig1],[sig6,sig3,sig2,sig0,sig94,sig1],[sig27,sig3,sig0,sig4,sig94,sig1],[sig3,sig2,sig12,sig0,sig4,sig94],[sig11,sig3,sig2,sig0,sig4,sig94],[sig109,sig2,sig0,sig29,sig4,sig1],[sig6,sig3,sig2,sig0,sig92,sig1],[sig3,sig40,sig2,sig0,sig92,sig1],[3688501078391795760,sig3,sig2,sig0,sig4,sig1],[sig6,sig3,sig7,sig0,sig29,sig1],[sig6,sig3,sig18,sig0,sig29,sig1],[sig39,sig6,sig3,sig2,sig0,sig29],[sig11,sig6,sig3,sig2,sig0,sig29],[sig6,sig3,14757432642362994380,sig0,sig4,sig1],[186916976765440,sig3,sig7,sig0,sig4,sig1],[186916976765440,sig3,sig18,sig0,sig4,sig1],[sig120,sig3,sig7,sig0,sig4,sig1],[sig120,sig3,sig18,sig0,sig4,sig1],[sig3,12297922840961417130,sig7,sig0,sig4,sig1],[93458488382720,sig3,sig7,sig0,sig4,sig1],[263882790727680,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,sig65,sig4,sig1],[16492674420480,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,sig52,sig0,sig4,sig1],[sig6,sig106,sig3,sig7,sig0,sig1],[sig6,sig3,sig7,sig12,sig0,sig4],[sig11,sig6,sig3,sig7,sig0,sig4],[sig3,sig7,sig108,sig0,sig4,sig1],[sig27,sig3,sig7,sig0,sig4,sig1],[sig3,sig2,sig7,sig12,sig0,sig4],[sig11,sig3,sig2,sig7,sig0,sig4],[9838300889373780616,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,17216979827159924718,sig0,sig4,sig1],[2459528493099253794,sig3,sig7,sig0,sig4,sig1],[4919150444686890308,sig3,sig7,sig0,sig4,sig1],[sig24,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,sig150,sig4,sig1],[sig68,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,sig1,sig69],[sig125,sig3,sig7,sig0,sig4,sig1],[sig3,sig145,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,18229726853730205692,sig4,sig1],[868085372591804172,sig3,sig7,sig0,sig4,sig1],[3472275519669534768,sig3,sig7,sig0,sig4,sig1],[sig3,sig7,sig12,sig0,sig4,sig1],[sig3,sig7,sig12,sig0,sig4],[sig11,sig3,sig7,sig0,sig4,sig1],[sig11,sig3,sig7,sig0,sig4],[sig3,12297922840961417130,sig18,sig0,sig4,sig1],[93458488382720,sig3,sig18,sig0,sig4,sig1],[263882790727680,sig3,sig18,sig0,sig4,sig1],[sig3,sig18,sig0,sig65,sig4,sig1],[16492674420480,sig3,sig18,sig0,sig4,sig1],[sig3,sig18,sig52,sig0,sig4,sig1],[sig6,sig3,sig18,sig12,sig0,sig4],[sig11,sig6,sig3,sig18,sig0,sig4],[3472331594762564400,sig3,sig2,sig0,sig4,sig1],[sig6,sig127,sig2,sig0,sig4,sig1],[sig6,sig3,sig151,sig0,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l5 : LevelN true cert13_T 5 cert13_d5 := levelStep_fast (nl := 551) (nx := cert13_d4_blocks) [106,1,107,4,7,98,5,5,5,6,6,98,108,1,107,109,110,99,111,101,0,4,0,1,7,4,2,3,2,4,4,112,113,37,4,114,2,2,115,98,3,102,4,1,7,7,7,7,116,117,102,118,6,6,4,99,119,102,3,120,121,1,3,122,0,83,123,0,0,114,1,0,115,124,1,1,6,0,119,4,4,125,4,126,3,7,4,127,94,128,129,94,94,127,94,94,96,0,130,3,131,3,92,0,101,4,0,132,1,0,7,1,133,1,1,96,134,1,135,96,136,58,46,137,3,102,48,7,138,4,139,1,7,7,7,7,140,141,102,142,6,6,4,143,102,3,144,0,145,146,0,133,138,147,96,0,144,148,2,5,61,149,150,151,152,61,148,153,154,0,155,2,156,2,2,21,157,154,158,5,65,159,160,161,162,163,164,0,2,6,102,137,143,165,4,32,4,32,3,0,3,4,32,166,3,167,6,2,93,168,94,3,169,98,5,98,5,5,6,6,98,170,169,171,5,6,6,6,172,1,173,174,99,175,19,176,102,3,177,6,3,3,178,3,1,0,0,3,3,179,0,3,0,0,0,3,0,0,3,180,159,181,0,0,182,7,32,183,105,7,184,185,167,186,187,188,189,177,32,190,32,191,4,192,4,7,92,193,0,3,194,195,32,4,3,7,32,190,196,53,3,7,197,4,198,3,0,192,193,53,191,199,197,198,200,53,27,201,53,202,19,93,203,103,4,4,7,98,204,103,205,99,206,207,53,201,98,4,208,3,7,209,210,98,204,211,98,98,170,98,208,212,207,213,214,215,0,3,99,98,99,103,216,217,218,219,32,7,3,220,221,222,223,224,225,99,175,226,218,227,32,3,0,98,19,7,7,228,7,202,229,210,221,27,0,230,3,7,27,200,27,0,231,32,3,7,27,3,0,7,230,7,7,7,7,3,3,191,7,202,7,7,230,232,233,234,235,215,7,3,27,3,7,215,20,236,7,76,230,7,101,7,7,230,7,237,238,239,240,32,0,3,241,53,53,242,87,243,92,32,244,53,3,0,0,3,3,245,7,246,4,32,3,7,247,4,248,7,3,53,7,3,243,249,250,3,7,53,7,251,252,247,249,179,250,253,0,253,32,250,3,7,32,86,3,0,4,254,7,3,32,3,255,0,0,7,7,7,7,7,53,3,3,255,256,257,258,259,7,242,32,257,32,258,84,84,215,99,0,3,4,0,0,260,261,0,53,7,3,7,261,90,3,262,7,7,0,0,244,263,3,3,264,262,53,7,3,0,32,265,266,181,267,268,269,270,271,250,272,273,266,273,3,274,0,0,3,3,3,3,274,275,88,271,276,88,277,278,279,84,3,7,7,7,277,7,280,7,87,7,7,278,87,281,282,277,283,7,284,285,84,3,84,286,7,7,7,277,7,287,7,84,288,7,7,7,289,290,84,84,291,292,7,53,293,88,3,280,287,7,294,7,88,3,295,296,297,237,233,298,0,20,20,7,239,235,299,300,301,302,303,7,304,7,305,306,307,53,308,309,310,87,311,7,312,313,314,87,315,278,84,316,317,318,319,237,199,298,314,86,300,320,321,322,252,307,314,3,3,323,233,314,84,301,324,279,286,302,310,91,325,7,326,281,291,91,327,328,329,330,331,239,300,332,326,90,7,3,333,334,53,326,3,3,335,235,301,336,337,338,339,326,88,282,292,293,295,229,299,55,55,340,341,55,92,103,103,3,3,103,342,55,55,343,340,344,34,345,0,34,3,7,0,346,7,3,55,341,267,267,347,83,0,87,7,348,347,349,350,34,351,267,7,3,34,3,352,4,4,7,7,353,352,103,7,350,351,0,354,34,340,34,355,34,356,103,83,3,55,7,7,7,356,7,83,357,7,7,7,83,83,356,7,3,55,103,358,7,7,7,356,7,80,7,359,7,7,80,358,357,7,359,360,7,361,7,362,7,103,55,343,103,55,363,0,364,365,4,4,344,366,103,103,367,368,365,364,0,364,34,7,3,369,370,181,250,371,372,103,103,267,4,83,3,7,94,373,374,94,375,376,94,94,98,375,376,4,7,4,0,3,1,2,4,377,3,98,98,99,83,377,378,2,2,379,4,4,0,380,4,3,381,382,383,93,5,93,384,7,0,4,3,4,4,4,385,2,386,97,3,98,98,5,99,4,387,0,92,4,1,145,0,0,379,4,4,97,152,386,0,155,0,162,2,388,2,96,87,44,389,1,390,340,44,391,44,43,392,43,243,341,390,1,2,92,393,97,41,394,92,395,56,5,396,391,5,104,5,5,92,244,245,4,0,5,2,1,7,5,6,41,83,4,0,61,1,7,7,7,7,397,398,399,146,400,247,3,4,0,7,7,7,7,5,5,3,401,249,7,2,2,400,401,0,4,251,1,1,6,94,7,402,403,404,402,405,6,6,87,1,406,407,408,409,40,102,6,410,46,0,411,410,412,0,0,413,414,5,415,416,94,84,7,1,417,3,1,48,1,418,419,48,4,420,46,3,421,422,423,380,1,424,425,1,1,65,424,46,49,3,5,83,426,1,427,2,3,348,428,1,3,46,2,426,427,429,56,5,430,431,0,432,430,433,416,434,46,414,96,435,5,436,437,436,438,439,440,441,437,442,432,46,3,434,46,414,443,49,49,7,0,87,46,0,4,444,4,4,5,350,351,445,446,423,434,49,46,447,414,447,441,448,449,450,46,451,452,453,454,455,456,457,458,46,444,458,459,460,85,461,462,463,85,464,465,46,46,427,466,467,85,468,469,470,471,450,147,469,416,472,473,469,469,414,421,474,475,476,105,443,477,414,105,49,416,425,49,105,477,439,478,104,5,388,104,4,0,7,2,479,257,413,48,258,415,1,389,5,83,479,390,56,5,391,104,61,61,5,480,62,481,5,61,5,357,482,83,483,484,83,61,485,61,7,480,61,103,61,486,482,485,4,61,5,487,83,5,41,488,489,490,6,61,5,61,83,83,61,491,492,5,41,151,493,494,61,5,5,61,83,495,496,41,497,105,498,61,83,499,41,500,501,502,83,61,105,499,503,504,505,506,83,83,507,154,498,500,508,509,5,510,511,359,62,62,7,481,62,103,62,41,83,512,513,417,514,5,7,7,515,513,6,6,417,512,482,7,7,5,5,7,484,511,485,3,94,516,517,518,41,519,503,520,105,521,522,521,523,489,394,524,70,490,525,0,23,7,526,527,5,56,5,56,5,5,5,528,5,5,5,56,4,0,7,23,4,526,4,4,395,529,530,7,103,7,531,527,7,532,5,56,530,4,533,534,535,536,4,5,56,23,4,5,56,537,538,396,5,56,7,101,4,539,540,56,5,541,542,5,56,7,23,4,532,104,4,215,7,543,5,0,4,7,215,0,543,5,5,544,545,528,541,546,415,547,0,7,4,0,5,3,5,65,5,548,549,550,5,65,5,265,551,552,266,549,553,4,65,5,554,555,556,557,5,558,3,7,5,559,560,158,515,559,550,561,417,562,65,5,563,564,565,566,115,6,5,45,567,267,65,5,250,568,5,65,569,160,181,568,161,45,570,65,5,371,571,572,163,571,573,574,575,573,6,558,576,577,5,45,372,571,578,579,571,548,580,581,582,164,80,83,105,105,548,270,583,584,585,45,271,5,272,586,587,273,3,585,48,413,46,3,6,3,5,414,46,416,7,104,102,588,102,6,3,94,589,3,2,590,46,48,1,591,592,48,1,7,593,594,387,105,33,184,182,594,595,596,597,7,598,7,599,413,87,600,601,602,603,604,605,280,518,413,519,606,48,46,281,87,87,607,599,606,282,4,87,608,609,5,87,610,48,48,48,48,611,87,608,87,87,119,612,613,87,614,615,616,617,618,87,619,620,95,87,621,622,87,182,48,623,624,625,624,400,87,626,627,628,48,629,630,87,631,87,610,632,633,634,87,518,635,636,637,615,165,638,639,48,48,635,415,640,641,87,642,635,623,643,644,645,635,413,646,647,183,33,593,648,649,650,7,602,651,7,521,40,105,84,652,653,598,547,654,655,287,40,520,413,105,291,84,84,48,415,592,292,2,417,601,653,5,656,7,48,1,7] cert13_cfg cert13_l4 cert13_d4_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d5_blocks := toC16 cert13_d5
set_option maxRecDepth 16384 in
theorem cert13_d5_len : 589 = cert13_d5.length := rfl
set_option maxRecDepth 16384 in
def cert13_d6_0 : List (List Nat) := [[sig3,sig2,sig0,17506321826814554866,sig4,sig1],[sig3,sig2,sig146,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig55],[sig3,sig2,sig116,sig0,sig4,sig1],[sig34,sig15,sig3,sig0,sig4,sig1],[sig13,sig34,sig3,sig2,sig0,sig4,sig1],[sig34,sig3,sig2,sig0,sig4,sig1,sig20],[sig23,sig34,sig3,sig2,sig0,sig4,sig1],[sig34,sig3,sig2,sig0,sig29,sig4,sig1],[sig6,sig34,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig64,sig0,sig4,sig1],[sig3,sig2,sig0,17654379923751630080,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig56],[sig3,sig2,sig0,sig98,sig4,sig1],[sig19,sig3,sig2,sig17,sig4,sig1],[sig19,sig21,sig3,sig2,sig0,sig4,sig1],[sig19,sig3,sig2,sig0,sig4,sig1,sig16],[sig19,sig15,sig3,sig2,sig0,sig4,sig1],[sig19,sig13,sig3,sig2,sig4,sig1],[sig19,sig23,sig3,sig2,sig4,sig1],[sig19,sig3,sig2,sig0,sig29,sig4,sig1],[sig6,sig19,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig43,sig0,sig4,sig1],[sig3,sig2,sig0,sig35,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig41],[sig60,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig17,sig4,sig1],[sig5,sig3,sig2,sig0,sig4,sig1,sig16],[sig15,sig5,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig4,sig1,sig20],[sig23,sig5,sig3,sig2,sig0,sig4,sig1],[sig6,sig5,sig3,sig2,sig0,sig1],[sig5,sig2,sig43,sig0,sig4,sig1],[sig5,sig2,sig0,sig35,sig4,sig1],[sig5,sig2,sig0,sig4,sig1,sig41],[sig60,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig0,sig17,sig4,sig1],[sig5,sig2,sig0,sig4,sig1,sig16],[sig15,sig5,sig2,sig0,sig4,sig1],[sig5,sig2,sig0,sig4,sig1,sig20],[sig23,sig5,sig2,sig0,sig4,sig1],[sig6,sig5,sig2,sig0,sig1],[sig9,sig2,sig0,sig17,sig4,sig1],[sig9,sig2,sig0,sig4,sig1,sig16],[sig15,sig9,sig2,sig0,sig4,sig1],[sig13,sig9,sig2,sig0,sig1],[sig9,sig2,sig0,sig4,sig1,sig20],[sig23,sig9,sig2,sig0,sig4,sig1],[sig3,sig2,sig93,sig0,sig4,sig1],[sig3,sig2,sig0,18085032171453214960,sig4,sig1],[sig89,sig3,sig2,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig17,sig4,sig1],[sig21,sig51,sig3,sig2,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig4,sig1,sig16],[sig13,sig51,sig3,sig2,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig4,sig1,sig20],[sig6,sig51,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig72,sig0,sig4,sig1],[sig3,sig2,sig0,17361652519204354810,sig4,sig1],[sig3,sig2,sig0,sig66,sig4,sig1],[sig30,sig3,sig2,sig0,sig17,sig4,sig1],[sig30,sig21,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig4,sig1,sig16],[sig30,sig15,sig3,sig2,sig0,sig4,sig1],[sig30,sig13,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig4,sig1,sig20],[sig30,sig23,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig29,sig4,sig1],[sig30,sig6,sig3,sig2,sig0,sig4,sig1],[12153149036796881064,sig3,sig2,sig0,sig17,sig4,sig1],[sig15,sig3,sig0,sig17,sig4,sig1],[sig13,sig3,sig2,sig17,sig4,sig1],[sig3,sig2,sig17,sig4,sig1,sig20],[sig3,sig2,sig0,sig82,sig17,sig4,sig1],[sig3,sig2,sig0,sig82,sig4,sig1],[216176080698999552,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig57,sig17,sig4,sig1],[sig3,sig2,sig0,sig57,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig83],[sig37,sig3,sig2,sig0,sig17,sig4,sig1],[sig37,sig3,sig2,sig0,sig4,sig1],[217017207094444032,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig17,sig29,sig4,sig1],[sig6,sig3,sig2,sig0,sig17,sig4,sig1],[2449995581255328256,sig21,sig3,sig2,sig0,sig4,sig1],[sig21,9847833801217706154,sig3,sig2,sig0,sig4,sig1],[sig21,sig3,sig2,sig0,sig148,sig4,sig1],[sig3,sig2,sig0,sig148,sig4,sig1],[216176080698999552,sig21,sig3,sig2,sig0,sig4,sig1],[sig106,sig21,sig3,sig2,sig0,sig4,sig1],[sig106,sig3,sig2,sig0,sig4,sig1],[sig21,sig3,sig2,sig0,sig4,sig1,sig107],[sig3,sig2,sig0,sig4,sig1,sig107],[sig61,sig21,sig3,sig2,sig0,sig4,sig1],[sig61,sig3,sig2,sig0,sig4,sig1],[sig21,sig3,sig2,sig91,sig0,sig4,sig1],[sig3,sig2,sig91,sig0,sig4,sig1],[sig21,sig3,sig2,sig0,sig4,sig1,sig20],[sig23,sig21,sig3,sig2,sig0,sig4,sig1],[sig6,sig21,sig3,sig2,sig0,sig1],[sig149,sig3,sig2,sig0,sig4,sig1,sig16],[37529424241186,sig3,sig2,sig0,sig4,sig1,sig16],[sig15,sig3,sig0,sig4,sig1,sig16],[sig13,sig3,sig2,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig4,sig1,sig16,sig20],[sig23,sig3,sig2,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig4,sig1,sig16,sig83],[sig73,sig3,sig2,sig0,sig4,sig1,sig16],[sig73,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig29,sig4,sig1,sig16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l6_0 : LevelN true cert13_T 6 cert13_d6_0 := levelStep_fast (nl := 589) (nx := cert13_d5_blocks) [4,4,4,5,1,4,1,0,1,0,5,4,9,9,4,5,5,30,5,1,5,0,1,0,5,0,30,106,4,4,107,3,3,5,5,6,108,5,5,109,110,5,4,11,1,4,0,1,0,7,0,4,11,4,4,4,4,7,11,4,1,0,1,0,34,34,2,5,5,2,4,4,6,111,112,6,73,113,114,73,4,16,4,4,1,0,1,0,36,115,36,36,36,116,1,36,0,1,0,16,0,117,118,2,5,2,5,119,120,121,3,112,3,4,4,1,0,6,1,4,1,0,4,14,4,14,4,6,4,4,1,0,1,0,38,6,2,5,5,2,6,6,3,3,3,6,122,123,4,4,124,6,6,125,0,17,0,96,0,1,1,106,96,87,87,96,116,96,96,17,0,0,96,52,52,1,1,96,17,96,17,17,96,126,127,4,128,5,4,0,4,129,1,2,5,3,113,52,21,52,117,124,4,5,4,130,4,0,52,1,131,4,132,5,4,0,4,133,1,118,6,52,4,134,4,6,3,114,119,6,0,4,46,4,135,112,4,4,0,136,1,102,3,120,125,102,48,4,4,2,0,2,0,4,10,4,10,10,4,4,4,5,5,137,31,138,31,1,0,0,1,139,140,141,3,142,3,3,143,6,144,145,6,51,146,4,18,2,4,0,2,0,7,0,4,4,4,4,7,18,4,147,55,1,148,1,143,2,0,2,0,5,5,4,4,6,149,150,6,4,24,4,4,2,0,2,0,151,57,152,153,1,154,1,144,1,155,156,157,57,5,5,158,2,57,0,2,0,24,0,159,160,161,3,150,3,4,4,4,22,2,0,6,2,4,2,0,4,22,4,6,4,4,4,1,162,1,6,163,6,2,0,2,0,5,5,6,6,3,3,3,6,164,165,4,4,6,166,2,2,1,5,5,1,1,0,0,1,0,5,147,151,5,5,0,0,5,92,8,8,92,2,2,31,167,168,5,169,5,4,170,4,143,2,5,138,1,152,163,4,144,4,171,65,65,2,5,172,75,4,173,4,6,1,96,153,6,0,4,2,5,167,67,0,3,0,3,0,2,2,146,5,5,3,3,5,5,0,0,5,5,174,175,5,5,2,2,5,176,75,21,21,21,21,21,97,177,75,75,178,0,5,0,5,0,2,2,5,158,5,5,5,0,0,5,5,179,180,5,5,5,181,2,2,100,25,25,100,4,182,4,6,159,6,0,4,2,5,68,4,183,150,4,4,0,184,31,5,2,102,3,160,166,102,178,70,4,4,4,12,3,4,3,0,3,0,12,4,12,4,12,12,4,4,4,32,185,32,32,32,72,32,186,2,5,5,2,12,0,0,1,32,1,0,6,187,188,6,72,189,4,4,4,4,5,3,4,3,0,3,0,5,4,4,4,19,19,19,4,1,5,1,190,191,74,4,4,5,53,5,5,5,53,5,0,0,2,5,2,0,5,6,192,5,5,193,194,5,74,195,27,4,27,4,4,27,4,4,4,27,3,4,3,0,3,0,27,1,187,1,196,2,5,2,5,77,77,0,3,0,3,4,4,3,6,0,0,4,3,3,1,197,6,1,2,5,5,2,0,6,3,3,6,0,0,4,4,4,29,4,29,4,6,4,4,198,79,6,6,79,6,2,5,4,5,4,199,53,92,4,0,4,0,8,53,200,3,4,187,4,201,15,4,0,4,0,202,3,4,203,6,4,4,0,0,4,3,204,186,1,32,96,17,32,5,2,4,5,4,205,23,4,0,4,0,206,3,4,207,5,4,4,0,0,4,208,32,3,209,53,100,25,28,0,0,0,6,7,28,0,7,0,0,102,32,210,211,32,32,53,53,3,3,3,3,189,102,195,102,6,102,102,6,102,28,102,28,102,28,102,28,102,28,102,28,212,213,214,215,4,4,4,32,4,32,4,216,4,12,217,4,4,4,32,218,7,7,32,219,53,220,221,53,0,3,3,0,222,223,224,225,226,72,72,227,4,4,4,4,53,4,53,4,19,19,228,4,32,220,32,229,4,4,53,7,53,53,7,230,53,53,0,0,3,53,3,3,0,231,232,233,234,235,236,237,238,74,239,217,4,228,4,4,27,4,4,4,240,4,240,32,223,32,241,242,77,53,234,53,243,7,77,7,244,245,0,3,77,3,0,27,0,3,4,4,240,4,32,246,225,32,53,247,238,53,0,79,3,3,3,248,0,0,4,4,4,249,4,29,4,240,4,4,250,79,7,79,7,251,252,53,92,4,220,4,253,8,8,32,32,32,53,32,53,32,254,32,32,53,53,53,53,81,255,53,256,7,257,3,81,3,3,7,258,259,260,261,81,262,15,15,4,223,4,263,32,264,32,32,32,265,32,265,266,85,267,268,53,259,53,269,85,270,7,3,7,3,32,32,4,271,225,4,265,32,53,272,261,53,7,87,3,3,3,273,7,274,32,32,219,32,17,17,254,32,87,32,32,265,32,32,275,87,276,277,87,278,230,53,23,23,4,279,4,234,4,280,281,282,255,53,32,259,32,283,53,53,53,53,53,284,53,284,89,285,7,286,287,3,7,3,89,3,53,53,4,288,238,4,32,289,290,291,261,292,32,32,284,53,7,91,3,3,3,293,7,294,53,53,25,25,53,53,53,284,53,53,91,295,7,7,0,7,0,7,7,296,297,7,298,299,7,53,300,7,301,53,3,3,3,7,227,7,302,7,239,7,303,7,244,245,7,251,252,304,262,305,306,307,308,270,309,310,278,311,312,285,313,314,295,8,8,0,8,0,8,8,32,34,34,34,55,10,55,34,315,9,34,55,55,55,81,316,317,55,7,3,3,7,318,319,320,321,15,32,15,15,0,15,0,15,34,322,34,34,34,323,17,323,85,324,325,326,55,319,55,327,7,328,329,3,7,3,85,3,16,34,0,17,17,0,323,15,55,330,321,55,7,3,3,7,34,14,17,17,17,32,17,17,315,34,87,34,34,323,34,34,87,331,332,333,7,7,21,7,4,7,7,334,335,7,336,337,3,3,3,7,338,7,339,7,21,7,21,7,21,21,7,21,21,7,21,7,21,55,55,316,55,55,55,340,324,341,331,55,55,55,55,23,53,0,23,0,23,0,23,342,343,317,55,34,319,34,344,55,55,55,55,55,345,25,345,7,3,7,3,24,55,0,25,25,0,34,346,347,348,321,349,34,34,345,23,7,3,3,7,55,22,25,25,25,53,55,55,55,345,55,55,4,4,4,0,4,0,4,15,4,15,15,4,4,4,35,350,6,6,2,5,5,2,351,352,353,3,354,3,3,355,0,1,1,0,356,357,4,4,4,5,4,4,4,0,4,0,5,4,23,23,4,5,56,1,5,1,358,4,4,5,56,5,6,5,5,359,3,3,5,5,0,0,2,5,2,0,4,4,0,7,0,0,4,1,360,355,1,2,5,5,2,4,4,0,3,3,0,4,28,4,4,4,4,7,28,4,76,361,76,362,363,364,6,6,5,2,4,5,4,365,56,4,0,56,6,366,4,367,355,4,3,361,16,368,76,4,369,5,4,0,4,370,35,371,6,3,362,56,21,24,4,0,6,24,27,4,0,372,35,6,3,102,4,4,4,0,4,0,4,17,4,4,373,37,374,37,375,37,2,5,5,2,376,3,3,377,1,0,0,1,378,379,4,4,4,0,4,0,4,25,1,5,1,5,1,380,5,381,4,4,5,5,5,58,382,3,3,5,5,2,0,5,0,0,2,26,4,26,4,4,4,0,4,0,7,0,4,4,4,4,7,4,26,1,383,1,377,384,78,2,5,2,5,78,385,386,387,4,4,3,0,0,3,78,388,373,1,2,5,4,5,4,389,92,0,4,58,390,391,4,392,4,377,4,0,375,1,1,0,4,0,4,0,393,78,14,1,96,4,0,96,37,4,394,4,5,3,385,4,0,395,37,396,397,97,21,5,2,2,0,4,0,4,0,58,24,22,2,5,4,0,398,37,22,100,58,29,4,0,4,0,3,0,3,388,0,4,399,37,102,2,1,0,5,5,4,50,2,400,67,2,2,2,401,67,2,2,1,1,67,167,96,96,254,315,1,1,67,402,67,403,67,67,87,87,404,401,405,406,407,5,92,1,5,5,1,1,3,3,1,1,2,2,408,5,97,5,81,81,409,81,316,2,2,41,41,41,402,5,3,5,3,81,410,255,317,92,5,411,5,5,2,2,43,403,1,5,1,5,5,6,5,5,1,5,1,1,5,412,5,2,2,256,2,1,5,3,5,5,60,168,4,0,4,0,200,7,257,81,7,1,2,1,2,39,39,2,1,2,1,5,5,5,5,6,413,414,6,415,81,4,0,0,4,5,41,61,5,5,5,39,5,416,5,6,63,5,7,7,41,41,81,417,8,418,1,2,404,1,2,5,44,81,419,5,5,64,169,4,0,6,0,4,6,4,0,258,318,6,390,1,2,1,2,42,6,2,1,6,1,2,6,1,5,6,6,5,6,6,3,3,3,6,420,421,5,5,6,422,259,319,4,5,4,0,4,0,5,0,5,5,43,401,43,5,5,5,5,5,423,5,424,3,5,3,5,3,44,5,2,1,2,1,6,66,405,5,5,5,4,0,0,4,1,66,2,2,2,44,1,2,1,1,2,414,3,3,425,5,5,260,320,366,391,44,66,44,44,44,406,407,5,5,426,427,4,0,0,4,5,45,65,5,5,5,3,3,428,5,6,67,5,261,321,5,5,5,6,46,5,2,6,5,429,5,415,3,6,426,430,1,2,5,414,5,5,431,262,48,410,3,417,422,427,0,72,34,13,4,32,0,4,13,33,63,5,2,40,432,13,433,434,4,5,4,0,4,0,5,0,82,82,5,40,1,3,1,3,40,40,5,5,63,5,1,2,2,1,5,6,435,5,5,436,437,5,82,438,2,83,39,5,63,41,48,85,48,87,46,439,6,4,0,0,4,6,46,2,5,5,2,6,48,6,6,7,7,46,87,46,46,6,46,6,440,6,6,439,441,6,442,3,1,86,86,4,0,4,0,47,47,1,3,1,3,2,5,2,5,86,86,1,3,1,3,48,441,6,87,46,441,443,4,0,0,4,444,48,87,2,5,5,2,445,46,46,441,47,7,7,48,48,446,447,84,47,49,6,443,13,448,3,1,449,4,0,6,0,4,6,4,0,84,84,1,3,1,3,49,84,49,49,49,6,2,5,5,2,1,6,3,3,6,1,1,6,6,6,6,84,6,450,5,5,451,452,13,5,453,5,454,455,1,3,456,48,1,1,1,6,1,457,48,1,1,3,3,102,102,3,3,438,417,6,442,449,6,48,48,458,459,0,15,4,96,460,461,375,85,462,36,0,4,15,96,463,464,6,65,1,1,1,1,0,265,323,96,96,6,465,401,466,467,87,87,468,87,1,1,469,1,470,471,5,472,5,473,324,65,474,3,475,15,1,476,65,2,5,477,89,44,1,5,1,2,65,1,42,42,478,91,479,15,401,476,65,5,480,481,482,85,44,2,65,1,1,42,2,65,466,65,5,65,483,484,4,0,0,4,1,5,45,65,5,5,1,5,5,5,3,3,485,2,5,1,1,1,5,2,65,5,269,327,5,5,45,5,45,466,5,5,5,65,49,46,3,46] cert13_cfg cert13_l5 cert13_d5_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d6_1 : List (List Nat) := [[sig6,sig3,sig2,sig0,sig4,sig1,sig16],[sig3,sig2,sig0,sig10,sig4,sig1,sig16],[sig3,sig2,sig0,sig10,sig4,sig1],[sig3,sig2,sig0,sig10,sig1,sig16],[sig3,sig2,sig0,sig10,sig1],[sig61,sig3,sig2,sig0,sig4,sig1,sig16],[sig26,sig3,sig2,sig0,sig1,sig16],[sig15,9838301035402668714,sig3,sig2,sig0,sig4,sig1],[sig15,sig3,sig2,sig0,sig105,sig4,sig1],[sig3,sig2,sig0,sig105,sig4,sig1],[sig15,sig3,sig45,sig2,sig0,sig4,sig1],[sig3,sig45,sig2,sig0,sig4,sig1],[sig13,sig15,sig3,sig2,sig0,sig4,sig1],[sig15,sig3,sig2,sig0,sig4,sig1,sig20],[sig6,sig15,sig3,sig2,sig0,sig4,sig1],[sig13,sig103,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig14,sig0,sig4,sig1],[sig13,sig3,sig14,sig0,sig4,sig1],[sig3,sig2,sig14,sig0,sig4,sig1],[sig3,sig14,sig0,sig4,sig1],[sig13,sig3,sig38,sig0,sig4,sig1],[1080863910820577280,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig0,sig4,sig1,sig36],[sig3,sig2,sig0,sig4,sig1,sig36],[16492674420480,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig0,sig42,sig4,sig1],[sig3,sig2,sig0,sig42,sig4,sig1],[sig6,sig13,sig3,sig2,sig0,sig1],[sig22,sig3,sig2,sig0,sig4,sig1,sig20],[sig22,sig2,sig0,sig4,sig1,sig20],[sig22,sig2,sig0,sig4,sig1],[sig79,sig2,sig0,sig4,sig1,sig20],[sig49,sig3,sig2,sig0,sig4,sig1,sig20],[sig49,sig3,sig2,sig0,sig4,sig1],[sig23,sig3,sig2,sig4,sig1,sig20],[sig3,sig2,sig0,sig29,sig4,sig1,sig20],[sig6,sig3,sig2,sig0,sig4,sig1,sig20],[sig3,sig2,sig0,sig44,sig4,sig1,sig20],[sig3,sig2,sig0,sig44,sig4,sig1],[sig23,sig152,sig3,sig2,sig0,sig4,sig1],[sig23,sig3,sig2,sig8,sig0,sig4,sig1],[sig23,sig3,sig8,sig0,sig4,sig1],[sig3,sig2,sig8,sig0,sig4,sig1],[sig3,sig8,sig0,sig4,sig1],[sig23,sig3,sig48,sig0,sig4,sig1],[sig23,sig3,sig2,sig50,sig0,sig4,sig1],[sig3,sig2,sig50,sig0,sig4,sig1],[sig6,sig23,sig3,sig2,sig0,sig4,sig1],[48038393173158570,sig3,sig2,sig0,sig29,sig4,sig1],[sig3,sig2,sig0,sig29,sig4,sig94,sig1],[sig3,sig2,sig0,sig4,sig94,sig1],[sig3,sig2,sig0,sig29,sig4,sig92,sig1],[sig3,sig2,sig0,sig4,sig92,sig1],[sig6,sig3,sig2,sig0,sig29,sig1],[186916976765440,sig6,sig3,sig2,sig0,sig4,sig1],[sig6,sig120,sig3,sig2,sig0,sig4,sig1],[sig6,sig3,sig2,sig7,sig0,sig4,sig1],[sig6,sig3,sig7,sig0,sig4,sig1],[sig3,sig2,sig7,sig0,sig4,sig1],[sig3,sig7,sig0,sig4,sig1],[sig61,sig6,sig3,sig2,sig0,sig4,sig1],[sig6,sig3,sig18,sig0,sig4,sig1],[sig6,sig3,sig2,sig0,sig65,sig4,sig1],[sig3,sig2,sig0,sig65,sig4,sig1],[16492674420480,sig6,sig3,sig2,sig0,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l6_1 : LevelN true cert13_T 6 cert13_d6_1 := levelStep_fast (nl := 589) (nx := cert13_d5_blocks) [486,1,1,3,48,1,270,487,3,48,328,3,85,445,85,46,4,0,4,0,202,7,85,85,488,7,329,1,46,1,6,46,46,46,46,46,46,2,5,2,5,489,85,85,474,490,491,445,48,3,1,1,3,46,85,487,85,460,492,463,493,46,494,46,46,46,467,46,467,495,496,497,480,498,483,85,49,3,46,46,46,46,46,46,499,500,172,501,502,503,504,505,368,506,393,507,46,46,46,46,46,46,46,46,46,46,46,46,508,509,510,511,512,513,477,514,515,478,46,46,46,85,486,46,47,3,445,85,48,85,85,85,46,46,461,516,464,517,49,518,49,49,49,468,49,468,87,519,520,521,481,522,484,49,49,0,4,6,1,96,96,6,5,2,523,17,400,401,1,6,1,44,4,5,4,0,4,0,5,0,272,330,5,43,1,5,1,43,5,5,5,6,5,5,524,3,3,5,5,1,1,2,5,2,1,3,6,6,48,273,87,1,87,4,0,4,0,204,7,274,87,7,1,87,48,87,48,48,1,2,5,5,2,6,6,1,3,3,1,48,87,48,48,48,48,87,525,526,527,6,6,5,528,5,6,529,1,530,6,3,525,331,402,41,2,5,44,531,17,403,401,1,6,44,47,87,1,6,3,48,278,87,0,4,5,532,533,54,2,3,3,2,5,21,5,5,41,1,334,5,61,41,41,3,2,2,3,5,534,5,532,5,41,1,5,5,5,61,5,535,5,536,61,5,7,83,537,7,335,5,61,61,41,5,5,5,61,83,538,41,539,129,41,4,0,4,0,61,174,83,83,5,5,41,5,5,61,41,41,61,41,41,41,83,41,469,41,529,1,3,3,1,41,2,2,1,41,1,2,6,472,540,6,83,541,542,543,544,545,61,61,5,5,175,61,83,83,83,83,83,83,370,546,395,547,41,5,5,61,61,61,61,41,41,61,548,549,550,551,61,5,61,5,61,5,61,5,83,83,83,83,552,83,5,553,5,533,5,41,61,5,5,5,39,5,554,5,555,62,5,7,80,556,7,337,5,41,41,41,5,5,5,62,80,557,4,0,0,4,1,5,558,559,5,5,1,1,5,5,5,70,5,6,68,5,7,7,560,91,5,5,6,6,535,554,5,5,6,338,561,3,2,90,90,371,396,4,0,4,0,408,69,470,530,1,472,1,562,5,5,2,3,2,3,90,90,2,3,2,3,5,5,4,5,0,0,0,5,4,4,1,5,563,564,5,5,1,1,5,5,5,68,5,69,7,7,5,70,5,5,536,555,69,5,5,21,565,339,3,2,566,71,176,4,0,6,0,4,6,4,0,88,88,6,397,1,567,1,6,568,88,471,6,2,3,2,3,5,5,2,6,3,3,6,2,2,5,5,6,6,88,6,70,2,2,2,6,21,21,41,569,570,41,41,2,571,70,2,3,3,102,102,538,541,552,417,557,3,3,6,561,566,6,70,178,410,70,572,573,70,70,0,5,4,23,100,56,279,574,23,5,0,5,56,575,5,5,576,5,56,5,5,5,5,577,578,5,5,579,56,5,56,4,4,4,4,4,4,4,4,4,4,4,4,4,580,4,4,4,4,56,5,411,5,56,56,581,582,583,452,584,475,585,531,56,5,56,5,56,56,56,5,56,56,5,577,586,587,588,589,23,590,23,5,4,5,59,591,5,5,592,5,59,5,5,5,5,593,5,5,594,24,5,2,5,1,576,592,5,5,5,67,4,0,0,4,5,5,1,5,5,1,450,3,3,595,1,2,2,1,43,131,283,344,5,5,596,43,476,43,67,67,5,597,5,5,2,2,2,2,0,284,345,100,5,577,5,5,2,2,586,26,71,68,598,43,5,2,2,3,5,2,285,588,28,599,3,70,279,23,286,578,593,3,5,5,68,4,7,4,0,4,0,7,0,206,7,287,89,7,412,68,1,600,1,450,601,89,2,5,2,5,5,5,68,68,5,5,3,2,2,3,89,599,0,4,5,602,603,58,2,5,5,5,5,45,1,597,65,604,91,5,605,5,602,5,45,1,5,5,5,606,5,607,5,6,65,5,289,346,608,609,5,5,5,6,45,610,133,45,4,0,4,0,65,179,290,347,5,5,45,5,5,65,45,611,45,455,6,65,45,6,1,5,5,1,612,613,614,3,615,3,3,454,2,1,1,2,65,597,65,65,616,617,618,619,65,65,5,5,180,65,208,291,620,621,622,348,6,623,398,6,45,5,5,65,624,625,626,627,628,629,6,65,45,6,65,5,65,5,6,5,65,5,6,630,631,6,5,632,5,603,5,45,65,5,5,5,633,5,634,5,6,66,5,292,349,5,5,5,6,607,634,3,5,5,70,293,4,0,4,0,70,181,209,7,294,91,7,1,635,1,454,91,456,2,5,5,2,5,5,2,3,3,2,5,5,70,70,6,6,69,636,45,631,48,6,3,70,295,0,4,6,102,6,6,46,6,637,1,46,3,3,46,85,85,4,0,4,0,46,638,46,46,46,85,6,6,46,6,46,6,2,5,2,5,639,640,46,46,46,1,48,1,46,85,637,46,3,3,1,46,1,3,641,26,6,5,6,642,2,3,68,5,68,89,89,4,5,4,0,4,0,5,0,5,68,643,89,1,5,1,644,68,5,5,5,5,6,68,5,5,68,2,5,2,89,642,5,3,3,2,5,2,3,46,645,646,46,46,3,3,0,3,3,6,102,637,6,6,647,642,6,6,648,3,3,0,649,48,388,77,28,4,650,651,7,0,4,28,652,653,6,3,102,48,444,48,1,296,87,457,48,48,3,6,48,3,650,654,655,652,48,48,1,656,657,658,659,645,87,87,87,210,7,297,87,7,87,660,48,87,87,569,661,662,645,87,87,87,48,663,136,48,4,0,4,0,87,87,48,444,48,430,48,664,48,87,48,87,48,48,48,486,48,48,87,2,5,5,2,48,1,1,6,48,1,3,48,3,3,1,665,666,667,668,669,670,671,672,184,673,87,87,87,87,87,87,372,674,399,675,676,677,678,679,87,87,48,87,48,48,87,87,87,87,87,87,87,87,680,681,598,682,683,636,87,87,87,87,1,87,487,86,444,48,7,651,684,685,653,87,48,87,686,687,688,689,646,46,46,84,47,48,48,211,7,299,84,7,48,48,48,48,48,48,84,570,690,691,646,84,84,84,657,687,70,5,2,300,571,70,3,6,70,3,70,5,4,0,4,0,91,91,1,5,1,692,5,5,70,5,5,5,5,70,70,2,2,5,5,2,3,5,3,3,2,2,28,693,694,48,599,90,658,688,5,70,7] cert13_cfg cert13_l5 cert13_d5_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d6 : List (List Nat) := cert13_d6_0 ++ cert13_d6_1
set_option maxRecDepth 16384 in
theorem cert13_l6 : LevelN true cert13_T 6 cert13_d6 := (LevelN_append cert13_l6_0 cert13_l6_1)
set_option maxRecDepth 16384 in
def cert13_d6_blocks := toC16 cert13_d6
set_option maxRecDepth 16384 in
theorem cert13_d6_len : 175 = cert13_d6.length := rfl
set_option maxRecDepth 16384 in
def cert13_d7 : List (List Nat) := [[sig34,sig3,sig2,sig0,sig4,sig1],[sig19,sig3,sig2,sig0,sig4,sig1],[sig5,sig3,sig2,sig0,sig4,sig1],[sig5,sig2,sig0,sig4,sig1],[sig9,sig2,sig0,sig4,sig1],[sig51,sig3,sig2,sig0,sig4,sig1],[sig30,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig17,sig4,sig1],[sig21,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig16],[sig15,sig3,sig2,sig0,sig4,sig1],[sig13,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig4,sig1,sig20],[sig23,sig3,sig2,sig0,sig4,sig1],[sig3,sig2,sig0,sig29,sig4,sig1],[sig6,sig3,sig2,sig0,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l7 : LevelN true cert13_T 7 cert13_d7 := levelStep_fast (nl := 175) (nx := cert13_d6_blocks) (decHints [[0,3,1,2,4,6,5,32,65,53,48,15,46,28,70,58],[67,23,56,37,13,85,17,21,43,25,26,68,52,35,8,63],[87,41,89,45,31,34,78,81,208,250,91,269,73,75,55,76],[181,184,187,196,200,237,240,110,111,112,113,114,115,120,121,122],[123,124,125,126,127,132,133,134,135,136,137,142,143,144,145,146],[147,148,149,150,151,152,153,157,158,159,160,161,162,166,167,168],[169,170,171,172,173,174,176,177,178,188,189,203,204,205,209,210],[211,215,216,228,229,230,243,251,252,263,106,107,108,109,116,117],[118,119,128,129,130,131,138,139,140,141,154,155,156,163,164,165],[175,179,180,182,183,185,186,190,191,192,193,194,195,197,198,199],[201,202,206,207,212,213,214,217,218,219,220,221,222,223,224,225],[226,227,231,232,233,234,235,236,238,239,241,242,244,245,246,247],[248,249,253,254,255,256,257,258,259,260,261,262,264,265,266,267],[268,270,271,272,273,274,275,276,277,278,279,280]] 979 [4831886583345045536,4705995804995830030,301182889448591118,2075436094570234974,1152108884393794589,5711197852849467856,17587701016462233155,16169313425635206212,2374294505227804722,1124827856209821923,17501939173203966404,4616239718627544944,5210457244877410114,17358162626131919630,4674807745115865252,17798297059307033568,1115502314492368800,16276283729244985628,5498692058820505841,141833653481377289,1806540971248312727,5904748259929356574,15764322369755250177,16249544663666269715,16263047847564120562,3756253829946147841,17587701017047467508,19668351228174357,17493338607753895724,17849128396318176721,5572495882201839089,1027488403144331567,4687757990678184770,4612862514357886785,5443483026155651808,10034856368215407755,5425538979359667503,18143084813336491823,6859561804799065250,13843960733224011333,2518581051789659331,3111826964713038396,1026028189470876430,6871756135615297119,9037422243664532984,11190424507963461167,6860321516255381936,17357493938049512958,18002135892293029142,12902702208665415510,16328700922163052057,17636165736937611796,17345647092503273747,840777927289146176,8570548205041874719,2895286843277770932,9457430269073218686,7896766750262838264,8357192443308437304,12391371181058191275,1018121317496195057,5970686959940582213,10183583776261486579,14793804154336792924,2448849594574681522,6138330804293164219,3297728237704785698,4565339676409092878,12998976175447848377,10950642296336352780,2506243047226342015,15485624568548287251,4376897090346809339,17951098198625226526,16411947434171681777,4570084856781958160,12804844115526225464,3602051899408176829,3416828015582870635,6945552456392177335,1026028186276660916,15799750851173252315,10329272268868139327,17855716906333142582,14687952012240190675,5300461946663920407,15481401413300031270,14615938648502761671,13312890130588964383,18306911548355821534,3452953731970952001,17659732135159915352,18181282299758611539,12740595453538295359,6060139735605281023,16353051364918902288,5916386249696152603,1973686821914259853,15361995616891917595,1516601210214620698,194897167974261005,17987247111975596075,2511313822841282473,4304608911851909947,12876089489702849811,5904765505068135091,3432510577758630625,12051538199242161071,4556301092075447290,12966342587298749]) cert13_cfg cert13_l6 cert13_d6_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def cert13_d7_blocks := toC16 cert13_d7
set_option maxRecDepth 16384 in
theorem cert13_d7_len : 16 = cert13_d7.length := rfl
set_option maxRecDepth 16384 in
def cert13_d8 : List (List Nat) := [[sig3,sig2,sig0,sig4,sig1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_l8 : LevelN true cert13_T 8 cert13_d8 := levelStep_fast (nl := 16) (nx := cert13_d7_blocks) [1,0,106,0,2,0,107,0,108,109,0,3,0,110,111,0,112,0,1,113,1,2,1,3,1,114,1,115,1,116,2,3,2,117,2,118,2,119,120,3,121,3] cert13_cfg cert13_l7 cert13_d7_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert13_L : LowN true cert13_R cert13_T 9 := lowSearch cert13_B cert13_l8 (by decide +kernel)
def cert14_T : Nat := 3684563660526628620
def cert14_R : List Nat := [0,1,2,3,4,5]
def cert14_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,2,6),(3,0,8),(4,2,18),(5,2,34)]
theorem cert14_B : baseOK cert14_T cert14_R cert14_E = true := by decide +kernel
def cert14_Z : List SliceD := [(1085102592571150095,9,[0,1,3,4,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert14_s0 : SliceProp true cert14_R cert14_T (1085102592571150095,9,[0,1,3,4,5],false) := mkSlice (w := 0) cert14_B cert13_B cert13_L (by decide +kernel)
theorem cert14_Z_ok : ∀ s ∈ cert14_Z, SliceProp true cert14_R cert14_T s := by
  intro s hs; simp only [cert14_Z, List.mem_cons, List.not_mem_nil, or_false] at hs
  subst s; exact cert14_s0
def cert14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def cert14_t : Tabs := (cert14_C.map (mkCut true cert14_Z),[],[[]],[3,10,15,25,27,29,37,49,53,56,60],[7,14,17,19,21,24,26,28,33,48,52])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert14_tp : TabsP true cert14_R cert14_T cert14_t := mkTabsP (cutsGood cert14_Z_ok (by decide +kernel)) (by decide +kernel)
def cert14_C16 := toC16 cert14_t.cuts
def cert14_K16 := toC16 (cert14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert14_cfg : DagCfg true cert14_R cert14_T cert14_E cert14_t 1 1 2047 11 11 1298708349570020393652962442872833 2658455991569831745807614120560689151 cert14_C16 cert14_K16 := mkDagCfg cert14_B cert14_tp (by decide +kernel)
def cert14_d0 : List (List Nat) := []
theorem cert14_l0 : LevelN true cert14_T 0 cert14_d0 := LevelN_nil true cert14_T 0
def cert14_d1 : List (List Nat) := []
theorem cert14_l1 : LevelN true cert14_T 1 cert14_d1 := LevelN_nil true cert14_T 1
def cert14_d2 : List (List Nat) := []
theorem cert14_l2 : LevelN true cert14_T 2 cert14_d2 := LevelN_nil true cert14_T 2
def cert14_d3 : List (List Nat) := []
theorem cert14_l3 : LevelN true cert14_T 3 cert14_d3 := LevelN_nil true cert14_T 3
def cert14_d4 : List (List Nat) := []
theorem cert14_l4 : LevelN true cert14_T 4 cert14_d4 := LevelN_nil true cert14_T 4
def cert14_d5 : List (List Nat) := []
theorem cert14_l5 : LevelN true cert14_T 5 cert14_d5 := LevelN_nil true cert14_T 5
def cert14_d6 : List (List Nat) := []
theorem cert14_l6 : LevelN true cert14_T 6 cert14_d6 := LevelN_nil true cert14_T 6
def cert14_d7 : List (List Nat) := []
theorem cert14_l7 : LevelN true cert14_T 7 cert14_d7 := LevelN_nil true cert14_T 7
def cert14_d8 : List (List Nat) := []
theorem cert14_l8 : LevelN true cert14_T 8 cert14_d8 := LevelN_nil true cert14_T 8
set_option maxRecDepth 16384 in
def cert14_d8_blocks := toC16 cert14_d8
set_option maxRecDepth 16384 in
theorem cert14_d8_len : 0 = cert14_d8.length := rfl
set_option maxRecDepth 16384 in
def cert14_d9 : List (List Nat) := [[sig3,sig2,sig0,sig4,sig1,18446744069414584320]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert14_l9 : LevelN true cert14_T 9 cert14_d9 := levelStep_fast (nl := 0) (nx := cert14_d8_blocks) (decHints [[0]] 2 [298976]) cert14_cfg cert14_l8 cert14_d8_len rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem cert14_L : LowN true cert14_R cert14_T 10 := lowSearch cert14_B cert14_l9 (by decide +kernel)

def targetCircuit : Circuit := ⟨[⟨.and, [0,3]⟩, ⟨.or, [1,3]⟩, ⟨.or, [2,4]⟩, ⟨.and, [1,5]⟩, ⟨.or, [5,6]⟩, ⟨.and, [0,8]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.or, [7,11]⟩, ⟨.or, [10,12]⟩, ⟨.and, [14,15]⟩, ⟨.and, [13,16]⟩], 17⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem targetUpper :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf 3684563660526628620) 12 :=
  ⟨targetCircuit, by simp [PEqualNP.MetaComplexity.FanInTwo, targetCircuit],
    by decide +kernel, by decide +kernel⟩
theorem targetLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf 3684563660526628620) t) :
    12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := 3684563660526628620) (Tp := cert14_T) (V := 12) (p0 := 2) (p1 := 6) (p2 := 15) (p3 := 47) (by decide +kernel) (by decide +kernel) cert14_B cert14_L h hlt

end PEqualNP.Outside.V_meta_127047__k12

theorem PEqualNP.Outside.V_meta_127047__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563660526628620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3684563660526628620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127047__k12.targetUpper, PEqualNP.Outside.V_meta_127047__k12.targetLower⟩
