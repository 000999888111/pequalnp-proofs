import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127801__k13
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
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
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
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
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
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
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
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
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
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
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
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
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
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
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
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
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
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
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
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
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
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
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
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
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
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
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
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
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
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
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
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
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
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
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
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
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
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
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
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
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
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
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
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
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
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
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
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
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
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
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
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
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
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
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
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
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
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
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
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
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
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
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
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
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
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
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
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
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
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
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
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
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
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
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
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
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
              | nil => intro _; exact List.nodup_nil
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
      · simp only [hkwu, ite_true] at hi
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
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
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
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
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
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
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
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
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
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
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
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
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
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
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
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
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
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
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
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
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
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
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
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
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
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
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
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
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
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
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
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 12297829382473034410
def w1 : Nat := 18374966859414961920
def w2 : Nat := 17361641481138401520
def w3 : Nat := 18446462603027742720
def w4 : Nat := 14757395258967641292
def w5 : Nat := 18446744069414584320
def w6 : Nat := 18229723555195321596
def w7 : Nat := 18442521884633399280
def w8 : Nat := 47851476196393130
def w9 : Nat := 18442240478376099840
def w10 : Nat := 18446744072850558156
def w11 : Nat := 6076574518398440532
def w12 : Nat := 18442505391958978800
def w13 : Nat := 12153149036796881064
def w14 : Nat := 1080880403494997760
def w15 : Nat := 3435973836
def w16 : Nat := 12249977906276641280
def w17 : Nat := 18374686483949813760
def w18 : Nat := 1085086035472220160
def w19 : Nat := 71776119077928960
def w20 : Nat := 18446639212082995360
def w21 : Nat := 723401728380766730
def w22 : Nat := 12297818344407081120
def w23 : Nat := 18085043209519168250
def w24 : Nat := 18446727516610621680
def w25 : Nat := 11574427654092267680
def w26 : Nat := 17361376567555522560
def w27 : Nat := 18446742978492890880
def w28 : Nat := 67555025218437360
def w29 : Nat := 12295014589755599520
def w30 : Nat := 5787213827046133840
def w31 : Nat := 281406257299440
def w32 : Nat := 187647121205930
def w33 : Nat := 18397204482091909120
def w34 : Nat := 3674993371882992384
def w35 : Nat := 868082074056920076
def w36 : Nat := 12322036599842974464
def w37 : Nat := 6147507294877799760
def w38 : Nat := 18422818335611355050
def w39 : Nat := 6124988953138320640
def w40 : Nat := 6148820867675914240
def w41 : Nat := 18158790778715962368
def w42 : Nat := 264913582878960
def w43 : Nat := 18397485201154441040
def w44 : Nat := 18445055228143861760
def w45 : Nat := 18082228416801733360
def w46 : Nat := 18398330381999013888
def w47 : Nat := 17365863605790044400
def w48 : Nat := 280719062531920
def w49 : Nat := 3472328296227680304
def w50 : Nat := 12297641735351828480
def w51 : Nat := 18445336677350834170
def w52 : Nat := 17364456273855836410
def w53 : Nat := 11577242403860029600
def w54 : Nat := 18379188984066604800
def w55 : Nat := 12295108391841366000
def w56 : Nat := 2814792717434890
def w57 : Nat := 144680345676153346
def w58 : Nat := 9847833801217706154
def w59 : Nat := 17577817561837401072
def w60 : Nat := 18398611118241414996
def w61 : Nat := 71777149870080240
def w62 : Nat := 18446463333172183210
def w63 : Nat := 18442520853841248000
def w64 : Nat := 2459565876494606882
def w65 : Nat := 18377781652132396810
def w66 : Nat := 216176080698999552
def w67 : Nat := 18432388630850633676
def w68 : Nat := 12297829339523361440
def w69 : Nat := 730144440490
def w70 : Nat := 67835400683585520
def w71 : Nat := 70932776479359228
def w72 : Nat := 17940362863843014904
def w73 : Nat := 12442509728149187756
def w74 : Nat := 18374403900871474942
def w75 : Nat := 13522827173100698538
def w76 : Nat := 12321754755499010730
def w77 : Nat := 17216961135462248174
def w78 : Nat := 12321848583354580992
def w79 : Nat := 12369980804383309824
def w80 : Nat := 17294086455919964160
def w81 : Nat := 18446744009285042160
def w82 : Nat := 12297828652328593920
def w83 : Nat := 18374966855136706560
def w84 : Nat := 18445242875265067690
def w85 : Nat := 18014674465325120250
def w86 : Nat := 17339139675023015850
def w87 : Nat := 12317532931495078640
def w88 : Nat := 4222124651642880
def w89 : Nat := 17506321826814554866
def w90 : Nat := 13889313184910721216
def w91 : Nat := 12369888076039367594
def w92 : Nat := 12153711995340368042
def w93 : Nat := 17721934948970067440
def w94 : Nat := 14916149568230969088
def w95 : Nat := 47851433246720160
def w96 : Nat := 18374967589559402410
def w97 : Nat := 1085102528146640640
def w98 : Nat := 14699973487531969536
def w99 : Nat := 12295091899166945520
def w100 : Nat := 6849787018337015040
def w101 : Nat := 17294087486712115440
def w102 : Nat := 6147501797319659600
def w103 : Nat := 70369817935872250
def w104 : Nat := 1083695196212432650
def w105 : Nat := 18422537230001766400
def w106 : Nat := 17723336826295808240
def w107 : Nat := 9838263505978427528
def w108 : Nat := 17651002172490708212
def w109 : Nat := 17072280789786094828
def w110 : Nat := 18154010102157279232
def w111 : Nat := 8309268101867795280
def w112 : Nat := 6123863036051346684
def w113 : Nat := 6293499005738876928
def w114 : Nat := 13902824189954408688
def w115 : Nat := 18216212550151634124
def w116 : Nat := 9570295239278626
def w117 : Nat := 18446473641093696010
def w118 : Nat := 11038065953290
def w119 : Nat := 18374967890207113200
def w120 : Nat := 18398611856975790080
def w121 : Nat := 17361652519204354810
def w122 : Nat := 3526372316402430192
def w123 : Nat := 18397485196870942720
def w124 : Nat := 4283498320
def w125 : Nat := 4293984240
def w126 : Nat := 70644695842880250
def w127 : Nat := 5836471947981967440
def w128 : Nat := 18445320141726740720
def w129 : Nat := 68962400102318320
def w130 : Nat := 1082287778378878720
def w131 : Nat := 6869413300897386240
def w132 : Nat := 11577242446809702570
def w133 : Nat := 12299049110235709440
def w134 : Nat := 6004142729612951552
def w135 : Nat := 17940089119807373312
def w136 : Nat := 6124614019673161728
def w137 : Nat := 6269106340270987008
def w138 : Nat := 18374123533996261376
def w139 : Nat := 18301784464964780032
def w140 : Nat := 18154287110368066544
def w141 : Nat := 1012762419733073422
def w142 : Nat := 18014673391583296000
def w143 : Nat := 17654379923751630080
def w144 : Nat := 15914838024376868060
def w145 : Nat := 12610271374108307200
def w146 : Nat := 14973571339666640844
def w147 : Nat := 18446743665687658400
def w148 : Nat := 18422818292661682080
def w149 : Nat := 71776806272696480
def w150 : Nat := 18443912766842859760
def w151 : Nat := 17316604797659443280
def w152 : Nat := 12297652773417781770
def w153 : Nat := 6148909172203540560
def w154 : Nat := 49539591615335628
def w155 : Nat := 18445335603609009920
def w156 : Nat := 18424224980350795520
def w157 : Nat := 18397292786619535440
def w158 : Nat := 1083959766197927850
def w159 : Nat := 18086439546337095920
def w160 : Nat := 17721757996317431040
def w161 : Nat := 18443929259517280240
def w162 : Nat := 17678299799219466240
def w163 : Nat := 6193857894752256240
def w164 : Nat := 17294102948594384640
def w165 : Nat := 18445331179792694010
def w166 : Nat := 18084767257870336000
def w167 : Nat := 18398892232440938240
def w168 : Nat := 12659524727630441130
def w169 : Nat := 15046755950319947984
def w170 : Nat := 3617008641903833650
def w171 : Nat := 12294826985584066560
def w172 : Nat := 6151635617443676160
def w173 : Nat := 18398423101753021524
def w174 : Nat := 18157371240484696304
def w175 : Nat := 17316340571271331840
def w176 : Nat := 6003389907745133392
def w177 : Nat := 12369699329406533632
def w178 : Nat := 6292936055785324544
def w179 : Nat := 5832250510525092080
def w180 : Nat := 17149969068787297792
def w181 : Nat := 15924971278159633664
def w182 : Nat := 12176793295623334140
def w183 : Nat := 18398787778836275200
def w184 : Nat := 18429010879589711808
def w185 : Nat := 18398876083363901520
def w186 : Nat := 6872299862518354000
def w187 : Nat := 18446463290222510240
def w188 : Nat := 18401426606743552000
def w189 : Nat := 45300909867069680
def w190 : Nat := 18420003542893920160
def w191 : Nat := 18422817605466914560
def w192 : Nat := 18446463633819894000
def w193 : Nat := 45036683478958240
def w194 : Nat := 47850746051952640
def w195 : Nat := 723578337436019370
def w196 : Nat := 11574438692158220970
def w197 : Nat := 18085032171453214960
def w198 : Nat := 176609055252640
def w199 : Nat := 17361464872083148880
def w200 : Nat := 12252792698994076170
def w201 : Nat := 17361640450346250240
def w202 : Nat := 1030792151280
def w203 : Nat := 18389041707765399552
def w204 : Nat := 17348130476094714048
def w205 : Nat := 57421771435671756
def w206 : Nat := 14754017507706719424
def w207 : Nat := 3688504376926679856
def w208 : Nat := 18436892298341829836
def w209 : Nat := 39407101470887116
def w210 : Nat := 18445336676491906248
def w211 : Nat := 18445336673915122482
def w212 : Nat := 18442521880339415040
def w213 : Nat := 18446744072277895850
def w214 : Nat := 4293980400
def w215 : Nat := 14717988160923552832
def w216 : Nat := 3679497040230888208
def w217 : Nat := 6147413492792033280
def w218 : Nat := 17298308580571607040
def w219 : Nat := 49258851080274090
def w220 : Nat := 724809103264647690
def w221 : Nat := 17365598692207165440
def w222 : Nat := 18378908608601456640
def w223 : Nat := 12321567108377804800
def w224 : Nat := 12731870419501494448
def w225 : Nat := 5497853135693827148
def w226 : Nat := 14468034567615334600
def w227 : Nat := 16927600444109941482
def w228 : Nat := 3038287259199220266
def w229 : Nat := 4919131752989213764
def w230 : Nat := 191968863329059498
def w231 : Nat := 12297266423929547432
def w232 : Nat := 18445899635894321148
def w233 : Nat := 18384537154654240546
def w234 : Nat := 12288259087233755784
def w235 : Nat := 1084258154755919628
def w236 : Nat := 18109238332261199952
def w237 : Nat := 18154275015740158192
def w238 : Nat := 6076759957906455804
def w239 : Nat := 1081989810727682048
def w240 : Nat := 12442319873414791168
def w241 : Nat := 506373483220369408
def w242 : Nat := 18370463191067066096
def w243 : Nat := 1075813776603614958
def w244 : Nat := 16208139425533583598
def w245 : Nat := 18298404497500732912
def w246 : Nat := 17447774138291909154
def w247 : Nat := 3396328892856938274
def w248 : Nat := 17005851681654631424
def w249 : Nat := 12943542831852598176
def w250 : Nat := 14482108531202509050
def w251 : Nat := 4254277713131092746
def w252 : Nat := 15852912584593300480
def w253 : Nat := 17279449533789302732
def w254 : Nat := 1012199461189586444
def w255 : Nat := 13416428008381659696
def w256 : Nat := 940140767623253260
def w257 : Nat := 8444378152304670000
def w258 : Nat := 12152963597288865792
def w259 : Nat := 6076481798644432896
def w260 : Nat := 18302908165848628736
def w261 : Nat := 18230849472282295552
def w262 : Nat := 12144141700101089416
def w263 : Nat := 6072070850050544708
def w264 : Nat := 6845575888801652480
def w265 : Nat := 14902075604643794638
def w266 : Nat := 17207390840222969548
def w267 : Nat := 15982393049595305420
def w268 : Nat := 18062524867779689130
def w269 : Nat := 768438411859724970
def w270 : Nat := 12658122850304700330
def w271 : Nat := 18433514547937607632
def w272 : Nat := 3038276221133266976
def w273 : Nat := 18413248006012338048
def w274 : Nat := 2459563668881416224
def w275 : Nat := 3689327842416599072
def w276 : Nat := 17319419590376878170
def w277 : Nat := 18398612587120230570
def w278 : Nat := 38281180957114504
def w279 : Nat := 17361475910149102170
def w280 : Nat := 9838263471618689152
def w281 : Nat := 2459565867904672288
def w282 : Nat := 3689345503322124336
def w283 : Nat := 1085103558938791920
def w284 : Nat := 9261793923088023680
def w285 : Nat := 2315448480772005920
def w286 : Nat := 281062659915680
def w287 : Nat := 6872316011595390720
def w288 : Nat := 11601167776886005920
def w289 : Nat := 18446743021442563850
def w290 : Nat := 280418414821130
def w291 : Nat := 18446462645977415690
def w292 : Nat := 71776162027601930
def w293 : Nat := 18374966902364634890
def w294 : Nat := 17723341293061797120
def w295 : Nat := 792363097690933770
def w296 : Nat := 264956532551930
def w297 : Nat := 17364192047467724970
def w298 : Nat := 2815479912202410
def w299 : Nat := 48115702584504570
def w300 : Nat := 47850789001625610
def w301 : Nat := 1130122761900851370
def w302 : Nat := 45036726428631210
def w303 : Nat := 70369774986199280
def w304 : Nat := 6147694899049332720
def w305 : Nat := 12320160764286075120
def w306 : Nat := 67555068168110330
def w307 : Nat := 187604171532960
def w308 : Nat := 18442334280461866320
def w309 : Nat := 67741985144875770
def w310 : Nat := 186959926438410
def w311 : Nat := 18446650207199275680
def w312 : Nat := 12297641778301501450
def w313 : Nat := 18446649562954181130
def w314 : Nat := 12297642422546596000
def w315 : Nat := 18379172491392184320
def w316 : Nat := 18377782339327164330
def w317 : Nat := 12295013902560832000
def w318 : Nat := 12249977949226314250
def w319 : Nat := 18422817648416587530
def w320 : Nat := 12249978593471408800
def w321 : Nat := 18420003585843593130
def w322 : Nat := 12252792656044403200
def w323 : Nat := 11574427697041940650
def w324 : Nat := 6872211557990727680
def w325 : Nat := 17723071912712929280
def w326 : Nat := 12249978636421081770
def w327 : Nat := 4539697694678990592
def w328 : Nat := 18229445395933298688
def w329 : Nat := 17510262536618963712
def w330 : Nat := 18388477864458649392
def w331 : Nat := 18226345803934399728
def w332 : Nat := 17307597460963651632
def w333 : Nat := 12297829381900372104
def w334 : Nat := 18420003886491303920
def w335 : Nat := 18445899635035524300
def w336 : Nat := 3377754696109260
def w337 : Nat := 18442240478376798890
def w338 : Nat := 18445331178933766344
def w339 : Nat := 18445331176356983346
def w340 : Nat := 3090701416594170
def w341 : Nat := 14757395255531667456
def w342 : Nat := 3689348813882916864
def w343 : Nat := 3095855377350570
def w344 : Nat := 6129211077789963520
def w345 : Nat := 18445071763767955210
def w346 : Nat := 70650193401020410
def w347 : Nat := 3096198974734330
def w348 : Nat := 12295003594639319200
def w349 : Nat := 2863311530
def w350 : Nat := 18376093858833694720
def w351 : Nat := 17362783942439403520
def w352 : Nat := 17721664537829048320
def w353 : Nat := 17654374426193489920
def w354 : Nat := 17316604454062059520
def w355 : Nat := 6147506951280416000
def w356 : Nat := 6126396328022201600
def w357 : Nat := 5788621201930014800
def w358 : Nat := 12659337080509235200
def w359 : Nat := 1152640029898506240
def w360 : Nat := 67818908009165040

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_2 : List (List Nat) := [[w107,w77,w2],[w0,w4,w89],[w0,w4,w169],[w0,w4,w108],[w0,w224,w4],[w0,w109,w2],[w225,w0,w2],[w0,w226,w2],[w170,w0,w2],[w21,w30,w4],[w4,w227,w2],[w228,w4,w2],[w13,w4,w2],[w11,w4,w2],[w35,w49,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_3 : List (List Nat) := [[w107,w0,w4,w2],[w0,w4,w77,w2],[w64,w0,w4,w2],[w229,w0,w4,w2],[w25,w0,w4,w2],[w0,w4,w2,w23],[w21,w0,w4,w2],[w30,w0,w4,w2],[w0,w90,w4,w2],[w0,w4,w2,w6],[w35,w0,w4,w2],[w49,w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [12734510242861429248,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_4 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 7378697629483820646
def s1_R : List Nat := [0,1]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4]
def s1_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_2 : List (List Nat) := [[w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_x_2 := toC16 s1_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_2 : 1 = s1_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T : Nat := 434041037028460038
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s2_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 2 4 16 17 255 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s3_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,32]
def s3_QM : List Nat := [1,2,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 2 5 32 33 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 3327647950551526958
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,32]
def s4_QM : List Nat := [1,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 2 4 16 17 255 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_2 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_x_2 := toC16 s4_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_2 : 1 = s4_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 170013480133067356
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s5_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (71777214294589695,3,[1,2,0],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false),(12297829382473034410,4,[1,3,2],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,3,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
  · exact s5_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(0,[(1,1,2),(0,0,3)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(1,0,2)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(1,[]),(1,[(1,0,2)]),(1,[(1,1,2)]),(1,[(1,0,2),(1,1,2)]),(1,[(2,1,2)]),(2,[]),(2,[(0,0,2)]),(2,[(2,0,1)]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,6,9],[0,1,5,7,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,64,512]
def s5_QM : List Nat := [1,2,32,128,256,1024,2048,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 18 18 1023 5 10 1024 1100586419201 1125899906842623 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := [[14,0,9,17,19,2,10,12,18,20,15,21,11,22,23,24],[26,8,4,25,27,28,29,31,1,30,7,3,5,6,16,32],[33,34,35,36,37,38,13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_2 : List (List Nat) := [[w29,w41,w6],[w71,w29,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [7]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 2 = s5_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_3 : List (List Nat) := [[w0,w6,w1,w65],[w56,w0,w6,w1],[w8,w21,w6,w1],[w21,w13,w6,w1],[w0,w45,w6,w1],[w29,w0,w6,w1],[w29,w6,w1,w7],[w29,w6,w1],[w37,w6,w1,w7],[w0,w41,w6,w7],[w71,w0,w6,w7],[w230,w2,w6,w1],[w231,w2,w6,w1],[w71,w66,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 12 [79668564357205]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_3 := toC16 s5_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_3 : 14 = s5_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4_0 : List (List Nat) := [[w0,w4,w2,w1,w65],[w56,w0,w4,w2,w1],[w8,w21,w4,w2,w1],[w21,w0,w6,w1],[w21,w0,w4,w1,w7],[w0,w4,w2,w45,w1],[w16,w0,w2,w6,w1],[w0,w4,w2,w52,w1],[w8,w0,w2,w6,w1],[w13,w0,w2,w6,w1],[w57,w0,w2,w6,w1],[w0,w6,w1,w7],[w0,w2,w41,w6,w1],[w0,w2,w6,w1,w232],[w71,w0,w2,w6,w1],[w66,w0,w2,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_0 : LevelN true s5_T 4 s5_d_4_0 := levelStep_fast (nl := 14) (nx := s5_x_3) (decHints s5_P 58 [10835859169866220632,666564219095437746,5239009867041259697,12689936486459218779,14658033347792170681]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4_1 : List (List Nat) := [[w29,w0,w4,w2,w1],[w29,w4,w2,w1,w7],[w29,w4,w2,w1],[w37,w4,w2,w1,w7],[w132,w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4_1 : LevelN true s5_T 4 s5_d_4_1 := levelStep_fast (nl := 14) (nx := s5_x_3) (decHints s5_P 14 [6393512481572237744,23310]) s5_cfg s5_l_3 s5_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_4 : List (List Nat) := (s5_d_4_0 ++ s5_d_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := (LevelN_append s5_l_4_0 s5_l_4_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_4 : 21 = s5_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_5 : List (List Nat) := [[w21,w0,w4,w2,w1],[w16,w0,w4,w2,w1],[w8,w0,w4,w2,w1],[w0,w2,w6,w1],[w0,w4,w2,w1,w7],[w14,w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 21) (nx := s5_x_4) (decHints s5_P 131 [2320623890553745696,1310594770750257438,3522556117746979596,10016422814765073586,13092212851872948740,7257176319967567367,13740729556871812699,8965570761687680204,1156211703659250316,2463472307826766187,16157720157253251500,48]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_5 : 6 = s5_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_6 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 6) (nx := s5_x_5) (decHints s5_P 19 [1202762994874974689,990031950]) s5_cfg s5_l_5 s5_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 1799778463527868666
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s6_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,6,11,12],[0,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,64,2048,4096]
def s6_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 255 4 8 256 16843009 4294967295 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [36832]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_5 := toC16 s6_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_5 : 1 = s6_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7668058320836127338
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2],false) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(14757395258967641292,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s7_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64]
def s7_QM : List Nat := [4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 7 3 3 8 73 511 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [736]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3238137542137097456
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s8_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[2,1,3],false),(18374966859414961920,4,[0,1,2],false),(4919131752989213764,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s8_s_0
  · exact s8_s_1
  · exact s8_s_2
  · exact s8_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[4,10,11,13],[0,3,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [16,1024,2048,8192]
def s8_QM : List Nat := [1,8,256,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 4 4 31 4 5 32 33825 1048575 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 13 [16221441588367065856,7]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_5 := toC16 s8_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_5 : 1 = s8_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 4485090715960753726
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s9_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s9_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32]
def s9_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 3 5 2 4 341 1023 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [480]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2170205185142300190
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s10_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,4],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,16]
def s10_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 3 3 8 73 511 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [736]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 7957419012188434030
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s11_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s11_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64]
def s11_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 3 5 2 4 341 1023 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [480]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 574780672900204538
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s12_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,3,1],false),(1229782938247303441,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,6,7,8,9,10],[0,2,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,64,128,256,512,1024]
def s12_QM : List Nat := [1,4,2048,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 31 6 5 32 34636833 1073741823 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 16 [16154413934593454560,123189]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 502721979333871354
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6,9,10],[2,8,11,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64,512,1024]
def s13_QM : List Nat := [4,256,2048,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 4 4 15 5 4 16 69905 1048575 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0,1,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 15 [16226770852801160160,7713]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 1079191527864536826
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[3,5,6,9,10],[2,8,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [8,32,64,512,1024]
def s14_QM : List Nat := [4,256,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [1504]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 3237011625050123500
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s15_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s15_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[5,6,7,10,13],[1,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [32,64,128,1024,8192]
def s15_QM : List Nat := [2,16,256,4096,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 5 6 64 17043521 1073741823 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [1504]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 170292292230119408
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s16_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (3689348814741910323,6,[3,0,2,4],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s16_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_3 : SliceProp true s16_R s16_T (14757395258967641292,6,[2,0,3,4],false) := mkSlice (w := 2) s16_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_4 : SliceProp true s16_R s16_T (12297829382473034410,6,[3,1,2,4],false) := mkSlice (w := 1) s16_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_5 : SliceProp true s16_R s16_T (6148914691236517205,5,[2,1,3,4],false) := mkSlice (w := 0) s16_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_6 : SliceProp true s16_R s16_T (71777214294589695,5,[1,2,4,0],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false),(3689348814741910323,6,[3,0,2,4],false),(1085102592571150095,6,[0,1,3,4],false),(14757395258967641292,6,[2,0,3,4],false),(12297829382473034410,6,[3,1,2,4],false),(6148914691236517205,5,[2,1,3,4],false),(71777214294589695,5,[1,2,4,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s16_s_0
  · exact s16_s_1
  · exact s16_s_2
  · exact s16_s_3
  · exact s16_s_4
  · exact s16_s_5
  · exact s16_s_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2),(1,3,4)]),(0,[(2,0,2)]),(0,[(1,2,3),(2,0,2)]),(0,[(0,0,3),(1,2,4)]),(0,[(0,0,3),(1,2,4),(1,1,2)]),(0,[(0,0,3)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2),(3,0,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,0,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(1,2,3),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,2,3),(3,0,3)]),(0,[(1,1,2),(1,2,3),(0,0,5)]),(0,[(1,2,3),(3,0,4),(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(2,1,2)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(3,0,4)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(1,[]),(1,[(2,1,2)]),(1,[(0,0,1)]),(1,[(3,0,1)]),(1,[(1,0,2),(0,1,4)]),(1,[(1,0,2),(3,1,4)]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[]),(2,[(1,0,2)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(3,[]),(3,[(3,0,1)]),(3,[(1,0,2)]),(3,[(0,1,2),(1,0,4)]),(3,[(0,1,2)]),(3,[(2,1,2)]),(3,[(1,0,2),(0,1,4)]),(3,[(1,0,2),(3,1,4)]),(3,[(3,0,2)]),(4,[]),(4,[(1,0,2)]),(4,[(1,1,2),(1,0,2)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(4,[(2,0,2)]),(5,[]),(5,[(1,0,2)]),(5,[(1,0,1)]),(5,[(3,0,1)]),(6,[]),(6,[(1,0,1)]),(6,[(0,1,3)]),(6,[(2,1,3)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[5,6,8,11,18,19,20,22,25],[0,1,2,3,16,17,21,23,24,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [32,64,256,2048,262144,524288,1048576,4194304,33554432]
def s16_QM : List Nat := [1,2,4,8,65536,131072,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 65 65 16383 9 14 16384 (ofL [72061992352890881,4503874522055680]) (ofL [1152921504606846975,1152921504606846975,63]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[37,57,51,61,29,39,42,0,21,53,52,25,44,41,7,10],[27,3,40,23,28,22,4,26,55,16,1,32,5,48,9,31],[11,14,66,33,49,58,2,6,19,24,59,38,67,47,35,65],[46,13,68,69,71,54,60,70,45,34,72,73,74,62,63,64],[30,43,36,50,20,8,12,15,17,18,75,76,77,78,79,56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w171,w6,w1,w7,w3],[w172,w6,w1,w7,w3],[w133,w6,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 3 [700648]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 3 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_5 : List (List Nat) := [[w0,w45,w6,w1,w3],[w0,w4,w52,w1,w7,w3],[w8,w0,w6,w1,w7,w3],[w29,w0,w6,w1,w7,w3],[w29,w6,w1,w7,w3],[w56,w0,w6,w1,w7,w3],[w37,w6,w1,w7,w3],[w171,w4,w2,w1,w7,w3],[w172,w4,w2,w1,w7,w3],[w133,w4,w2,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 3) (nx := s16_x_4) (decHints s16_P 67 [4738290369720868181,16830216701500047364,10092052727366130000,3110749021080671624,13455276641207048585,12790425812380332722,46116158138]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_5 := toC16 s16_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_5 : 10 = s16_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_6_0 : List (List Nat) := [[w0,w4,w2,w1,w65,w3],[w21,w0,w4,w1,w7,w3],[w0,w4,w2,w45,w1,w3],[w16,w0,w2,w6,w1,w3],[w35,w16,w0,w2,w1,w3],[w0,w4,w2,w52,w1,w3],[w8,w0,w2,w6,w1,w3],[w8,w35,w0,w2,w1,w3],[w8,w0,w4,w2,w1,w7,w3],[w0,w6,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_0 : LevelN true s16_T 6 s16_d_6_0 := levelStep_fast (nl := 10) (nx := s16_x_5) (decHints s16_P 301 [5062275640332394513,12759262896821616566,12442374509750630271,12304091929056059955,1636689036808168108,12745522640371717390,13527516287828057563,8627524707269948177,24010446662794427,2025560594485962333,4368433198495782204,14140243253178157884,6682580208590933060,13065475486054548816,1156884920790670781,7882535729319710224,8605536801508823405,7362549451337825389,8879721997878229293,4268195948736097659,13890292277372062812,1142515415986715968,14101017573310379469,14249650612034057669,15139624281137153989,9050297469697647025,16999834650201086349,1964644434798414731,12745340378533301131,13744617626460403896,8]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_6_1 : List (List Nat) := [[w29,w0,w4,w2,w1,w7,w3],[w29,w4,w2,w1,w7,w3],[w29,w4,w2,w1,w3],[w56,w0,w4,w2,w1,w7,w3],[w37,w4,w2,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6_1 : LevelN true s16_T 6 s16_d_6_1 := levelStep_fast (nl := 10) (nx := s16_x_5) (decHints s16_P 118 [6330390826322112560,5962783486522336684,795778739715462541,6128004022867652837,13884632702604807691,12882760901653480792,816571348627783856,971663763760155528,1205291428367620626,17089801165028987130,1084852714537282972,14639843167986315956,3417025294]) s16_cfg s16_l_5 s16_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_6 : List (List Nat) := (s16_d_6_0 ++ s16_d_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_6 : LevelN true s16_T 6 s16_d_6 := (LevelN_append s16_l_6_0 s16_l_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_6 := toC16 s16_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_6 : 15 = s16_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_7 : List (List Nat) := [[w21,w0,w4,w2,w1,w3],[w16,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w1,w3],[w0,w2,w6,w1,w3],[w35,w0,w2,w1,w3],[w0,w4,w2,w1,w7,w3],[w14,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 15) (nx := s16_x_6) (decHints s16_P 379 [16213526101393412320,13553326952811467984,2454991821685522914,5833867207668407841,850001377085867535,1350231046918899648,16221139111314330642,16342462535608361472,15330783168686318098,13604461756571502549,13527630335978556347,4711153617562887116,8133797932846338305,1306376086688809329,15044787824255701986,12949756319575652287,4281858575031518915,2189277649207258171,4268247912227384701,7268828421569174748,5603519988962352174,15976750442066362462,1067006442307767743,1953222948480085086,11745663406299013181,1305808673492115215,6587476920074706730,1959593676235276379,13122156526133564221,233630508682491317,3942253921639260208,1394809075042819675,3477732615238394659,17802618513468043744,4752196871843745664,16839490337208119523,2729964126539267]) s16_cfg s16_l_6 s16_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_7 : 7 = s16_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_8 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_8 : LevelN true s16_T 8 s16_d_8 := levelStep_fast (nl := 7) (nx := s16_x_7) (decHints s16_P 32 [8222772201529558628,16673561709519922238,405770652931]) s16_cfg s16_l_7 s16_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_8 := toC16 s16_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_8 : 1 = s16_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 9 := lowSearch s16_B s16_l_8 (by decide +kernel)

def s17_T : Nat := 12442509728149187756
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := []
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,32]
def s17_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 0 0 15 2 4 16 17 255 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_2 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_2 : LevelN true s17_T 2 s17_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_x_2 := toC16 s17_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_2 : 1 = s17_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 3 := lowSearch s17_B s17_l_2 (by decide +kernel)

def s18_T : Nat := 552825289704212396
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1085102592571150095,4,[1,3,0],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (14757395258967641292,3,[3,2,0],true) := mkSlice (w := 2) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[1,3,0],false),(14757395258967641292,3,[3,2,0],true),(71777214294589695,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s18_s_0
  · exact s18_s_1
  · exact s18_s_2
  · exact s18_s_3
  · exact s18_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(1,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(2,[]),(2,[(0,1,2)]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,128,256,512,1024]
def s18_QM : List Nat := [1,2,16,64,2048,4096,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 10 10 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[3,6,8,0,1,9,7,13,10,11,5,4,12,2,14,16],[17,18,19,15,20,21,22,23,24,25,26,27,28,29,30,31],[32,33,34,35,36,37,38,39,40,41,42,43,44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_3 : List (List Nat) := [[w0,w45,w6,w1],[w0,w52,w6,w1],[w13,w72,w6,w1],[w71,w13,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [4]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 4 = s18_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4_0 : List (List Nat) := [[w0,w4,w2,w89,w1],[w0,w4,w2,w1,w233],[w0,w4,w2,w1,w65],[w56,w0,w4,w2,w1],[w8,w21,w4,w2,w1],[w0,w4,w2,w45,w1],[w16,w0,w2,w6,w1],[w35,w16,w0,w2,w1],[w16,w0,w4,w2,w67],[w16,w0,w4,w2,w7],[w0,w4,w2,w52,w1],[w8,w0,w2,w6,w1],[w8,w35,w0,w2,w1],[w8,w0,w4,w2,w67],[w8,w34,w0,w4,w2],[w8,w0,w4,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 4) (nx := s18_x_3) (decHints s18_P 18 [12916773655304082946,816]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4_1 : List (List Nat) := [[w8,w14,w0,w4,w2],[w13,w0,w4,w2,w1],[w13,w4,w2,w1],[w71,w0,w4,w2,w1],[w13,w0,w2,w6,w1],[w13,w2,w6,w1],[w11,w2,w6,w1],[w0,w2,w41,w6,w1],[w71,w0,w2,w6,w1],[w234,w0,w4,w2,w1],[w235,w0,w4,w2,w1],[w58,w0,w4,w2,w1],[w58,w4,w2,w1],[w0,w4,w2,w59,w1],[w29,w0,w4,w2,w1],[w29,w4,w2,w1,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 4) (nx := s18_x_3) (decHints s18_P 43 [4684203905356284929,4759820070254025486,3469215037379453620]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4_2 : List (List Nat) := [[w29,w4,w2,w1],[w37,w4,w2,w1,w7],[w132,w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_2 : LevelN true s18_T 4 s18_d_4_2 := levelStep_fast (nl := 4) (nx := s18_x_3) (decHints s18_P 2 [230]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ (s18_d_4_1 ++ s18_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 (LevelN_append s18_l_4_1 s18_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 35 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_5 : List (List Nat) := [[w64,w0,w4,w2,w1],[w21,w0,w4,w2,w1],[w16,w0,w4,w2,w1],[w8,w0,w4,w2,w1],[w0,w4,w2,w6,w1],[w0,w2,w6,w1],[w35,w0,w2,w1],[w0,w4,w2,w1,w67],[w34,w0,w4,w2,w1],[w0,w4,w2,w1,w7],[w14,w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 35) (nx := s18_x_4) (decHints s18_P 233 [1022407902742253104,8193511181293519362,1162495300572668693,6578410015859873163,8768792286824215915,13452502035583775537,13925167498849533115,72389660023921696,1014454657051787778,336438144639585340,89511774843429134,2167000746945536286,2440989633627777824,13983169006215962912,3293538783224409034,4597838557320577536,1517169924287696183,1014719627994026261,4648214453]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 11 = s18_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_6 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 11) (nx := s18_x_5) (decHints s18_P 26 [4252369033928718384,1707263405923283083,155]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_6 := toC16 s18_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_6 : 1 = s18_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 7 := lowSearch s18_B s18_l_6 (by decide +kernel)

def s19_T : Nat := 2228752873664945902
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s19_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[5,6,9,10],[4,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [32,64,512,1024]
def s19_QM : List Nat := [16,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 4 4 16 4369 65535 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2016]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 7704087667619293930
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s20_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,6,7,11,13],[2,4,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,64,128,2048,8192]
def s20_QM : List Nat := [4,16,1024,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 5 4 16 69905 1048575 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [2272]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 9845019008500271264
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := []
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[5,11],[1,3,4,9,10,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [32,2048]
def s21_QM : List Nat := [2,8,16,512,1024,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 0 0 63 2 6 64 65 4095 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 12465028069888666876
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s22_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[5,6,10,15],[1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [32,64,1024,32768]
def s22_QM : List Nat := [2,256,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 15 4 4 16 4369 65535 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 553095013650463996
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,20,21),(1,0,2),(2,0,4),(3,16,24),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (18374966859414961920,6,[1,0,2,4],false) := mkSlice (w := 8) s23_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (6148914691236517205,5,[1,3,2,4],false) := mkSlice (w := 0) s23_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (1085102592571150095,5,[1,3,4,0],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (71777214294589695,4,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(18446462603027742720,7,[0,1,2,3],false),(3689348814741910323,6,[0,3,2,4],false),(18374966859414961920,6,[1,0,2,4],false),(6148914691236517205,5,[1,3,2,4],false),(12297829382473034410,5,[1,2,3,4],false),(1085102592571150095,5,[1,3,4,0],false),(14757395258967641292,4,[4,3,2,0],true),(71777214294589695,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
  · exact s23_s_3
  · exact s23_s_4
  · exact s23_s_5
  · exact s23_s_6
  · exact s23_s_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,1,2),(1,0,1),(3,2,5)]),(0,[(1,0,1),(3,2,4)]),(0,[(1,0,1),(0,3,4)]),(0,[(2,0,1),(1,2,4)]),(0,[(2,0,1),(1,2,4),(1,1,2)]),(0,[(2,0,1),(2,3,4)]),(0,[(2,0,1)]),(0,[(1,1,2),(2,0,1)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(2,3,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(3,0,3)]),(0,[(1,0,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(2,0,3),(1,2,5)]),(0,[(1,1,2),(0,0,3),(1,2,5)]),(0,[(1,1,2),(0,0,4),(1,0,2)]),(0,[(2,1,2),(1,0,2)]),(0,[(3,1,2),(1,0,2)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(2,0,2),(2,3,4)]),(0,[(2,0,2)]),(0,[(1,1,2),(2,0,2)]),(0,[(1,1,2),(3,0,4),(1,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(3,0,2),(1,1,4)]),(0,[(3,0,2),(2,3,4)]),(0,[(3,0,2)]),(0,[(0,0,3),(3,0,2)]),(0,[(3,0,2),(1,1,2),(3,0,1),(2,3,6)]),(0,[(0,0,3),(1,1,2),(3,0,2)]),(0,[(3,0,2),(1,1,2),(3,0,3)]),(0,[(1,1,2),(3,0,2)]),(0,[(3,0,2),(1,1,2),(3,0,1)]),(0,[(1,1,2),(0,0,4),(3,0,2)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,3),(1,2,4)]),(0,[(1,1,2),(1,2,3),(0,0,5)]),(0,[(2,1,2),(1,2,3),(0,0,5)]),(0,[(0,0,3)]),(0,[(1,1,2),(2,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(2,1,2),(2,0,3)]),(0,[(2,1,2),(3,0,3)]),(0,[(0,0,3),(3,1,3)]),(0,[(0,0,3),(3,2,3)]),(0,[(3,0,3),(1,1,4)]),(0,[(3,0,3),(1,2,4)]),(0,[(1,1,2),(1,2,3),(3,0,5)]),(0,[(2,1,2),(1,2,3),(3,0,5)]),(0,[(3,0,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(2,1,2),(1,0,3)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,1,2)]),(0,[(1,1,2),(3,1,3),(1,0,5)]),(0,[(3,1,3),(1,0,4),(2,1,2)]),(0,[(1,1,2),(3,1,3),(2,0,5)]),(0,[(3,1,3),(2,0,4),(2,1,2)]),(0,[(3,1,3),(1,2,4),(1,1,2)]),(0,[(1,1,2),(3,1,3)]),(0,[(1,1,2),(0,3,4)]),(0,[(3,1,3),(1,2,4)]),(0,[(1,1,2),(2,3,4)]),(0,[(1,1,2),(3,0,4),(3,0,2)]),(0,[(1,1,2),(3,0,4),(0,0,1),(1,2,6)]),(0,[(1,1,2),(3,2,3)]),(0,[(2,1,2)]),(0,[(2,1,2),(3,2,3)]),(0,[(3,1,2),(2,3,4)]),(0,[(3,1,2)]),(0,[(3,1,3),(1,0,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(3,1,3)]),(0,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3)]),(0,[(0,2,3),(1,1,4)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,2,3)]),(1,[]),(1,[(2,0,2)]),(1,[(0,0,1)]),(1,[(1,0,2)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(3,0,2)]),(1,[(3,0,2),(2,1,4)]),(1,[(3,0,2),(1,1,4)]),(1,[(2,0,1),(0,2,4)]),(1,[(3,0,2),(0,0,2)]),(1,[(1,0,1)]),(1,[(2,1,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(2,0,1)]),(1,[(1,1,2),(0,3,4),(2,0,1)]),(1,[(2,1,2),(1,0,4)]),(1,[(2,1,2),(2,0,4)]),(1,[(2,0,1)]),(1,[(0,1,2),(1,0,4)]),(1,[(0,1,2),(2,0,4)]),(2,[]),(2,[(1,0,2)]),(2,[(1,0,1)]),(2,[(3,0,1)]),(2,[(0,1,2),(1,0,4)]),(2,[(2,1,2)]),(2,[(0,1,2)]),(2,[(1,1,2)]),(2,[(1,1,2),(1,0,2)]),(2,[(2,0,2),(1,1,2)]),(2,[(3,0,2),(1,1,2)]),(2,[(2,1,2),(1,0,2)]),(2,[(2,1,2),(2,0,2)]),(2,[(2,1,2),(2,0,4)]),(2,[(3,1,2),(1,0,4)]),(2,[(3,1,2)]),(2,[(3,1,2),(1,0,2)]),(2,[(2,0,2)]),(2,[(1,0,2),(0,1,4)]),(2,[(1,0,2),(2,0,1)]),(2,[(1,0,2),(0,0,1)]),(2,[(1,0,2),(2,0,1),(3,2,5)]),(2,[(1,0,2),(3,1,4)]),(2,[(2,0,2),(1,0,2)]),(2,[(0,0,1),(1,2,4),(1,0,2)]),(2,[(2,0,1),(1,2,4),(2,0,2)]),(2,[(3,0,2)]),(2,[(2,0,1)]),(3,[]),(3,[(2,0,2)]),(3,[(1,0,2)]),(3,[(3,0,1)]),(3,[(2,1,2)]),(4,[]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)]),(4,[(1,0,1),(0,2,3)]),(4,[(3,2,3),(1,0,1)]),(4,[(0,2,3),(2,0,1)]),(5,[]),(5,[(2,1,3)]),(5,[(0,1,3)]),(5,[(2,0,3)]),(5,[(0,0,3)]),(5,[(2,0,3),(2,1,4)]),(6,[]),(7,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[2,3,4,10,11,12,13,15,18,19,21,23,24,25,26],[0,1,8,9,16,17,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [4,8,16,1024,2048,4096,8192,32768,262144,524288,2097152,8388608,16777216,33554432,67108864]
def s23_QM : List Nat := [1,2,256,512,65536,131072,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 158 158 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[138,150,143,156,88,110,157,144,0,140,94,2,111,93,16,61],[60,19,147,62,118,28,132,91,20,11,30,85,95,37,128,119],[96,139,35,152,7,89,90,100,69,15,3,31,82,158,159,101],[1,162,117,63,65,92,46,47,71,79,80,87,160,173,21,52],[78,81,163,164,165,172,174,176,188,189,18,6,115,24,51,83],[26,75,161,175,126,39,151,14,33,48,50,127,70,9,13,32],[84,166,167,170,171,177,186,187,10,27,68,74,44,57,73,168],[169,178,180,182,183,185,153,99,67,190,191,192,194,200,205,208],[210,221,145,29,76,97,179,181,184,195,196,201,202,203,209,219],[4,41,53,54,236,237,86,131,129,155,102,197,199,204,207,211],[212,213,215,216,218,22,125,40,222,154,229,232,233,234,136,77],[268,107,148,130,121,98,64,66,193,198,206,214,217,220,5,112],[8,12,23,25,223,224,230,231,241,242,36,134,141,146,120,122],[225,226,227,228,235,238,239,240,243,244,245,246,247,248,249,250],[263,264,265,137,269,270,271,272,113,104,135,34,103,149,17,123],[38,42,43,55,56,133,72,105,106,114,124,45,49,142,58,59],[251,252,253,254,255,256,257,258,259,260,261]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_2 : List (List Nat) := [[w13,w26,w173],[w236,w6,w3],[w174,w6,w46],[w237,w6,w46],[w78,w175,w6],[w110,w6,w60]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_2 : LevelN true s23_T 2 s23_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [15995]) s23_cfg (LevelN_nil true s23_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_2 := toC16 s23_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_2 : 6 = s23_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3_0 : List (List Nat) := [[w111,w16,w6,w3],[w112,w73,w1,w3],[w176,w16,w6,w3],[w238,w73,w1,w3],[w134,w50,w6,w1],[w134,w0,w6,w17],[w35,w11,w6,w46],[w11,w13,w26,w17],[w13,w2,w173,w3],[w113,w135,w6,w1],[w113,w72,w6,w17],[w13,w135,w6,w17],[w0,w36,w110,w6],[w0,w78,w26,w6],[w2,w108,w6,w46],[w174,w6,w60,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3_0 : LevelN true s23_T 3 s23_d_3_0 := levelStep_fast (nl := 6) (nx := s23_x_2) (decHints s23_P 14 [3277270272014507100,17709244105784540847,16]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3_1 : List (List Nat) := [[w79,w26,w6,w60],[w79,w2,w6,w46],[w11,w26,w6,w46],[w18,w11,w6,w46],[w78,w2,w6,w46],[w11,w175,w6,w46],[w239,w11,w6,w46],[w11,w110,w6,w1],[w136,w79,w2,w6],[w36,w79,w26,w6],[w11,w36,w110,w6],[w11,w78,w26,w6],[w177,w26,w6,w1],[w91,w26,w6,w17],[w178,w2,w6,w17],[w92,w26,w6,w17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3_1 : LevelN true s23_T 3 s23_d_3_1 := levelStep_fast (nl := 6) (nx := s23_x_2) (decHints s23_P 12 [8893890147879292764,135725111540589]) s23_cfg s23_l_2 s23_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3 : List (List Nat) := (s23_d_3_0 ++ s23_d_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := (LevelN_append s23_l_3_0 s23_l_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 32 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4_0 : List (List Nat) := [[w113,w23,w6,w1,w3],[w34,w30,w16,w6,w3],[w16,w73,w6,w1,w3],[w30,w112,w6,w1,w3],[w66,w30,w16,w6,w3],[w111,w16,w4,w2,w3],[w111,w0,w6,w1,w3],[w50,w73,w6,w1,w3],[w0,w240,w6,w1,w3],[w134,w0,w6,w1,w3],[w0,w73,w6,w17,w3],[w19,w0,w73,w6,w3],[w30,w137,w6,w1,w3],[w176,w0,w6,w1,w3],[w11,w45,w6,w1,w3],[w16,w0,w59,w6,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_0 : LevelN true s23_T 4 s23_d_4_0 := levelStep_fast (nl := 32) (nx := s23_x_3) (decHints s23_P 27 [4441949670011136875,15175754228456217167,13238066592340898514,2140822011080951]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4_1 : List (List Nat) := [[w13,w36,w4,w2,w3],[w11,w4,w2,w6,w46],[w13,w36,w2,w6,w3],[w11,w13,w26,w1,w3],[w18,w11,w13,w1,w3],[w11,w13,w2,w17,w3],[w19,w11,w13,w2,w3],[w113,w72,w6,w1,w3],[w13,w135,w6,w1,w3],[w241,w13,w6,w1,w3],[w13,w72,w6,w17,w3],[w19,w13,w72,w6,w3],[w0,w26,w6,w74,w17],[w18,w0,w6,w138,w1],[w0,w2,w6,w138,w17],[w18,w0,w6,w139,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_1 : LevelN true s23_T 4 s23_d_4_1 := levelStep_fast (nl := 32) (nx := s23_x_3) (decHints s23_P 24 [17422191910927727967,4580428274604773171,3743968428185055987,13456697082816754751,0]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4_2 : List (List Nat) := [[w0,w2,w6,w139,w17],[w57,w40,w2,w6,w17],[w57,w0,w26,w6,w17],[w50,w36,w2,w6,w3],[w0,w36,w140,w6,w3],[w179,w0,w36,w6,w3],[w0,w78,w2,w6,w3],[w136,w0,w2,w6,w3],[w0,w36,w26,w6,w3],[w18,w0,w36,w6,w3],[w2,w108,w6,w60,w3],[w79,w2,w6,w60,w3],[w11,w26,w6,w60,w3],[w18,w11,w6,w60,w3],[w11,w2,w6,w46,w3],[w11,w2,w6,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_2 : LevelN true s23_T 4 s23_d_4_2 := levelStep_fast (nl := 32) (nx := s23_x_3) (decHints s23_P 45 [18329540994420902667,17955706008038995739,1126170136648284023,6683617890876240114,11744278979156621871,7203423774400188283,127523207836351]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4_3 : List (List Nat) := [[w11,w140,w6,w1,w3],[w36,w79,w2,w6,w3],[w11,w36,w140,w6,w3],[w179,w11,w36,w6,w3],[w11,w78,w2,w6,w3],[w11,w136,w2,w6,w3],[w11,w36,w26,w6,w3],[w18,w11,w36,w6,w3],[w177,w2,w6,w1,w3],[w91,w26,w6,w1,w3],[w18,w91,w6,w1,w3],[w91,w2,w6,w17,w3],[w178,w2,w6,w1,w3],[w92,w26,w6,w1,w3],[w18,w92,w6,w1,w3],[w92,w2,w6,w17,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4_3 : LevelN true s23_T 4 s23_d_4_3 := levelStep_fast (nl := 32) (nx := s23_x_3) (decHints s23_P 27 [17960326693361351775,11815114121711393989,17422808013181548415,15058963462618820530,60394896911]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_4 : List (List Nat) := ((s23_d_4_0 ++ s23_d_4_1) ++ (s23_d_4_2 ++ s23_d_4_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := (LevelN_append (LevelN_append s23_l_4_0 s23_l_4_1) (LevelN_append s23_l_4_2 s23_l_4_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_4 : 64 = s23_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_0 : List (List Nat) := [[w141,w0,w2,w6,w1,w3],[w141,w0,w6,w1,w3],[w0,w180,w2,w6,w1,w3],[w0,w4,w2,w242,w1,w3],[w243,w0,w4,w2,w1,w3],[w0,w4,w244,w2,w1,w3],[w0,w2,w89,w6,w1,w3],[w0,w89,w6,w1,w3],[w0,w181,w2,w6,w1,w3],[w0,w4,w2,w245,w1,w3],[w0,w4,w2,w246,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_0 : LevelN true s23_T 5 s23_d_5_0 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 27 [167178283057660644,2205713356930879812,16976]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_1 : List (List Nat) := [[w247,w0,w4,w2,w1,w3],[w0,w248,w109,w2,w1,w3],[w0,w249,w4,w2,w1,w3],[w13,w4,w23,w6,w1,w3],[w34,w0,w23,w6,w1,w3],[w13,w2,w23,w6,w1,w3],[w14,w0,w23,w6,w1,w3],[w0,w2,w142,w6,w1,w3],[w13,w23,w6,w1,w3],[w0,w23,w41,w6,w1,w3],[w66,w0,w23,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_1 : LevelN true s23_T 5 s23_d_5_1 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 36 [17974624344104512322,13382331527163517755,10923232866845011353,39831]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_2 : List (List Nat) := [[w35,w0,w2,w142,w1,w3],[w0,w250,w4,w2,w1,w3],[w0,w2,w143,w6,w1,w3],[w35,w0,w2,w143,w1,w3],[w21,w11,w2,w6,w1,w3],[w251,w0,w4,w2,w1,w3],[w0,w252,w144,w2,w1,w3],[w0,w145,w4,w253,w2,w3],[w30,w16,w4,w6,w1,w3],[w30,w16,w6,w1,w3],[w34,w30,w16,w4,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_2 : LevelN true s23_T 5 s23_d_5_2 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 36 [11190304433691627777,1222386148358066682,17940495906956409119,8140194508355632252,251858]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_3 : List (List Nat) := [[w30,w13,w4,w6,w1,w3],[w34,w30,w0,w6,w1,w3],[w0,w73,w6,w1,w3],[w30,w13,w6,w1,w3],[w30,w0,w41,w6,w1,w3],[w66,w30,w0,w6,w1,w3],[w111,w0,w4,w2,w1,w3],[w254,w0,w4,w2,w1,w3],[w0,w4,w45,w6,w1,w3],[w0,w2,w45,w6,w1,w3],[w0,w45,w6,w1,w3],[w35,w0,w2,w45,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_3 : LevelN true s23_T 5 s23_d_5_3 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 69 [12989142013452861227,1259054549086139058,14031619897527825967,3430223526848066230,493558878976254456,17926934784017633108,11212732690926246763,8931463859889307407]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_4 : List (List Nat) := [[w49,w0,w4,w45,w1,w3],[w112,w0,w4,w2,w1,w3],[w34,w16,w0,w2,w6,w3],[w112,w0,w2,w6,w1,w3],[w11,w16,w2,w6,w1,w3],[w14,w16,w0,w2,w6,w3],[w66,w16,w0,w2,w6,w3],[w35,w14,w16,w0,w2,w3],[w0,w255,w4,w2,w1,w3],[w16,w0,w4,w2,w59,w3],[w16,w0,w4,w146,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_4 : LevelN true s23_T 5 s23_d_5_4 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 25 [8364096144701206287,13957774612943902495,36224137039736]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_5 : List (List Nat) := [[w256,w0,w4,w2,w1,w3],[w0,w2,w93,w6,w1,w3],[w35,w0,w2,w93,w1,w3],[w182,w0,w4,w2,w1,w3],[w182,w0,w2,w6,w1,w3],[w39,w13,w2,w6,w1,w3],[w257,w0,w4,w2,w1,w3],[w11,w13,w4,w2,w1,w3],[w258,w4,w2,w6,w1,w3],[w13,w4,w2,w41,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_5 : LevelN true s23_T 5 s23_d_5_5 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 23 [10337792014128037684,13438639218431361807,13754]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_6 : List (List Nat) := [[w14,w13,w4,w2,w1,w3],[w0,w36,w4,w2,w6,w3],[w11,w4,w2,w6,w60,w3],[w11,w36,w4,w2,w6,w3],[w259,w4,w2,w6,w1,w3],[w11,w4,w2,w41,w1,w3],[w14,w11,w4,w2,w1,w3],[w75,w2,w6,w1,w3],[w58,w2,w6,w1,w3],[w0,w2,w59,w6,w1,w3],[w0,w59,w6,w1,w3],[w137,w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_6 : LevelN true s23_T 5 s23_d_5_6 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 57 [6646202938864373532,5425547947069786143,17931325319754758003,18003653229604819895,17442216469129188295,15275435075957505963,143983745253171]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_7 : List (List Nat) := [[w11,w13,w2,w6,w1,w3],[w11,w13,w2,w1,w3],[w13,w2,w72,w6,w1,w3],[w13,w72,w6,w1,w3],[w137,w13,w2,w6,w1,w3],[w14,w13,w2,w6,w1,w3],[w13,w2,w41,w6,w1,w3],[w50,w2,w6,w74,w1,w3],[w0,w26,w6,w74,w1,w3],[w18,w0,w6,w74,w1,w3],[w0,w2,w6,w260,w1,w3],[w0,w2,w6,w138,w1,w3],[w0,w2,w6,w74,w17,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_7 : LevelN true s23_T 5 s23_d_5_7 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 66 [9204225970092030495,16904105871681491770,12282436927167803280,11459966333431524139,17960218917380837264,18206923732142407636,795944141123996463,8911446069238044587,50750763004]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_8 : List (List Nat) := [[w19,w0,w2,w6,w74,w3],[w0,w2,w6,w261,w1,w3],[w0,w2,w6,w139,w1,w3],[w57,w40,w2,w6,w1,w3],[w57,w0,w26,w6,w1,w3],[w57,w18,w0,w6,w1,w3],[w57,w0,w2,w6,w17,w3],[w19,w57,w0,w2,w6,w3],[w0,w36,w2,w6,w1,w3],[w0,w36,w2,w6,w3],[w11,w2,w108,w6,w1,w3],[w11,w2,w6,w60,w3],[w11,w36,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_8 : LevelN true s23_T 5 s23_d_5_8 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 79 [18307022641664097451,358536170060934115,13386595914230766603,8330651079934993392,17431153752032632763,17653634540814989248,17487881870040481903,4355233462386485796,18139291785105472439,13525241134773853973,773085707131]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_9 : List (List Nat) := [[w11,w36,w2,w6,w3],[w14,w11,w2,w6,w1,w3],[w11,w2,w41,w6,w1,w3],[w14,w0,w2,w41,w6,w3],[w91,w2,w6,w1,w3],[w92,w2,w6,w1,w3],[w58,w75,w4,w2,w1,w3],[w75,w4,w2,w59,w1,w3],[w75,w114,w4,w2,w1,w3],[w58,w4,w2,w59,w1,w3],[w58,w114,w4,w2,w1,w3],[w262,w0,w2,w115,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_9 : LevelN true s23_T 5 s23_d_5_9 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 58 [13904835201015987131,5113080045099759351,8302232423633984540,9725364227030421435,15850823041624551823,17537646303198004723,15888484527412605879,20]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5_10 : List (List Nat) := [[w263,w0,w2,w115,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5_10 : LevelN true s23_T 5 s23_d_5_10 := levelStep_fast (nl := 64) (nx := s23_x_4) (decHints s23_P 2 [1613]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_5 : List (List Nat) := (((s23_d_5_0 ++ s23_d_5_1) ++ (s23_d_5_2 ++ (s23_d_5_3 ++ s23_d_5_4))) ++ ((s23_d_5_5 ++ (s23_d_5_6 ++ s23_d_5_7)) ++ (s23_d_5_8 ++ (s23_d_5_9 ++ s23_d_5_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := (LevelN_append (LevelN_append (LevelN_append s23_l_5_0 s23_l_5_1) (LevelN_append s23_l_5_2 (LevelN_append s23_l_5_3 s23_l_5_4))) (LevelN_append (LevelN_append s23_l_5_5 (LevelN_append s23_l_5_6 s23_l_5_7)) (LevelN_append s23_l_5_8 (LevelN_append s23_l_5_9 s23_l_5_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_5 : 117 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_0 : List (List Nat) := [[w0,w77,w2,w6,w1,w3],[w141,w0,w4,w2,w1,w3],[w0,w4,w180,w2,w1,w3],[w0,w4,w77,w80,w2,w1,w3],[w14,w0,w4,w77,w2,w1,w3],[w0,w4,w2,w89,w1,w3],[w0,w4,w181,w2,w1,w3],[w64,w0,w2,w6,w1,w3],[w64,w0,w4,w80,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_0 : LevelN true s23_T 6 s23_d_6_0 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 214 [3680297463172855620,3535065136131816749,135306188864664347,6206594069142618180,6192979821480730469,6151730121066491186,1220546152184816724,17908038448081613756,2396761870366445368,296680565646713453,4375545559474368516,7302024003857108772,16164637381678891039,1385655333328017648,10332822735960500015,1014217079839200325,807885073664779058,15203359809464816371,3468057856713764676,4]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_1 : List (List Nat) := [[w14,w64,w0,w4,w2,w1,w3],[w0,w4,w109,w2,w1,w3],[w0,w109,w2,w1,w3],[w264,w0,w4,w2,w1,w3],[w39,w25,w4,w2,w1,w3],[w34,w25,w0,w4,w2,w1,w3],[w0,w4,w2,w23,w6,w1,w3],[w0,w4,w23,w6,w1,w3],[w0,w2,w23,w6,w1,w3],[w0,w23,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_1 : LevelN true s23_T 6 s23_d_6_1 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 240 [292173994688664560,12910445811102441524,3843299198945717042,16153055129358272747,17002076990947270332,5782317760883932851,17908001128579281925,2778547115867037800,2242795577734730224,2283883696217001484,3467834587304935931,4846789964417014260,724799287912608770,14647899804684368311,16407193759630692724,3321705021703209985,12795073143536057103,3763623566708415260,795795118660259651,10914889516621827643,5528578058664484507,13381952879296362935,2117842169]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_2 : List (List Nat) := [[w35,w0,w2,w23,w1,w3],[w49,w0,w4,w23,w1,w3],[w170,w0,w4,w2,w1,w3],[w34,w0,w4,w2,w23,w1,w3],[w14,w0,w4,w2,w23,w1,w3],[w0,w4,w2,w142,w1,w3],[w0,w4,w265,w2,w1,w3],[w0,w4,w2,w143,w1,w3],[w21,w0,w4,w2,w6,w1,w3],[w21,w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_2 : LevelN true s23_T 6 s23_d_6_2 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 226 [13915195733775027915,17780734538759802390,1154027301102177395,4175856175569517371,2468503725483815695,8036733274615202340,12032052272992547370,2693732559970509570,5948224324058293504,1091998828269555938,15010592653772616700,16174949061127184999,5387149725040394304,2446448701990069282,6940293750360834591,3761794283188318432,9869785919569995045,2323897244672362742,12806340907013575084,10512229122131854321,18316025307386411281,1022992499170]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_3 : List (List Nat) := [[w21,w35,w0,w2,w1,w3],[w21,w34,w0,w4,w2,w1,w3],[w21,w14,w0,w4,w2,w1,w3],[w0,w4,w144,w2,w1,w3],[w0,w144,w2,w1,w3],[w0,w145,w4,w2,w1,w3],[w0,w145,w4,w2,w3],[w30,w16,w4,w2,w1,w3],[w30,w0,w4,w6,w1,w3],[w30,w0,w6,w1,w3],[w34,w30,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_3 : LevelN true s23_T 6 s23_d_6_3 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 285 [14179233146713328324,12431339862732280820,5713366566325457166,5769656630924739048,4747536319851423013,4187803270561801251,3843264006000474938,18135479134035609851,18155051272112247266,2683858809440124851,2329773000432102949,1593349536146622562,2170975684814493214,6976311247432499958,152579094702263565,945511891671720573,17928003085983025354,14659185981162032352,4675089610334786040,1056510427034364692,1351862538526061552,14395688865139072929,14475088107762946274,10519862922836004754,14035406403028875551,14037526051905594610,2504784003519924167,5756715590154858607,0]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_4 : List (List Nat) := [[w0,w4,w266,w2,w1,w3],[w0,w4,w2,w45,w1,w3],[w16,w0,w4,w2,w6,w1,w3],[w16,w0,w2,w6,w1,w3],[w35,w16,w0,w2,w1,w3],[w49,w16,w0,w4,w2,w1,w3],[w34,w16,w0,w4,w2,w3],[w14,w16,w0,w4,w2,w3],[w0,w4,w267,w2,w1,w3],[w0,w4,w2,w93,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_4 : LevelN true s23_T 6 s23_d_6_4 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 287 [7765051036951463168,9855831208987456275,361849337039275763,5699013266374495237,14694036356924914,1037508545184354918,1091824048925524788,14923633068290589197,3715779275419613456,16847133926387195775,15640468478838765760,15912430363958443228,13568154690573955516,6850484436698189086,15842504600065939137,7803695829973650975,18311448000483950111,1323888746634342625,6266009162264880268,17518831465907036006,13561731693227687705,7302137053152611873,3239230942985147407,2473870716562575244,7697511750368908372,17312964005468790579,16335109312822347893,1292781936218676992,2464652650360023135,1046515753026932838]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_5 : List (List Nat) := [[w39,w0,w4,w2,w6,w1,w3],[w39,w0,w2,w6,w1,w3],[w35,w39,w0,w2,w1,w3],[w49,w39,w0,w4,w2,w1,w3],[w13,w0,w4,w2,w6,w1,w3],[w13,w4,w2,w6,w1,w3],[w13,w4,w2,w1,w3],[w11,w0,w4,w2,w6,w1,w3],[w11,w4,w2,w6,w1,w3],[w11,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_5 : LevelN true s23_T 6 s23_d_6_5 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 251 [13461830039887823668,10877098098949176561,16695402167376010457,2287192054064170481,15126136139077638879,7788781521553126603,12826005292922830367,17230574274923120463,4689419273537490721,4557538312171205140,4551779347155608816,12910471844517340415,12923979300772655794,3729993097475730230,12700116157185045339,3112747290458796725,10321191408650368435,13165905061323650490,11934287241885599157,16876019362106604083,13303485924412450032,3797558822213138996,4302053599933080491,12700118287220650827,12919483977808786340,12343162595064889146,21193823934630827]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_6 : List (List Nat) := [[w34,w0,w2,w6,w1,w3],[w14,w0,w4,w2,w6,w1,w3],[w0,w4,w2,w41,w6,w1,w3],[w0,w4,w2,w41,w1,w3],[w66,w0,w4,w2,w1,w3],[w13,w0,w2,w6,w1,w3],[w13,w2,w6,w1,w3],[w0,w2,w6,w74,w1,w3],[w57,w0,w2,w6,w1,w3],[w11,w0,w2,w6,w1,w3],[w11,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_6 : LevelN true s23_T 6 s23_d_6_6 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 371 [9165115483572729651,4922807355079600113,17523593153237430451,18387991614031076148,4842762677154698226,10328667890270552916,231147117212464889,1603669890511520258,9827758302606734947,1022320474665633500,15983757615103881519,1029375146141666365,6600572474508415257,11070686878446062347,11959695371381571183,6587476919719281609,13519711493810760491,10716983360884827890,13165910352822484028,10321191408607868341,16786522982447429053,7735877075434419139,12919435596020800363,16858050021423569396,3580134873835454367,17535709851637445387,12919405778593976192,14325831200224431920,3723625661747154746,16264598017041645847,5407428197777919856,10806684712212265791,5439147354319567455,14949450798408117163,13212336422292552365,5431374135147883771,12966120936312646475,13455265524958084027,4229807194816312500,82788374760267]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_7 : List (List Nat) := [[w14,w0,w2,w6,w1,w3],[w0,w2,w41,w6,w1,w3],[w66,w0,w2,w6,w1,w3],[w35,w14,w0,w2,w1,w3],[w0,w4,w94,w2,w1,w3],[w34,w0,w75,w4,w2,w1,w3],[w34,w75,w4,w2,w1,w3],[w75,w4,w2,w1,w3],[w34,w58,w0,w4,w2,w1,w3],[w34,w58,w4,w2,w1,w3],[w58,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_7 : LevelN true s23_T 6 s23_d_6_7 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 293 [284030461869266809,12671143091990629131,2071941633952924917,284210213814329627,16787052842239389759,13030272804754146991,15867055718639893233,15914649822517005067,12690573325124892467,3509390488186591219,15110525851516227549,15109827291867041245,14757201744786902493,17357238467565145964,17307145322771504020,10734698122524053396,3767248440555610144,17908019957748404532,17727715297721717063,4156556581883040906,15613820288003095215,16351838033378492126,14122320020446785244,4094877329224252479,17117493809586886134,3854803026966011606,12614074959638558292,9182790837405003579,18259297366446170070,18036643775668805344,7177963559336502119,8059712563556382847,68179893757]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_8 : List (List Nat) := [[w34,w0,w4,w2,w59,w1,w3],[w0,w4,w2,w59,w1,w3],[w34,w0,w114,w4,w2,w1,w3],[w4,w2,w268,w1,w3],[w269,w4,w2,w1,w3],[w0,w4,w2,w115,w1,w3],[w0,w2,w115,w1,w3],[w14,w0,w270,w4,w2,w1,w3],[w14,w132,w0,w4,w2,w1,w3],[w14,w0,w4,w146,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_8 : LevelN true s23_T 6 s23_d_6_8 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 179 [2325318879007144367,17515327085012676384,6864828627699269399,4995730260016547151,14626195214821785903,15428808823570370863,16221440161689767415,15428520204683783717,1294290199071556049,17761653651873292511,3696683385895526209,15232265806556438605,3766774301815147572,1287781075753601036,892189596993844017,3806498128192082238,868175209250734860,303541170096660518]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6_9 : List (List Nat) := [[w0,w4,w146,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6_9 : LevelN true s23_T 6 s23_d_6_9 := levelStep_fast (nl := 117) (nx := s23_x_5) (decHints s23_P 27 [13113179433981648928,17385042817992933603,12505702434997]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_6 : List (List Nat) := (((s23_d_6_0 ++ s23_d_6_1) ++ (s23_d_6_2 ++ (s23_d_6_3 ++ s23_d_6_4))) ++ ((s23_d_6_5 ++ s23_d_6_6) ++ (s23_d_6_7 ++ (s23_d_6_8 ++ s23_d_6_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := (LevelN_append (LevelN_append (LevelN_append s23_l_6_0 s23_l_6_1) (LevelN_append s23_l_6_2 (LevelN_append s23_l_6_3 s23_l_6_4))) (LevelN_append (LevelN_append s23_l_6_5 s23_l_6_6) (LevelN_append s23_l_6_7 (LevelN_append s23_l_6_8 s23_l_6_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_6 : 93 = s23_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_7_0 : List (List Nat) := [[w0,w4,w77,w2,w1,w3],[w64,w0,w4,w2,w1,w3],[w25,w0,w4,w2,w1,w3],[w0,w4,w2,w23,w1,w3],[w21,w0,w4,w2,w1,w3],[w30,w0,w4,w2,w1,w3],[w16,w0,w4,w2,w1,w3],[w39,w0,w4,w2,w1,w3],[w0,w4,w2,w6,w1,w3],[w0,w2,w6,w1,w3],[w35,w0,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7_0 : LevelN true s23_T 7 s23_d_7_0 := levelStep_fast (nl := 93) (nx := s23_x_6) (decHints s23_P 660 [144680345690964452,10250989074334745181,2675436207039635986,17806989395574459941,4620209320206045000,5787371884260684000,16438966024564408560,10445046208329212928,17811695834377681124,139860279972339490,17294981463739133983,1009369559045848899,3388967575956161797,661868620823604739,13002137501036654382,16227312502372802802,3401060763621602037,2450769637139415555,17442179811261818832,4546999325946290096,13248670152398873638,17401083090006995964,5931948738567127492,283377304299552994,16149912722081776670,17329993069255217232,2260245295643746385,12401839892655128341,2243343606406103327,2445983398631657970,17662873587357209073,16353694219023540817,17448393364932002881,301503852558778116,1508723476482105386,5697372396708700674,502915493768679198,4825010253672199215,1032502179379786799,1653067632500797504,4541889080509927648,1437739264318074369,2734071709948858300,18239527849950638821,2292878939081860371,9161488108279370749,5840644726631697967,2314889732946977360,4540443184551072496,18073894479438422050,2288376438586634068,13978081582693819388,4814598820539093567,1891424922200459535,3616548173060177487,1955953736932292336,13308331206299111195,1027296683656044104,1029267008338676079,13308431065826660785,15488813382199355640,796727256918756235,12897200483659909899,7635184291366827249,3887083324472686495,1217251228598897547,10055148978480541979,795883454325701519,12962639056781119115,17392651276850912840,15808186781476597506,572241863406657499,7061008358259498417,1567]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_7_1 : List (List Nat) := [[w49,w0,w4,w2,w1,w3],[w34,w0,w4,w2,w1,w3],[w0,w4,w80,w2,w1,w3],[w14,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7_1 : LevelN true s23_T 7 s23_d_7_1 := levelStep_fast (nl := 93) (nx := s23_x_6) (decHints s23_P 258 [1029270512865452289,9331705920860803297,17357264325901046001,1103650667223023397,1028244930273685749,17514233216769297985,11093068484386819888,13398395784230311410,18261882701788296276,9476452542172774888,17816135611680093711,17730423597384626128,4927208537466281824,6985616621360269679,2185951531431490335,17375170269256556365,2184774830026457561,5977735882496734511,16231326047285145921,16524535866302864981,4491547983901234449,2427165451523936993,17747265215726268198,1081134738830576854,3417611996643690116,6003106855055727815,1099146654355820318,575562929218322672,68696665897246289,1103398487532430613,7760]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_7 : List (List Nat) := (s23_d_7_0 ++ s23_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := (LevelN_append s23_l_7_0 s23_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_7 : 15 = s23_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_8 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 15) (nx := s23_x_7) (decHints s23_P 32 [1111669963187540692,7130392868423041271,9436259838804838191,35617645530378728]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_8 := toC16 s23_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_8 : 1 = s23_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def s24_T : Nat := 1781200831592798392
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s24_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[4,5,7,11,12],[1,6,8,9,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [16,32,128,2048,4096]
def s24_QM : List Nat := [2,64,256,512,1024,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 127 5 7 128 270549121 34359738367 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [45024]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_5 := toC16 s24_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_5 : 1 = s24_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 1880844493789993498
def s25_R : List Nat := [0,1,2]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s25_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16]
def s25_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 2 5 32 33 1023 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_3 : List (List Nat) := [[w0,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [480]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_3 := toC16 s25_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 241509215155913562
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s26_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s26_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s26_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,3,[0,3,1],false),(14355442858917939,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s26_s_0
  · exact s26_s_1
  · exact s26_s_2
  · exact s26_s_3
  · exact s26_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,8,9],[2,5,7,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,256,512]
def s26_QM : List Nat := [4,32,128,1024,2048,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 5 5 63 4 6 64 266305 16777215 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[0,1,4,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 15 [2609239159983843296,36]) s26_cfg (LevelN_nil true s26_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_5 := toC16 s26_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_5 : 1 = s26_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 6 := lowSearch s26_B s26_l_5 (by decide +kernel)

def s27_T : Nat := 1943895850660535034
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s27_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s27_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5,6,11,12],[2,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,64,2048,4096]
def s27_QM : List Nat := [4,256,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 31 5 5 32 1082401 33554431 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [1504]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_4 : 1 = s27_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 17213583384201326306
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s28_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s28_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,11,13,14],[2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,2048,8192,16384]
def s28_QM : List Nat := [4,8,16,256,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 31 4 5 32 33825 1048575 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 11926883665600368
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (14757395258967641292,7,[0,3,2,4],false) := mkSlice (w := 2) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (3689348814741910323,7,[0,2,4,3],false) := mkSlice (w := 0) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (71777214294589695,6,[0,4,2,1],false) := mkSlice (w := 0) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (12297829382473034410,6,[4,1,3,2],false) := mkSlice (w := 1) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (281470681808895,5,[3,1,2,0],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (17361641481138401520,4,[4,0,1,3],true) := mkSlice (w := 4) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(14757395258967641292,7,[0,3,2,4],false),(3689348814741910323,7,[0,2,4,3],false),(71777214294589695,6,[0,4,2,1],false),(12297829382473034410,6,[4,1,3,2],false),(281470681808895,5,[3,1,2,0],false),(17361641481138401520,4,[4,0,1,3],true),(217020518514230019,4,[0,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
  · exact s29_s_3
  · exact s29_s_4
  · exact s29_s_5
  · exact s29_s_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2),(1,1,4)]),(0,[(1,1,2),(0,0,4)]),(0,[(0,0,2),(1,1,4),(1,2,3)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(1,3,4),(3,0,3),(1,1,6)]),(0,[(1,2,3),(0,0,4)]),(0,[(0,0,2),(1,3,4),(3,0,3)]),(0,[(1,1,2),(0,0,2),(1,3,5)]),(0,[(2,0,1),(0,0,2),(1,3,5)]),(0,[(0,0,2),(1,3,4),(1,0,1)]),(0,[(2,0,1),(1,1,2),(0,0,2),(1,3,6)]),(0,[(1,2,3),(0,0,4),(3,0,3)]),(0,[(0,0,2),(2,3,4)]),(0,[(2,0,1),(0,0,2)]),(0,[(2,0,1),(0,0,2),(1,1,2)]),(0,[(0,0,2),(0,0,3)]),(0,[(0,0,2),(0,0,3),(1,1,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,2)]),(0,[(0,0,2),(1,2,3)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,1,4)]),(0,[(2,0,1),(3,2,4)]),(0,[(2,0,2),(1,3,4)]),(0,[(1,1,2),(2,0,2),(1,3,5)]),(0,[(2,0,2),(3,3,4)]),(0,[(3,1,2),(1,2,3),(0,0,5)]),(0,[(2,0,2),(2,3,4)]),(0,[(2,0,2),(1,1,2)]),(0,[(3,1,2),(2,0,2)]),(0,[(2,0,2),(1,2,3)]),(0,[(2,0,2),(2,2,3),(1,1,5)]),(0,[(2,2,3),(2,0,2)]),(0,[(2,0,1)]),(0,[(2,0,1),(0,2,4)]),(0,[(2,0,1),(1,2,4)]),(0,[(2,0,1),(1,2,4),(1,1,2)]),(0,[(2,0,1),(2,2,4)]),(0,[(2,0,1),(3,3,4)]),(0,[(2,0,1),(0,3,4)]),(0,[(2,0,1),(1,3,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(2,0,3),(1,1,4)]),(0,[(2,0,1),(2,3,4)]),(0,[(2,0,1),(2,3,4),(1,1,3)]),(0,[(2,0,3),(2,0,1)]),(0,[(2,0,1),(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,2,3),(0,0,4),(1,1,2)]),(0,[(2,2,3),(1,1,2)]),(0,[(0,2,3)]),(0,[(0,2,3),(2,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(3,2,3)]),(0,[(2,0,1),(1,1,3)]),(0,[(0,0,3),(1,2,4)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,0,3)]),(0,[(0,0,3),(1,1,2)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,0,3),(1,1,2)]),(0,[(1,2,3),(1,0,3)]),(0,[(1,1,2)]),(0,[(2,2,3),(2,0,4),(1,1,2)]),(0,[(1,1,2),(0,3,4)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(3,1,2),(2,0,4)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,2,3)]),(0,[(1,2,3)]),(0,[(0,0,2),(1,3,4),(3,0,3),(1,2,6)]),(0,[(1,2,3),(3,0,4)]),(0,[(2,2,3),(2,0,4)]),(0,[(2,2,3),(1,1,4)]),(0,[(2,2,3)]),(0,[(3,2,3),(2,0,4)]),(0,[(3,2,3),(1,1,4)]),(0,[(1,1,3),(3,2,4)]),(0,[(3,1,3),(2,0,4)]),(0,[(3,1,3),(1,2,4)]),(1,[]),(1,[(1,1,2),(0,0,4)]),(1,[(2,0,3),(0,0,1),(1,2,5)]),(1,[(2,0,3),(1,1,3),(0,0,1),(1,2,6)]),(1,[(1,1,2),(0,0,4),(3,0,2)]),(1,[(2,0,3),(0,0,1)]),(1,[(2,0,3),(0,0,1),(1,1,3)]),(1,[(0,0,1),(0,0,2)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,0,4)]),(1,[(2,2,3),(1,1,4)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,3,4)]),(1,[(2,0,1),(3,3,4)]),(1,[(2,0,1),(1,2,4)]),(1,[(2,0,1),(3,2,4)]),(1,[(2,0,1),(2,2,4)]),(1,[(2,0,1),(1,1,3)]),(1,[(2,0,1),(1,1,2)]),(1,[(2,0,3)]),(1,[(2,0,3),(1,1,4)]),(1,[(0,0,2),(3,3,4)]),(1,[(2,0,3),(1,2,4)]),(1,[(2,0,3),(1,2,4),(1,1,2)]),(1,[(2,0,2),(3,3,4)]),(1,[(2,0,3),(2,2,4)]),(1,[(2,0,2),(2,0,3)]),(1,[(2,0,3),(1,1,3)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,3),(1,2,3)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2)]),(1,[(2,0,2),(1,1,4)]),(1,[(2,0,2),(1,3,4)]),(1,[(2,0,2)]),(1,[(2,0,2),(1,1,2)]),(1,[(2,0,2),(2,1,2)]),(1,[(1,1,3)]),(1,[(1,1,3),(0,0,4)]),(1,[(1,1,3),(1,1,2)]),(1,[(1,1,2),(0,0,4),(1,1,3)]),(1,[(1,1,3),(0,2,4)]),(1,[(1,1,2),(1,3,4)]),(1,[(1,1,3),(3,2,4)]),(1,[(2,1,3),(1,1,2),(0,0,5)]),(1,[(1,1,2),(3,0,4)]),(1,[(1,1,2)]),(1,[(0,0,1),(1,2,4),(1,1,2),(3,0,6)]),(1,[(1,1,2),(1,2,3)]),(1,[(1,1,2),(3,3,4)]),(1,[(2,1,2)]),(1,[(2,1,2),(1,2,3)]),(1,[(3,1,2),(2,0,4)]),(1,[(3,1,2),(1,3,4)]),(1,[(3,1,2)]),(1,[(1,2,3),(3,1,4)]),(1,[(2,2,3),(2,0,4)]),(1,[(2,2,3)]),(2,[]),(2,[(0,0,2)]),(2,[(0,0,2),(1,1,4)]),(2,[(0,0,2),(2,1,4)]),(2,[(3,0,2)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(2,[(2,0,1)]),(2,[(1,0,1)]),(2,[(0,0,1)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,4)]),(2,[(0,1,2)]),(2,[(3,1,2)]),(2,[(1,1,2),(3,0,4)]),(2,[(2,1,2)]),(3,[]),(3,[(1,2,3)]),(3,[(1,0,3)]),(3,[(1,2,3),(1,0,3)]),(3,[(1,0,3),(0,1,3)]),(3,[(2,0,3)]),(3,[(2,2,3)]),(3,[(3,2,3)]),(3,[(3,0,3)]),(3,[(0,2,3)]),(3,[(0,0,3)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(3,[(2,0,2)]),(3,[(2,0,3),(1,0,3)]),(3,[(3,2,3),(1,0,4)]),(3,[(3,2,3),(1,0,3)]),(4,[]),(4,[(0,2,3)]),(4,[(2,2,3)]),(5,[]),(6,[]),(6,[(2,0,1)]),(6,[(0,0,2)]),(6,[(1,0,1)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[4,5,6,8,9,10,11,12,14,17,19,21],[0,1,2,3,7,13,15,16,18,20,22,23,25,26,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [16,32,64,256,512,1024,2048,4096,16384,131072,524288,2097152]
def s29_QM : List Nat := [1,2,4,8,128,8192,32768,65536,262144,1048576,4194304,8388608,33554432,67108864,134217728,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 188 188 131071 12 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,128]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,16777215]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_P : List (List Nat) := [[184,180,183,147,163,0,87,165,6,181,88,186,21,185,2,14],[174,45,149,158,148,154,164,188,168,92,22,41,157,189,29,160],[190,51,192,166,16,23,111,62,193,194,195,4,203,208,152,56],[69,71,36,76,8,198,201,204,205,222,78,227,95,24,26,171],[43,44,191,197,199,200,202,96,97,207,209,214,50,134,242,156],[248,249,138,60,9,196,206,210,211,215,52,216,217,219,220,133],[223,224,225,228,94,99,170,109,256,260,127,162,135,11,89,15],[212,54,55,118,218,179,226,229,230,1,19,101,231,35,241,243],[244,245,176,251,255,114,49,258,259,263,264,266,270,273,159,132],[141,82,142,83,66,5,90,93,27,213,129,221,20,100,25,31],[32,173,232,236,107,38,237,239,240,175,246,155,247,250,253,254],[113,48,257,261,53,265,268,269,271,274,275,117,57,276,277,58],[278,119,59,281,284,288,122,290,291,292,296,72,73,75,323,80],[327,145,85,86,98,126,143,136,167,7,169,151,34,13,150,187],[102,28,104,105,33,233,234,235,238,252,262,267,272,279,280,282],[285,121,63,286,289,182,294,298,299,128,300,301,302,68,131,70],[307,178,310,311,312,313,318,321,322,79,328]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_2 : List (List Nat) := [[w53,w271,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_2 : LevelN true s29_T 2 s29_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_2 := toC16 s29_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_2 : 1 = s29_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_3 : List (List Nat) := [[w95,w4,w7,w20],[w4,w183,w7,w20],[w22,w67,w7,w20],[w272,w1,w20,w24],[w22,w184,w20,w24],[w61,w22,w184,w3],[w53,w169,w1,w3],[w53,w2,w273,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 1) (nx := s29_x_2) (decHints s29_P 3 [875267178719]) s29_cfg s29_l_2 s29_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_3 := toC16 s29_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_3 : 8 = s29_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_4_0 : List (List Nat) := [[w8,w4,w7,w3,w20],[w8,w4,w2,w20,w27],[w95,w4,w2,w1,w20],[w4,w2,w1,w183,w20],[w8,w4,w7,w20],[w8,w4,w2,w20,w147],[w274,w22,w2,w1,w20],[w4,w2,w1,w148,w20],[w22,w2,w1,w67,w20],[w275,w22,w2,w1,w20],[w22,w4,w1,w7,w20],[w149,w0,w4,w7,w20],[w68,w4,w2,w1,w20],[w8,w25,w4,w3,w81],[w31,w8,w25,w4,w3],[w25,w4,w1,w185,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_0 : LevelN true s29_T 4 s29_d_4_0 := levelStep_fast (nl := 8) (nx := s29_x_3) (decHints s29_P 23 [2592771176829598303,2592770618627665099,15705682823737899615,294705126603]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_4_1 : List (List Nat) := [[w31,w25,w50,w4,w1],[w186,w22,w4,w1,w3],[w116,w0,w2,w1,w187],[w116,w0,w2,w1,w188],[w0,w4,w276,w1,w3],[w0,w4,w2,w1,w277],[w22,w4,w2,w1,w62],[w278,w0,w1,w150,w3],[w116,w0,w1,w150,w3],[w116,w189,w0,w1,w3],[w32,w31,w8,w4,w2],[w8,w22,w4,w7,w3],[w0,w4,w279,w1,w3],[w95,w22,w4,w7,w3],[w107,w68,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_1 : LevelN true s29_T 4 s29_d_4_1 := levelStep_fast (nl := 8) (nx := s29_x_3) (decHints s29_P 5 [873692657344]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_4_2 : List (List Nat) := [[w64,w68,w2,w1,w3],[w280,w68,w2,w1,w3],[w281,w68,w2,w1,w3],[w22,w90,w1,w20,w24],[w282,w22,w2,w1,w20],[w61,w22,w90,w1,w3],[w283,w0,w4,w1,w3],[w107,w53,w2,w1,w3],[w64,w53,w2,w1,w3],[w284,w53,w2,w1,w3],[w285,w53,w2,w1,w3],[w53,w4,w2,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4_2 : LevelN true s29_T 4 s29_d_4_2 := levelStep_fast (nl := 8) (nx := s29_x_3) (decHints s29_P 7 [17076784318812649231]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_4 : List (List Nat) := (s29_d_4_0 ++ (s29_d_4_1 ++ s29_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := (LevelN_append s29_l_4_0 (LevelN_append s29_l_4_1 s29_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_4 := toC16 s29_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_4 : 43 = s29_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_0 : List (List Nat) := [[w0,w4,w1,w190,w3,w24],[w0,w4,w2,w1,w3,w147],[w286,w0,w4,w2,w1,w3],[w8,w4,w2,w1,w3,w20],[w22,w4,w2,w1,w3,w20],[w0,w4,w1,w7,w3,w20],[w0,w4,w2,w1,w20,w27],[w19,w0,w4,w2,w1,w20],[w149,w0,w4,w2,w1,w3],[w8,w4,w2,w1,w20],[w22,w4,w2,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_0 : LevelN true s29_T 5 s29_d_5_0 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 56 [8875692808095334623,3975725369620213407,11533146426989020519,4580716208423636828,13238269200102798323,1005938578690653639,795907814290530240,12245007]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_1 : List (List Nat) := [[w0,w4,w1,w7,w20],[w0,w4,w2,w1,w20,w147],[w149,w0,w4,w2,w1,w20],[w8,w25,w4,w52,w1,w3],[w8,w25,w4,w7,w3],[w8,w25,w4,w1,w3,w24],[w8,w25,w4,w2,w3,w27],[w25,w4,w2,w1,w191,w3],[w25,w50,w4,w1,w7,w3],[w25,w0,w4,w1,w3,w81],[w31,w25,w0,w4,w1,w3],[w186,w0,w4,w1,w3,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_1 : LevelN true s29_T 5 s29_d_5_1 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 67 [14616370712092850640,44202364069846280,6632966214220582779,4898895168545950983,3101572352903503684,13638021582284356811,16081178636884744975,15063655712391221520,13]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_2 : List (List Nat) := [[w25,w22,w4,w1,w3,w24],[w61,w25,w0,w4,w1,w3],[w287,w0,w4,w2,w1,w3],[w25,w82,w4,w2,w1,w3],[w288,w0,w4,w2,w1,w3],[w25,w0,w4,w47,w1,w3],[w0,w4,w1,w65,w3,w24],[w42,w0,w4,w1,w65,w3],[w0,w4,w2,w1,w3,w289],[w290,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_2 : LevelN true s29_T 5 s29_d_5_2 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 22 [7115953580657663386,6940736163589]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_3 : List (List Nat) := [[w0,w4,w2,w1,w3,w291],[w42,w56,w0,w4,w1,w3],[w0,w4,w1,w7,w3,w117],[w28,w0,w4,w1,w3,w117],[w292,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w293,w3],[w118,w28,w0,w4,w1,w3],[w31,w21,w0,w4,w1,w3],[w21,w0,w4,w1,w3,w192],[w61,w21,w0,w4,w1,w3],[w21,w0,w4,w1,w119,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_3 : LevelN true s29_T 5 s29_d_5_3 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 6 [1852144211440]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_4 : List (List Nat) := [[w0,w4,w2,w294,w1,w3],[w295,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w1,w187],[w8,w0,w4,w2,w1,w188],[w193,w0,w4,w52,w1,w3],[w8,w0,w4,w52,w7,w3],[w296,w0,w4,w2,w1,w3],[w56,w0,w4,w151,w1,w3],[w8,w0,w4,w151,w7,w3],[w194,w0,w4,w2,w1,w62],[w69,w0,w4,w2,w1,w62]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_4 : LevelN true s29_T 5 s29_d_5_4 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 12 [8218491930570071812,1594831571]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_5 : List (List Nat) := [[w32,w8,w4,w2,w1,w62],[w8,w0,w4,w2,w62,w27],[w0,w4,w2,w1,w62,w24],[w18,w0,w4,w2,w1,w62],[w69,w0,w4,w2,w1,w120],[w69,w82,w4,w2,w1,w3],[w69,w0,w4,w2,w96,w3],[w32,w8,w4,w2,w1,w120],[w8,w0,w4,w1,w150,w3],[w189,w8,w0,w4,w1,w3],[w8,w0,w4,w2,w120,w27]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_5 : LevelN true s29_T 5 s29_d_5_5 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 11 [2257975705638665247,4258270658188285]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_6 : List (List Nat) := [[w32,w8,w4,w2,w96,w3],[w32,w8,w4,w2,w7,w3],[w32,w8,w4,w2,w3,w27],[w8,w29,w4,w2,w7,w3],[w8,w0,w4,w7,w3,w24],[w42,w8,w0,w4,w7,w3],[w8,w0,w4,w2,w3,w81],[w31,w8,w0,w4,w2,w3],[w0,w4,w2,w297,w1,w3],[w298,w0,w4,w2,w1,w3],[w8,w195,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_6 : LevelN true s29_T 5 s29_d_5_6 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 18 [17924642368631349035,142725118942981089,6550358]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_7 : List (List Nat) := [[w8,w0,w4,w2,w63,w3],[w95,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w185,w3],[w8,w22,w4,w2,w1,w3],[w299,w0,w4,w2,w1,w3],[w300,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w119,w3],[w301,w0,w4,w2,w1,w3],[w302,w0,w4,w2,w1,w3],[w8,w196,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_7 : LevelN true s29_T 5 s29_d_5_7 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 31 [11763795035011041087,17390155316451721720,3390430163994]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_8 : List (List Nat) := [[w8,w0,w4,w2,w54,w3],[w8,w82,w4,w2,w3,w27],[w8,w97,w0,w4,w2,w3],[w28,w0,w4,w197,w1,w3],[w303,w0,w4,w2,w1,w3],[w304,w0,w4,w2,w1,w3],[w29,w50,w4,w2,w1,w3],[w31,w50,w0,w4,w2,w1],[w0,w305,w4,w2,w1,w3],[w32,w152,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_8 : LevelN true s29_T 5 s29_d_5_8 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 12 [6155526058532926484]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_9 : List (List Nat) := [[w198,w0,w4,w121,w1,w3],[w42,w0,w4,w121,w1,w3],[w306,w0,w4,w2,w1,w3],[w32,w22,w4,w2,w1,w3],[w118,w0,w4,w199,w1,w3],[w0,w4,w2,w96,w3,w27],[w32,w82,w4,w2,w1,w3],[w307,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w308,w3],[w32,w31,w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_9 : LevelN true s29_T 5 s29_d_5_9 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 14 [795823630420144175,8392101935]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_10 : List (List Nat) := [[w309,w0,w4,w2,w1,w3],[w310,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w3,w311],[w29,w0,w4,w1,w3,w24],[w42,w29,w0,w4,w1,w3],[w22,w0,w4,w1,w7,w3],[w22,w4,w1,w7,w3],[w152,w0,w4,w1,w7,w3],[w68,w0,w4,w2,w1,w3],[w68,w4,w2,w1,w3],[w312,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_10 : LevelN true s29_T 5 s29_d_5_10 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 45 [6845625435395871574,14942781440980989647,6849531434732026038,7151961460086810319,12835381202608165877,2232]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_11 : List (List Nat) := [[w0,w4,w2,w1,w3,w313],[w200,w0,w4,w1,w3,w24],[w314,w0,w4,w2,w1,w3],[w0,w4,w1,w315,w3,w24],[w28,w22,w0,w4,w1,w3],[w28,w22,w4,w1,w3,w24],[w28,w22,w4,w1,w3],[w28,w153,w4,w1,w3,w24],[w0,w4,w2,w1,w316,w3],[w317,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w148,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_11 : LevelN true s29_T 5 s29_d_5_11 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 26 [18060546954614408544,4342299226167786562,2576656309227765515,86]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_12 : List (List Nat) := [[w22,w4,w2,w1,w20,w24],[w61,w22,w4,w2,w1,w3],[w22,w4,w2,w1,w148,w3],[w95,w22,w4,w2,w1,w3],[w22,w4,w2,w1,w3,w27],[w61,w153,w4,w2,w1,w3],[w61,w0,w4,w2,w3,w27],[w318,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w319,w3],[w320,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_12 : LevelN true s29_T 5 s29_d_5_12 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 23 [2751484462141325015,2239122208587418364,6643666]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5_13 : List (List Nat) := [[w0,w4,w2,w119,w3,w27],[w42,w97,w0,w4,w1,w3],[w0,w4,w2,w1,w321,w3],[w322,w0,w4,w2,w1,w3],[w0,w4,w201,w1,w3,w81],[w68,w4,w2,w1,w3,w27],[w202,w97,w0,w4,w1,w3],[w323,w0,w4,w2,w1,w3],[w53,w0,w4,w2,w1,w3],[w53,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5_13 : LevelN true s29_T 5 s29_d_5_13 := levelStep_fast (nl := 43) (nx := s29_x_4) (decHints s29_P 26 [7013919875653785093,4594788925611654917,9562938352285]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5 : List (List Nat) := (((s29_d_5_0 ++ (s29_d_5_1 ++ s29_d_5_2)) ++ ((s29_d_5_3 ++ s29_d_5_4) ++ (s29_d_5_5 ++ s29_d_5_6))) ++ ((s29_d_5_7 ++ (s29_d_5_8 ++ s29_d_5_9)) ++ ((s29_d_5_10 ++ s29_d_5_11) ++ (s29_d_5_12 ++ s29_d_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := (LevelN_append (LevelN_append (LevelN_append s29_l_5_0 (LevelN_append s29_l_5_1 s29_l_5_2)) (LevelN_append (LevelN_append s29_l_5_3 s29_l_5_4) (LevelN_append s29_l_5_5 s29_l_5_6))) (LevelN_append (LevelN_append s29_l_5_7 (LevelN_append s29_l_5_8 s29_l_5_9)) (LevelN_append (LevelN_append s29_l_5_10 s29_l_5_11) (LevelN_append s29_l_5_12 s29_l_5_13))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 149 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_0 : List (List Nat) := [[w0,w4,w2,w1,w190,w3],[w0,w4,w2,w1,w3,w20],[w0,w4,w2,w1,w20],[w324,w0,w4,w2,w1],[w8,w25,w4,w2,w1,w3],[w25,w50,w4,w2,w1,w3],[w25,w0,w4,w1,w7,w3],[w25,w0,w4,w1,w3,w24],[w25,w0,w4,w2,w1,w3,w27],[w19,w25,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 288 [1009689480918721520,4563929856171310655,3175284900655005790,9432674455987749212,445294306631239804,1446832016968210006,729357481993301115,13262835334894325054,15411332622271884663,8908392419172610048,3315404819085124029,3095626862856876975,12751026121598514400,12917533106466204450,3110721766229227954,11177260463136918507,2992936191422877083,17951944671501076783,17955742435643771313,17307387107196079072,11237590342515408906,13695237714739968923,68663268297621259,1210061612110516013,11301527013211246848,17294226395967385831,17013210640388402454,3260641168122194945,15055536803712737040,130299]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_1 : List (List Nat) := [[w21,w0,w4,w2,w1,w65,w3],[w0,w4,w2,w1,w65,w3],[w56,w0,w4,w2,w1,w3],[w21,w0,w4,w2,w1,w3,w117],[w0,w4,w2,w1,w3,w117],[w118,w0,w4,w2,w1,w3],[w21,w0,w4,w2,w325,w1,w3],[w21,w0,w4,w1,w7,w3],[w28,w21,w0,w4,w1,w3],[w21,w0,w4,w1,w3,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 232 [2354311861968630959,4445884815177821956,2373977146113854255,2696019438325819951,3391818820241077298,7359133743486939890,17469201300618014946,1147611341107880502,3526405387385439475,3526405645605598223,7130657632867906319,16317371731352305954,4553744375813924992,2843653019890819883,1215848819144485618,153195036961803774,17461286111060042530,15416459428933955450,2315648418196157551,2450033831897498354,17739453555666717759,63615567102668800,12628449670500324090,10014227816703826680,550760674]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_2 : List (List Nat) := [[w42,w21,w0,w4,w1,w3],[w21,w0,w4,w2,w1,w3,w27],[w19,w21,w0,w4,w2,w1,w3],[w193,w8,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w52,w1,w3],[w0,w4,w2,w52,w1,w3],[w56,w8,w0,w4,w2,w1,w3],[w8,w0,w4,w151,w2,w1,w3],[w194,w8,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 124 [17356910352906086128,2661647091862921252,8008014906452017743,15059949339473285159,914154839611454418,18045808191697395935,13183371690514514566,2526008803749097268,17664636586637280067,4916119755941310374,3452936668432757267,2368625600495560443,3813224158692044840,16124590864896937327,20249120]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_3 : List (List Nat) := [[w8,w0,w4,w2,w1,w3,w62],[w0,w4,w2,w1,w3,w62],[w69,w8,w0,w4,w2,w1,w3],[w69,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w1,w120,w3],[w32,w8,w4,w2,w1,w3],[w8,w0,w4,w2,w7,w3],[w8,w0,w4,w26,w2,w1,w3],[w8,w0,w4,w2,w1,w3,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_3 : LevelN true s29_T 6 s29_d_6_3 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 186 [4967806785043889199,1135737535059454772,1135738561273784053,17682658462874423541,572522367946126672,4751633992006250623,5904640438929442639,7737729663725037071,868275591060714271,1517680148943527868,17892778552591597951,3110598535100183786,5079875611316144115,17762012148641582868,4232591638783164263,7999434980209698035,13040822808442099451,12990492094448348091,18036834019812113339,9799322431017399220,17650766168433203184,2332607661104708223,3967095917756877810,4273430547435]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_4 : List (List Nat) := [[w42,w8,w0,w4,w2,w1,w3],[w8,w18,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w3,w27],[w0,w4,w2,w197,w1,w3],[w0,w4,w2,w1,w191,w3],[w50,w0,w4,w2,w1,w7,w3],[w28,w50,w0,w4,w2,w1,w3],[w198,w32,w0,w4,w2,w1,w3],[w32,w0,w4,w2,w121,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_4 : LevelN true s29_T 6 s29_d_6_4 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 167 [276958367995447280,15345013934175093327,4753255631234735089,17527363202507390591,4904762995916246792,3412422147827601217,3393726817725851901,1019864071672117502,9507741965173803048,9508382297084536354,1455435786929893905,4752910725607231297,10333774409113145179,1297605575706638583,1097736058269021214,1858068904785774846,11282345046363280575,414216373893006735,7403679524287]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_5 : List (List Nat) := [[w0,w4,w2,w121,w1,w3],[w118,w32,w0,w4,w2,w1,w3],[w32,w0,w4,w199,w2,w1,w3],[w32,w0,w4,w2,w1,w96,w3],[w0,w4,w2,w1,w96,w3],[w69,w32,w0,w4,w2,w1,w3],[w32,w0,w4,w2,w1,w7,w3],[w32,w28,w0,w4,w2,w1,w3],[w32,w0,w4,w2,w1,w3,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_5 : LevelN true s29_T 6 s29_d_6_5 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 116 [13669572840200599231,13797891424343188013,1436962682279235110,17456228986640073028,7060159595891390363,8429250569252915187,6249015747667767601,12378414189035659350,12349431409561252931,17964667727174864672,2157430867079463949,174439722797469554,1005614383340011743,7060679]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_6 : List (List Nat) := [[w32,w42,w0,w4,w2,w1,w3],[w32,w0,w4,w2,w1,w3,w27],[w29,w0,w4,w2,w1,w7,w3],[w29,w0,w4,w2,w1,w3],[w0,w4,w1,w7,w3,w24],[w42,w0,w4,w1,w7,w3],[w0,w4,w2,w1,w9,w7,w3],[w0,w4,w2,w1,w3,w81],[w31,w0,w4,w2,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_6 : LevelN true s29_T 6 s29_d_6_6 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 180 [8133387625940599360,15635705367796893949,12837369055491930884,4275727144463364851,2440690414654801493,11212593338143336697,18387980932242716815,14191336243668565963,2364160829136055487,3035445934672450034,3680305189600043038,154071279585919489,2237969880831020831,14920708079633887743,1323249268112756210,16132722631480505295,2468608389234503457,2473134073388528847,6721048297725088365,226]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_7 : List (List Nat) := [[w31,w0,w4,w2,w1,w3],[w200,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w3,w192],[w28,w0,w4,w1,w3,w24],[w195,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w63,w3],[w22,w0,w4,w2,w1,w3,w24],[w22,w0,w4,w2,w1,w3],[w22,w4,w2,w1,w3,w24],[w22,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_7 : LevelN true s29_T 6 s29_d_6_7 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 341 [3559345720613162639,17363017443457368851,6898376357704943663,21475808316347860,17524706155386178038,17302705674369708576,1008981139907215369,17784648889504105935,11457244928773578604,1369184031510758913,14919870119421942803,5989207035848204293,10157815787742505456,11457203609222052303,3477911776007291698,17294178896316084703,1293929949570527331,17536862948918968064,17356959066356834215,220119364748656499,9962244984611753491,7647827567670930719,14059661072561166422,16764830417595674719,8758296174176379058,14986847649727490295,4789528854313171111,2893600842089376296,13533073386173442255,16108093976970045472,13463451209954098993,10029105421277103984,12829393223038995698,160156920]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_8 : List (List Nat) := [[w153,w4,w2,w1,w3,w24],[w0,w4,w2,w1,w3,w24,w27],[w61,w0,w4,w2,w1,w3,w24],[w61,w0,w4,w2,w1,w3],[w152,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w119,w3],[w42,w0,w4,w2,w1,w3,w27],[w196,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w54,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_8 : LevelN true s29_T 6 s29_d_6_8 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 237 [2247252387794395133,2459514040532062754,2173759960745235197,14926072506642178271,3603355857406784956,18144775334178993055,428090924291530716,6257019896916467524,15501161232449213285,2264586523984745462,4712267143586640423,3527498693640844052,43052541737234498,1508787170340441807,294410061499694924,24301407237873422,3878220252500209969,14919441361645286815,5068069060333662495,15786002871345951778,18280716028355862852,7347164664823656935,9152431956631295327,6878672449733664255,6874047695298725368,86498657908696423]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_9 : List (List Nat) := [[w82,w0,w4,w2,w1,w3,w27],[w82,w0,w4,w2,w1,w3],[w69,w0,w4,w2,w1,w3,w27],[w0,w4,w201,w2,w1,w3,w27],[w0,w4,w2,w1,w3,w27,w81],[w202,w0,w4,w2,w1,w3,w27],[w97,w0,w4,w2,w1,w3,w27],[w97,w0,w4,w2,w1,w3],[w326,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_9 : LevelN true s29_T 6 s29_d_6_9 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 130 [2256855035554100243,4832696797838532805,17730602421039723571,17704810403255557984,10358549688864215000,12978796175182530556,2157700376009383408,152095376029643444,4746547789419069919,7065675498895918125,652442722704110118,1004904764010680543,2292086190856265541,3678432850128295265,17373403810351412036,306349178593129]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6_10 : List (List Nat) := [[w0,w4,w2,w47,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6_10 : LevelN true s29_T 6 s29_d_6_10 := levelStep_fast (nl := 149) (nx := s29_x_5) (decHints s29_P 41 [3405248122598325519,1092298016565514719,1119695523341820461,1239454319835357469,3]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_6 : List (List Nat) := (((s29_d_6_0 ++ s29_d_6_1) ++ (s29_d_6_2 ++ (s29_d_6_3 ++ s29_d_6_4))) ++ ((s29_d_6_5 ++ (s29_d_6_6 ++ s29_d_6_7)) ++ (s29_d_6_8 ++ (s29_d_6_9 ++ s29_d_6_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append (LevelN_append (LevelN_append s29_l_6_0 s29_l_6_1) (LevelN_append s29_l_6_2 (LevelN_append s29_l_6_3 s29_l_6_4))) (LevelN_append (LevelN_append s29_l_6_5 (LevelN_append s29_l_6_6 s29_l_6_7)) (LevelN_append s29_l_6_8 (LevelN_append s29_l_6_9 s29_l_6_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 94 = s29_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_7_0 : List (List Nat) := [[w25,w0,w4,w2,w1,w3],[w21,w0,w4,w2,w1,w3],[w8,w0,w4,w2,w1,w3],[w50,w0,w4,w2,w1,w3],[w32,w0,w4,w2,w1,w3],[w0,w4,w2,w1,w7,w3],[w28,w0,w4,w2,w1,w3],[w0,w4,w26,w2,w1,w3],[w0,w4,w2,w1,w3,w24],[w42,w0,w4,w2,w1,w3],[w18,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 94) (nx := s29_x_6) (decHints s29_P 739 [5045526940050523140,13835342889136173070,16431352939217290690,1005956512545523651,12745464220205113377,12421561400484930041,2370132115251680684,15069956539585460947,16430508152984875259,777645730678021898,995870290238687647,17569154634732284703,6980435447539252720,17761446502042220138,18018622826165301457,10660353539520606433,5171509031364391471,15342952769560568606,16392341220210642423,16380422202447935443,17523523415719240432,7012475572941022082,15272041691247538401,17600522875643900129,2277838421352308609,8133362354736628216,17829492488509725128,7734570398440087873,8055527612722670789,14338809455225270744,4966887938461990255,13602765817984593473,13190476840075840710,3599308123539943787,12350261151983268267,17005757066875936513,18405988678572760354,13480668671323030039,4134025365029630799,7682965172245181363,12698749715923821138,2235227013133639219,9579739694547088166,17311908298734698159,16384188904211087431,2162024729257509633,17429787211398267103,16374537592495615862,15199649717347884547,1013476981261349088,7418377593731645204,5864057674940151343,1373666128556455392,1157952930264783951,2520890499294031982,17830063679834164751,18084344916595405124,4579321777505817154,637269039086965745,5936095465677357375,15199738842292508770,13915266276957098002,16142583863594775089,6940135399225311299,14988839427357475041,13847775012420787720,6121534375487029492,5827462254154419713,1010529251520220673,2167582166790242321,1519209604529984532,1017108810853062241,2449973924284337683,15785402498503345136,15334841402913652961,16222001171359571716,188674]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_7_1 : List (List Nat) := [[w0,w4,w2,w1,w3,w27],[w19,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 94) (nx := s29_x_6) (decHints s29_P 118 [1106656193695256347,7274915627953698239,3674514283302951921,1433022208031175771,1973057240972729115,1116642568507039285,3167595158380540559,4702005462046020579,17357261440748174321,1008720430388797832,18167368030590270249,12867030405031781236,3594187177199546863,930062]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_7 : List (List Nat) := (s29_d_7_0 ++ s29_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append s29_l_7_0 s29_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_7 : 13 = s29_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_8 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 13) (nx := s29_x_7) (decHints s29_P 35 [3874278944315401573,3338959898619430671,12502267580863401411,2700316915]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_8 := toC16 s29_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_8 : 1 = s29_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 9870352142957185274
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := []
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,6,11],[0,2,9,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,64,2048]
def s30_QM : List Nat := [1,4,512,1024,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 0 0 31 3 5 32 1057 32767 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 0 []) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_x_3 := toC16 s30_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_3 : 1 = s30_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T : Nat := 12306273760625339080
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := []
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[3,6,13],[1,2,4,5,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [8,64,8192]
def s31_QM : List Nat := [2,4,16,32,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 0 0 31 3 5 32 1057 32767 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 0 []) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 264027556895392682
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s32_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[7,9],[0,6,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [128,512]
def s32_QM : List Nat := [1,64,1024,2048,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 2 7 128 129 16383 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_3 : 1 = s32_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 270462062151393232
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s33_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (6148820867675914240,5,[1,2,3],false) := mkSlice (w := 16) s33_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (17361641481138401520,4,[4,3,0,1],true) := mkSlice (w := 4) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (18374966859414961920,4,[4,2,0,1],true) := mkSlice (w := 8) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (3689348814741910323,4,[3,0,4,2],false) := mkSlice (w := 0) s33_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s33_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_7 : SliceProp true s33_R s33_T (4919131752989213764,3,[2,3,4],false) := mkSlice (w := 2) s33_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(6148914691236517205,6,[2,1,3,4],false),(12297829382473034410,6,[1,2,3,4],false),(6148820867675914240,5,[1,2,3],false),(17361641481138401520,4,[4,3,0,1],true),(18374966859414961920,4,[4,2,0,1],true),(3689348814741910323,4,[3,0,4,2],false),(281470681808895,4,[1,3,2,0],false),(4919131752989213764,3,[2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s33_s_0
  · exact s33_s_1
  · exact s33_s_2
  · exact s33_s_3
  · exact s33_s_4
  · exact s33_s_5
  · exact s33_s_6
  · exact s33_s_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(2,1,2)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(0,3,4)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(1,[]),(1,[(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[(3,0,1),(1,2,4)]),(1,[(3,0,1),(2,2,4)]),(1,[(3,0,1)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2),(2,1,4)]),(1,[(1,0,2)]),(1,[(1,0,2),(0,1,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,1,2),(3,0,4)]),(1,[(1,1,2),(0,3,4)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(2,[]),(2,[(0,0,1)]),(2,[(3,0,1)]),(2,[(1,1,2)]),(2,[(3,1,2)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[4,7,9,11,12,15,22,23,24,25],[0,1,3,5,13,16,18,20,26,27,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [16,128,512,2048,4096,32768,4194304,8388608,16777216,33554432]
def s33_QM : List Nat := [1,2,8,32,8192,65536,262144,1048576,67108864,134217728,268435456,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 46 46 8191 10 13 8192 (ofL [4504149450301441,144132782409646112]) (ofL [1152921504606846975,1152921504606846975,1023]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_P : List (List Nat) := [[41,42,43,0,45,36,14,44,48,46,47,49,8,50,19,5],[23,55,56,57,29,34,12,18,1,15,51,52,53,54,20,3],[21,61,62,24,7,27,66,28,30,9,35,13,40,22,4,25],[6,26,31,10,32,33,11,37,16,17,2,38,58,59,60,63],[64,65,67,68,69,39,70]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_4 : List (List Nat) := [[w0,w4,w94,w7,w3],[w122,w0,w4,w94,w3],[w49,w0,w98,w7,w3],[w122,w0,w4,w7,w3],[w14,w0,w4,w2,w203]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_4 := toC16 s33_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_4 : 5 = s33_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_5_0 : List (List Nat) := [[w327,w0,w4,w2,w1,w3],[w34,w0,w90,w2,w1,w3],[w28,w0,w4,w6,w1,w3],[w0,w4,w2,w41,w1,w3],[w0,w4,w2,w328,w1],[w0,w4,w2,w329,w1,w3],[w0,w4,w2,w330,w3],[w0,w4,w94,w2,w1,w3],[w0,w4,w94,w2,w3],[w49,w0,w98,w2,w1,w3],[w49,w0,w4,w1,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_0 : LevelN true s33_T 5 s33_d_5_0 := levelStep_fast (nl := 5) (nx := s33_x_4) (decHints s33_P 38 [1282134187082515520,4916598812968883403,714133248162619]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_5_1 : List (List Nat) := [[w28,w49,w0,w4,w1,w3],[w0,w4,w331,w1,w3],[w122,w0,w4,w2,w1,w3],[w122,w0,w4,w1,w3],[w0,w98,w4,w2,w7,w3],[w14,w0,w98,w4,w2,w3],[w0,w4,w204,w2,w1,w3],[w0,w4,w332,w2,w1,w3],[w0,w4,w2,w1,w203],[w205,w14,w0,w4,w2,w3],[w0,w114,w4,w2,w1,w3],[w0,w206,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_1 : LevelN true s33_T 5 s33_d_5_1 := levelStep_fast (nl := 5) (nx := s33_x_4) (decHints s33_P 47 [12998265951291965666,6566987908940608948,6710950810891062091,15550931861360441197,520]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_5_2 : List (List Nat) := [[w207,w0,w2,w1,w3],[w0,w4,w2,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5_2 : LevelN true s33_T 5 s33_d_5_2 := levelStep_fast (nl := 5) (nx := s33_x_4) (decHints s33_P 14 [8073787363693707588,7]) s33_cfg s33_l_4 s33_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_5 : List (List Nat) := (s33_d_5_0 ++ (s33_d_5_1 ++ s33_d_5_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := (LevelN_append s33_l_5_0 (LevelN_append s33_l_5_1 s33_l_5_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_5 := toC16 s33_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_5 : 25 = s33_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_6_0 : List (List Nat) := [[w0,w90,w4,w2,w1,w3],[w0,w4,w2,w6,w1,w3],[w35,w0,w4,w2,w1,w3],[w49,w0,w4,w2,w1,w3],[w0,w98,w4,w2,w1,w3],[w0,w4,w2,w1,w67,w3],[w205,w0,w4,w2,w1,w3],[w34,w0,w4,w2,w1,w3],[w0,w4,w80,w2,w1,w3],[w0,w4,w2,w1,w7,w3],[w28,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_0 : LevelN true s33_T 6 s33_d_6_0 := levelStep_fast (nl := 25) (nx := s33_x_5) (decHints s33_P 351 [16999922159178703459,177138543381053659,3904673671957094944,13267046010494768646,6931133307215151360,5835258901863542798,3747558930528608885,1207321087935145059,4340359840417366468,10050697427762028580,6655278059922612835,17442195138949550412,13984000865876460080,2633589161307555782,6156719827587252449,1080883784205623601,11250661433381559829,7366693898843630764,5140140061794255123,13380512409161878542,2603566266798454321,14825868696499519764,1066726416737906702,1081990364260297851,1112417759706087689,12763554520790028379,13455554722313605121,68745399226]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_6_1 : List (List Nat) := [[w14,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6_1 : LevelN true s33_T 6 s33_d_6_1 := levelStep_fast (nl := 25) (nx := s33_x_5) (decHints s33_P 31 [12745222405564196355,13898038085075555585,2000667151303]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_6 : List (List Nat) := (s33_d_6_0 ++ s33_d_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := (LevelN_append s33_l_6_0 s33_l_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_6 := toC16 s33_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_6 : 12 = s33_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_7 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_7 : LevelN true s33_T 7 s33_d_7 := levelStep_fast (nl := 12) (nx := s33_x_6) (decHints s33_P 27 [12181733682911786547,3179068275530313912,25325960043]) s33_cfg s33_l_6 s33_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_7 := toC16 s33_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_7 : 1 = s33_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T : Nat := 551699372617238440
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s34_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s34_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s34_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (1085102592571150095,4,[3,0,1],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(14757395258967641292,4,[0,2,3],false),(1085102592571150095,4,[3,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
  · exact s34_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[3,5,9,10],[1,2,4,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [8,32,512,1024]
def s34_QM : List Nat := [2,4,16,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 4 4 63 4 6 64 266305 16777215 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_P : List (List Nat) := [[0,1,3,2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 9 [33143745747936]) s34_cfg (LevelN_nil true s34_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 1 = s34_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 6 := lowSearch s34_B s34_l_5 (by decide +kernel)

def s35_T : Nat := 2229315832208432880
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s35_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_Z : List SliceD := [(2459565876494606882,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ p ∈ s35_Z, SliceProp true s35_R s35_T p := by
  intro p hp
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s35_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[7,9,10,12],[1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [128,512,1024,4096]
def s35_QM : List Nat := [2,4,8,256,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 127 4 7 128 2113665 268435455 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [1760]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_n_4 : 1 = s35_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T : Nat := 240383298068939606
def s36_R : List Nat := [0,1,2,3]
def s36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s36_B s10_B s10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_Z_ok : ∀ p ∈ s36_Z, SliceProp true s36_R s36_T p := by
  intro p hp
  simp only [s36_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s36_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[2,4,9],[0,3,5,10,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [4,16,512]
def s36_QM : List Nat := [1,8,32,1024,2048,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 1 1 127 3 7 128 16513 2097151 s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 2 [2016]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s36_x_4 := toC16 s36_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_n_4 : 1 = s36_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T : Nat := 16918030148870662856
def s37_R : List Nat := [0,1,2,3]
def s37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s37_B : baseOK s37_T s37_R s37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_Z : List SliceD := []
theorem s37_Z_ok : ∀ p ∈ s37_Z, SliceProp true s37_R s37_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_t : Tabs := (s37_C.map (mkCut true s37_Z),[],[[]],[3,9,14],[1,2,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_tp : TabsP true s37_R s37_T s37_t := mkTabsP (cutsGood s37_Z_ok (by decide +kernel)) (by decide +kernel)
def s37_PM : List Nat := [8,512,16384]
def s37_QM : List Nat := [2,4,256,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_C16 := toC16 s37_t.cuts
def s37_K16 := toC16 (s37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_cfg : DagCfg true s37_R s37_T s37_E s37_t 0 0 31 3 5 32 1057 32767 s37_PM s37_QM s37_C16 s37_K16 := mkDagCfg s37_B s37_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_d_3 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_l_3 : LevelN true s37_T 3 s37_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s37_P 0 []) s37_cfg (LevelN_nil true s37_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s37_x_3 := toC16 s37_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_n_3 : 1 = s37_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 4 := lowSearch s37_B s37_l_3 (by decide +kernel)

def s38_T : Nat := 16993416067702636
def s38_R : List Nat := [0,1,2,3,4]
def s38_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s38_s_0 : SliceProp true s38_R s38_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s38_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_1 : SliceProp true s38_R s38_T (12297829382473034410,6,[1,4,2,3],false) := mkSlice (w := 1) s38_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_2 : SliceProp true s38_R s38_T (3689348814741910323,6,[2,0,4,3],false) := mkSlice (w := 0) s38_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_3 : SliceProp true s38_R s38_T (71777214294589695,5,[0,4,1,2],false) := mkSlice (w := 0) s38_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_4 : SliceProp true s38_R s38_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s38_B s36_B s36_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_5 : SliceProp true s38_R s38_T (281470681808895,5,[1,3,0,2],false) := mkSlice (w := 0) s38_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_6 : SliceProp true s38_R s38_T (14757395258967641292,4,[2,4,3,0],true) := mkSlice (w := 2) s38_B s37_B s37_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_7 : SliceProp true s38_R s38_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s38_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s38_s_8 : SliceProp true s38_R s38_T (361700864190383365,3,[1,3,4],false) := mkSlice (w := 0) s38_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_Z : List SliceD := [(6148914691236517205,6,[1,2,3,4],false),(12297829382473034410,6,[1,4,2,3],false),(3689348814741910323,6,[2,0,4,3],false),(71777214294589695,5,[0,4,1,2],false),(17361641481138401520,5,[0,1,3,4],false),(281470681808895,5,[1,3,0,2],false),(14757395258967641292,4,[2,4,3,0],true),(6148820867675914240,4,[1,2,3],false),(361700864190383365,3,[1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_Z_ok : ∀ p ∈ s38_Z, SliceProp true s38_R s38_T p := by
  intro p hp
  simp only [s38_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s38_s_0
  · exact s38_s_1
  · exact s38_s_2
  · exact s38_s_3
  · exact s38_s_4
  · exact s38_s_5
  · exact s38_s_6
  · exact s38_s_7
  · exact s38_s_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,1,2)]),(1,[]),(1,[(1,0,3)]),(1,[(2,2,3)]),(2,[]),(3,[]),(4,[]),(4,[(1,1,2)]),(5,[]),(5,[(1,0,1)]),(6,[]),(7,[]),(7,[(1,0,2)]),(8,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_t : Tabs := (s38_C.map (mkCut true s38_Z),[],[[]],[2,5,9,11,14,18,19,20],[1,4,7,13,15,17,22,26,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_tp : TabsP true s38_R s38_T s38_t := mkTabsP (cutsGood s38_Z_ok (by decide +kernel)) (by decide +kernel)
def s38_PM : List Nat := [4,32,512,2048,16384,262144,524288,1048576]
def s38_QM : List Nat := [2,16,128,8192,32768,131072,4194304,67108864,134217728,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_C16 := toC16 s38_t.cuts
def s38_K16 := toC16 (s38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_cfg : DagCfg true s38_R s38_T s38_E s38_t 16 16 1023 8 10 1024 (ofL [1127000493261825,1025]) (ofL [1152921504606846975,1048575]) s38_PM s38_QM s38_C16 s38_K16 := mkDagCfg s38_B s38_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_P : List (List Nat) := [[7,0,6,1,8,12,9,3,10,13,11,15,4,16,14,2],[5,17]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_d_5 : List (List Nat) := [[w0,w204,w2,w1,w67,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_5 : LevelN true s38_T 5 s38_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s38_P 3 [1538]) s38_cfg (LevelN_nil true s38_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_x_5 := toC16 s38_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_5 : 1 = s38_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_d_6 : List (List Nat) := [[w0,w2,w1,w67,w3],[w28,w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_6 : LevelN true s38_T 6 s38_d_6 := levelStep_fast (nl := 1) (nx := s38_x_5) (decHints s38_P 65 [1949554319799988963,7666624860300247267,1529916154012640827,13301803986820866423,18260737889946432,180]) s38_cfg s38_l_5 s38_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_x_6 := toC16 s38_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_6 : 2 = s38_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_d_7 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_l_7 : LevelN true s38_T 7 s38_d_7 := levelStep_fast (nl := 2) (nx := s38_x_6) (decHints s38_P 25 [3115964144870848225,9263985007200044258]) s38_cfg s38_l_6 s38_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s38_x_7 := toC16 s38_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_n_7 : 1 = s38_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 8 := lowSearch s38_B s38_l_7 (by decide +kernel)

def s39_T : Nat := 264582080123108352
def s39_R : List Nat := [0,1,2,3,4]
def s39_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,8,12),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s39_s_0 : SliceProp true s39_R s39_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s39_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_Z : List SliceD := [(3689348814741910323,6,[0,3,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_Z_ok : ∀ p ∈ s39_Z, SliceProp true s39_R s39_T p := by
  intro p hp
  simp only [s39_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s39_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_t : Tabs := (s39_C.map (mkCut true s39_Z),[],[[]],[11,13,14,16,19,21],[5,6,9,18,20,27,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_tp : TabsP true s39_R s39_T s39_t := mkTabsP (cutsGood s39_Z_ok (by decide +kernel)) (by decide +kernel)
def s39_PM : List Nat := [2048,8192,16384,65536,524288,2097152]
def s39_QM : List Nat := [32,64,512,262144,1048576,134217728,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_C16 := toC16 s39_t.cuts
def s39_K16 := toC16 (s39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_cfg : DagCfg true s39_R s39_T s39_E s39_t 1 1 127 6 7 128 34630287489 4398046511103 s39_PM s39_QM s39_C16 s39_K16 := mkDagCfg s39_B s39_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_d_6 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_l_6 : LevelN true s39_T 6 s39_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s39_P 2 [131040]) s39_cfg (LevelN_nil true s39_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s39_x_6 := toC16 s39_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_n_6 : 1 = s39_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 7 := lowSearch s39_B s39_l_6 (by decide +kernel)

def s40_T : Nat := 4353490521388922
def s40_R : List Nat := [0,1,2,3,4]
def s40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s40_B : baseOK s40_T s40_R s40_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s40_s_0 : SliceProp true s40_R s40_T (1085102592571150095,6,[0,1,4,3],false) := mkSlice (w := 0) s40_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_Z : List SliceD := [(1085102592571150095,6,[0,1,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_Z_ok : ∀ p ∈ s40_Z, SliceProp true s40_R s40_T p := by
  intro p hp
  simp only [s40_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s40_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_t : Tabs := (s40_C.map (mkCut true s40_Z),[],[[]],[1,5,6,9,10,17],[0,2,7,11,21,25,26])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_tp : TabsP true s40_R s40_T s40_t := mkTabsP (cutsGood s40_Z_ok (by decide +kernel)) (by decide +kernel)
def s40_PM : List Nat := [2,32,64,512,1024,131072]
def s40_QM : List Nat := [1,4,128,2048,2097152,33554432,67108864]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_C16 := toC16 s40_t.cuts
def s40_K16 := toC16 (s40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_cfg : DagCfg true s40_R s40_T s40_E s40_t 1 1 127 6 7 128 34630287489 4398046511103 s40_PM s40_QM s40_C16 s40_K16 := mkDagCfg s40_B s40_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_d_6 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_l_6 : LevelN true s40_T 6 s40_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s40_P 2 [139232]) s40_cfg (LevelN_nil true s40_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s40_x_6 := toC16 s40_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_n_6 : 1 = s40_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 7 := lowSearch s40_B s40_l_6 (by decide +kernel)

def s41_T : Nat := 551972051500990376
def s41_R : List Nat := [0,1,2,3,4]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s41_s_0 : SliceProp true s41_R s41_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s41_B s34_B s34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_Z_ok : ∀ p ∈ s41_Z, SliceProp true s41_R s41_T p := by
  intro p hp
  simp only [s41_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s41_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_t : Tabs := (s41_C.map (mkCut true s41_Z),[],[[]],[3,5,11,13,14,25,26],[1,4,6,17,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_tp : TabsP true s41_R s41_T s41_t := mkTabsP (cutsGood s41_Z_ok (by decide +kernel)) (by decide +kernel)
def s41_PM : List Nat := [8,32,2048,8192,16384,33554432,67108864]
def s41_QM : List Nat := [2,16,64,131072,134217728,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_C16 := toC16 s41_t.cuts
def s41_K16 := toC16 (s41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_cfg : DagCfg true s41_R s41_T s41_E s41_t 1 1 127 7 7 128 4432676798593 562949953421311 s41_PM s41_QM s41_C16 s41_K16 := mkDagCfg s41_B s41_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_d_6 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_l_6 : LevelN true s41_T 6 s41_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s41_P 2 [118752]) s41_cfg (LevelN_nil true s41_T 5) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s41_x_6 := toC16 s41_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_n_6 : 1 = s41_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 7 := lowSearch s41_B s41_l_6 (by decide +kernel)

def s42_T : Nat := 263464598351905704
def s42_R : List Nat := [0,1,2,3]
def s42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s42_B : baseOK s42_T s42_R s42_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s42_s_0 : SliceProp true s42_R s42_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s42_B s10_B s10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_Z_ok : ∀ p ∈ s42_Z, SliceProp true s42_R s42_T p := by
  intro p hp
  simp only [s42_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s42_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_t : Tabs := (s42_C.map (mkCut true s42_Z),[],[[]],[3,5,8],[0,1,2,4,10,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_tp : TabsP true s42_R s42_T s42_t := mkTabsP (cutsGood s42_Z_ok (by decide +kernel)) (by decide +kernel)
def s42_PM : List Nat := [8,32,256]
def s42_QM : List Nat := [1,2,4,16,1024,2048,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_C16 := toC16 s42_t.cuts
def s42_K16 := toC16 (s42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_cfg : DagCfg true s42_R s42_T s42_E s42_t 1 1 255 3 8 256 65793 16777215 s42_PM s42_QM s42_C16 s42_K16 := mkDagCfg s42_B s42_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_d_4 : List (List Nat) := [[w0,w4,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_l_4 : LevelN true s42_T 4 s42_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s42_P 2 [1248]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s42_x_4 := toC16 s42_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_n_4 : 1 = s42_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 5 := lowSearch s42_B s42_l_4 (by decide +kernel)

def s43_T : Nat := 4484813441461994
def s43_R : List Nat := [0,1,2,3,4]
def s43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s43_B : baseOK s43_T s43_R s43_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s43_s_0 : SliceProp true s43_R s43_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s43_B s42_B s42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_Z_ok : ∀ p ∈ s43_Z, SliceProp true s43_R s43_T p := by
  intro p hp
  simp only [s43_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s43_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_t : Tabs := (s43_C.map (mkCut true s43_Z),[],[[]],[3,6,10,13,17],[2,4,8,12,21,22,25,26,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_tp : TabsP true s43_R s43_T s43_t := mkTabsP (cutsGood s43_Z_ok (by decide +kernel)) (by decide +kernel)
def s43_PM : List Nat := [8,64,1024,8192,131072]
def s43_QM : List Nat := [4,16,256,4096,2097152,4194304,33554432,67108864,536870912]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_C16 := toC16 s43_t.cuts
def s43_K16 := toC16 (s43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_cfg : DagCfg true s43_R s43_T s43_E s43_t 1 1 511 5 9 512 68853957121 35184372088831 s43_PM s43_QM s43_C16 s43_K16 := mkDagCfg s43_B s43_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_d_5 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_l_5 : LevelN true s43_T 5 s43_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s43_P 2 [2272]) s43_cfg (LevelN_nil true s43_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s43_x_5 := toC16 s43_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_n_5 : 1 = s43_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 6 := lowSearch s43_B s43_l_5 (by decide +kernel)

def s44_T : Nat := 16927603837134106112
def s44_R : List Nat := [0,1,2,3,4]
def s44_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,18,22),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s44_B : baseOK s44_T s44_R s44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_Z : List SliceD := []
theorem s44_Z_ok : ∀ p ∈ s44_Z, SliceProp true s44_R s44_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_t : Tabs := (s44_C.map (mkCut true s44_Z),[],[[]],[10,22,27,29],[2,6,8,12,18,20,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_tp : TabsP true s44_R s44_T s44_t := mkTabsP (cutsGood s44_Z_ok (by decide +kernel)) (by decide +kernel)
def s44_PM : List Nat := [1024,4194304,134217728,536870912]
def s44_QM : List Nat := [4,64,256,4096,262144,1048576,67108864,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_C16 := toC16 s44_t.cuts
def s44_K16 := toC16 (s44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_cfg : DagCfg true s44_R s44_T s44_E s44_t 0 0 255 4 8 256 16843009 4294967295 s44_PM s44_QM s44_C16 s44_K16 := mkDagCfg s44_B s44_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_d_4 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_l_4 : LevelN true s44_T 4 s44_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s44_P 0 []) s44_cfg (LevelN_nil true s44_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s44_x_4 := toC16 s44_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_n_4 : 1 = s44_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s44_L : LowN true s44_R s44_T 5 := lowSearch s44_B s44_l_4 (by decide +kernel)

def s45_T : Nat := 16918047955805076218
def s45_R : List Nat := [0,1,2,3,4]
def s45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s45_B : baseOK s45_T s45_R s45_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s45_s_0 : SliceProp true s45_R s45_T (3689348814741910323,4,[0,3,2,4],false) := mkSlice (w := 0) s45_B s30_B s30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_Z : List SliceD := [(3689348814741910323,4,[0,3,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_Z_ok : ∀ p ∈ s45_Z, SliceProp true s45_R s45_T p := by
  intro p hp
  simp only [s45_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s45_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_t : Tabs := (s45_C.map (mkCut true s45_Z),[],[[]],[12,19,25,30],[8,17,18,20,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_tp : TabsP true s45_R s45_T s45_t := mkTabsP (cutsGood s45_Z_ok (by decide +kernel)) (by decide +kernel)
def s45_PM : List Nat := [4096,524288,33554432,1073741824]
def s45_QM : List Nat := [256,131072,262144,1048576,16777216,67108864,268435456]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_C16 := toC16 s45_t.cuts
def s45_K16 := toC16 (s45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_cfg : DagCfg true s45_R s45_T s45_E s45_t 1 1 127 4 7 128 2113665 268435455 s45_PM s45_QM s45_C16 s45_K16 := mkDagCfg s45_B s45_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_d_4 : List (List Nat) := [[w0,w4,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_l_4 : LevelN true s45_T 4 s45_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s45_P 1 [0]) s45_cfg (LevelN_nil true s45_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s45_x_4 := toC16 s45_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_n_4 : 1 = s45_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s45_L : LowN true s45_R s45_T 5 := lowSearch s45_B s45_l_4 (by decide +kernel)

def stop_T : Nat := 25349285532417848
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,6,22),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[4,0,3,2,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (4294967295,9,[4,3,2,0,1],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,9,[4,5,3,0,2],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (6148914691236517205,8,[1,4,2,3,5],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18446462603027742720,8,[1,2,0,3,5],false) := mkSlice (w := 16) stop_B s38_B s38_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,7,[4,1,5,0,2],false) := mkSlice (w := 0) stop_B s39_B s39_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (12297829382473034410,7,[3,4,1,5,2],false) := mkSlice (w := 1) stop_B s40_B s40_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,1,5,3,4],false) := mkSlice (w := 0) stop_B s41_B s41_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (3689348813882916864,7,[4,0,3,2],false) := mkSlice (w := 32) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (281470681808895,6,[3,0,1,5,2],false) := mkSlice (w := 0) stop_B s43_B s43_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (18374966859414961920,5,[5,1,0,2,4],true) := mkSlice (w := 8) stop_B s44_B s44_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (17361641481138401520,5,[5,0,1,3,4],true) := mkSlice (w := 4) stop_B s45_B s45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(3689348814741910323,9,[4,0,3,2,5],false),(4294967295,9,[4,3,2,0,1],false),(14757395258967641292,9,[4,5,3,0,2],false),(6148914691236517205,8,[1,4,2,3,5],false),(18446462603027742720,8,[1,2,0,3,5],false),(71777214294589695,7,[4,1,5,0,2],false),(12297829382473034410,7,[3,4,1,5,2],false),(1085102592571150095,7,[0,1,5,3,4],false),(3689348813882916864,7,[4,0,3,2],false),(281470681808895,6,[3,0,1,5,2],false),(18374966859414961920,5,[5,1,0,2,4],true),(17361641481138401520,5,[5,0,1,3,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(1,2,3),(1,1,3)]),(0,[(1,1,3),(3,2,5),(1,2,3)]),(0,[(0,0,2),(1,2,3)]),(0,[(2,0,2),(1,2,3)]),(0,[(1,2,3),(0,0,5)]),(0,[(1,2,3),(0,0,5),(3,1,3)]),(0,[(1,2,3),(0,0,5),(1,1,3)]),(0,[(1,2,3),(0,0,5),(3,0,3),(1,1,7)]),(0,[(1,1,3),(2,2,3)]),(0,[(2,2,3),(2,0,5)]),(0,[(1,1,3),(3,2,5),(2,2,3)]),(0,[(2,0,2),(2,2,3)]),(0,[(1,1,3),(2,0,3)]),(0,[(2,0,3),(1,2,5)]),(0,[(1,1,3),(3,2,5)]),(0,[(1,1,3),(0,0,5)]),(0,[(0,0,2),(3,1,3)]),(0,[(1,1,3),(0,0,2)]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,2),(1,3,5),(3,1,3)]),(0,[(0,0,2),(1,3,5),(1,1,3)]),(0,[(0,0,2),(2,3,5)]),(0,[(1,1,3),(3,0,2)]),(0,[(1,1,3),(2,0,2)]),(0,[(1,1,3),(1,0,2)]),(0,[(2,0,2),(3,1,3)]),(0,[(2,0,2),(2,1,3)]),(0,[(3,1,3),(1,2,5)]),(0,[(0,0,2),(3,1,3),(1,2,6)]),(0,[(2,0,2),(3,1,3),(1,2,6)]),(0,[(3,1,3),(2,0,5)]),(0,[(3,1,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(3,1,3),(3,0,2)]),(0,[(3,1,3),(1,0,2)]),(0,[(2,0,2),(0,1,3)]),(0,[(1,1,2)]),(0,[(1,1,2),(1,2,3)]),(0,[(1,1,2),(3,3,5),(1,2,3)]),(0,[(1,1,2),(1,2,3),(0,0,6)]),(0,[(1,2,3),(0,0,5),(3,1,2)]),(0,[(1,2,3),(0,0,5),(3,0,2),(1,1,7)]),(0,[(1,1,2),(1,2,3),(1,0,3)]),(0,[(1,1,2),(0,0,5),(1,2,3)]),(0,[(1,1,2),(0,0,5),(2,2,3)]),(0,[(1,1,2),(1,2,3),(3,0,3)]),(0,[(1,2,3),(3,0,5),(1,1,2)]),(0,[(1,2,3),(3,0,5),(3,1,2)]),(0,[(1,1,2),(3,2,3)]),(0,[(3,2,3),(1,1,2),(3,3,6)]),(0,[(2,2,3),(1,1,2)]),(0,[(2,2,3),(2,0,1),(3,2,6)]),(0,[(1,1,2),(3,3,5)]),(0,[(0,0,3),(1,1,2)]),(0,[(0,0,3),(3,1,2)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(0,0,3),(1,2,6)]),(0,[(0,0,3),(1,2,5),(3,1,2)]),(0,[(1,1,2),(2,0,3)]),(0,[(0,0,3),(2,1,2)]),(0,[(1,1,2),(1,0,3)]),(0,[(2,0,3),(3,1,2)]),(0,[(2,0,3),(2,1,2)]),(0,[(1,1,2),(2,0,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,1,2),(1,3,5),(3,0,3)]),(0,[(3,1,2),(2,0,5)]),(0,[(1,2,3),(2,0,2),(1,1,6)]),(0,[(3,1,2),(2,0,5),(1,2,3)]),(0,[(3,1,2)]),(0,[(3,1,2),(1,2,3)]),(0,[(3,1,2),(1,2,3),(1,0,3)]),(0,[(3,1,2),(1,2,3),(3,0,3)]),(0,[(0,0,3),(0,1,2)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,1,2),(1,0,3)]),(0,[(2,0,3),(0,1,2)]),(0,[(2,0,1),(1,3,5)]),(0,[(2,0,1),(1,3,5),(1,2,3)]),(0,[(2,0,1),(1,3,5),(3,2,3)]),(0,[(2,0,1),(1,2,5)]),(0,[(2,0,1)]),(0,[(0,2,3),(1,0,1)]),(0,[(0,2,3),(2,0,1)]),(0,[(0,2,3),(0,0,1)]),(0,[(2,0,1),(3,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(1,2,3),(1,0,1)]),(0,[(1,2,3),(2,0,1)]),(0,[(0,0,2),(1,2,3),(2,0,1),(2,3,7)]),(0,[(1,2,3),(0,0,1)]),(0,[(2,0,1),(1,2,3),(1,0,3)]),(0,[(0,0,2),(1,2,3),(1,0,1)]),(0,[(2,0,1),(0,0,2),(1,2,3)]),(0,[(2,0,1),(0,0,2),(2,2,3)]),(0,[(3,2,3),(1,0,1)]),(0,[(3,2,3),(0,0,1)]),(0,[(2,2,3),(1,0,1)]),(0,[(2,2,3),(0,0,1)]),(0,[(2,0,3),(2,0,1)]),(0,[(2,0,1),(0,0,2)]),(0,[(0,0,2),(1,3,5),(1,0,1)]),(0,[(0,0,2),(1,3,5),(3,0,3),(1,1,7)]),(0,[(2,0,1),(0,0,2),(1,3,6)]),(0,[(0,0,2),(1,3,5),(1,0,1),(2,3,7)]),(0,[(0,2,3)]),(0,[(0,2,3),(2,0,5)]),(0,[(1,1,2),(1,3,5)]),(0,[(2,1,2),(3,3,5)]),(0,[(1,2,3),(3,1,5)]),(0,[(1,2,3),(0,0,5),(0,1,3)]),(0,[(1,2,3),(0,0,5),(0,1,2)]),(0,[(1,2,3),(3,0,5),(3,1,3)]),(0,[(1,2,3),(3,0,5),(0,1,3)]),(0,[(1,2,3),(3,0,5),(0,1,2)]),(0,[(1,2,3),(2,0,3)]),(0,[(1,2,3),(1,0,3)]),(0,[(2,0,3),(1,2,5),(1,2,3)]),(0,[(1,2,3),(0,0,2),(2,3,6)]),(0,[(1,2,3),(0,0,5),(0,0,2),(2,3,7)]),(0,[(0,0,2),(1,2,3),(0,0,6)]),(0,[(0,0,2),(1,2,3),(0,0,3)]),(0,[(0,0,2),(1,2,3),(3,0,3)]),(0,[(2,0,2),(1,3,5),(1,2,3)]),(0,[(2,0,2),(1,2,3),(1,0,3)]),(0,[(2,0,2),(1,2,3),(3,0,3)]),(0,[(2,0,2),(1,2,3),(0,0,6)]),(0,[(1,2,3),(0,0,5),(0,0,2),(1,3,7)]),(0,[(0,0,2),(1,3,5),(1,2,3),(3,0,7)]),(0,[(1,2,3),(0,0,5),(3,0,3)]),(0,[(0,0,2),(1,3,5),(3,0,3)]),(0,[(1,2,3),(3,0,5)]),(0,[(2,0,2),(3,3,5)]),(0,[(1,0,2),(1,3,5)]),(0,[(2,0,2),(1,3,5)]),(0,[(3,2,3),(2,0,5)]),(0,[(3,2,3)]),(0,[(2,0,2),(3,2,3)]),(0,[(3,2,3),(2,0,2),(1,3,6)]),(0,[(2,2,3)]),(0,[(2,0,3),(2,2,3)]),(0,[(2,2,3),(2,0,3),(1,2,6)]),(0,[(0,0,3)]),(0,[(0,0,3),(1,2,5)]),(0,[(0,0,3),(0,0,2)]),(0,[(2,0,3),(1,1,5)]),(0,[(2,0,3),(2,2,5),(1,0,1)]),(0,[(2,0,3)]),(0,[(2,0,3),(2,2,5)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,3,5)]),(0,[(0,0,2),(1,3,5),(0,1,3)]),(0,[(0,0,2),(1,3,5),(1,1,3),(3,0,7)]),(0,[(2,0,2),(1,1,5)]),(0,[(2,0,2),(1,1,5),(2,2,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,3,5)]),(1,[]),(1,[(1,2,3)]),(1,[(1,2,3),(1,1,2)]),(1,[(1,2,3),(3,1,5),(1,1,2)]),(1,[(1,2,3),(1,1,2),(0,0,6)]),(1,[(1,2,3),(2,1,2)]),(1,[(1,2,3),(3,1,5),(2,1,2)]),(1,[(1,2,3),(2,0,2)]),(1,[(1,2,3),(3,1,5)]),(1,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(0,0,1)]),(1,[(1,2,3),(0,0,1),(1,2,6)]),(1,[(1,2,3),(2,0,1)]),(1,[(2,2,3),(1,1,5)]),(1,[(0,0,1),(2,2,3),(1,1,6)]),(1,[(2,0,1),(2,2,3),(1,1,6)]),(1,[(2,2,3),(2,0,5)]),(1,[(2,2,3)]),(1,[(0,0,1),(2,2,3)]),(1,[(0,0,1),(1,2,5),(2,2,3)]),(1,[(2,2,3),(2,0,1)]),(1,[(1,1,3)]),(1,[(1,1,3),(1,1,2)]),(1,[(1,1,3),(3,2,5),(1,1,2)]),(1,[(1,1,3),(1,1,2),(0,0,6)]),(1,[(1,1,3),(0,0,5),(1,1,2)]),(1,[(1,1,2),(3,0,5),(1,1,3)]),(1,[(1,1,3),(3,1,2)]),(1,[(3,1,2),(1,1,3),(3,2,6)]),(1,[(2,1,2),(1,1,3)]),(1,[(2,1,2),(1,1,3),(0,0,6)]),(1,[(1,1,3),(3,2,5)]),(1,[(0,0,2),(1,1,3)]),(1,[(1,1,3),(0,0,2),(1,1,6)]),(1,[(1,1,3),(2,0,2)]),(1,[(1,1,3),(2,0,1)]),(1,[(1,1,3),(0,0,5)]),(1,[(2,1,3),(1,2,5)]),(1,[(2,1,3),(2,0,5)]),(1,[(2,1,3),(2,0,5),(1,1,2)]),(1,[(2,1,3)]),(1,[(2,1,3),(1,1,2)]),(1,[(2,1,3),(1,1,2),(0,0,6)]),(1,[(1,1,2),(3,0,5),(2,1,3)]),(1,[(0,0,2),(2,1,3)]),(1,[(2,1,3),(0,0,2),(1,1,6)]),(1,[(2,1,3),(2,0,2)]),(1,[(2,0,3),(1,2,5)]),(1,[(2,0,3),(1,2,5),(1,1,2)]),(1,[(3,1,2),(2,0,3),(1,2,6)]),(1,[(2,0,3),(1,1,5)]),(1,[(2,0,3)]),(1,[(0,1,2)]),(1,[(0,1,2),(2,0,3)]),(1,[(1,1,2),(2,0,3)]),(1,[(2,0,3),(0,0,1),(1,1,2)]),(1,[(2,0,3),(3,1,2)]),(1,[(2,0,3),(2,1,2)]),(1,[(2,0,2),(2,0,3)]),(1,[(2,0,3),(0,0,1)]),(1,[(2,0,3),(0,0,1),(1,2,6)]),(1,[(0,1,2),(2,0,5)]),(1,[(1,1,2),(1,3,5)]),(1,[(3,0,2),(1,1,2),(0,0,6)]),(1,[(1,1,2),(3,3,5)]),(1,[(1,1,2)]),(1,[(2,0,2),(1,1,5),(1,1,2)]),(1,[(1,1,2),(2,0,2)]),(1,[(0,0,1),(1,1,2)]),(1,[(0,0,1),(1,1,2),(0,0,6)]),(1,[(2,0,1),(1,2,5),(1,1,2)]),(1,[(1,1,2),(2,0,1)]),(1,[(2,0,1),(2,2,5),(1,1,2)]),(1,[(2,0,1),(1,1,2),(0,0,6)]),(1,[(1,1,2),(0,0,5)]),(1,[(1,1,2),(0,0,5),(0,0,1),(1,2,7)]),(1,[(0,0,1),(1,2,5),(1,1,2),(3,0,7)]),(1,[(1,1,2),(0,0,5),(0,0,2),(1,1,7)]),(1,[(1,1,2),(3,0,5)]),(1,[(2,0,1),(3,2,5),(1,1,2)]),(1,[(2,0,1),(3,2,5)]),(1,[(3,1,2),(2,0,5)]),(1,[(3,1,2)]),(1,[(2,0,1),(3,1,2)]),(1,[(3,1,2),(2,0,1),(1,2,6)]),(1,[(2,1,2),(2,0,5)]),(1,[(2,1,2)]),(1,[(2,0,2),(2,1,2)]),(1,[(2,1,2),(2,0,2),(1,1,6)]),(1,[(2,0,1),(2,1,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(1,1,5)]),(1,[(0,0,2),(0,0,1)]),(1,[(2,0,2),(1,3,5)]),(1,[(2,0,2),(1,1,5)]),(1,[(2,0,2),(2,1,5)]),(1,[(2,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,5)]),(1,[(0,0,1),(1,2,5),(1,2,3),(3,0,7)]),(1,[(0,0,1),(1,2,5),(3,0,2),(3,3,7)]),(1,[(0,0,1),(2,2,5)]),(1,[(2,0,1),(1,3,5)]),(1,[(2,0,1),(1,2,5)]),(1,[(2,0,1),(2,2,5)]),(1,[(2,0,1)]),(2,[]),(2,[(1,2,4)]),(2,[(0,0,2),(1,2,4)]),(2,[(2,0,2),(1,2,4)]),(2,[(1,2,4),(0,0,5)]),(2,[(2,2,4),(2,0,5)]),(2,[(2,0,2),(2,2,4)]),(2,[(2,0,4),(1,2,5)]),(2,[(1,3,4),(0,0,2)]),(2,[(0,0,2),(1,4,5)]),(2,[(2,0,2),(1,3,4)]),(2,[(2,0,3),(0,2,4)]),(2,[(2,0,3),(1,2,4)]),(2,[(2,0,3),(0,0,2),(1,2,4)]),(2,[(3,2,4),(2,0,3)]),(2,[(2,2,4),(2,0,3)]),(2,[(1,2,3),(1,4,5)]),(2,[(3,0,4),(1,2,4)]),(2,[(3,0,4),(1,2,4),(0,0,6)]),(2,[(1,2,4),(3,0,5)]),(2,[(1,2,4),(0,0,5),(0,0,2),(1,4,7)]),(2,[(2,0,2),(3,4,5)]),(3,[]),(3,[(1,2,3)]),(3,[(2,2,3),(1,2,3)]),(3,[(1,2,3),(0,1,5)]),(3,[(3,1,2)]),(3,[(3,2,3)]),(3,[(2,2,3),(3,2,3)]),(3,[(0,1,2)]),(3,[(0,2,3)]),(3,[(2,1,2)]),(3,[(2,2,3)]),(3,[(2,2,3),(1,1,2)]),(3,[(1,0,4),(1,2,3),(0,1,6)]),(3,[(2,0,4),(1,2,3),(0,1,6)]),(3,[(0,1,3)]),(3,[(0,1,3),(1,2,5)]),(3,[(0,1,3),(2,2,5)]),(3,[(2,1,3),(2,2,5)]),(3,[(2,1,3)]),(3,[(0,1,3),(1,2,3)]),(3,[(1,0,4),(1,2,3),(3,1,6)]),(3,[(2,0,4),(1,2,3),(3,1,6)]),(3,[(1,2,3),(3,1,5)]),(3,[(2,1,2),(0,3,5)]),(3,[(3,2,3),(1,2,3)]),(3,[(3,1,3)]),(3,[(3,2,3),(0,1,3)]),(3,[(0,1,2),(1,3,5)]),(3,[(0,1,2),(2,3,5)]),(3,[(2,1,2),(2,3,5)]),(3,[(2,1,3),(1,2,5)]),(3,[(2,1,3),(1,2,3)]),(3,[(0,1,2),(3,3,5)]),(3,[(2,1,2),(1,3,5)]),(3,[(1,2,3),(1,1,2)]),(3,[(1,1,2),(1,3,5)]),(3,[(1,1,3),(0,2,5)]),(3,[(1,1,3),(3,2,5)]),(3,[(1,1,3)]),(3,[(1,2,3),(3,1,5),(0,1,3)]),(3,[(1,0,4),(3,1,2),(1,3,6)]),(3,[(2,0,4),(3,1,2),(1,3,6)]),(3,[(2,2,3),(1,1,5)]),(3,[(3,2,3),(1,1,5)]),(3,[(1,0,4),(3,1,2),(2,3,6)]),(3,[(2,0,4),(3,1,2),(2,3,6)]),(3,[(3,1,2),(0,1,3),(1,2,6)]),(3,[(2,1,2),(3,3,5)]),(3,[(2,2,3),(2,1,5)]),(3,[(3,2,3),(2,1,5)]),(3,[(2,1,3),(3,2,3)]),(3,[(0,1,2),(0,1,3)]),(4,[]),(4,[(1,1,2),(3,3,5),(1,1,3)]),(4,[(1,1,2),(2,3,5)]),(4,[(1,1,3)]),(4,[(1,1,2),(1,1,3)]),(4,[(1,1,2)]),(4,[(1,1,2),(1,3,5)]),(4,[(3,1,3)]),(4,[(0,1,3)]),(4,[(1,1,2),(3,3,5)]),(4,[(1,1,2),(0,3,5)]),(4,[(2,1,2),(1,3,5)]),(4,[(2,1,2),(3,3,5)]),(4,[(2,1,2)]),(4,[(2,1,2),(1,1,3)]),(4,[(1,2,3),(1,1,3)]),(4,[(1,2,3)]),(4,[(1,2,3),(3,1,3)]),(4,[(2,1,3)]),(4,[(2,1,3),(1,2,3)]),(4,[(1,2,3),(3,1,5)]),(4,[(1,2,3),(0,1,5)]),(4,[(3,2,3),(1,1,5)]),(4,[(1,1,3),(3,2,3)]),(4,[(3,2,3),(3,1,3)]),(4,[(3,2,3)]),(4,[(3,2,3),(2,1,5)]),(4,[(3,1,2),(1,1,3)]),(4,[(3,1,2),(3,3,5)]),(4,[(2,2,3),(2,1,5)]),(4,[(2,2,3),(1,1,5)]),(4,[(2,2,3)]),(4,[(0,1,3),(2,2,5)]),(4,[(1,1,3),(0,2,5)]),(4,[(1,0,4)]),(4,[(2,0,4)]),(4,[(3,1,3),(2,2,5)]),(4,[(0,1,2),(1,3,5),(1,1,3)]),(4,[(1,1,3),(3,2,5)]),(4,[(2,1,3),(1,1,3)]),(4,[(3,1,3),(1,1,3)]),(4,[(0,1,3),(1,1,3)]),(4,[(1,1,3),(1,0,4),(0,3,4)]),(4,[(1,1,3),(0,3,4)]),(4,[(1,1,3),(1,0,4)]),(4,[(2,0,4),(1,1,3)]),(5,[]),(5,[(0,0,4)]),(5,[(1,3,4)]),(5,[(1,3,4),(0,0,5)]),(5,[(2,0,4)]),(5,[(1,3,4),(3,0,5)]),(5,[(3,3,4)]),(5,[(2,0,3),(0,4,5)]),(5,[(2,0,3),(0,4,5),(1,1,2)]),(5,[(0,3,4)]),(5,[(2,3,4)]),(5,[(0,0,3)]),(5,[(1,0,4)]),(5,[(3,0,4)]),(5,[(2,0,3)]),(5,[(2,0,3),(2,4,5)]),(5,[(1,0,3)]),(5,[(0,0,4),(1,1,2)]),(6,[]),(6,[(1,0,4)]),(6,[(0,0,1),(1,0,4)]),(6,[(1,0,4),(0,1,5)]),(6,[(2,0,4)]),(6,[(0,0,4)]),(6,[(2,1,4)]),(6,[(0,0,1)]),(6,[(0,0,1),(1,4,5)]),(6,[(3,0,1)]),(6,[(2,0,1)]),(6,[(0,0,1),(1,2,3)]),(6,[(2,0,1),(1,2,3)]),(6,[(2,1,4),(1,0,4)]),(6,[(0,0,1),(1,4,5),(1,0,4)]),(6,[(3,0,4),(2,1,5)]),(6,[(3,0,4)]),(6,[(2,0,4),(2,1,4)]),(6,[(0,1,4)]),(6,[(1,0,4),(1,2,3)]),(6,[(1,0,4),(0,1,5),(1,2,3)]),(6,[(1,0,4),(3,1,5)]),(6,[(1,0,4),(3,1,5),(1,2,3)]),(6,[(1,2,3),(0,0,1),(1,4,6)]),(6,[(2,2,3),(0,0,1),(1,4,6)]),(7,[]),(7,[(2,0,3)]),(7,[(0,0,4)]),(7,[(0,3,4)]),(7,[(0,3,4),(1,1,2)]),(7,[(2,1,2),(0,3,4)]),(7,[(2,3,4)]),(7,[(1,3,4)]),(7,[(3,3,4)]),(7,[(1,0,3)]),(7,[(1,0,3),(0,4,5)]),(7,[(1,0,3),(3,4,5)]),(7,[(3,0,3)]),(7,[(0,0,3)]),(7,[(3,0,4)]),(8,[]),(8,[(3,0,3),(1,2,3),(0,0,5)]),(8,[(3,0,3),(1,2,3)]),(8,[(0,0,2),(1,2,3)]),(8,[(1,2,3),(0,0,4)]),(8,[(1,2,3),(3,0,4)]),(8,[(1,2,3)]),(8,[(2,0,2),(3,3,4)]),(8,[(0,0,2),(1,3,4)]),(9,[]),(9,[(1,0,4)]),(9,[(2,0,4)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(10,[]),(11,[]),(11,[(3,1,4)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,4,8,9,10,11,12,19,20,21,22,25,26,30,33,40,41,42,49,51,52,54],[0,1,2,6,7,14,15,16,17,18,23,27,31,32,36,37,44,45,48,50,53,55,56,57,58,60,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,16,256,512,1024,2048,4096,524288,1048576,2097152,4194304,33554432,67108864,1073741824,8589934592,1099511627776,2199023255552,4398046511104,562949953421312,2251799813685248,4503599627370496,18014398509481984]
def stop_QM : List Nat := [1,2,4,64,128,16384,32768,65536,131072,262144,8388608,134217728,2147483648,4294967296,68719476736,137438953472,17592186044416,35184372088832,281474976710656,1125899906842624,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,1152921504606846976,2305843009213693952,4611686018427387904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 462 462 268435455 22 28 268435456 (ofL [72057594306363393,4503599644147712,281474977759232,17592186109952,1099511631872,68719476992,4294967312,72057594306363393,4503599644147712,281474977759232]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[454,387,459,405,430,341,289,460,344,161,0,445,267,7,388,292],[290,433,165,401,406,304,6,163,298,356,2,348,5,359,235,22],[40,311,391,16,438,294,393,364,303,408,49,166,409,15,187,172],[389,173,183,407,43,208,14,174,107,1,168,39,413,306,231,81],[414,352,236,455,444,379,190,56,411,394,221,162,182,154,223,439],[51,198,103,138,250,349,412,308,363,216,11,193,84,309,271,12],[47,421,442,188,136,259,24,342,380,194,127,346,18,19,171,30],[357,57,68,219,139,253,301,287,131,296,297,227,232,255,264,462],[374,446,343,347,97,53,74,211,213,467,436,59,299,170,86,110],[135,302,463,464,471,286,4,184,41,42,185,46,54,200,400,125],[17,33,55,61,70,202,104,229,242,246,148,226,151,159,465,472],[491,164,305,358,320,322,240,20,26,307,87,89,90,92,239,147],[140,143,106,428,468,457,470,473,476,492,493,495,291,398,319,268],[169,28,354,192,195,64,67,218,220,225,262,34,73,85,109,146],[257,153,266,466,469,474,328,475,335,480,484,485,486,489,490,494],[276,8,410,456,500,501,503,399,515,517,368,366,222,339,252,243],[247,402,478,479,481,450,488,429,453,496,497]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4 : List (List Nat) := [[w154,w333,w2,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 1 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w0,w2,w83,w33,w43,w10],[w0,w2,w1,w33,w123,w10],[w124,w0,w2,w1,w33,w10],[w0,w2,w1,w33,w208,w5],[w209,w0,w2,w1,w33,w5],[w15,w0,w2,w1,w33,w10],[w154,w0,w4,w2,w1,w5],[w154,w0,w2,w1,w5,w10],[w48,w0,w2,w83,w43,w10],[w48,w0,w2,w1,w123,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 4 [2158437026287886815,26]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w124,w48,w0,w2,w1,w10],[w48,w0,w2,w1,w208,w5],[w48,w209,w0,w2,w1,w5],[w55,w0,w2,w17,w5,w10],[w15,w55,w0,w2,w17,w5],[w99,w0,w4,w334,w12,w5],[w99,w0,w1,w12,w5,w10],[w15,w99,w0,w1,w12,w5],[w0,w2,w1,w9,w210,w5],[w0,w2,w1,w9,w211,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 3 [8312791396831]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w31,w0,w2,w1,w210,w5],[w31,w0,w2,w1,w211,w5],[w0,w2,w83,w7,w44,w10],[w0,w2,w1,w212,w44,w10],[w125,w0,w2,w1,w44,w10],[w0,w2,w1,w44,w335,w5],[w336,w0,w2,w1,w44,w5],[w70,w0,w2,w9,w5,w10],[w15,w70,w0,w2,w9,w5],[w29,w4,w1,w12,w84,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 2 [945395638751]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w125,w0,w1,w9,w12,w10],[w0,w1,w9,w12,w213,w10],[w0,w4,w1,w337,w12,w5],[w214,w0,w1,w9,w12,w10],[w0,w1,w12,w338,w3,w5],[w0,w1,w12,w339,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 1) (nx := stop_x_4) (decHints stop_P 2 [2298442207]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := ((stop_d_5_0 ++ stop_d_5_1) ++ (stop_d_5_2 ++ stop_d_5_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append stop_l_5_0 stop_l_5_1) (LevelN_append stop_l_5_2 stop_l_5_3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 36 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w126,w0,w4,w2,w7,w3,w5],[w0,w4,w2,w85,w7,w3,w5],[w340,w0,w4,w2,w1,w9,w5],[w14,w0,w4,w2,w85,w3,w5],[w0,w2,w1,w155,w3,w5,w10],[w15,w0,w2,w1,w155,w3,w5],[w126,w0,w2,w1,w3,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 11 [6848738355121753585,151761654]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w15,w126,w0,w2,w1,w3,w5],[w0,w2,w85,w1,w3,w5,w10],[w15,w0,w2,w85,w1,w3,w5],[w0,w215,w4,w2,w1,w33,w5],[w216,w0,w4,w2,w1,w33,w5],[w0,w2,w1,w33,w43,w5,w10],[w15,w0,w2,w1,w33,w43,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 8 [8498907420011584303,1662908511]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w0,w4,w1,w33,w43,w12,w5],[w0,w4,w2,w83,w33,w43,w5],[w0,w4,w2,w1,w33,w123,w5],[w124,w0,w4,w2,w1,w33,w5],[w0,w341,w4,w2,w1,w33,w5],[w0,w4,w2,w1,w33,w5,w10],[w0,w2,w1,w33,w5,w10],[w15,w0,w4,w2,w1,w33,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 29 [17545825743378373679,10181343500023848842,11664057726061710927,16120667794376206576,5721253431904631681,58622]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w15,w0,w2,w1,w33,w5],[w342,w0,w4,w2,w1,w33,w5],[w48,w0,w215,w4,w2,w1,w5],[w48,w216,w0,w4,w2,w1,w5],[w48,w0,w2,w1,w43,w5,w10],[w15,w48,w0,w2,w1,w43,w5],[w48,w0,w4,w2,w83,w43,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 13 [4259836533151104591,17969284427467127615,3254524856131399]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w48,w0,w4,w2,w1,w123,w5],[w124,w48,w0,w4,w2,w1,w5],[w0,w2,w1,w156,w3,w5,w10],[w15,w0,w2,w1,w156,w3,w5],[w0,w2,w1,w157,w3,w5,w10],[w15,w0,w2,w1,w157,w3,w5],[w127,w0,w2,w1,w3,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 14 [5184371024980406831,7346708795968766137]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w15,w127,w0,w2,w1,w3,w5],[w343,w0,w4,w2,w1,w9,w5],[w0,w4,w86,w2,w7,w3,w5],[w0,w4,w38,w9,w12,w7,w5],[w28,w0,w4,w1,w128,w3,w5],[w14,w0,w4,w86,w2,w3,w5],[w158,w0,w2,w1,w3,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 5 [16963716321924358367]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w15,w158,w0,w2,w1,w3,w5],[w0,w86,w2,w1,w3,w5,w10],[w15,w0,w86,w2,w1,w3,w5],[w0,w2,w1,w128,w3,w5,w10],[w15,w0,w2,w1,w128,w3,w5],[w0,w2,w159,w1,w3,w5,w10],[w15,w0,w2,w159,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 4 [27364399935]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w0,w87,w2,w7,w3,w5,w10],[w15,w0,w87,w2,w7,w3,w5],[w0,w87,w4,w7,w3,w24,w5],[w0,w87,w4,w2,w9,w7,w5],[w31,w0,w87,w4,w2,w7,w5],[w100,w0,w4,w2,w7,w3,w5],[w344,w0,w4,w2,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 1 [203]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w0,w2,w160,w1,w3,w5,w10],[w15,w0,w2,w160,w1,w3,w5],[w100,w0,w2,w1,w3,w5,w10],[w15,w100,w0,w2,w1,w3,w5],[w0,w2,w1,w161,w3,w5,w10],[w15,w0,w2,w1,w161,w3,w5],[w129,w0,w2,w1,w3,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 12 [6848743353631871161,9486278]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w15,w129,w0,w2,w1,w3,w5],[w130,w0,w2,w1,w3,w5,w10],[w15,w130,w0,w2,w1,w3,w5],[w0,w2,w162,w1,w3,w5,w10],[w15,w0,w2,w162,w1,w3,w5],[w55,w0,w4,w2,w17,w7,w5],[w55,w0,w4,w2,w1,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 13 [629088727399891129,802979572818]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w55,w0,w2,w1,w3,w5,w10],[w15,w55,w0,w2,w1,w3,w5],[w18,w55,w0,w4,w2,w1,w5],[w55,w0,w4,w2,w17,w5],[w70,w40,w0,w4,w2,w7,w5],[w163,w0,w2,w1,w3,w5,w10],[w15,w163,w0,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 27 [17945714853275988447,10375348090183999434,15829919247275205373,15635565223863106296,12778860246351]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w131,w0,w2,w1,w3,w5,w10],[w15,w131,w0,w2,w1,w3,w5],[w18,w131,w0,w4,w2,w1,w5],[w99,w0,w4,w2,w1,w12,w5],[w99,w0,w4,w1,w12,w5],[w0,w4,w1,w7,w345,w3,w5],[w42,w0,w4,w1,w9,w51,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 33 [16437558895351513567,15776407494800242271,12665826358941250895,12640742166169984509,9006548184692939517,16127704700184107215,6615264]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w42,w0,w4,w1,w7,w44,w5],[w346,w0,w4,w2,w7,w3,w5],[w0,w2,w1,w9,w51,w5,w10],[w15,w0,w2,w1,w9,w51,w5],[w347,w0,w4,w2,w1,w9,w5],[w31,w0,w2,w1,w51,w5,w10],[w15,w31,w0,w2,w1,w51,w5],[w0,w206,w4,w2,w1,w44,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 29 [5727209803185816031,3593763593867225846,4575307778715088822,18205224120649315291,3042612377543135]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w207,w0,w4,w2,w1,w44,w5],[w0,w2,w1,w7,w44,w5,w10],[w15,w0,w2,w1,w7,w44,w5],[w0,w4,w2,w83,w7,w44,w5],[w0,w4,w2,w1,w212,w44,w5],[w125,w0,w4,w2,w1,w44,w5],[w37,w0,w2,w1,w9,w5,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 16 [14029204372492304303,13816190306363308479,169453500350240]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w15,w37,w0,w2,w1,w9,w5],[w37,w0,w4,w1,w9,w12,w5],[w31,w37,w0,w2,w1,w5,w10],[w15,w31,w37,w0,w2,w1,w5],[w70,w0,w2,w7,w3,w5,w10],[w15,w70,w0,w2,w7,w3,w5],[w70,w0,w4,w2,w9,w7,w5],[w70,w0,w4,w2,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 18 [16121230749147841264,4321890896233413232,3169742295817482463,56636928959]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w0,w76,w4,w47,w7,w3,w5],[w0,w76,w4,w101,w7,w3,w5],[w0,w4,w1,w12,w7,w84,w5],[w217,w0,w4,w1,w12,w7,w5],[w29,w0,w4,w1,w9,w12,w5],[w0,w1,w9,w12,w7,w5,w10],[w15,w0,w1,w9,w12,w7,w5],[w125,w0,w4,w1,w9,w12,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 19 [2158719295198131583,9153684835769847610,18343004043005096181,1000577386509]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w0,w2,w1,w9,w84,w5,w10],[w15,w0,w2,w1,w9,w84,w5],[w0,w2,w1,w9,w12,w5,w10],[w15,w0,w2,w1,w9,w12,w5],[w348,w0,w4,w1,w9,w12,w5],[w102,w0,w4,w1,w9,w12,w5],[w0,w4,w1,w9,w12,w5,w213],[w349,w0,w4,w1,w9,w12,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 19 [7497926922324129935,1083340472345579387,5476252975022268161,0]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w0,w1,w9,w12,w5,w10],[w15,w0,w1,w9,w12,w5],[w214,w0,w4,w1,w9,w12,w5],[w0,w2,w1,w9,w63,w5,w10],[w15,w0,w2,w1,w9,w63,w5],[w0,w4,w218,w47,w1,w3,w5],[w0,w4,w218,w2,w54,w3,w5],[w219,w0,w4,w164,w2,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 30 [18176370864017701007,17690384841439645635,14122232526459070477,14947712064998209295,17802580867170684156,5727433094770657309,6]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w0,w1,w12,w165,w3,w5,w10],[w15,w0,w1,w12,w165,w3,w5],[w102,w0,w1,w12,w3,w5,w10],[w15,w102,w0,w1,w12,w3,w5],[w220,w0,w4,w101,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 36) (nx := stop_x_5) (decHints stop_P 20 [15921583687173994639,16126545631511314127,9871273891258563265,1007908603754250719,198]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ stop_d_6_1) ++ (stop_d_6_2 ++ stop_d_6_3)) ++ ((stop_d_6_4 ++ stop_d_6_5) ++ (stop_d_6_6 ++ (stop_d_6_7 ++ stop_d_6_8)))) ++ (((stop_d_6_9 ++ stop_d_6_10) ++ (stop_d_6_11 ++ (stop_d_6_12 ++ stop_d_6_13))) ++ ((stop_d_6_14 ++ stop_d_6_15) ++ (stop_d_6_16 ++ (stop_d_6_17 ++ stop_d_6_18)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) (LevelN_append stop_l_6_2 stop_l_6_3)) (LevelN_append (LevelN_append stop_l_6_4 stop_l_6_5) (LevelN_append stop_l_6_6 (LevelN_append stop_l_6_7 stop_l_6_8)))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_9 stop_l_6_10) (LevelN_append stop_l_6_11 (LevelN_append stop_l_6_12 stop_l_6_13))) (LevelN_append (LevelN_append stop_l_6_14 stop_l_6_15) (LevelN_append stop_l_6_16 (LevelN_append stop_l_6_17 stop_l_6_18)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 137 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w103,w0,w4,w2,w7,w3,w5],[w0,w4,w2,w166,w1,w7,w3,w5],[w0,w4,w2,w23,w17,w7,w3,w5],[w19,w0,w4,w2,w23,w7,w3,w5],[w0,w4,w2,w23,w1,w9,w3,w5],[w0,w4,w2,w23,w1,w9,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 103 [2886572148083794244,6874737897478763211,7062229646270493307,16076880303196534607,5138475299015576833,5419765620968551922,17512618646158912492,13767069412446261789,1006399172782082934,1042865748557625232,603324510618866143,7845755]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w0,w4,w2,w221,w23,w1,w3,w5],[w103,w14,w0,w4,w2,w3,w5],[w14,w0,w4,w2,w166,w1,w3,w5],[w19,w14,w0,w4,w2,w23,w3,w5],[w0,w4,w2,w23,w1,w54,w3,w5],[w103,w18,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 52 [2158121427796242230,10086021446380273490,17426434525368618253,5723581707674679821,13792306813017194520,2159688303836477432,1081604939301469985,13]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w103,w0,w4,w2,w1,w350,w3,w5],[w0,w4,w2,w1,w155,w3,w5],[w0,w4,w23,w1,w12,w3,w5],[w126,w0,w4,w2,w1,w3,w5],[w19,w0,w4,w2,w85,w1,w3,w5],[w0,w4,w2,w85,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 146 [7162372820447654405,5935268817100479395,834100873234882055,16072972645413734667,1006401441064089937,15498875193880475505,14048821195226617365,13430637949466660104,5865797094656156081,8644953104008414515,4970196735416721198,17442219489669018461,10807389079645910301,5842665392398361700,2159618818529343765,245]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w0,w4,w2,w17,w43,w3,w5],[w19,w0,w4,w2,w43,w3,w5],[w0,w4,w2,w1,w33,w43,w3,w5],[w0,w4,w2,w1,w33,w43,w5],[w0,w4,w2,w1,w33,w5],[w48,w0,w4,w2,w1,w43,w5],[w0,w4,w2,w1,w156,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 187 [1008701724446957363,6986966574528447729,14829547601345470943,6139606088369003295,796570692032000595,16090170856970395871,12827957240923111184,18198802311670801588,2645510253654618026,3301665253785329906,16479388959608481295,2191878951620882982,14982053058550312463,13833637356859432441,2191913873750286576,1089311325040996832,17780776894280443590,9087685849862906402,874380228110842831,3904215318186409762,17459329370540849718,10616446536153062173,592651]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w0,w4,w2,w1,w157,w3,w5],[w30,w0,w4,w1,w12,w3,w5],[w19,w127,w0,w4,w2,w1,w3,w5],[w127,w0,w4,w2,w1,w3,w5],[w104,w0,w4,w1,w7,w3,w5],[w0,w4,w2,w1,w105,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 137 [11653815737611889579,12349339768179433243,5767738061167326897,16485278049358599695,9358342715332148241,14047679276374823164,5569560708764355848,17777049893084048230,1953337603001628189,833540938970562666,1257088076044105995,3644289450775650611,3269549530838851363,3022164689776287218,99606278814427975,235]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w0,w4,w2,w1,w38,w9,w3,w5],[w0,w4,w2,w1,w38,w9,w5],[w18,w0,w4,w2,w38,w7,w3,w5],[w0,w4,w2,w105,w7,w3,w5],[w0,w4,w2,w38,w9,w7,w3,w5],[w0,w4,w2,w38,w9,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 133 [16082612855126117174,5469057006623013425,17725992126831513826,6914712487445915122,1021951764597521198,8864194432228258539,16112739075839161842,12745118759078937249,5977544393051342586,18167273418836013727,13096107144423088884,18356302855156974777,6910209245891048641,17721913349417675230,2791774329155563359,12745867696679862030,4326728229433892]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w31,w0,w4,w2,w38,w7,w5],[w0,w4,w2,w1,w222,w38,w3,w5],[w28,w104,w0,w4,w1,w3,w5],[w28,w0,w4,w2,w1,w105,w3,w5],[w14,w18,w0,w4,w2,w38,w3,w5],[w14,w0,w4,w2,w105,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 88 [18171671222158060779,4399491471819988988,1020205014499458062,92919673476948588,2537707059914334003,17739522930188140818,6949014866772351757,2158472295822149711,17482808955485756806,1236792797738598150,18424472035967840735,8006705214740448338,53457]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w104,w0,w4,w2,w351,w1,w3,w5],[w19,w104,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w38,w63,w3,w5],[w158,w0,w4,w2,w1,w3,w5],[w18,w0,w4,w86,w2,w1,w3,w5],[w0,w4,w86,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 104 [6847144989254706949,14059660116098223600,16938394465824813035,16348893618148624107,1527663771083215200,2159769640594899302,17428806441847873491,16075061006743756601,1991077732904136241,7004596875751518687,17996261724692763670,182647673446331]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w0,w4,w2,w47,w1,w38,w3,w5],[w0,w4,w2,w1,w128,w3,w5],[w0,w4,w2,w352,w93,w1,w3,w5],[w0,w4,w2,w159,w1,w3,w5],[w0,w223,w4,w2,w7,w3,w5],[w0,w87,w4,w2,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 117 [12926289341556145938,2160867861774580234,5931365917997791199,17406606869299278594,260986909090075661,18383129568779936186,1536032385559951104,17978131397068501177,2073924430576284823,13913942375937129649,1869450438173064396,3313730924557955553,16077901183108439808,4410392181681]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w18,w39,w0,w4,w2,w7,w3,w5],[w39,w0,w4,w2,w9,w7,w3,w5],[w39,w0,w4,w2,w9,w7,w5],[w31,w39,w0,w4,w2,w7,w5],[w88,w39,w0,w4,w2,w7,w3,w5],[w0,w4,w2,w160,w1,w3,w5],[w39,w0,w4,w2,w63,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 108 [17561803356658147007,4260984470071275904,8897947328612088683,13392509983570873163,16078710473909058755,14730164753713200064,17541508400010140942,16078679904370901037,3962430858149625024,13417972191156634335,1549288810743798689,382916223660007189,17600679905883893945,3450584197538714653,13915050686964168302,214154444]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w18,w100,w0,w4,w2,w1,w3,w5],[w100,w0,w4,w2,w1,w3,w5],[w0,w4,w106,w1,w7,w3,w5],[w28,w0,w4,w106,w1,w3,w5],[w0,w4,w2,w353,w106,w1,w3,w5],[w0,w4,w2,w1,w161,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 110 [11651298646270811633,12734285650057368913,3312682160526884752,7052626150057492384,1005203499844378111,1373933724643680029,16139774887350820676,1095226861514781136,1005095323061156857,1668360520996229429,1991077390251728370,16072827826490507999,12734320825677783409,144]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w129,w0,w4,w2,w106,w1,w3,w5],[w129,w0,w4,w2,w1,w3,w5],[w0,w4,w354,w2,w1,w167,w3,w5],[w130,w0,w4,w2,w1,w167,w3,w5],[w130,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w162,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 102 [13430638378902311135,13332150379181351345,8277666679805153456,2468660749755348007,1953337603084377885,795888453927768618,17306759705835871737,8205337647848100575,1237911254226789731,3681895775442440927,16132167691075474785,1393]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w55,w0,w4,w2,w1,w7,w3,w5],[w55,w0,w4,w2,w1,w3,w5],[w18,w40,w0,w4,w2,w1,w7,w5],[w40,w0,w4,w2,w17,w7,w5],[w40,w0,w4,w2,w1,w9,w7,w5],[w163,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 145 [6122302542852473160,6122199770656346847,3536347917124550885,7806465425177201073,13170435956883035733,5849597775288125129,7851765225756168927,17605966565116605775,16100700652992984333,16070547682809148065,2264020947932870673,9308363267221916972,18167395286077153165,16209124522094841825,13166039533568057132,13749142297738609187,11651298655387340676,12734320841712538417,18019711023752556432,45357]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_13 : List (List Nat) := [[w131,w0,w4,w2,w1,w3,w5],[w14,w18,w40,w0,w4,w2,w1,w5],[w40,w0,w4,w2,w1,w12,w5],[w40,w0,w4,w1,w12,w5],[w0,w2,w1,w7,w51,w3,w5,w10],[w42,w0,w4,w1,w7,w51,w3,w5],[w0,w4,w2,w17,w7,w51,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 148 [10031525872369558870,17683036619796501265,16077165333481625373,13624197843541617729,16212416460102695096,17357204969168138719,16070710303242116048,3310392478083713376,2209878669691431921,17432830208124562315,17297780310834929136,14846504157503102704,12370014736543130335,17361634609698089867,1045096655843417374,14263778744252436363,4481627471781951103,16073960553833504715,2462901853275156528,2157471473163510495,16087417528424107515,17906585137721507201,12705761]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_14 : List (List Nat) := [[w0,w4,w2,w1,w9,w51,w3,w5],[w0,w4,w2,w1,w9,w51,w5],[w31,w0,w4,w2,w1,w51,w5],[w0,w4,w2,w1,w7,w44,w3,w5],[w0,w4,w2,w1,w7,w44,w5],[w0,w133,w4,w2,w1,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 140 [3312172069118325595,12808764534728715298,3671034794883727044,17825860805961134834,7793236021598429741,2432470898409191346,14173537179303069775,11957802420224064550,4404000994404868831,16101620655024185917,17439716777745584930,11686263941008924804,2512940619838709538,17447827724456485501,5702120228028019328,12827146685149737048,6558755241466126137,41200]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_15 : List (List Nat) := [[w37,w0,w4,w2,w17,w7,w3,w5],[w19,w37,w0,w4,w2,w7,w3,w5],[w37,w0,w4,w2,w1,w9,w7,w5],[w37,w0,w4,w2,w1,w9,w3,w5],[w37,w0,w4,w2,w1,w9,w5],[w31,w37,w0,w4,w2,w1,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 66 [14168596211552541105,12928724181052137724,11599600674576795221,8556605314855545634,247943319263841783,2843951448654022731,17452256779482480322,17447804726108173101,57890]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_16 : List (List Nat) := [[w31,w37,w0,w4,w2,w1,w5],[w88,w37,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w54,w7,w3,w5],[w70,w0,w4,w2,w7,w3,w5],[w0,w4,w2,w17,w9,w7,w5],[w0,w4,w47,w1,w7,w3,w5],[w19,w0,w76,w4,w2,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 140 [18018740072778520261,16139957659359781536,2463714561161131120,12258229528767696370,5993715178429118269,1004390244657938911,725311498961887639,16256757712852661313,16128231102984942628,17372410022628030738,18243944848840011764,10176988173908808493,13275423189395103629,13323633382592525238,3665792855088178099,17514441717594961849,17448142367815243762,16077886000934868765,4115723947078449714]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_17 : List (List Nat) := [[w19,w0,w4,w2,w47,w7,w3,w5],[w19,w0,w4,w47,w7,w3,w5],[w19,w0,w4,w101,w7,w3,w5],[w19,w0,w4,w2,w9,w7,w5],[w0,w4,w2,w1,w9,w7,w84,w5],[w217,w0,w4,w2,w1,w9,w7,w5],[w0,w4,w1,w9,w12,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 119 [13991051126092089794,3527179621019618857,2414174625957224239,2157862608851643890,1005037253452231399,7718658222680235784,17848471084224868626,2892358256349392397,9579869836698184779,2573445633255047755,15217087816304693983,18172832893774729101,3687875791277773613,3314423787414846783,17802575055654664196,8140107310258249584,118762999]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_18 : List (List Nat) := [[w0,w4,w2,w1,w9,w84,w5],[w0,w4,w2,w1,w9,w12,w5],[w0,w4,w1,w9,w12,w5],[w0,w4,w2,w1,w9,w63,w5],[w88,w0,w2,w1,w7,w3,w5,w10],[w15,w88,w0,w2,w1,w7,w3,w5],[w28,w0,w4,w47,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 193 [3398866361712134912,17298593637267156467,2893708928933691408,8605107186722911408,9025192175377387371,4912850153719448567,17325355718420021983,2915719504474433549,4599291657496260647,1220477576661681148,17817048779705938144,17802610777178431344,4548086141969776595,4818785618773669757,9358604250136957946,31793150587517815,4818701033121677535,17447717647435412092,160973097875463986,17153631401124766336,356645452703576578,9208729969133977823,13970086817020487931,3141276105082663668,17594985573321982431,1290296643200942114,68]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_19 : List (List Nat) := [[w14,w0,w4,w2,w54,w3,w5],[w19,w14,w0,w76,w4,w2,w3,w5],[w355,w0,w4,w2,w1,w63,w3,w5],[w0,w168,w4,w2,w1,w54,w3,w5],[w0,w168,w4,w164,w2,w1,w3,w5],[w219,w18,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 54 [16077038130706642722,940482737415780848,3631241664255876893,7195388551811366594,1526140958614281009,16077940201259176159,13693266]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_20 : List (List Nat) := [[w356,w0,w4,w2,w1,w54,w3,w5],[w102,w0,w4,w2,w1,w12,w3,w5],[w0,w4,w1,w12,w165,w3,w5],[w102,w0,w4,w1,w12,w3,w5],[w0,w76,w4,w2,w47,w1,w3,w5],[w0,w76,w4,w101,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 112 [8648803603941999158,8840820794123679543,8414778064412544683,3310799795344858103,3420202641556336949,15924111968756920460,13552674604336857319,18171743094389256636,15064502222606577568,18066954802276514756,1113565539547956525,16084098161249034490,1096099791270443570,16793356896817771570,733919]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_21 : List (List Nat) := [[w19,w220,w0,w4,w2,w1,w3,w5],[w357,w0,w4,w2,w47,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 137) (nx := stop_x_6) (decHints stop_P 9 [519714055106339056]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ stop_d_7_1) ++ (stop_d_7_2 ++ (stop_d_7_3 ++ stop_d_7_4))) ++ ((stop_d_7_5 ++ (stop_d_7_6 ++ stop_d_7_7)) ++ (stop_d_7_8 ++ (stop_d_7_9 ++ stop_d_7_10)))) ++ (((stop_d_7_11 ++ stop_d_7_12) ++ (stop_d_7_13 ++ (stop_d_7_14 ++ stop_d_7_15))) ++ ((stop_d_7_16 ++ (stop_d_7_17 ++ stop_d_7_18)) ++ (stop_d_7_19 ++ (stop_d_7_20 ++ stop_d_7_21)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) (LevelN_append stop_l_7_2 (LevelN_append stop_l_7_3 stop_l_7_4))) (LevelN_append (LevelN_append stop_l_7_5 (LevelN_append stop_l_7_6 stop_l_7_7)) (LevelN_append stop_l_7_8 (LevelN_append stop_l_7_9 stop_l_7_10)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_11 stop_l_7_12) (LevelN_append stop_l_7_13 (LevelN_append stop_l_7_14 stop_l_7_15))) (LevelN_append (LevelN_append stop_l_7_16 (LevelN_append stop_l_7_17 stop_l_7_18)) (LevelN_append stop_l_7_19 (LevelN_append stop_l_7_20 stop_l_7_21)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 134 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w0,w4,w2,w23,w1,w7,w3,w5],[w14,w0,w4,w2,w23,w1,w3,w5],[w18,w0,w4,w2,w23,w1,w3,w5],[w103,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w166,w1,w3,w5],[w0,w4,w2,w23,w17,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 479 [3906439861532247876,1006413469917600567,12898555038964250416,5148864400495480316,3618103627121893655,13243811583304480294,17855588588891096188,2265380384168365962,2267112773184375664,8156356983675940223,8131135840827425894,17424685072483893279,1287887791584311281,8149057317719109840,968493517026031063,3990418901876699351,7351139954421294862,6734147489306445109,12746440664120547140,8587646358230659309,8391382570903664429,6157828579971791940,18025145368999460816,1581091905116183382,16509615833049585190,12829446890024793381,6871984368965478384,17450146008366274299,6869954668500049750,6266037283856537339,11664211940498272861,9207889065761119743,2157889872547764726,11486415842764649189,3895110574710675957,12727202276744183774,17383635016241517553,17727582126773190437,832896679418989341,17298359317033911280,12685242674833318090,135775393438107904,17455866329050537774,12821817472180434609,18194292664680873756,17133943532526973213,15875485539574742143,15591308379061968244,2248935660469876405,6727548896838284763,3742584765828608497,18266421491223973662,5693658370732670721,6124791]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w19,w0,w4,w2,w23,w1,w3,w5],[w0,w4,w2,w1,w43,w3,w5],[w0,w358,w4,w2,w1,w3,w5],[w30,w0,w4,w2,w17,w1,w3,w5],[w19,w30,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w1,w38,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 445 [8425627961653027638,17523562572820836423,12758125240449830780,17302668608332922717,1110688228450402080,9204187739455481845,16149333295939189693,4031302007007313773,15125005462080199007,16387723235480794357,4896015598414717792,4547302990346888255,1469550128350942180,3364114215888753764,15189846445249209871,3435969309353844220,12870390693805121781,1024060858598210768,1946030718701567542,2013127056532202656,49551729198567648,17757444849254997577,856825664411590502,18095214821228207902,16130798906047929543,9087696472921682720,12663191900396469187,6313853201394944974,17559780391847673605,14079217590733888563,17455789368901631437,5462792041882663693,1115193669104420028,1007916398170738166,17730524384771235643,4320376098969926752,13790926077967749360,5316996803065768438,18217693520730125839,9174110435679361805,16078127431489813437,1517477569103861280,12745005586015343873,18338412444568843989,6988401115253398285,3319734963709999007,9042554442816566822,13988197331011047969,4774449890633041877,1302137046627090215,7089549152460345874,2485191714590487363,2244270268439330703,163105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w0,w4,w2,w38,w7,w3,w5],[w28,w0,w4,w2,w1,w38,w3,w5],[w14,w0,w4,w2,w38,w3,w5],[w104,w0,w4,w2,w1,w3,w5],[w0,w4,w26,w2,w1,w38,w3,w5],[w18,w0,w4,w2,w1,w38,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 465 [6585864511022644828,16706580992440514082,16555836711463216579,12980107816837957588,716616273111161273,17993048340406869629,2869579652923306732,2161360786620927947,3630437665866240575,2382420854989808142,2765829484860294593,2238837134009823979,7129584199141511669,3409772634152564783,4752463244107534840,2415651202761993202,9435748145929056735,4544514920721290770,11887901384117280287,16915767722259969327,3433138399227212242,11886459177048974581,17667521236171027759,2136107341882003364,9189581981543944660,10312664605642439672,17355482206726256767,3546076642240433840,15416304328054044209,15572874076070809146,11465590111733674097,4162998099537164656,17829601210620161230,8058619167952564181,9941537667213678071,17859057270901898591,2159267078345072471,15572875258456569750,18082479814710223327,11512885509709406149,7164118428781873656,16425672648640357363,18162736853789373759,18355562686595206912,17491732404055941901,8799458052277539137,2159372526603678771,3387534987446460367,8799457811057545712,16087419438982185460,8799458898888359472,3899557558596400384,16933807756802002787,1084539582808010975,16127669480887354173,17987115211026464497,13901970413907419033,15057010262227593719,9724072517464357279,8391538647841044895,12772454745042236447,1142119464285787405]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w19,w0,w4,w2,w1,w38,w3,w5],[w0,w4,w2,w1,w105,w3,w5],[w0,w4,w2,w93,w1,w3,w5],[w0,w223,w4,w2,w1,w3,w5],[w39,w0,w4,w2,w7,w3,w5],[w39,w0,w4,w26,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 441 [17448086191086822182,6922668089139917312,1004884798037054294,2597998920496968268,13897919327607067153,4674493125095067124,3008723688079756786,149200571653365234,3624287134988718672,17325205041345279662,8050730171553050553,16148511891241613808,17325167506643420913,16135551455799779257,16069979205288982257,12744911239663321090,12325777963912793594,1010282962262974544,17708399321285308639,49551729198607117,16227420412179586569,12051478634561494577,8354706291775140279,8284056016785907518,1684899735742108151,15129121738013945366,8121713112150831221,3895110315664170521,1946030717359350142,7007847449002786976,12685242674805035345,8006839253903800576,1229085739155691257,2196646050747260351,1244930132554942433,14640672145577083615,13127530696735936413,8045384343677003189,11363982480091457274,18004071474108422991,18108865967186484660,18356424469635981748,6930461962949783334,16104922831267496671,17469365074130303234,13903652667235397414,12772702182057442319,4877744854322344691,15280148658410434318,13898068927510938960,16425681444652057341,1006061511983619647,3395222499128393692,3391557121931604919,13898068927610595831,18239311256763720189,55628476369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_4 : List (List Nat) := [[w18,w39,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w106,w1,w3,w5],[w0,w4,w2,w1,w167,w3,w5],[w40,w0,w4,w80,w2,w1,w3,w5],[w40,w0,w4,w2,w1,w7,w3,w5],[w28,w40,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 502 [937557399339659536,12248056177771397244,8943938715025791647,13897934685342986620,3280581808898182655,16130565054665456287,16139790556952068176,1004845565567033280,15129613686755991548,6008738037806264527,8809309218399123939,17302338225256245019,1129630498507984704,18303437546623742180,70921800657330064,3312133724199114669,6924057025510039313,12469193778858540887,2210440309348800267,6008738054983715536,1364923985918359011,17379111347566025514,16226404522595119122,16079048235321272496,437657653564678418,2217160967369945567,2157912374601515235,2157272940067881031,5124518521909438068,2358847214199305733,17536913579034038025,17731199464012635957,13767842019869163511,1264166463756695735,4546586895382974708,16099539624531398143,8016235311314302672,18392687652890442739,8068182720594788257,10343633608624830449,626252831885162672,18074863812523981520,18307010414221626256,17803257074139658401,5746507977485229864,1852186400845068187,17481629819961776929,16105204292929130797,15050972664337643794,11194642023451528695,3916833819211815835,1653541341972772955,10056804666010628751,3310682885211076879,12767133796981051297,1359837558217957256,17857018456736026636,17739556831470910733,17740632158914269485,644418705936147298,10345049267329495183,16117539263945714690,6980347071623461328,1287757884290978291,3406163129964366073,5057369753964744950,9436273630577238548,7131502361532027103,11469570875483943263,1119998801375860209,14463608300547838201,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_5 : List (List Nat) := [[w14,w40,w0,w4,w2,w1,w3,w5],[w18,w40,w0,w4,w2,w1,w5],[w40,w0,w4,w2,w17,w1,w5],[w359,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w1,w7,w51,w3,w5],[w37,w0,w4,w2,w1,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 453 [1779450915235344689,8027292562915472267,12866655591079024881,15011918470882260984,6200877016034560506,80485967548251935,5149006352032002447,18068755663320453515,2093551488634545677,12397300006636989612,13335030451203252140,14461284971352813768,6946309898230165696,16144931738343202880,3315860991402444978,15059401300781260292,2198865946956738267,10444101658416244511,9511341689449091807,434034876031755614,8040321579517609486,15902770819509499643,10078171960331755534,16284347586261749468,17429131739824322895,8040327691422625684,17297041625504012795,16208982902567862829,2273157795833634699,2161980579923352062,3486034591009603103,16474197130993492016,207536465654338640,16437652625709599497,16271239415345454609,6846701915995184705,1445952648935065076,1009315392530146318,12851921153490793906,13479800500946598325,3311446605661666095,6337253454824808226,2512802922768772599,17663926043039440676,17470076449026368045,3312435867677749809,2243579637702075026,11477986260505337331,4943616577440403380,13412528418078438833,12851997678010834428,16094499144661162793,8282525296716013936,18018797590740938684,18168329803134349154,18312445128649646057,18018624130136404525,8701475746157357]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_6 : List (List Nat) := [[w18,w0,w4,w2,w1,w7,w3,w5],[w0,w4,w2,w17,w7,w3,w5],[w19,w0,w4,w2,w1,w7,w3,w5],[w19,w0,w4,w2,w7,w3,w5],[w0,w4,w2,w1,w9,w7,w3,w5],[w0,w4,w2,w1,w9,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 497 [9202955265423145399,8228971463446040052,4922803967442882577,13744715568769797623,8587697283285448573,5147859900419240159,17316208755889096462,1006551241122121476,13977026730135766862,2512940357417374059,2272279296374456820,14338458330011459468,8033889700750151199,13267063629184819660,16284013253122539142,14640669885990100753,16282858496843787768,18190005901543799919,12878929008433962950,82263425029206607,5701861989358576964,5832761915522272033,1995463775062004257,1013888336995213601,5703475042222875154,10950980349650137633,3312453460409658290,2676304361834529427,1090240318648964178,10949235409643355315,9907851207830503324,3526686934603630975,16983442869356474043,1509074421814922768,17462853975712695055,1509074421784310320,13381801991265383183,2512809933426440629,12880220248544609470,13165067014370681535,8553377691309539651,13165265538726851304,3312441666163409846,14749893124360469427,4358077214335218627,2173966743779375932,12839513989141198667,17635026175500758515,12853886805137412909,14107454514266254836,16335156949403482035,12745947545020279588,16102255118067676851,4357148748962893362,7721054883984307127,6883887423952747371,16411695914545871706,31520]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_7 : List (List Nat) := [[w0,w4,w2,w1,w9,w3,w5],[w0,w4,w2,w1,w9,w5],[w31,w0,w4,w2,w1,w7,w5],[w88,w0,w4,w2,w1,w7,w3,w5],[w88,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w1,w222,w3,w5],[w28,w19,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 569 [17633480096323673643,16154517624267164664,13237138992191025280,1009281993202599394,16335614346115854379,72344582522844080,12684397148744192005,289642170685834183,555002441515927566,4327406190507788574,5468764892384702688,3665652696364305259,6785652762206733503,1020975896632406704,16070019880177052475,17328510221697974594,13869745707877409837,6916551290825505539,2891566560868869626,18429812160817443304,7851172140077637461,14412327184624459250,3665767537047447238,4411543631539940848,18182705357566998524,14222180705224749820,17680945219065828863,3960903718437605174,3181574296295633095,1026015387798724431,2716404103408138482,17448689741581722783,2157834635770475309,368724535243748091,2440707537582087970,8134191707545939440,2449996370732525682,3485826526676221832,45065690345922608,12722716286597990431,368716728341891840,2163911590043163767,13254640019417463679,10588570958207351087,3395448007956820448,17850003793419682025,17356639313873805069,2157756516469432353,3485922541723827989,2222228311755468896,721051617110258148,4600138120865898523,6058489411523199209,16163573015834263780,10380306679161815745,5926809542364692656,2454221068831970629,2358498697222652127,2797385239863763173,2246593484957885999,1316214736042967621,17356735466129191438,2390333954320764404,17]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_8 : List (List Nat) := [[w0,w4,w2,w221,w1,w3,w5],[w14,w18,w0,w4,w2,w1,w3,w5],[w19,w14,w0,w4,w2,w3,w5],[w0,w4,w2,w1,w63,w3,w5],[w0,w4,w26,w2,w17,w1,w5],[w18,w0,w168,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 433 [2159914885879817263,135442653484456997,12727205819824631582,17595315262580263425,9363071647486996290,8002334412549193808,12722719615404085742,8142822620460485376,9058938934762230101,16532729930944909535,2125654558556749936,1476933771128175303,17817385230264039367,16072358316819844877,5134262865054531346,16109109719804954382,8371614253662017776,11249636919951802141,15645239112196944068,5844467118657933808,17969130455786774865,2237212527468452908,868840212756419049,5256983920811515678,17428697675655430239,2793109157822020395,14059666305706751523,2183734808156300016,2428179480212283487,6845576200473757946,5256983920776268016,9099597901202740452,3328128170212852656,3099113019367433167,14919064245261142098,5115577920144351411,16190986037222637423,483101080054734320,4270852754170306334,8067904540562811455,5115930052212618996,17613476985148211055,5621250860783726582,7726834654551466043,17428946302908960315,494003647414279843,436573808653340895,16072795402457924319,15782706628616195824,15389045500304085216,14646515026765305154,17356869957423848263,1008508211406245374,127860825]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_9 : List (List Nat) := [[w18,w0,w4,w2,w1,w54,w3,w5],[w0,w4,w2,w1,w54,w3,w5],[w18,w0,w4,w164,w2,w1,w3,w5],[w0,w4,w2,w1,w12,w3,w5],[w0,w4,w1,w12,w3,w5],[w360,w0,w4,w1,w3,w5],[w19,w0,w76,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 463 [10090526792651910640,16147586628809048768,18283787495549183216,2664093415826795728,4818899981212874636,16775858374343382101,17704177522624669681,16096483451162337959,5693940433026038850,14466163336121623794,10127471555226219176,17472856649369176256,2412913648956748589,17316061165663732005,12423244526276388,372763304571904079,657721598155490548,16071731745775354447,473123188757171761,3316831927762193532,15780646010937536571,1005095060922809615,16068876423877569929,18434452908173248656,17295933425300996125,13025007303009558689,2003938743493294778,275896013698804510,18027712505143405448,17638103811640544674,12041352496045760289,2255182745196147231,639829945854239474,3419592006948122731,567823956687286506,14989536842737533663,11741050304789002132,2167570759641515216,9292102486129303467,3432575045080124088,2446793937245836506,14568900654648795632,1454082816410067444,17315675337728524520,16433094155150086306,540198866891223797,806059602688995231,16217096119173446447,1095252186823106309,1004541370794381058,17299784052515926132,504929839667413201,1007592464821191135,16091636122048847833,7860277876645491282,134946842150896095,8371619080227589623,52992]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_10 : List (List Nat) := [[w19,w0,w4,w2,w47,w1,w3,w5],[w0,w4,w2,w47,w1,w3,w5],[w19,w0,w4,w101,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 134) (nx := stop_x_7) (decHints stop_P 226 [17330396972729052656,16144283832441626866,1103648055765251312,5729136969216905458,3665692820657701363,16216352098252491817,30738992075707728,18388058706264911884,16097896294078248761,17555030376619914066,17532285682698993867,17507778151440387892,2302168132647066490,17362212325630669560,2270376265388662770,17998128896284757512,8290845492431508525,105003734597071695,17345494182748276081,17514218303731993396,3526376714449145652,724499139334057456,14141445739612081648,2157284626100329993,1103648057595916432,1007593146642288882,17365891218269134602,17785089922512774561,16080602579844698141,178060227521074]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ stop_d_8_1) ++ (stop_d_8_2 ++ (stop_d_8_3 ++ stop_d_8_4))) ++ ((stop_d_8_5 ++ (stop_d_8_6 ++ stop_d_8_7)) ++ (stop_d_8_8 ++ (stop_d_8_9 ++ stop_d_8_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) (LevelN_append stop_l_8_2 (LevelN_append stop_l_8_3 stop_l_8_4))) (LevelN_append (LevelN_append stop_l_8_5 (LevelN_append stop_l_8_6 stop_l_8_7)) (LevelN_append stop_l_8_8 (LevelN_append stop_l_8_9 stop_l_8_10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 65 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_0 : List (List Nat) := [[w0,w4,w2,w23,w1,w3,w5],[w30,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w1,w38,w3,w5],[w39,w0,w4,w2,w1,w3,w5],[w40,w0,w4,w2,w1,w3,w5],[w0,w4,w80,w2,w1,w3,w5],[w0,w4,w2,w1,w7,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 65) (nx := stop_x_8) (decHints stop_P 554 [15284763511107237862,1961935235287568094,16577447871107748275,6863555407886176064,9155309175243284296,4111282012536385843,17311559883427089166,3581385775995953048,1025043016012178203,808743094348746289,4548157225304494307,788762200989698802,12744917506037838399,10806919516491031538,3102413707930105759,16080962274144202975,1612709106021094064,1288046047899562726,12944219690737135631,17369821848425857265,16376171203053400008,17671935786634518002,17389507630281596812,6024957659899359722,1295119904136029011,1878477249550095902,16217009319816847118,1202902271460987216,1942810170011576590,17415248174579906111,11244909580212350819,16283592460965967423,7057632153366891504,6779641044162691295,7059885957508363807,3682591759591421526,1387358816037823402,808731372773686515,6045575514086084835,17487267289169458406,1089399072532639552,17487267298323409652,16566761156097785642,5552363093560785138,5552369695019759021,4247843457518063839,16434023379963868079,3170322627696729617,4733741821116673359,12625265064252924190,4247844241766561267,716443236431893423,16442101387418972561,5711109349952151061,12616195195301610932,12969511898676422079,12717892654646385541,12660177083322596172,17577463307684223995,9524572532432108295,5527051388034349128,12392145960545677582,8006833599888751793,9622488021334883263,17428859218338443743,14630796544777886908,13952185007289]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_1 : List (List Nat) := [[w28,w0,w4,w2,w1,w3,w5],[w14,w0,w4,w2,w1,w3,w5],[w0,w4,w26,w2,w1,w3,w5],[w18,w0,w4,w2,w1,w3,w5],[w0,w4,w2,w17,w1,w3,w5],[w19,w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 65) (nx := stop_x_8) (decHints stop_P 533 [1964049530659026020,4991411497499419044,2274568548947718623,12615115071904766197,6336950793638319612,1289299381296363567,5905784068470076815,17662920881125586319,3189696513308987224,5544475528149079268,9436395048736359153,1950535420301357409,2157595117202641313,10372345255615894015,1246027459084642550,16037225968515816847,17435280516039269616,7565800434823011860,17766685093048942367,12934707423666536,1225787437542038772,1084625296076639534,7220506882483374844,13827167753212126260,17356801555494280784,16436812911082734331,2185564962455273713,12664399164122790927,4756609627811302132,5264216158769533198,17430579778897044766,5778046913721982722,494041584071827486,64636791153170426,18226594383856135153,51140005209403437,4814769217471118603,2016971411008895071,18256174175728759525,9164007148478076916,9164080810036108881,12934857155155953,15124773399328646469,12617993652941052671,10808021523149646582,17635865603604558177,14068999073915068211,11608901149207063281,16098945633064194481,16072809062801195521,206906205537245186,15849589942425427482,2314271873391915493,1013505153847677759,206989791238110809,122300466917748795,207095411482737435,2185618207303393037,13361347767187771473,17982846905331165179,2184782375296466919,12862205139682307949,13483304198664693755,17377124317652513407,1165853887861276571,5861109113751523813,33358230516014]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 13 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w0,w4,w2,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 13) (nx := stop_x_9) (decHints stop_P 37 [7520843562134495722,11234825861555643263,18126877421841215722,17680163598652888469,387498]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 25349285532417848
def wit : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [0,6]⟩, ⟨.or, [2,3]⟩, ⟨.and, [1,7]⟩, ⟨.and, [2,7]⟩, ⟨.or, [5,9]⟩, ⟨.and, [0,11]⟩, ⟨.and, [3,4]⟩, ⟨.or, [10,13]⟩, ⟨.or, [8,12]⟩, ⟨.and, [11,14]⟩, ⟨.not, [16]⟩, ⟨.and, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 22) (p3 := 23) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127801__k13

theorem PEqualNP.Outside.V_meta_127801__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (25349285532417848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (25349285532417848 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127801__k13.upper, PEqualNP.Outside.V_meta_127801__k13.lower⟩
