import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PEqualNP.Outside.L_lib_7164

private def target : Nat := 753224214670571203
private def limit : Nat := 15

private def index (x : Fin 6 → Bool) : Nat :=
  ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

private def ones : Fin 6 → Nat := ![12297829382473034410, 14757395258967641292, 17361641481138401520, 18374966859414961920, 18446462603027742720, 18446744069414584320]

private def full : Nat := 2 ^ 64 - 1

private def literal (i : Fin 6) : Fin 3 → Nat :=
  ![full ^^^ ones i, ones i, full]

private def point (n : Fin 64) : Fin 6 → Bool := fun i => n.val.testBit i.val

private lemma point_index : ∀ n : Fin 64, index (point n) = n.val := by
  decide +kernel

private lemma full_spec (n : Fin 64) : full.testBit n.val = true := by
  simpa only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using n.isLt

private lemma ones_spec : ∀ (i : Fin 6) (n : Fin 64), (ones i).testBit n.val = point n i := by
  decide +kernel

private lemma literal_truth : ∀ (b : Bool) (v : Fin 3),
    ![true ^^ b, b, true] v = true ↔ v = 2 ∨ v = (if b then 1 else 0) := by
  decide +kernel

private lemma literal_spec (i : Fin 6) (v : Fin 3) (n : Fin 64) :
    (literal i v).testBit n.val = true ↔ v = 2 ∨ v = (if point n i then 1 else 0) := by
  have hv : (literal i v).testBit n.val = ![true ^^ point n i, point n i, true] v := by
    fin_cases v
    · change (full ^^^ ones i).testBit n.val = _
      rw [Nat.testBit_xor, full_spec, ones_spec]
      rfl
    · exact ones_spec i n
    · exact full_spec n
  rw [hv]
  exact literal_truth (point n i) v

private def boxBits (a b c d e f : Fin 3) : Nat :=
  literal 0 a &&& (literal 1 b &&& (literal 2 c &&&
  (literal 3 d &&& (literal 4 e &&& literal 5 f))))

private def cubeBits (c : Fin 6 → Fin 3) : Nat :=
  boxBits (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)

private lemma cubeBits_spec (c : Fin 6 → Fin 3) (n : Fin 64) :
    (cubeBits c).testBit n.val = true ↔
      ∀ i : Fin 6, c i = 2 ∨ c i = (if point n i then 1 else 0) := by
  simp only [cubeBits, boxBits, Nat.testBit_and, Bool.and_eq_true, literal_spec]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

private lemma cubeBits_lt (c : Fin 6 → Fin 3) : cubeBits c < 2 ^ 64 := by
  apply lt_of_le_of_lt Nat.and_le_left
  exact (show ∀ v : Fin 3, literal 0 v < 2 ^ 64 by decide) (c 0)

private def Submask (small large : Nat) : Prop := small &&& large = small

private lemma submask_bit {small large n : Nat} (hs : Submask small large)
    (hb : small.testBit n = true) : large.testBit n = true := by
  have h := congrArg (fun m : Nat => m.testBit n) hs
  simpa only [Nat.testBit_and, hb, Bool.true_and] using h

private def UnionSpec (cover : Finset (Fin 6 → Fin 3)) : Prop :=
  ∀ x : Fin 6 → Bool, target.testBit (index x) = true ↔
    ∃ cube ∈ cover, ∀ i : Fin 6, cube i = 2 ∨ cube i = (if x i then 1 else 0)

private lemma valid_bits {cover : Finset (Fin 6 → Fin 3)} (h : UnionSpec cover)
    {c : Fin 6 → Fin 3} (hc : c ∈ cover) : Submask (cubeBits c) target := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.testBit_and]
  by_cases hn : n < 64
  · cases hb : (cubeBits c).testBit n with
    | false => simp
    | true =>
      have ht := (h (point ⟨n, hn⟩)).mpr ⟨c, hc, (cubeBits_spec c ⟨n, hn⟩).mp hb⟩
      rw [point_index] at ht
      simp [ht]
  · have hb : (cubeBits c).testBit n = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (cubeBits_lt c)
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hn)))
    simp [hb]

private def Covers (cover : Finset Nat) (rem : Nat) : Prop :=
  ∀ n : Fin 64, rem.testBit n.val = true → ∃ p ∈ cover, p.testBit n.val = true

private lemma supported {cover : Finset (Fin 6 → Fin 3)}
    (h : UnionSpec cover) (n : Fin 64) (hn : target.testBit n.val = true) :
    ∃ c ∈ cover, (cubeBits c).testBit n.val = true := by
  rw [← point_index n] at hn
  obtain ⟨c, hc, hmatch⟩ := (h (point n)).mp hn
  exact ⟨c, hc, (cubeBits_spec c n).mpr hmatch⟩

private def WeightRows := List (Fin 64 × Nat)

private def weight (rows : WeightRows) (mask : Nat) : Nat :=
  (rows.map fun (n, w) => if mask.testBit n.val then w else 0).sum

private lemma weight_le (cover : Finset Nat) (r : Nat) (hc : Covers cover r)
    (rows : WeightRows) : weight rows r ≤ ∑ p ∈ cover, weight rows p := by
  induction rows with
  | nil => simp [weight]
  | cons a tail ih =>
    obtain ⟨n, w⟩ := a
    have hrow :
        (if r.testBit n.val then w else 0) ≤
          ∑ p ∈ cover, (if p.testBit n.val then w else 0) := by
      cases hn : r.testBit n.val with
      | false => simp
      | true =>
        obtain ⟨p, hp, hbit⟩ := hc n hn
        simpa only [if_true, if_pos hbit] using
          (Finset.single_le_sum (f := fun p => if p.testBit n.val then w else 0)
            (fun _ _ => Nat.zero_le _) hp)
    simp only [weight, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add hrow ih

private lemma dual_absurd {cover : Finset Nat} {r b d : Nat} {rows : WeightRows}
    (hcard : cover.card ≤ b) (hc : Covers cover r) (hw : ∀ p ∈ cover, weight rows p ≤ d)
    (hgt : b * d < weight rows r) : False := by
  have hs : ∑ p ∈ cover, weight rows p ≤ cover.card * d := by
    simpa using (Finset.sum_le_sum hw : ∑ p ∈ cover, weight rows p ≤ ∑ _p ∈ cover, d)
  exact (Nat.not_lt_of_ge ((weight_le cover r hc rows).trans
    (hs.trans (Nat.mul_le_mul_right d hcard)))) hgt

private def certificateRows : WeightRows := [(0, 2), (1, 2), (7, 4), (9, 2), (10, 2), (12, 2), (13, 1), (14, 2), (16, 2), (19, 4), (21, 4), (24, 2), (25, 1), (26, 2), (28, 1), (33, 2), (34, 2), (35, 2), (37, 2), (38, 2), (40, 4), (47, 4), (48, 2), (52, 2), (54, 2), (57, 3), (59, 1)]
private def denominator : Nat := 4

set_option maxRecDepth 1024 in
set_option maxHeartbeats 800000 in
private lemma cube_bound :
    ∀ a b c d e f : Fin 3,
      let p := boxBits a b c d e f
      p &&& target = p → weight certificateRows p ≤ denominator := by
  decide +kernel

lemma bound :
    ¬ ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ limit ∧ UnionSpec cover := by
  rintro ⟨cover, hcard, hu⟩
  apply dual_absurd (cover := cover.image cubeBits)
    (Finset.card_image_le.trans hcard) (r := target) (rows := certificateRows)
  · intro n hn
    obtain ⟨c, hc, hb⟩ := supported hu n hn
    exact ⟨cubeBits c, Finset.mem_image_of_mem cubeBits hc, hb⟩
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    have hb := cube_bound (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)
    exact hb (valid_bits hu hc)
  · exact (show limit * denominator < weight certificateRows target by decide +kernel)

end PEqualNP.Outside.L_lib_7164

theorem PEqualNP.Outside.L_lib_7164 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3081336515 : Nat) + (175373678 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_7164.bound
