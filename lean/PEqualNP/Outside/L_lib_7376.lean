import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_7376

private def lattice {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (v : Fin m → ℤ) : Prop :=
  ∃ (c : Fin n → ℤ) (k : Fin m → ℤ),
    ∀ i : Fin m, v i = c (edge i).2 - c (edge i).1 + 3 * k i

private def energy {m : ℕ} (v : Fin m → ℤ) : ℤ :=
  Finset.univ.sum (fun i => (2 * v i - 3) ^ 2)

private def monochromatic {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (c : Fin n → ZMod 3) : Finset (Fin m) :=
  Finset.univ.filter (fun i => c (edge i).1 = c (edge i).2)

private def edgeCost {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (c : Fin n → ZMod 3) (i : Fin m) : ℤ :=
  1 + if c (edge i).1 = c (edge i).2 then 8 else 0

private lemma one_le_square (z : ℤ) : 1 ≤ (2 * z - 3) ^ 2 := by
  have hprod : 0 ≤ (z - 1) * (z - 2) := by
    by_cases hz : z ≤ 1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith only [hprod]

private lemma nine_le_square (z : ℤ) (hz : 3 ∣ z) : 9 ≤ (2 * z - 3) ^ 2 := by
  have hprod : 0 ≤ z * (z - 3) := by
    by_cases hlow : z ≤ 0
    · exact mul_nonneg_of_nonpos_of_nonpos hlow (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith only [hprod]

private lemma cast_eq_iff_dvd (a b z t : ℤ) (hz : z = b - a + 3 * t) :
    (a : ZMod 3) = (b : ZMod 3) ↔ 3 ∣ z := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  omega

private lemma sum_edgeCost {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (c : Fin n → ZMod 3) :
    Finset.univ.sum (edgeCost edge c) = (m : ℤ) + 8 * (monochromatic edge c).card := by
  unfold edgeCost monochromatic
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [mul_comm]

private lemma energy_lower {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    {v : Fin m → ℤ} (hv : lattice edge v) :
    ∃ c : Fin n → ZMod 3,
      (m : ℤ) + 8 * (monochromatic edge c).card ≤ energy v := by
  obtain ⟨c, k, h⟩ := hv
  refine ⟨fun u => (c u : ZMod 3), ?_⟩
  rw [← sum_edgeCost]
  apply Finset.sum_le_sum
  intro i _
  dsimp only [edgeCost]
  by_cases hi : (c (edge i).1 : ZMod 3) = (c (edge i).2 : ZMod 3)
  · rw [if_pos hi]
    exact nine_le_square (v i) ((cast_eq_iff_dvd _ _ _ _ (h i)).mp hi)
  · rw [if_neg hi, add_zero]
    exact one_le_square (v i)

private lemma energy_attained {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (c : Fin n → ZMod 3) :
    ∃ v : Fin m → ℤ, lattice edge v ∧
      energy v = (m : ℤ) + 8 * (monochromatic edge c).card := by
  let lift (u : Fin n) : ℤ := (c u).val
  have hlift (u : Fin n) : (lift u : ZMod 3) = c u := by
    exact (Int.cast_natCast (c u).val).trans (ZMod.natCast_zmod_val (c u))
  let d (i : Fin m) : ℤ := lift (edge i).2 - lift (edge i).1
  let v (i : Fin m) : ℤ := d i % 3
  let k (i : Fin m) : ℤ := -(d i / 3)
  have hv (i : Fin m) : v i = lift (edge i).2 - lift (edge i).1 + 3 * k i := by
    change d i % 3 = d i + 3 * -(d i / 3)
    omega
  refine ⟨v, ⟨lift, k, hv⟩, ?_⟩
  rw [← sum_edgeCost]
  apply Finset.sum_congr rfl
  intro i _
  have hres : 0 ≤ v i ∧ v i < 3 := by
    change 0 ≤ d i % 3 ∧ d i % 3 < 3
    omega
  have hcolor : c (edge i).1 = c (edge i).2 ↔ 3 ∣ v i := by
    simpa only [hlift] using cast_eq_iff_dvd _ _ _ _ (hv i)
  unfold edgeCost
  by_cases hi : c (edge i).1 = c (edge i).2
  · have hdvd := hcolor.mp hi
    have hzero : v i = 0 := by omega
    rw [if_pos hi, hzero]
    decide
  · have hndvd : ¬ 3 ∣ v i := fun hdvd => hi (hcolor.mpr hdvd)
    have hone : v i = 1 ∨ v i = 2 := by omega
    rw [if_neg hi]
    rcases hone with h | h <;> rw [h] <;> decide

private lemma proper_iff_count_zero {n m : ℕ} (edge : Fin m → Fin n × Fin n)
    (c : Fin n → ZMod 3) :
    (∀ i, c (edge i).1 ≠ c (edge i).2) ↔ (monochromatic edge c).card = 0 := by
  rw [Finset.card_eq_zero]
  constructor
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact h i (Finset.mem_filter.mp hi).2
  · intro h i hi
    have hm : i ∈ monochromatic edge c := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at hm
    exact Finset.notMem_empty i hm

end PEqualNP.Outside.L_lib_7376

theorem PEqualNP.Outside.L_lib_7376 : ∀ (n m : ℕ) (edge : Fin m → Fin n × Fin n),
  let L3 : (Fin m → ℤ) → Prop := fun v =>
    ∃ (c : Fin n → ℤ) (k : Fin m → ℤ),
      ∀ i : Fin m, v i = c (edge i).2 - c (edge i).1 + 3 * k i
  let energy : (Fin m → ℤ) → ℤ := fun v =>
    (Finset.univ : Finset (Fin m)).sum (fun i => (2 * v i - 3) ^ 2)
  let proper3 : Prop :=
    ∃ c : Fin n → ZMod 3, ∀ i : Fin m, c (edge i).1 ≠ c (edge i).2
  (∀ v : Fin m → ℤ, L3 v → (m : ℤ) ≤ energy v) ∧
  (∀ k : ℕ,
    (∃ c : Fin n → ZMod 3,
      (Finset.univ.filter (fun i : Fin m => c (edge i).1 = c (edge i).2)).card ≤ k) ↔
    (∃ v : Fin m → ℤ, L3 v ∧ energy v ≤ (m : ℤ) + 8 * (k : ℤ))) ∧
  (proper3 ↔ ∃ v : Fin m → ℤ, L3 v ∧ energy v = (m : ℤ)) ∧
  (¬ proper3 → ∀ v : Fin m → ℤ, L3 v → (m : ℤ) + 8 ≤ energy v) := by
  intro n m edge
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, h⟩ := PEqualNP.Outside.L_lib_7376.energy_lower edge hv
    have hn : 0 ≤ ((PEqualNP.Outside.L_lib_7376.monochromatic edge c).card : ℤ) :=
      Int.natCast_nonneg _
    change _ ≤ PEqualNP.Outside.L_lib_7376.energy v
    omega
  · intro k
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨v, hv, he⟩ := PEqualNP.Outside.L_lib_7376.energy_attained edge c
      change (PEqualNP.Outside.L_lib_7376.monochromatic edge c).card ≤ k at hc
      refine ⟨v, hv, ?_⟩
      change PEqualNP.Outside.L_lib_7376.energy v ≤ _
      omega
    · rintro ⟨v, hv, he⟩
      obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_7376.energy_lower edge hv
      change PEqualNP.Outside.L_lib_7376.energy v ≤ _ at he
      refine ⟨c, ?_⟩
      change (PEqualNP.Outside.L_lib_7376.monochromatic edge c).card ≤ k
      omega
  · constructor
    · rintro ⟨c, hc⟩
      have hzero := (PEqualNP.Outside.L_lib_7376.proper_iff_count_zero edge c).mp hc
      obtain ⟨v, hv, he⟩ := PEqualNP.Outside.L_lib_7376.energy_attained edge c
      refine ⟨v, hv, ?_⟩
      change PEqualNP.Outside.L_lib_7376.energy v = _
      omega
    · rintro ⟨v, hv, he⟩
      obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_7376.energy_lower edge hv
      change PEqualNP.Outside.L_lib_7376.energy v = _ at he
      refine ⟨c, (PEqualNP.Outside.L_lib_7376.proper_iff_count_zero edge c).mpr ?_⟩
      omega
  · intro hproper v hv
    obtain ⟨c, hc⟩ := PEqualNP.Outside.L_lib_7376.energy_lower edge hv
    have hnonzero : (PEqualNP.Outside.L_lib_7376.monochromatic edge c).card ≠ 0 :=
      fun hz => hproper ⟨c, (PEqualNP.Outside.L_lib_7376.proper_iff_count_zero edge c).mpr hz⟩
    change _ ≤ PEqualNP.Outside.L_lib_7376.energy v
    omega
