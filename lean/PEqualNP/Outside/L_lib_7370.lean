import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7370

private theorem colorStep :
    ∀ a b : ZMod 3, a ≠ b → (if b = a + 1 then (1 : ZMod 3) else -1) = b - a := by
  decide +kernel

end PEqualNP.Outside.L_lib_7370

theorem PEqualNP.Outside.L_lib_7370 : ∀ (n : ℕ) [NeZero n] (c : ZMod n → ZMod 3), (∀ i : ZMod n, c i ≠ c (i + 1)) →
  let S : ℤ := (Finset.univ : Finset (ZMod n)).sum (fun i => if c (i + 1) = c i + 1 then (1 : ℤ) else -1)
  (3 : ℤ) ∣ S ∧ (2 : ℤ) ∣ (S - (n : ℤ)) ∧ |S| ≤ (n : ℤ) := by
  intro n _ c hproper
  let step : ZMod n → ℤ := fun i => if c (i + 1) = c i + 1 then 1 else -1
  let total : ℤ := ∑ i, step i
  change (3 : ℤ) ∣ total ∧ (2 : ℤ) ∣ (total - (n : ℤ)) ∧ |total| ≤ (n : ℤ)
  have carry (i : ZMod n) : (step i : ZMod 3) = c (i + 1) - c i := by
    have e := PEqualNP.Outside.L_lib_7370.colorStep (c i) (c (i + 1)) (hproper i)
    by_cases h : c (i + 1) = c i + 1 <;> simpa [step, h] using e
  have invariant : (∑ i, c (i + 1)) = ∑ i, c i := Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) c
  have three : (total : ZMod 3) = 0 := by
    dsimp only [total]
    rw [Int.cast_sum]
    simp_rw [carry, Finset.sum_sub_distrib, invariant, sub_self]
  have even (i : ZMod n) : (step i : ZMod 2) = 1 := by
    unfold step
    split_ifs <;> decide
  have two : ((total - (n : ℤ) : ℤ) : ZMod 2) = 0 := by
    dsimp only [total]
    rw [Int.cast_sub, Int.cast_sum]
    simp [even, ZMod.card]
  have unitSize (i : ZMod n) : |step i| = 1 := by
    unfold step
    split_ifs <;> decide
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd total 3).mp three,
    (ZMod.intCast_zmod_eq_zero_iff_dvd (total - (n : ℤ)) 2).mp two, ?_⟩
  calc
    |total| ≤ ∑ i, |step i| := Finset.abs_sum_le_sum_abs _ _
    _ = (n : ℤ) := by simp [unitSize, ZMod.card]
