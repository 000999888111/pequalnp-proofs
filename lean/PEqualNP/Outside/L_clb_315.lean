import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_315

theorem cut_exists (n : Nat) (f : Fin n → Bool) (hf : Monotone f) :
    ∃ c : Nat, c ≤ n ∧ ∀ i : Fin n, f i = true ↔ c ≤ i.val := by
  classical
  have hP : ∃ c : Nat, c ≤ n ∧ ∀ i : Fin n, c ≤ i.val → f i = true :=
    ⟨n, le_refl n, fun i hi => absurd i.isLt (by omega)⟩
  refine ⟨Nat.find hP, (Nat.find_spec hP).1, fun i => ⟨fun hi => ?_, fun hi => (Nat.find_spec hP).2 i hi⟩⟩
  by_contra hlt0
  have hlt : i.val < Nat.find hP := Nat.lt_of_not_le hlt0
  have hPi : i.val ≤ n ∧ ∀ j : Fin n, i.val ≤ j.val → f j = true := by
    refine ⟨le_of_lt i.isLt, fun j hj => ?_⟩
    have hm : f i ≤ f j := hf (Fin.le_def.mpr hj)
    rw [hi] at hm
    revert hm
    cases f j <;> decide
  have := Nat.find_min' hP hPi
  omega

theorem sum_eq (n : Nat) (sign : Fin n → ℚ) (f : Fin n → Bool) (c : Nat)
    (hc : ∀ i : Fin n, f i = true ↔ c ≤ i.val) :
    Finset.univ.sum (fun i => sign i * (if f i = true then (1 : ℚ) else 0)) =
      Finset.univ.sum (fun i : Fin n => if i.val < n then sign i else 0) -
      Finset.univ.sum (fun i : Fin n => if i.val < c then sign i else 0) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h1 := hc i
  have h2 := i.isLt
  by_cases h : c ≤ i.val
  · have : f i = true := h1.mpr h
    simp [this, h2, show ¬ i.val < c by omega]
  · have : f i ≠ true := fun e => h (h1.mp e)
    simp [this, h2, show i.val < c by omega]

end PEqualNP.Outside.L_clb_315

open PEqualNP.Outside.L_clb_315 in
theorem PEqualNP.Outside.L_clb_315 : ∀ (n : Nat) (B : ℚ) (sign : Fin n → ℚ) (first second : Fin n → Bool),
  let partialSum := fun (t : Nat) =>
    Finset.univ.sum (fun i : Fin n => if i.val < t then sign i else 0)
  let value := fun (b : Bool) => if b = true then (1 : ℚ) else 0
  (∀ a b : Nat, a ≤ n → b ≤ n → |partialSum a - partialSum b| ≤ B) →
  Monotone first → Monotone second →
    |Finset.univ.sum (fun i => sign i * value (first i))| ≤ B ∧
    |Finset.univ.sum (fun i => sign i * (value (first i) - value (second i)))| ≤ B := by
  intro n B sign first second partialSum value hB h1 h2
  obtain ⟨c1, hc1n, hc1⟩ := cut_exists n first h1
  obtain ⟨c2, hc2n, hc2⟩ := cut_exists n second h2
  have e1 := sum_eq n sign first c1 hc1
  have e2 := sum_eq n sign second c2 hc2
  have hsplit : Finset.univ.sum (fun i => sign i * (value (first i) - value (second i))) =
      Finset.univ.sum (fun i => sign i * value (first i)) -
      Finset.univ.sum (fun i => sign i * value (second i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have f1 : Finset.univ.sum (fun i => sign i * value (first i)) = partialSum n - partialSum c1 := e1
  have f2 : Finset.univ.sum (fun i => sign i * value (second i)) = partialSum n - partialSum c2 := e2
  refine ⟨?_, ?_⟩
  · rw [f1]; exact hB n c1 le_rfl hc1n
  · rw [hsplit, f1, f2]
    have : partialSum n - partialSum c1 - (partialSum n - partialSum c2) = partialSum c2 - partialSum c1 := by ring
    rw [this]; exact hB c2 c1 hc2n hc1n
