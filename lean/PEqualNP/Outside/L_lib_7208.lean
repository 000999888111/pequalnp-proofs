import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7208

theorem core (T B D : Nat) (w : (Fin 6 → Bool) → Nat)
    (hA : ∀ c : Fin 6 → Fin 3,
      (∀ x : Fin 6 → Bool, (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) → Nat.testBit T (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true) →
      (∑ x : Fin 6 → Bool, if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) then w x else 0) ≤ D)
    (hB : B * D < ∑ x : Fin 6 → Bool, if Nat.testBit T (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true then w x else 0) :
    ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0;
      ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ B ∧ ∀ x : Fin 6 → Bool,
        (Nat.testBit T (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6,
          cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have h1 : (∑ x : Fin 6 → Bool, if Nat.testBit T (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true then w x else 0) ≤
      ∑ x : Fin 6 → Bool, ∑ c ∈ cover, (if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) then w x else 0) := by
    apply Finset.sum_le_sum
    intro x _
    split_ifs with hx
    · obtain ⟨c, hc, hcx⟩ := (hiff x).1 hx
      have := Finset.single_le_sum (f := fun c : Fin 6 → Fin 3 => if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) then w x else 0)
        (fun _ _ => Nat.zero_le _) hc
      simp only [hcx] at this
      simpa using this
    · exact Nat.zero_le _
  rw [Finset.sum_comm] at h1
  have h2 : (∑ c ∈ cover, ∑ x : Fin 6 → Bool, (if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)) then w x else 0)) ≤ ∑ _c ∈ cover, D := by
    apply Finset.sum_le_sum
    intro c hc
    apply hA c
    intro x hx
    exact (hiff x).2 ⟨c, hc, hx⟩
  rw [Finset.sum_const, smul_eq_mul] at h2
  have h3 : cover.card * D ≤ B * D := Nat.mul_le_mul_right D hcard
  omega

end PEqualNP.Outside.L_lib_7208

theorem PEqualNP.Outside.L_lib_7208 :
    (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2500674583 : Nat) + (2843364212 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) :=
  PEqualNP.Outside.L_lib_7208.core _ _ 1 (fun x => List.getD [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0] (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) 0) (by decide +kernel) (by decide +kernel)
