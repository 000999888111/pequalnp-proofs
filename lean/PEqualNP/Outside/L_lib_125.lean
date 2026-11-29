import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_125

theorem main (α : Type) (D : (ℕ → ℕ) → Set α) (p' q : ℕ) (hp : 1 ≤ p') (hpq : p' < q)
    (h : ∀ s : ℕ, 1 ≤ s → D (fun m => 2 ^ (q * s * m)) ⊆ D (fun m => 2 ^ (p' * s * m))) :
    ∀ i r : ℕ, 1 ≤ r → D (fun m => 2 ^ (q ^ i * r * m)) ⊆ D (fun m => 2 ^ (p' ^ i * r * m)) := by
  intro i
  induction i with
  | zero =>
    intro r hr
    have e : (fun m => 2 ^ (q ^ 0 * r * m)) = (fun m => 2 ^ (p' ^ 0 * r * m)) := by
      funext m
      simp
    rw [e]
  | succ i ih =>
    intro r hr
    have hqr : 1 ≤ q * r := Nat.mul_pos (by omega) hr
    have hpr : 1 ≤ p' ^ i * r := Nat.mul_pos (pow_pos (by omega) i) hr
    have e1 : (fun m => 2 ^ (q ^ (i + 1) * r * m)) = (fun m => 2 ^ (q ^ i * (q * r) * m)) := by
      funext m
      congr 1
      ring
    have e2 : (fun m => 2 ^ (p' ^ i * (q * r) * m)) = (fun m => 2 ^ (q * (p' ^ i * r) * m)) := by
      funext m
      congr 1
      ring
    have e3 : (fun m => 2 ^ (p' ^ (i + 1) * r * m)) = (fun m => 2 ^ (p' * (p' ^ i * r) * m)) := by
      funext m
      congr 1
      ring
    have s1 := ih (q * r) hqr
    have s2 := h (p' ^ i * r) hpr
    rw [e2] at s1
    rw [e1, e3]
    exact Set.Subset.trans s1 s2

end PEqualNP.Outside.L_lib_125

theorem PEqualNP.Outside.L_lib_125 : ∀ (α : Type) (D : (ℕ → ℕ) → Set α) (p' q : ℕ), 1 ≤ p' → p' < q → (∀ s : ℕ, 1 ≤ s → D (fun m => 2 ^ (q * s * m)) ⊆ D (fun m => 2 ^ (p' * s * m))) → ∀ i r : ℕ, 1 ≤ r → D (fun m => 2 ^ (q ^ i * r * m)) ⊆ D (fun m => 2 ^ (p' ^ i * r * m)) :=
  PEqualNP.Outside.L_lib_125.main
