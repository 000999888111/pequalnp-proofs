import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_119

theorem geo (k : ℕ) : (∑ l ∈ Finset.range k, 2 ^ l) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

theorem main (n : ℕ) (hn : 1 ≤ n) (g : (Σ l : Fin (n - 1), List.Vector Bool l) → List.Vector Bool n) :
    2 ^ (n - 1) + 1 ≤ (Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y)).card := by
  have hsub : (Finset.image g Finset.univ)ᶜ ⊆
      Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y) := by
    intro y hy
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hy
  have hc := Finset.card_le_card hsub
  rw [Finset.card_compl] at hc
  have h2 : (Finset.image g Finset.univ).card ≤
      Fintype.card (Σ l : Fin (n - 1), List.Vector Bool l) :=
    Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  have h3 : Fintype.card (Σ l : Fin (n - 1), List.Vector Bool l) + 1 = 2 ^ (n - 1) := by
    rw [Fintype.card_sigma]
    simp only [card_vector, Fintype.card_bool]
    rw [Fin.sum_univ_eq_sum_range (fun l => 2 ^ l) (n - 1)]
    exact geo (n - 1)
  have h4 : Fintype.card (List.Vector Bool n) = 2 ^ n := by
    rw [card_vector, Fintype.card_bool]
  have h5 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h4] at hc
  omega

end PEqualNP.Outside.L_lib_119

theorem PEqualNP.Outside.L_lib_119 : ∀ n : ℕ, 1 ≤ n → ∀ g : (Σ l : Fin (n - 1), List.Vector Bool l) → List.Vector Bool n, 2 ^ (n - 1) + 1 ≤ (Finset.univ.filter (fun y : List.Vector Bool n => ∀ x, g x ≠ y)).card :=
  PEqualNP.Outside.L_lib_119.main
