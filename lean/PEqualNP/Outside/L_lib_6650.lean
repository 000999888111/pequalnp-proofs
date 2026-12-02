import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6650

def P (j : Fin 22) : Fin 6 → Bool := fun i => Nat.testBit (([0, 2, 5, 11, 12, 14, 18, 19, 21, 23, 28, 29, 34, 35, 41, 46, 47, 49, 52, 56, 59, 61] : List Nat).getD j.val 0) i
def W (j : Fin 22) : Nat := ([1, 2, 2, 3, 2, 1, 1, 2, 1, 1, 1, 1, 1, 2, 3, 2, 1, 3, 3, 3, 3, 2] : List Nat).getD j.val 0

def Off (q : Fin 26) : Fin 6 → Bool := fun i => Nat.testBit (([3, 7, 8, 13, 15, 16, 17, 22, 24, 25, 30, 32, 37, 42, 43, 44, 48, 50, 51, 53, 54, 55, 57, 58, 60, 62] : List Nat).getD q.val 0) i

theorem cube_bound : ∀ a0 a1 a2 a3 a4 a5 : Fin 3,
    (∃ q : Fin 26, ∀ i : Fin 6, (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) i = 2 ∨
        (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) i = (if Off q i then 1 else 0)) ∨
    (∑ j : Fin 22, if (∀ i : Fin 6, (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) i = 2 ∨
        (![a0, a1, a2, a3, a4, a5] : Fin 6 → Fin 3) i = (if P j i then 1 else 0)) then W j else 0) ≤ 3 := by
  decide +kernel

theorem P_on : ∀ j : Fin 22, Nat.testBit ((3166461559 : Nat) + (2836587486 : Nat) * 4294967296)
    (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem Off_off : ∀ q : Fin 26, Nat.testBit ((3166461559 : Nat) + (2836587486 : Nat) * 4294967296)
    (∑ i : Fin 6, if Off q i then 2 ^ (i : Nat) else 0) = false := by
  decide +kernel

theorem W_sum : ∑ j : Fin 22, W j = 41 := by
  decide +kernel

end PEqualNP.Outside.L_lib_6650

open PEqualNP.Outside.L_lib_6650 in
theorem PEqualNP.Outside.L_lib_6650 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3166461559 : Nat) + (2836587486 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have hP : ∀ j : Fin 22, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P j i then 1 else 0) :=
    fun j => (h (P j)).1 (P_on j)
  choose g hg hgc using hP
  have himp : ∀ c ∈ cover, ∀ q : Fin 26,
      ¬ ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if Off q i then 1 else 0) := by
    intro c hc q hcv
    have h1 := (h (Off q)).2 ⟨c, hc, hcv⟩
    rw [Off_off q] at h1
    exact Bool.false_ne_true h1
  have hbound : ∀ c ∈ cover,
      (∑ j : Fin 22, if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P j i then 1 else 0)) then W j else 0) ≤ 3 := by
    intro c hc
    have e : c = ![c 0, c 1, c 2, c 3, c 4, c 5] := by
      funext i; fin_cases i <;> rfl
    rcases cube_bound (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) with ⟨q, hq⟩ | hle
    · rw [← e] at hq
      exact absurd hq (himp c hc q)
    · rw [← e] at hle
      exact hle
  have hsum : ∑ j : Fin 22, W j ≤ ∑ c ∈ cover,
      (∑ j : Fin 22, if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P j i then 1 else 0)) then W j else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := cover) (g := g) (fun j _ => hg j)]
    refine Finset.sum_le_sum (fun c _ => ?_)
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset ?_
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hj]
    exact hgc j
  have h3 : ∑ c ∈ cover,
      (∑ j : Fin 22, if (∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P j i then 1 else 0)) then W j else 0)
      ≤ ∑ _c ∈ cover, 3 := Finset.sum_le_sum hbound
  rw [Finset.sum_const, smul_eq_mul] at h3
  rw [W_sum] at hsum
  omega
