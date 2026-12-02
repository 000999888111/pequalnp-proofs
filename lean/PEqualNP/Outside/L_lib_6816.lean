import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6816_aux

def P : List Nat := [0, 5, 6, 11, 12, 18, 24, 29, 30, 35, 36, 42, 47, 49, 59, 60]

def Z : List (List Nat) := [[0, 1, 2, 1, 4, 2, 16, 1, 2, 1, 4, 2, 1, 1, 1, 4], [4, 5, 4, 1, 4, 4, 4, 13, 4, 1, 4, 4, 13, 1, 1, 4], [4, 4, 6, 2, 4, 2, 4, 4, 22, 2, 4, 2, 38, 4, 2, 4], [2, 13, 2, 11, 13, 2, 26, 13, 26, 43, 13, 43, 43, 1, 43, 13], [4, 13, 4, 13, 12, 4, 28, 13, 28, 13, 4, 46, 13, 13, 13, 28], [16, 16, 22, 26, 16, 18, 16, 16, 22, 2, 16, 26, 22, 16, 26, 16], [16, 28, 26, 26, 28, 26, 24, 28, 26, 26, 28, 26, 26, 16, 26, 28], [28, 13, 28, 31, 28, 28, 28, 29, 28, 31, 28, 28, 31, 17, 31, 28], [28, 31, 22, 31, 28, 26, 28, 31, 30, 31, 28, 26, 31, 31, 31, 28], [34, 33, 34, 43, 34, 34, 34, 33, 34, 35, 34, 34, 39, 33, 43, 34], [32, 4, 38, 38, 4, 38, 32, 45, 38, 38, 36, 38, 38, 32, 38, 52], [34, 43, 46, 43, 46, 34, 56, 43, 46, 43, 46, 42, 43, 43, 43, 46], [46, 45, 46, 43, 46, 46, 46, 45, 46, 43, 46, 46, 47, 45, 43, 46], [33, 53, 51, 51, 53, 51, 56, 53, 51, 51, 53, 51, 51, 49, 51, 53], [56, 51, 51, 43, 56, 51, 56, 31, 26, 51, 56, 43, 43, 51, 59, 56], [56, 52, 52, 56, 28, 56, 56, 28, 28, 56, 52, 56, 45, 56, 56, 60]]

def pt (j : Fin 16) : Fin 6 → Bool := fun i => Nat.testBit (P.getD j 0) i
def zt (j k : Fin 16) : Fin 6 → Bool := fun i => Nat.testBit ((Z.getD j []).getD k 0) i

theorem pt_true : ∀ j : Fin 16, Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296)
    (∑ i : Fin 6, if pt j i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zt_false : ∀ j k : Fin 16, j ≠ k → Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296)
    (∑ i : Fin 6, if zt j k i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem zt_between : ∀ j k : Fin 16, ∀ i : Fin 6, zt j k i = pt j i ∨ zt j k i = pt k i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6816_aux

open PEqualNP.Outside.L_lib_6816_aux in
theorem PEqualNP.Outside.L_lib_6816 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1806491625 : Nat) + (4261647672 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have hc : ∀ j : Fin 16, ∃ cube ∈ cover, ∀ i : Fin 6,
      cube i = (2 : Fin 3) ∨ cube i = (if pt j i then 1 else 0) := fun j => (hiff (pt j)).mp (pt_true j)
  choose f hfm hfc using hc
  have inj : Function.Injective (fun j : Fin 16 => (⟨f j, hfm j⟩ : cover)) := by
    intro j k hjk
    have e : f j = f k := congrArg Subtype.val hjk
    by_contra hne
    have hz : ∃ cube ∈ cover, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if zt j k i then 1 else 0) := by
      refine ⟨f j, hfm j, fun i => ?_⟩
      rcases zt_between j k i with hb | hb
      · rw [hb]; exact hfc j i
      · rw [hb, e]; exact hfc k i
    have := (hiff (zt j k)).mpr hz
    rw [zt_false j k hne] at this
    exact Bool.false_ne_true this
  have := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin, Fintype.card_coe] at this
  omega
