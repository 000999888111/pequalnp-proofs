import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6658

def PL : List Nat := [3, 9, 12, 16, 23, 26, 29, 34, 36, 39, 46, 49, 54, 56, 59]
def ZL : List Nat := [0, 1, 15, 19, 19, 27, 27, 35, 38, 35, 47, 35, 55, 57, 35, 1, 0, 8, 25, 27, 27, 25, 41, 45, 47, 47, 57, 63, 57, 57, 15, 8, 0, 28, 30, 30, 28, 44, 44, 47, 44, 61, 62, 60, 63, 19, 25, 28, 0, 21, 24, 28, 50, 48, 55, 62, 48, 50, 48, 57, 19, 27, 30, 21, 0, 30, 21, 55, 55, 55, 63, 55, 55, 63, 63, 27, 27, 30, 24, 30, 0, 30, 50, 62, 63, 62, 57, 62, 24, 27, 27, 25, 28, 28, 21, 30, 0, 63, 61, 63, 63, 61, 63, 61, 63, 35, 41, 44, 50, 55, 50, 63, 0, 38, 38, 38, 50, 50, 50, 50, 38, 45, 44, 48, 55, 62, 61, 38, 0, 38, 44, 53, 38, 60, 63, 35, 47, 47, 55, 55, 63, 63, 38, 38, 0, 47, 55, 55, 63, 63, 47, 47, 44, 62, 63, 62, 63, 38, 44, 47, 0, 63, 62, 62, 63, 35, 57, 61, 48, 55, 57, 61, 50, 53, 55, 63, 0, 55, 57, 57, 55, 63, 62, 50, 55, 62, 63, 50, 38, 55, 62, 55, 0, 62, 63, 57, 57, 60, 48, 63, 24, 61, 50, 60, 63, 62, 57, 62, 0, 57, 35, 57, 63, 57, 63, 27, 63, 50, 63, 63, 63, 57, 63, 57, 0]
def pt (a : Fin 15) (i : Fin 6) : Bool := (PL.getD a.val 0).testBit i.val
def zp (a b : Fin 15) (i : Fin 6) : Bool := (ZL.getD (a.val * 15 + b.val) 0).testBit i.val

theorem ones : ∀ a : Fin 15, Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (∑ i : Fin 6, if pt a i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pairs : ∀ a b : Fin 15, a ≠ b → Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (∑ i : Fin 6, if zp a b i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, zp a b i = pt a i ∨ zp a b i = pt b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_6658

theorem PEqualNP.Outside.L_lib_6658 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2764143197 : Nat) + (224021684 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hex : ∀ a : Fin 15, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_6658.pt a i then 1 else 0) :=
    fun a => (hcov (PEqualNP.Outside.L_lib_6658.pt a)).mp (PEqualNP.Outside.L_lib_6658.ones a)
  choose f hf hfit using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨hz0, hz⟩ := PEqualNP.Outside.L_lib_6658.pairs a b hne
    have h1 : ∀ i : Fin 6, f a i = (2 : Fin 3) ∨ f a i = (if PEqualNP.Outside.L_lib_6658.zp a b i then 1 else 0) := by
      intro i
      rcases hz i with h | h
      · rw [h]
        exact hfit a i
      · rw [h, hab]
        exact hfit b i
    have h2 := (hcov (PEqualNP.Outside.L_lib_6658.zp a b)).mpr ⟨f a, hf a, h1⟩
    have h3 : true = false := h2.symm.trans hz0
    exact Bool.noConfusion h3
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := cover) f (fun a _ => hf a) (fun a _ b _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega
