import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7146

def PL : List Nat := [0, 12, 15, 19, 25, 30, 35, 38, 41, 42, 49, 50, 52, 55, 56]
def ZL : List Nat := [0, 8, 14, 17, 24, 26, 34, 36, 40, 40, 48, 48, 48, 54, 48, 8, 0, 14, 27, 24, 14, 46, 46, 40, 46, 57, 62, 36, 62, 40, 14, 14, 0, 27, 27, 14, 11, 46, 11, 46, 59, 62, 62, 7, 62, 17, 27, 27, 0, 27, 27, 51, 54, 59, 59, 51, 51, 54, 51, 59, 24, 24, 27, 27, 0, 27, 59, 62, 57, 59, 57, 59, 57, 59, 57, 26, 14, 14, 27, 27, 0, 62, 62, 62, 62, 62, 62, 62, 62, 62, 34, 46, 11, 51, 59, 62, 0, 34, 33, 34, 51, 51, 54, 51, 59, 36, 46, 46, 54, 62, 62, 34, 0, 46, 46, 54, 54, 54, 54, 62, 40, 40, 11, 59, 57, 62, 33, 46, 0, 40, 57, 59, 57, 59, 57, 40, 46, 46, 59, 59, 62, 34, 46, 40, 0, 59, 34, 62, 62, 40, 48, 57, 59, 51, 57, 62, 51, 54, 57, 59, 0, 51, 48, 51, 57, 48, 62, 62, 51, 59, 62, 51, 54, 59, 34, 51, 0, 54, 54, 48, 48, 36, 62, 54, 57, 62, 54, 54, 57, 62, 48, 54, 0, 54, 48, 54, 62, 7, 51, 59, 62, 51, 54, 59, 62, 51, 54, 54, 0, 62, 48, 40, 62, 59, 57, 62, 59, 62, 57, 40, 57, 48, 48, 62, 0]
def pt (a : Fin 15) (i : Fin 6) : Bool := (PL.getD a.val 0).testBit i.val
def zp (a b : Fin 15) (i : Fin 6) : Bool := (ZL.getD (a.val * 15 + b.val) 0).testBit i.val

theorem ones : ∀ a : Fin 15, Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (∑ i : Fin 6, if pt a i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem pairs : ∀ a b : Fin 15, a ≠ b → Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (∑ i : Fin 6, if zp a b i then 2 ^ (i : Nat) else 0) = false ∧ ∀ i : Fin 6, zp a b i = pt a i ∨ zp a b i = pt b i := by
  decide +kernel

end PEqualNP.Outside.L_lib_7146

theorem PEqualNP.Outside.L_lib_7146 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4074549341 : Nat) + (3048652488 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hex : ∀ a : Fin 15, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_7146.pt a i then 1 else 0) :=
    fun a => (hcov (PEqualNP.Outside.L_lib_7146.pt a)).mp (PEqualNP.Outside.L_lib_7146.ones a)
  choose f hf hfit using hex
  have hinj : Function.Injective f := by
    intro a b hab
    by_contra hne
    obtain ⟨hz0, hz⟩ := PEqualNP.Outside.L_lib_7146.pairs a b hne
    have h1 : ∀ i : Fin 6, f a i = (2 : Fin 3) ∨ f a i = (if PEqualNP.Outside.L_lib_7146.zp a b i then 1 else 0) := by
      intro i
      rcases hz i with h | h
      · rw [h]
        exact hfit a i
      · rw [h, hab]
        exact hfit b i
    have h2 := (hcov (PEqualNP.Outside.L_lib_7146.zp a b)).mpr ⟨f a, hf a, h1⟩
    have h3 : true = false := h2.symm.trans hz0
    exact Bool.noConfusion h3
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ) (t := cover) f (fun a _ => hf a) (fun a _ b _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega
