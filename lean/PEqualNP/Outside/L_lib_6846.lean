import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6846

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def N : Nat := (1441250909 : Nat) + (909837600 : Nat) * 4294967296
def P : Fin 14 → Nat := ![0, 3, 12, 15, 21, 22, 24, 37, 40, 48, 51, 57, 58, 60]
def Y : Fin 14 → Fin 14 → Nat := ![
    ![0, 1, 8, 1, 1, 20, 8, 1, 8, 32, 1, 1, 8, 8],
    ![1, 0, 1, 7, 1, 7, 1, 1, 1, 1, 19, 1, 19, 1],
    ![8, 1, 0, 14, 5, 14, 8, 5, 8, 8, 1, 8, 8, 44],
    ![1, 7, 14, 0, 5, 7, 8, 5, 8, 1, 7, 25, 14, 14],
    ![1, 1, 5, 5, 0, 20, 20, 5, 1, 20, 19, 25, 19, 20],
    ![20, 7, 14, 7, 20, 0, 20, 5, 8, 20, 19, 19, 50, 20],
    ![8, 1, 8, 8, 20, 20, 0, 1, 8, 56, 19, 25, 56, 56],
    ![1, 1, 5, 5, 5, 5, 1, 0, 32, 32, 33, 33, 32, 36],
    ![8, 1, 8, 8, 1, 8, 8, 32, 0, 32, 32, 41, 56, 44],
    ![32, 1, 8, 1, 20, 20, 56, 32, 32, 0, 50, 56, 50, 56],
    ![1, 19, 1, 7, 19, 19, 19, 33, 32, 50, 0, 59, 50, 50],
    ![1, 1, 8, 25, 25, 19, 25, 33, 41, 56, 59, 0, 56, 56],
    ![8, 19, 8, 14, 19, 50, 56, 32, 56, 50, 50, 56, 0, 56],
    ![8, 1, 44, 14, 20, 20, 56, 36, 44, 56, 50, 56, 56, 0]]
def pt (j : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (P j) i
def yp (a b : Fin 14) : Fin 6 → Bool := fun i => Nat.testBit (Y a b) i
def mem (c : Fin 6 → Fin 3) (x : Fin 6 → Bool) : Prop :=
  ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if x i then 1 else 0)

theorem pt_true : ∀ j : Fin 14, Nat.testBit N (code (pt j)) = true := by decide +kernel

theorem y_ok : ∀ a b : Fin 14, a ≠ b →
    (∀ i : Fin 6, pt a i = pt b i → yp a b i = pt a i) ∧ Nat.testBit N (code (yp a b)) = false := by
  decide +kernel

theorem local_join : ∀ (ci : Fin 3) (u v w : Bool), (u = v → w = u) →
    (ci = 2 ∨ ci = if u then 1 else 0) → (ci = 2 ∨ ci = if v then 1 else 0) →
    (ci = 2 ∨ ci = if w then 1 else 0) := by decide

theorem mem_join (c : Fin 6 → Fin 3) (a b : Fin 14) (h : a ≠ b)
    (ha : mem c (pt a)) (hb : mem c (pt b)) : mem c (yp a b) := fun i =>
  local_join (c i) (pt a i) (pt b i) (yp a b i) ((y_ok a b h).1 i) (ha i) (hb i)

end PEqualNP.Outside.L_lib_6846

open PEqualNP.Outside.L_lib_6846 in
theorem PEqualNP.Outside.L_lib_6846 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1441250909 : Nat) + (909837600 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro hS
  obtain ⟨cover, hc, h⟩ := hS
  have hpt : ∀ j : Fin 14, ∃ c ∈ cover, mem c (pt j) := fun j => (h (pt j)).1 (pt_true j)
  choose g hg hm using hpt
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hy := mem_join (g a) a b hne (hm a) (hab ▸ hm b)
    have h2 := (h (yp a b)).2 ⟨g a, hg a, hy⟩
    have h3 := (y_ok a b hne).2
    exact absurd (h2.symm.trans h3) (by decide)
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hg j
  have h13x : (Finset.univ.image g).card = 14 := by
    rw [Finset.card_image_of_injective _ inj]; simp
  have := Finset.card_le_card hsub
  omega

