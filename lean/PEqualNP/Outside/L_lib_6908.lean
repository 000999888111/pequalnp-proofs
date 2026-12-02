import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6908

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
def N : Nat := (3867144774 : Nat) + (1026861510 : Nat) * 4294967296
def P : Fin 14 → Nat := ![9, 12, 19, 21, 22, 31, 33, 34, 39, 40, 43, 45, 58, 60]
def Y : Fin 14 → Fin 14 → Nat := ![
    ![0, 8, 3, 5, 0, 11, 41, 0, 3, 8, 11, 41, 8, 8],
    ![8, 0, 0, 4, 4, 28, 0, 0, 4, 8, 8, 44, 8, 28],
    ![3, 0, 0, 23, 23, 23, 3, 3, 3, 0, 3, 3, 27, 23],
    ![5, 4, 23, 0, 23, 23, 5, 0, 5, 0, 3, 5, 23, 28],
    ![0, 4, 23, 23, 0, 23, 0, 54, 7, 0, 3, 4, 54, 28],
    ![11, 28, 23, 23, 23, 0, 3, 3, 7, 8, 11, 63, 27, 28],
    ![41, 0, 3, 5, 0, 3, 0, 32, 35, 32, 35, 37, 32, 32],
    ![0, 0, 3, 0, 54, 3, 32, 0, 35, 32, 35, 32, 42, 32],
    ![3, 4, 3, 5, 7, 7, 35, 35, 0, 32, 35, 37, 35, 36],
    ![8, 8, 0, 0, 0, 8, 32, 32, 32, 0, 41, 41, 42, 44],
    ![11, 8, 3, 3, 3, 11, 35, 35, 35, 41, 0, 41, 42, 41],
    ![41, 44, 3, 5, 4, 63, 37, 32, 37, 41, 41, 0, 41, 44],
    ![8, 8, 27, 23, 54, 27, 32, 42, 35, 42, 42, 41, 0, 62],
    ![8, 28, 23, 28, 28, 28, 32, 32, 36, 44, 41, 44, 62, 0]]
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

end PEqualNP.Outside.L_lib_6908

open PEqualNP.Outside.L_lib_6908 in
theorem PEqualNP.Outside.L_lib_6908 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((3867144774 : Nat) + (1026861510 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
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

