import Mathlib.Algebra.BigOperators.Fin
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6954_aux

def code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def F (x : Fin 6 → Bool) : Bool :=
  Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (code x)

def dec (j : Nat) : Fin 6 → Bool := fun i => Nat.testBit j i

def P : Fin 15 → Nat := ![6, 10, 12, 15, 19, 30, 34, 37, 40, 43, 46, 49, 58, 60, 63]

def R : Fin 15 → Fin 15 → Nat := ![
    ![0, 14, 4, 14, 3, 14, 38, 4, 4, 3, 14, 1, 14, 4, 14],
    ![14, 0, 14, 14, 3, 14, 42, 1, 42, 42, 14, 1, 42, 14, 14],
    ![4, 14, 0, 13, 1, 14, 4, 4, 44, 9, 14, 1, 14, 28, 13],
    ![14, 14, 13, 0, 3, 14, 3, 5, 9, 47, 14, 1, 14, 13, 31],
    ![3, 3, 1, 3, 0, 18, 3, 1, 1, 3, 3, 51, 18, 16, 23],
    ![14, 14, 14, 14, 18, 0, 14, 4, 14, 14, 14, 16, 62, 28, 31],
    ![38, 42, 4, 3, 3, 14, 0, 33, 42, 35, 38, 33, 42, 36, 35],
    ![4, 1, 4, 5, 1, 4, 33, 0, 33, 33, 36, 33, 33, 36, 39],
    ![4, 42, 44, 9, 1, 14, 42, 33, 0, 41, 42, 33, 42, 44, 41],
    ![3, 42, 9, 47, 3, 14, 35, 33, 41, 0, 42, 33, 42, 41, 47],
    ![14, 14, 14, 14, 3, 14, 38, 36, 42, 42, 0, 33, 42, 44, 47],
    ![1, 1, 1, 1, 51, 16, 33, 33, 33, 33, 33, 0, 48, 48, 51],
    ![14, 42, 14, 14, 18, 62, 42, 33, 42, 42, 42, 48, 0, 56, 59],
    ![4, 14, 28, 13, 16, 28, 36, 36, 44, 41, 44, 48, 56, 0, 62],
    ![14, 14, 13, 31, 23, 31, 35, 39, 41, 47, 47, 51, 59, 62, 0]]

theorem ptrue : ∀ a : Fin 15, F (dec (P a)) = true := by decide

theorem rfalse : ∀ a b : Fin 15, a ≠ b → F (dec (R a b)) = false := by decide

theorem rspan : ∀ a b : Fin 15, a ≠ b →
    ∀ i : Fin 6, dec (P a) i = dec (P b) i → dec (R a b) i = dec (P a) i := by decide

theorem bit_inj (u v : Bool) (h : ((if u then 1 else 0) : Fin 3) = (if v then 1 else 0)) :
    u = v := by
  revert h; cases u <;> cases v <;> decide

end PEqualNP.Outside.L_lib_6954_aux

open PEqualNP.Outside.L_lib_6954_aux in
theorem PEqualNP.Outside.L_lib_6954 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1332387269 : Nat) + (3031845157 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  intro h
  obtain ⟨cover, hcard, hf⟩ := h
  have hf' : ∀ x : Fin 6 → Bool, (F x = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) :=
    fun x => hf x
  have hc : ∀ a : Fin 15, ∃ c ∈ cover,
      ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if dec (P a) i then 1 else 0) :=
    fun a => (hf' (dec (P a))).1 (ptrue a)
  choose g hg hgc using hc
  have inj : Function.Injective g := by
    intro a b hab
    by_contra hne
    have hsub : ∀ i : Fin 6, g a i = (2 : Fin 3) ∨ g a i = (if dec (R a b) i then 1 else 0) := by
      intro i
      rcases hgc a i with h | h
      · exact Or.inl h
      · rcases hgc b i with h' | h'
        · left; rw [hab]; exact h'
        · right
          have heq : dec (P a) i = dec (P b) i := by
            rw [← hab, h] at h'
            exact bit_inj _ _ h'
          rw [h, rspan a b hne i heq]
    have h3 := (hf' (dec (R a b))).2 ⟨g a, hg a, hsub⟩
    rw [rfalse a b hne] at h3
    exact absurd h3 (by decide)
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 15))) g
    (fun a _ => hg a) inj.injOn
  simp at this
  omega
