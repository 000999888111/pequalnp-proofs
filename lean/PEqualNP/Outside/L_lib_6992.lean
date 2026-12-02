import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6992_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [6, 8, 13, 19, 20, 26, 31, 33, 34, 36, 39, 46, 53, 59]

def Z : List Nat := [0, 0, 4, 18, 4, 10, 22, 0, 38, 4, 38, 38, 4, 10, 0, 0, 12, 0, 0, 10, 10, 0, 0, 0, 0, 10, 0, 10, 4, 12, 0, 1, 4, 10, 29, 1, 0, 4, 5, 12, 5, 25, 18, 0, 1, 0, 17, 18, 27, 1, 18, 0, 51, 10, 17, 27, 4, 0, 4, 17, 0, 18, 21, 0, 0, 4, 4, 4, 21, 17, 10, 10, 10, 18, 18, 0, 27, 0, 10, 0, 10, 10, 17, 27, 22, 10, 29, 27, 21, 27, 0, 1, 10, 4, 47, 30, 21, 27, 0, 0, 1, 1, 0, 0, 1, 0, 32, 32, 37, 32, 37, 41, 38, 0, 0, 18, 0, 10, 10, 32, 0, 32, 38, 38, 32, 50, 4, 0, 4, 0, 4, 0, 4, 32, 32, 0, 37, 38, 37, 32, 38, 0, 5, 51, 4, 10, 47, 37, 38, 37, 0, 38, 37, 47, 38, 10, 12, 10, 4, 10, 30, 32, 38, 38, 38, 0, 37, 47, 4, 0, 5, 17, 21, 17, 21, 37, 32, 37, 37, 37, 0, 49, 10, 10, 25, 27, 17, 27, 27, 41, 50, 32, 47, 47, 49, 0]

def P (k : Fin 14) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 14) : Fin 6 → Bool := pt (Z.getD (14 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 14, Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 14, k ≠ l → Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296)
    (∑ i : Fin 6, if Q k l i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem span_ok : ∀ k l : Fin 14, k ≠ l → ∀ i : Fin 6, Q k l i = P k i ∨ P k i ≠ P l i := by decide +kernel

theorem val_inj (a b : Bool) (h : (if a then (1 : Fin 3) else 0) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem span {c : Fin 6 → Fin 3} {a b z : Fin 6 → Bool} (h : ∀ i, z i = a i ∨ a i ≠ b i)
    (ha : ∀ i, c i = (2 : Fin 3) ∨ c i = (if a i then 1 else 0))
    (hb : ∀ i, c i = (2 : Fin 3) ∨ c i = (if b i then 1 else 0)) :
    ∀ i, c i = (2 : Fin 3) ∨ c i = (if z i then 1 else 0) := by
  intro i
  rcases ha i with h1 | h1
  · exact Or.inl h1
  · rcases hb i with h2 | h2
    · exact Or.inl h2
    · rcases h i with h3 | h3
      · right; rw [h3]; exact h1
      · exact absurd (val_inj _ _ (h1.symm.trans h2)) h3

theorem main (cover : Finset (Fin 6 → Fin 3))
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    14 ≤ cover.card := by
  have hc : ∀ k : Fin 14, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P k i then 1 else 0) :=
    fun k => (hiff (P k)).1 (ones_ok k)
  choose f hf hcov using hc
  have hinj : Function.Injective f := by
    intro k l hkl
    by_contra hne
    have hz := span (span_ok k l hne) (hcov k) (by rw [hkl]; exact hcov l)
    have h1 := (hiff (Q k l)).2 ⟨f k, hf k, hz⟩
    rw [zeros_ok k l hne] at h1
    exact Bool.false_ne_true h1
  have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := cover) (by intro k _; exact hf k)
    (by intro a _ b _ h; exact hinj h)
  simpa using this

end PEqualNP.Outside.L_lib_6992_aux

theorem PEqualNP.Outside.L_lib_6992 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2241457100 : Nat) + (3157351838 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_6992_aux.main cover hiff
  omega
