import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_6476_aux

def pt (n : Nat) : Fin 6 → Bool := fun i => Nat.testBit n i

def W : List Nat := [3, 6, 10, 13, 16, 21, 27, 28, 34, 37, 41, 44, 47, 51, 61, 62]

def Z : List Nat := [0, 2, 2, 7, 2, 7, 11, 2, 2, 7, 9, 2, 7, 19, 7, 2, 2, 0, 2, 7, 2, 7, 2, 20, 2, 7, 2, 38, 7, 2, 7, 22, 2, 2, 0, 8, 2, 2, 11, 8, 2, 2, 8, 8, 11, 2, 8, 46, 7, 7, 8, 0, 8, 29, 9, 29, 2, 45, 9, 45, 15, 7, 29, 15, 2, 2, 2, 8, 0, 17, 17, 20, 2, 17, 8, 8, 2, 17, 17, 18, 7, 7, 2, 29, 17, 0, 17, 20, 2, 53, 9, 20, 7, 17, 29, 20, 11, 2, 11, 9, 17, 17, 0, 25, 2, 7, 9, 8, 11, 19, 25, 31, 2, 20, 8, 29, 20, 20, 25, 0, 2, 20, 8, 60, 15, 17, 29, 60, 2, 2, 2, 2, 2, 2, 2, 2, 0, 32, 32, 32, 35, 35, 32, 38, 7, 7, 2, 45, 17, 53, 7, 20, 32, 0, 33, 45, 45, 33, 45, 38, 9, 2, 8, 9, 8, 9, 9, 8, 32, 33, 0, 45, 43, 33, 45, 43, 2, 38, 8, 45, 8, 20, 8, 60, 32, 45, 45, 0, 45, 32, 45, 46, 7, 7, 11, 15, 2, 7, 11, 15, 35, 45, 43, 45, 0, 35, 45, 46, 19, 2, 2, 7, 17, 17, 19, 17, 35, 33, 33, 32, 35, 0, 49, 55, 7, 7, 8, 29, 17, 29, 25, 29, 32, 45, 45, 45, 45, 49, 0, 60, 2, 22, 46, 15, 18, 20, 31, 60, 38, 38, 43, 46, 46, 55, 60, 0]

def P (k : Fin 16) : Fin 6 → Bool := pt (W.getD k.val 0)

def Q (k l : Fin 16) : Fin 6 → Bool := pt (Z.getD (16 * k.val + l.val) 0)

theorem ones_ok : ∀ k : Fin 16, Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296)
    (∑ i : Fin 6, if P k i then 2 ^ (i : Nat) else 0) = true := by decide +kernel

theorem zeros_ok : ∀ k l : Fin 16, k ≠ l → Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296)
    (∑ i : Fin 6, if Q k l i then 2 ^ (i : Nat) else 0) = false := by decide +kernel

theorem span_ok : ∀ k l : Fin 16, k ≠ l → ∀ i : Fin 6, Q k l i = P k i ∨ P k i ≠ P l i := by decide +kernel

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
    (hiff : ∀ x : Fin 6 → Bool, (Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296)
      (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = true ↔
      ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) :
    16 ≤ cover.card := by
  have hc : ∀ k : Fin 16, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if P k i then 1 else 0) :=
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

end PEqualNP.Outside.L_lib_6476_aux

theorem PEqualNP.Outside.L_lib_6476 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((1562473595 : Nat) + (4014774196 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hiff⟩ := h
  have := PEqualNP.Outside.L_lib_6476_aux.main cover hiff
  omega
