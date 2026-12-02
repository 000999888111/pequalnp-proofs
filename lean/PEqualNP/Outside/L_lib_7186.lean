import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7186_aux

def codes : Fin 16 → Nat := ![4, 7, 8, 11, 13, 14, 17, 22, 26, 31, 33, 47, 48, 53, 57, 62]

def F (j : Fin 16) (i : Fin 6) : Bool := Nat.testBit (codes j) i

theorem span_match (cube : Fin 6 → Fin 3) (a b z : Fin 6 → Bool)
    (hz : ∀ i, a i = b i → z i = a i)
    (ha : ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if a i then 1 else 0))
    (hb : ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if b i then 1 else 0)) :
    ∀ i, cube i = (2 : Fin 3) ∨ cube i = (if z i then 1 else 0) := by
  intro i
  rcases ha i with h | h
  · exact Or.inl h
  rcases hb i with h' | h'
  · exact Or.inl h'
  right
  have hab : a i = b i := by
    rw [h] at h'
    cases hai : a i <;> cases hbi : b i <;> simp_all
  rw [hz i hab]
  exact h

theorem hon : ∀ j : Fin 16, Nat.testBit ((2380757402 : Nat) + (1998715307 : Nat) * 4294967296)
    (∑ i : Fin 6, if F j i then 2 ^ (i : Nat) else 0) = true := by
  decide +kernel

theorem hpair : ∀ j k : Fin 16, j ≠ k → ∃ z : Fin 6 → Bool, (∀ i, F j i = F k i → z i = F j i) ∧
    Nat.testBit ((2380757402 : Nat) + (1998715307 : Nat) * 4294967296) (∑ i : Fin 6, if z i then 2 ^ (i : Nat) else 0) = false := by
  decide +kernel

end PEqualNP.Outside.L_lib_7186_aux

theorem PEqualNP.Outside.L_lib_7186 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 15 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2380757402 : Nat) + (1998715307 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  dsimp only at h
  obtain ⟨cover, hcard, hx⟩ := h
  have hcov : ∀ j : Fin 16, ∃ cube ∈ cover, ∀ i : Fin 6,
      cube i = (2 : Fin 3) ∨ cube i = (if PEqualNP.Outside.L_lib_7186_aux.F j i then 1 else 0) :=
    fun j => (hx (PEqualNP.Outside.L_lib_7186_aux.F j)).mp (PEqualNP.Outside.L_lib_7186_aux.hon j)
  choose g hg hm using hcov
  have hinj : Function.Injective g := by
    intro j k hjk
    by_contra hne
    obtain ⟨z, hz, hoff⟩ := PEqualNP.Outside.L_lib_7186_aux.hpair j k hne
    have hmz := PEqualNP.Outside.L_lib_7186_aux.span_match (g j) (PEqualNP.Outside.L_lib_7186_aux.F j) (PEqualNP.Outside.L_lib_7186_aux.F k) z hz (hm j)
      (by rw [hjk]; exact hm k)
    have hz1 := (hx z).mpr ⟨g j, hg j, hmz⟩
    exact absurd (hoff.symm.trans hz1) Bool.false_ne_true
  have hsub : Finset.univ.image g ⊆ cover := by
    intro c hc
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc
    exact hg j
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hle
  omega
