import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4494_aux

def q0 : Fin 4 → Bool := fun i => decide (i = 1)

def q1 : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 1)

def q2 : Fin 4 → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 2)

def xx : Fin 4 → Bool := fun i => decide (i = 1 ∨ i = 2)

def cc : (Fin 4 → Bool) → ZMod 2 := fun p =>
  if p = q0 then 1 else if p = q1 then 1 else if p = q2 then 1 else 0

def T : Finset (Fin 4 → Bool) := {q0, q1, q2}

theorem sum_supp (R S : Finset (Fin 4 → Bool)) (hS : S ⊆ R) (f : (Fin 4 → Bool) → ZMod 2)
    (hf : ∀ p, p ∉ S → f p = 0) : ∑ p ∈ R, f p = ∑ p ∈ S, f p :=
  (Finset.sum_subset hS (fun p _ hp => hf p hp)).symm

theorem cc_zero (p : Fin 4 → Bool) (hp : p ∉ T) : cc p = 0 := by
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [cc, hp]

end PEqualNP.Outside.L_lib_4494_aux

open PEqualNP.Outside.L_lib_4494_aux in
theorem PEqualNP.Outside.L_lib_4494 : (¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 6, 9, 14, 15} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  have hx := Finset.ext_iff.mp h xx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine absurd (hx.mpr ⟨cc, ?_, ?_⟩) (by decide)
  · rw [sum_supp _ T ?_ _ (fun p hp => by rw [cc_zero p hp])]
    · decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  · intro i
    rw [sum_supp _ T ?_ _ (fun p hp => by rw [cc_zero p hp, zero_mul])]
    · revert i; decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
