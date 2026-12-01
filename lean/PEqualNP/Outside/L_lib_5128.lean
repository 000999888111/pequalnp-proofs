import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5128_aux

def q0 : Fin 7 → Bool := fun _ => false

def q1 : Fin 7 → Bool := fun i => decide (i = 1)

def q2 : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 1 ∨ i = 3)

def xx : Fin 7 → Bool := fun i => decide (i = 0 ∨ i = 3)

def cc : (Fin 7 → Bool) → ZMod 4 := fun p =>
  if p = q0 then 1 else if p = q1 then 3 else if p = q2 then 1 else 0

def T : Finset (Fin 7 → Bool) := {q0, q1, q2}

theorem sum_supp (R S : Finset (Fin 7 → Bool)) (hS : S ⊆ R) (f : (Fin 7 → Bool) → ZMod 4)
    (hf : ∀ p, p ∉ S → f p = 0) : ∑ p ∈ R, f p = ∑ p ∈ S, f p :=
  (Finset.sum_subset hS (fun p _ hp => hf p hp)).symm

theorem cc_zero (p : Fin 7 → Bool) (hp : p ∉ T) : cc p = 0 := by
  simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
  simp [cc, hp]

end PEqualNP.Outside.L_lib_5128_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5128 : (¬ (
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 39, 41, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 86, 88, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  dsimp only at h
  have hx := Finset.ext_iff.mp h PEqualNP.Outside.L_lib_5128_aux.xx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  refine absurd (hx.mpr ⟨PEqualNP.Outside.L_lib_5128_aux.cc, ?_, ?_⟩) (by decide)
  · rw [PEqualNP.Outside.L_lib_5128_aux.sum_supp _ PEqualNP.Outside.L_lib_5128_aux.T ?_ _ (fun p hp => by rw [PEqualNP.Outside.L_lib_5128_aux.cc_zero p hp])]
    · decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [PEqualNP.Outside.L_lib_5128_aux.T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
  · intro i
    rw [PEqualNP.Outside.L_lib_5128_aux.sum_supp _ PEqualNP.Outside.L_lib_5128_aux.T ?_ _ (fun p hp => by rw [PEqualNP.Outside.L_lib_5128_aux.cc_zero p hp, zero_mul])]
    · revert i; decide
    · intro p hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [PEqualNP.Outside.L_lib_5128_aux.T, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> decide
