import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4416 : (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 3 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
  @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro bit InHull hull rel
  have hrel : rel = Finset.univ := by
    ext p
    simp [rel]
  rw [hrel]
  ext x
  simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
  refine ⟨fun p => if p = x then 1 else 0, ?_, fun i => ?_⟩
  · simp
  · simp [ite_mul]
