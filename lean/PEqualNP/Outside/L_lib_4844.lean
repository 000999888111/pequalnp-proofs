import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4844 :
(¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 12, 14, 20, 22, 28, 30, 33, 35, 52, 54, 60, 67, 73, 75, 92, 94, 97, 99, 105, 107, 113, 115, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  simp only at h
  have hw := Finset.ext_iff.mp h (fun i => decide ((i : Nat) = 3))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hx := hw.mpr ⟨fun p => if p = (fun _ : Fin 7 => false) then 1 else if p = (fun i : Fin 7 => decide ((i : Nat) = 2 ∨ (i : Nat) = 3)) then 1 else if p = (fun i : Fin 7 => decide ((i : Nat) = 2)) then 2 else 0, by decide⟩
  revert hx
  decide
