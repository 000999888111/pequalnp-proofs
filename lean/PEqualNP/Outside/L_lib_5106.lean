import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_5106 :
(¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 14, 15, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 36, 37, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 60, 61, 66, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 90, 91, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 112, 113, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  dsimp only at h
  have hx := Finset.ext_iff.mp h (fun i : Fin 7 => decide (i.val ∈ ([0] : List Nat)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hin := hx.mpr ⟨fun p => if p = (fun i : Fin 7 => decide (i.val ∈ ([] : List Nat))) then (1 : ZMod 2) else if p = (fun i : Fin 7 => decide (i.val ∈ ([1] : List Nat))) then (1 : ZMod 2) else if p = (fun i : Fin 7 => decide (i.val ∈ ([0, 1] : List Nat))) then (1 : ZMod 2) else 0, by decide +kernel, by decide +kernel⟩
  revert hin
  decide +kernel
