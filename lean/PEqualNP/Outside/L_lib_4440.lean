import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem PEqualNP.Outside.L_lib_4440 : ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 4 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
      @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 4 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 2 rel) := by
  intro h
  let x : Fin 4 → Bool := fun i => (0 : Nat).testBit i.val
  let code (p : Fin 4 → Bool) : Nat := ∑ i : Fin 4, if p i then 2 ^ i.val else 0
  let coeff (p : Fin 4 → Bool) : ZMod 2 :=
    if code p = 3 ∨ code p = 5 then 1 else if code p = 6 then -1 else 0
  have outside : x ∉ (Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 6, 9, 10, 12} : Finset Nat) ↔ (1 : Nat) = 1)) : Finset (Fin 4 → Bool)) := by decide +kernel
  apply outside
  rw [h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_univ _, coeff, by decide +kernel, by decide +kernel⟩
