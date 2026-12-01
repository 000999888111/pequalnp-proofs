import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem PEqualNP.Outside.L_lib_4411 : ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 3 → Bool) → (Fin 3 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 3 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 3 → Bool) → Finset (Fin 3 → Bool) := fun k R =>
      @Finset.filter (Fin 3 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 3 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  let x : Fin 3 → Bool := fun i => (0 : Nat).testBit i.val
  let code (p : Fin 3 → Bool) : Nat := ∑ i : Fin 3, if p i then 2 ^ i.val else 0
  let coeff (p : Fin 3 → Bool) : ZMod 3 :=
    if code p = 1 ∨ code p = 2 then 1 else if code p = 3 then -1 else 0
  have outside : x ∉ (Finset.univ.filter (fun p => ((∑ i : Fin 3, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 7} : Finset Nat) ↔ (0 : Nat) = 1)) : Finset (Fin 3 → Bool)) := by decide +kernel
  apply outside
  rw [h]
  apply (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr
  exact ⟨Finset.mem_univ _, coeff, by decide +kernel, by decide +kernel⟩
