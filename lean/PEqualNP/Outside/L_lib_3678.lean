import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

theorem PEqualNP.Outside.L_lib_3678 : (¬ (
  let rel : Finset (Fin 5 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 6, 10, 14, 17, 21, 25, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 5 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
    @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 4 rel = rel)) := by
  intro h
  let x : Fin 5 → Bool := fun i => decide (i.val < 2)
  let code (p : Fin 5 → Bool) : Nat :=
    ∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0
  let c (p : Fin 5 → Bool) : ZMod 4 :=
    if code p = 0 then 3 else if code p = 1 ∨ code p = 2 then 1 else 0
  have hx := (Finset.ext_iff.mp h) x
  apply (show ¬ _ from by decide +kernel) (hx.mp ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c, by decide +kernel, by decide +kernel⟩
