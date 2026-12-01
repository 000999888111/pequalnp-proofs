import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4932 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 8, 9, 10, 16, 17, 18, 20, 21, 22, 24, 25, 26, 36, 38, 40, 42, 85, 87, 89, 91, 101, 102, 103, 105, 106, 107, 109, 110, 111, 117, 118, 119, 121, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel)) := by
  intro h
  let x : Fin 7 → Bool := fun i => Nat.testBit 32 i.val
  have e := Finset.ext_iff.mp h x
  apply absurd (e.mpr ?_) ?_
  · apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    refine ⟨fun p => if (∑ i : Fin 7, if p i then 2 ^ i.val else 0 : Nat) = 0 then 1 else if (∑ i : Fin 7, if p i then 2 ^ i.val else 0 : Nat) = 4 then 1 else if (∑ i : Fin 7, if p i then 2 ^ i.val else 0 : Nat) = 36 then 1 else 0, ?_⟩
    decide +kernel
  · decide +kernel
