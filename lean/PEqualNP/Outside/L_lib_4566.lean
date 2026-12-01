import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

/-! The point ![false, false, false, false, false] (index 0) is not in the relation but is the affine combination over ZMod 2 of its points
1*[1], 1*[10], 1*[11] (coefficients sum to 1): the hull has a 0/1 point more than the relation. -/

theorem PEqualNP.Outside.L_lib_4566 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 5 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
          @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
            Finset.univ
        let rel : Finset (Fin 5 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 30} : Finset Nat) ↔ (1 : Nat) = 1))
        rel = hull 2 rel)) := by
  intro h
  have hx := Finset.ext_iff.mp h ![false, false, false, false, false]
  refine absurd (hx.mpr ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 2) else if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 10 then (1 : ZMod 2) else if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 11 then (1 : ZMod 2) else 0, ?_⟩
  decide +kernel
