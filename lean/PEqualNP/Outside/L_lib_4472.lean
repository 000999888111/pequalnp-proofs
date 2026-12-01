import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic

/-! The point ![false, true, false, false] (index 2) is not in the relation but is the affine combination over ZMod 3 of its points
1*[1], 2*[5], 1*[6] (coefficients sum to 1): the hull has a 0/1 point more than the relation. -/

theorem PEqualNP.Outside.L_lib_4472 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
        let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
          ∃ c : (Fin 4 → Bool) → ZMod k,
            (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
        let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
          @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
            Finset.univ
        let rel : Finset (Fin 4 → Bool) :=
          Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 6, 9, 10, 12, 14} : Finset Nat) ↔ (1 : Nat) = 1))
        rel = hull 3 rel)) := by
  intro h
  have hx := Finset.ext_iff.mp h ![false, true, false, false]
  refine absurd (hx.mpr ?_) (by decide +kernel)
  refine (@Finset.mem_filter _ _ (fun y => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 3) else if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 5 then (2 : ZMod 3) else if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 6 then (1 : ZMod 3) else 0, ?_⟩
  decide +kernel
