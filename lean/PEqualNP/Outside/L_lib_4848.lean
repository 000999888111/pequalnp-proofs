import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4848 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x => ∃ c : (Fin 7 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R => @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
    let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 8, 12, 16, 20, 24, 48, 49, 50, 51, 52, 56, 60, 67, 71, 75, 76, 77, 78, 79, 103, 107, 111, 115, 119, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 2 rel) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 7 => Nat.testBit 5 i.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
  exact absurd (h2.mpr ⟨fun p : Fin 7 → Bool => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 2) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 4 then (1 : ZMod 2) else 0, by decide +kernel, by decide +kernel⟩) (by decide +kernel)
