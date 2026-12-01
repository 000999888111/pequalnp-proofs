import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_5162 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x => ∃ c : (Fin 7 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R => @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
    let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 5, 9, 13, 17, 21, 25, 29, 33, 34, 35, 37, 38, 39, 42, 43, 46, 47, 49, 51, 53, 55, 58, 62, 65, 69, 72, 74, 76, 78, 80, 81, 84, 85, 88, 89, 90, 92, 93, 94, 98, 102, 106, 110, 114, 118, 122, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 7 => Nat.testBit 1 i.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
  exact absurd (h2.mpr ⟨fun p : Fin 7 → Bool => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (1 : ZMod 3) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (2 : ZMod 3) else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then (1 : ZMod 3) else 0, by decide +kernel, by decide +kernel⟩) (by decide +kernel)
