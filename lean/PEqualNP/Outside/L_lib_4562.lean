import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4562 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x => ∃ c : (Fin 5 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R => @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
    let rel : Finset (Fin 5 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 7, 11, 14, 17, 20, 24, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 5 => Nat.testBit 3 i.val)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
  exact absurd (h2.mpr ⟨fun p : Fin 5 → Bool => if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then (2 : ZMod 3) else if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then (1 : ZMod 3) else if (∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (1 : ZMod 3) else 0, by decide +kernel, by decide +kernel⟩) (by decide +kernel)
