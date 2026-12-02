import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5070_aux

private def rows : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 7, 8, 10, 12, 16, 18, 20, 24, 25, 26, 28, 29, 32, 33, 34, 36, 37, 39, 40, 42, 44, 48, 50, 52, 56, 58, 60, 67, 69, 71, 75, 77, 79, 83, 85, 87, 88, 90, 91, 93, 94, 95, 98, 99, 101, 102, 103, 107, 109, 111, 115, 117, 119, 120, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))

private def code (p : Fin 7 → Bool) : ℕ :=
  ∑ i : Fin 7, if p i then 2 ^ (i : ℕ) else 0

private def bad : Fin 7 → Bool := fun i => (3 : ℕ).testBit i.val

private def weight : ℕ → ZMod 2
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | _ => 0

private def coeff (p : Fin 7 → Bool) : ZMod 2 := weight (code p)

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private def spanPoint (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 2,
    (∑ p ∈ rows, c p) = 1 ∧ ∀ i, (∑ p ∈ rows, c p * bit (p i)) = bit (x i)

private noncomputable def hull : Finset (Fin 7 → Bool) :=
  @Finset.filter _ spanPoint (fun x => Classical.propDecidable (spanPoint x)) Finset.univ

set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
private theorem obstruction :
    bad ∉ rows ∧ (∑ p ∈ rows, coeff p) = 1 ∧
      ∀ i : Fin 7, (∑ p ∈ rows, coeff p * bit (p i)) = bit (bad i) := by
  decide +kernel

theorem different : rows ≠ hull := by
  classical
  intro same
  obtain ⟨outside, affineSum, coordinates⟩ := obstruction
  have inside : bad ∈ hull :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨coeff, affineSum, coordinates⟩⟩
  exact outside (same.symm ▸ inside)

end PEqualNP.Outside.L_lib_5070_aux

theorem PEqualNP.Outside.L_lib_5070 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 7, 8, 10, 12, 16, 18, 20, 24, 25, 26, 28, 29, 32, 33, 34, 36, 37, 39, 40, 42, 44, 48, 50, 52, 56, 58, 60, 67, 69, 71, 75, 77, 79, 83, 85, 87, 88, 90, 91, 93, 94, 95, 98, 99, 101, 102, 103, 107, 109, 111, 115, 117, 119, 120, 122, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  exact PEqualNP.Outside.L_lib_5070_aux.different
