import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4998_aux

private def rows : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 9, 10, 11, 17, 18, 19, 25, 26, 27, 34, 35, 36, 37, 38, 49, 50, 53, 54, 57, 58, 59, 60, 62, 65, 67, 68, 69, 70, 73, 74, 77, 78, 89, 90, 91, 92, 93, 100, 101, 102, 108, 109, 110, 116, 117, 118, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))

private def code (p : Fin 7 → Bool) : ℕ :=
  ∑ i : Fin 7, if p i then 2 ^ (i : ℕ) else 0

private def bad : Fin 7 → Bool := fun i => (0 : ℕ).testBit i.val

private def weight : ℕ → ZMod 2
  | 1 => 1
  | 2 => 1
  | 3 => 1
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

end PEqualNP.Outside.L_lib_4998_aux

theorem PEqualNP.Outside.L_lib_4998 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 9, 10, 11, 17, 18, 19, 25, 26, 27, 34, 35, 36, 37, 38, 49, 50, 53, 54, 57, 58, 59, 60, 62, 65, 67, 68, 69, 70, 73, 74, 77, 78, 89, 90, 91, 92, 93, 100, 101, 102, 108, 109, 110, 116, 117, 118, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  exact PEqualNP.Outside.L_lib_4998_aux.different
