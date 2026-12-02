import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5134_aux

private def rows : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))

private def code (p : Fin 7 → Bool) : ℕ :=
  ∑ i : Fin 7, if p i then 2 ^ (i : ℕ) else 0

private def bad : Fin 7 → Bool := fun i => (1 : ℕ).testBit i.val

private def weight : ℕ → ZMod 4
  | 0 => 3
  | 8 => 3
  | 16 => 3
  | 32 => 3
  | 57 => 1
  | _ => 0

private def coeff (p : Fin 7 → Bool) : ZMod 4 := weight (code p)

private def bit (b : Bool) : ZMod 4 := if b then 1 else 0

private def spanPoint (x : Fin 7 → Bool) : Prop :=
  ∃ c : (Fin 7 → Bool) → ZMod 4,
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

end PEqualNP.Outside.L_lib_5134_aux

theorem PEqualNP.Outside.L_lib_5134 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel) := by
  exact PEqualNP.Outside.L_lib_5134_aux.different
