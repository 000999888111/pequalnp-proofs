import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4156_aux

abbrev Point := Fin 7 → Bool

def digit (k : ℕ) (b : Bool) : ZMod k := if b then 1 else 0

def code (p : Point) : ℕ := ∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0

def relation : Finset Point :=
  Finset.univ.filter fun p => code p ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 16, 17, 18, 20, 22, 23, 24, 32, 33, 34, 36, 38, 39, 40, 41, 44, 48, 49, 50, 52, 54, 55, 72, 73, 75, 77, 78, 79, 83, 86, 87, 88, 89, 91, 93, 94, 95, 103, 104, 105, 107, 109, 110, 111, 118, 119, 120, 121, 123, 125, 126, 127} : Finset ℕ) ↔ (1 : ℕ) = 1

def inHull (k : ℕ) (R : Finset Point) (x : Point) : Prop :=
  ∃ c : Point → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * digit k (p i)) = digit k (x i)

noncomputable def hull (k : ℕ) (R : Finset Point) : Finset Point :=
  @Finset.filter Point (fun x => inHull k R x) (fun x => Classical.propDecidable (inHull k R x))
    Finset.univ

def zero : Point := fun _ => false

def a : Point := fun i => i == 0

def b : Point := fun i => i == 1

def both : Point := fun i => a i || b i

def coefficients (p : Point) : ZMod 3 :=
  if p = zero then 2 else if p = a ∨ p = b then 1 else 0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma affineSum : (∑ p ∈ relation, coefficients p) = 1 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
lemma coordinates : ∀ i, (∑ p ∈ relation, coefficients p * digit 3 (p i)) = digit 3 (both i) := by
  decide +kernel

lemma targetExcluded : both ∉ relation := by decide +kernel

lemma targetInHull : both ∈ hull 3 relation := by
  classical
  change both ∈ @Finset.filter Point (fun x => inHull 3 relation x)
    (fun x => Classical.propDecidable (inHull 3 relation x)) Finset.univ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, coefficients, affineSum, coordinates⟩

end PEqualNP.Outside.L_lib_4156_aux

open PEqualNP.Outside.L_lib_4156_aux in
theorem PEqualNP.Outside.L_lib_4156 :
  ¬ (let rel : Finset (Fin 7 → Bool) :=
    Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 7, 8, 9, 16, 17, 18, 20, 22, 23, 24, 32, 33, 34, 36, 38, 39, 40, 41, 44, 48, 49, 50, 52, 54, 55, 72, 73, 75, 77, 78, 79, 83, 86, 87, 88, 89, 91, 93, 94, 95, 103, 104, 105, 107, 109, 110, 111, 118, 119, 120, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
  let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
    ∃ c : (Fin 7 → Bool) → ZMod k,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
  let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
    @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
      Finset.univ
  hull 3 rel = rel) := by
  change hull 3 relation ≠ relation
  intro h
  exact targetExcluded (h ▸ targetInHull)
