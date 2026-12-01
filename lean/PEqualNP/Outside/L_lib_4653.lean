import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4653

abbrev Pt (n : ℕ) := Fin n → Bool

def bitval (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

noncomputable def Hull (k : ℕ) {n : ℕ} (R : Finset (Pt n)) : Finset (Pt n) :=
  @Finset.filter (Pt n) (fun x => ∃ c : Pt n → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitval k (p i)) = bitval k (x i))
    (fun p => Classical.propDecidable _) Finset.univ

theorem included (k : ℕ) {n : ℕ} (R : Finset (Pt n)) (x : Pt n) (hx : x ∈ R) :
    x ∈ Hull k R := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun p => if p = x then 1 else 0, ?_, ?_⟩
  · simp [hx]
  · intro i
    simp [ite_mul, hx]

theorem fullHull (k n : ℕ) :
    Hull k (Finset.univ : Finset (Pt n)) = Finset.univ := by
  apply Finset.Subset.antisymm
  · exact Finset.subset_univ _
  · intro x hx
    exact included k _ x hx

theorem emptyHull (k n : ℕ) (hne : (0 : ZMod k) ≠ 1) :
    Hull k (∅ : Finset (Pt n)) = ∅ := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨_, c, h, _⟩ := Finset.mem_filter.mp hx
    exact (hne (by simpa using h)).elim
  · intro hx
    exact included k ∅ x hx

def givenRelation : Finset (Pt 6) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))

end PEqualNP.Outside.L_lib_4653

open PEqualNP.Outside.L_lib_4653 in
set_option maxRecDepth 32000 in
set_option maxHeartbeats 3000000 in
theorem PEqualNP.Outside.L_lib_4653 : (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 6 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
      @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 6 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({} : Finset Nat) ↔ (1 : Nat) = 1))
    rel = hull 4 rel
  ) := by
  change givenRelation = Hull 4 givenRelation
  apply Eq.symm
  change Hull 4 givenRelation = givenRelation
  have hr : givenRelation = ∅ := by decide +kernel
  rw [hr]
  exact emptyHull 4 6 (by decide +kernel)
