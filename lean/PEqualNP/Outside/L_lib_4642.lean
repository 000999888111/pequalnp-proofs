import Mathlib

namespace PEqualNP.Outside.L_lib_4642
abbrev X := Fin 5 → Bool
abbrev R := ZMod 4
def members : Finset X := Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
def bit (b : Bool) : R := if b then 1 else 0
def inside (x : X) : Prop := ∃ c : X → R, (∑ p ∈ members, c p) = 1 ∧ ∀ i, (∑ p ∈ members, c p * bit (p i)) = bit (x i)
noncomputable def closed : Finset X := @Finset.filter X inside (fun x => Classical.propDecidable (inside x)) Finset.univ
def extra (i : Fin 5) : Bool := Nat.testBit 1 i.val
def coeff (x : X) : R := if x = (fun i => Nat.testBit 0 i.val) then 1 else if x = (fun i => Nat.testBit 4 i.val) then 3 else if x = (fun i => Nat.testBit 5 i.val) then 1 else 0
set_option maxRecDepth 64000 in
set_option maxHeartbeats 0 in
theorem sums : (∑ p ∈ members, coeff p) = 1 ∧ ∀ i, (∑ p ∈ members, coeff p * bit (p i)) = bit (extra i) := by decide +kernel
theorem outside_rel : extra ∉ members := by decide +kernel
theorem gap : closed ≠ members := by
  classical
  intro eq
  have h : extra ∈ closed := Finset.mem_filter.mpr ⟨Finset.mem_univ _,coeff,sums⟩
  rw [eq] at h
  exact outside_rel h
end PEqualNP.Outside.L_lib_4642

theorem PEqualNP.Outside.L_lib_4642 :
  ¬ (
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 5 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
      @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 5 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 28, 30} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 4 rel) := by
  exact PEqualNP.Outside.L_lib_4642.gap.symm
