import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_lib_4662_aux

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 6 → Bool)) (x : Fin 6 → Bool) : Prop :=
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 6 → Bool)) : Finset (Fin 6 → Bool) :=
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 14, 17, 23, 27, 36, 40, 46, 49, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))

def x0 : Fin 6 → Bool := fun i => decide (i.val = 2)

def coef : (Fin 6 → Bool) → ZMod 2 := fun p =>
  if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then (1 : ZMod 2)
  else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 17 then (1 : ZMod 2)
  else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 23 then (1 : ZMod 2)
  else 0

theorem mem_hull_iff {k : Nat} {R : Finset (Fin 6 → Bool)} {x : Fin 6 → Bool} :
    x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  simp

theorem inHull_x0 : InHull 2 rel x0 := by
  refine ⟨coef, ?_, ?_⟩ <;> decide

theorem x0_not_rel : x0 ∉ rel := by
  decide

theorem key : rel ≠ hull 2 rel := by
  intro h
  have hx : x0 ∈ hull 2 rel := mem_hull_iff.mpr inHull_x0
  rw [← h] at hx
  exact x0_not_rel hx

end PEqualNP.Outside.L_lib_4662_aux

theorem PEqualNP.Outside.L_lib_4662 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 14, 17, 23, 27, 36, 40, 46, 49, 61, 62} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  show PEqualNP.Outside.L_lib_4662_aux.rel ≠ PEqualNP.Outside.L_lib_4662_aux.hull 2 PEqualNP.Outside.L_lib_4662_aux.rel
  exact PEqualNP.Outside.L_lib_4662_aux.key
