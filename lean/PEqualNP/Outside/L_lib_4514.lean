import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PEqualNP.Outside.L_lib_4514_aux

def bit (k : Nat) (v : Bool) : ZMod k := if v then 1 else 0

def InHull (k : Nat) (R : Finset (Fin 4 → Bool)) (x : Fin 4 → Bool) : Prop :=
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)

noncomputable def hull (k : Nat) (R : Finset (Fin 4 → Bool)) : Finset (Fin 4 → Bool) :=
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ

def rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6, 9, 14} : Finset Nat) ↔ (0 : Nat) = 1))

def x0 : Fin 4 → Bool := fun i => decide (i = 0)

def coef : (Fin 4 → Bool) → ZMod 3 := fun p =>
  if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then 1
  else if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then 2
  else if (∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 1
  else 0

theorem mem_hull_iff {k : Nat} {R : Finset (Fin 4 → Bool)} {x : Fin 4 → Bool} :
    x ∈ hull k R ↔ InHull k R x := by
  unfold hull
  simp

theorem inHull_x0 : InHull 3 rel x0 := by
  refine ⟨coef, ?_, ?_⟩ <;> decide

theorem x0_not_rel : x0 ∉ rel := by
  decide

theorem key : rel ≠ hull 3 rel := by
  intro h
  have hx : x0 ∈ hull 3 rel := mem_hull_iff.mpr inHull_x0
  rw [← h] at hx
  exact x0_not_rel hx

end PEqualNP.Outside.L_lib_4514_aux

theorem PEqualNP.Outside.L_lib_4514 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 6, 9, 14} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  show PEqualNP.Outside.L_lib_4514_aux.rel ≠ PEqualNP.Outside.L_lib_4514_aux.hull 3 PEqualNP.Outside.L_lib_4514_aux.rel
  exact PEqualNP.Outside.L_lib_4514_aux.key
