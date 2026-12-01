import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4784_aux

def x0 : Fin 6 → Bool := fun i => decide (i = 0)
def p0 : Fin 6 → Bool := fun _ => false
def p4 : Fin 6 → Bool := fun i => decide (i = 2)
def p5 : Fin 6 → Bool := fun i => decide (i = 0 ∨ i = 2)

def c : (Fin 6 → Bool) → ZMod 3 := fun p =>
  if p = p0 then 1 else if p = p4 then 2 else if p = p5 then 1 else 0

end PEqualNP.Outside.L_lib_4784_aux

open PEqualNP.Outside.L_lib_4784_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_lib_4784 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 6 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R =>
  @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 6 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 6, 10, 14, 17, 21, 25, 29, 30, 33, 34, 38, 42, 46, 49, 53, 57, 61, 62} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel) := by
  intro h
  simp only [] at h
  have e := Finset.ext_iff.mp h x0
  rw [Finset.mem_filter, Finset.mem_filter] at e
  have hx := e.mpr ⟨Finset.mem_univ _, c, by decide, by decide⟩
  revert hx
  decide
