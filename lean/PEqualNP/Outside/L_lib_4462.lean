import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4462

def x0 : Fin 4 → Bool := fun _ => false
def p2 : Fin 4 → Bool := fun i => decide (i = 1)
def p4 : Fin 4 → Bool := fun i => decide (i = 2)
def p6 : Fin 4 → Bool := fun i => decide (i = 1 ∨ i = 2)
def c : (Fin 4 → Bool) → ZMod 4 :=
  fun p => if p = p2 then 1 else if p = p4 then 1 else if p = p6 then 3 else 0

theorem mem_cf {α : Type} [Fintype α] (P : α → Prop) (x : α) (hx : P x) :
    x ∈ @Finset.filter α P (fun x => Classical.propDecidable (P x)) Finset.univ :=
  (@Finset.mem_filter α P (fun x => Classical.propDecidable (P x)) Finset.univ x).mpr
    ⟨Finset.mem_univ x, hx⟩

end PEqualNP.Outside.L_lib_4462

set_option maxRecDepth 1000000 in
theorem PEqualNP.Outside.L_lib_4462 :
  (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 4 → Bool) → (Fin 4 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 4 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 4 → Bool) → Finset (Fin 4 → Bool) := fun k R =>
  @Finset.filter (Fin 4 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 4 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 4, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 4, 6, 9, 11, 13, 14} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  dsimp only at h
  have h2 := (Finset.ext_iff.mp h PEqualNP.Outside.L_lib_4462.x0).mpr (by
    refine PEqualNP.Outside.L_lib_4462.mem_cf _ _ ⟨PEqualNP.Outside.L_lib_4462.c, ?_, ?_⟩
    · decide +kernel
    · decide +kernel)
  revert h2
  decide +kernel
