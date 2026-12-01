import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4578_aux

theorem mem_filter' {α : Type} {p : α → Prop} (inst : DecidablePred p) {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

end PEqualNP.Outside.L_lib_4578_aux

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4578 : ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 22, 23, 25, 27, 29, 30, 31} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 2 rel) := by
  intro h
  dsimp only at h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 5 => decide (i.val < 2))
  have h3 := (Finset.mem_filter.mp (h2.mpr ((PEqualNP.Outside.L_lib_4578_aux.mem_filter' _).mpr ⟨Finset.mem_univ _,
    fun p => if p = (fun _ => false) ∨ p = (fun i => decide (i.val = 0))
        ∨ p = (fun i => decide (i.val = 1)) then 1 else 0, by decide, by decide⟩))).2
  revert h3
  decide
