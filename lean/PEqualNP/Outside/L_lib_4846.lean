import PEqualNP.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi

namespace PEqualNP.Outside.L_lib_4846

private def pt (n : Nat) (i : Fin 7) := n.testBit i.val

private def bit (p : Fin 7 → Bool) (i : Fin 7) : ZMod 4 := if p i then 1 else 0

private theorem witness (R : Finset (Fin 7 → Bool))
    (ha : pt 3 ∈ R) (hb : pt 4 ∈ R) (hc : pt 2 ∈ R) :
    ∃ c : (Fin 7 → Bool) → ZMod 4, (∑ p ∈ R, c p) = 1 ∧
      ∀ i, (∑ p ∈ R, c p * bit p i) = bit (pt 5) i := by
  classical
  let d (n : Nat) (p : Fin 7 → Bool) : ZMod 4 := if p = pt n then 1 else 0
  refine ⟨fun p => d 3 p + d 4 p - d 2 p, ?_, ?_⟩
  · simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]
  · intro i
    have h : ∀ j, bit (pt 3) j + bit (pt 4) j - bit (pt 2) j = bit (pt 5) j := by
      decide +kernel
    simpa [d, sub_mul, add_mul, ite_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ha, hb, hc] using h i

end PEqualNP.Outside.L_lib_4846

open PEqualNP.Outside.L_lib_4846

theorem PEqualNP.Outside.L_lib_4846 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 4, 6, 12, 14, 20, 22, 28, 30, 33, 35, 52, 54, 60, 67, 73, 75, 92, 94, 97, 99, 105, 107, 113, 115, 121, 123, 124, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro heq
  have separate {R S : Finset (Fin 7 → Bool)} (h : R = S)
      (hn : pt 5 ∉ R) (hm : pt 5 ∈ S) : False := hn (h ▸ hm)
  apply separate heq
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    decide +kernel
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply witness <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> decide +kernel
