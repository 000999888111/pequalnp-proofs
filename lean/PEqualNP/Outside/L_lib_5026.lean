import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_5026

def point (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

lemma separates (R : Finset (Fin 7 → Bool))
    (h1 : point 1 ∈ R) (h6 : point 6 ∈ R) (h7 : point 7 ∈ R) (h0 : point 0 ∉ R) :
    R ≠ @Finset.filter (Fin 7 → Bool) (fun x => ∃ c : (Fin 7 → Bool) → ZMod 4,
      (∑ p ∈ R, c p) = 1 ∧ ∀ i : Fin 7,
        (∑ p ∈ R, c p * (if p i then 1 else 0)) = (if x i then 1 else 0))
      (fun _ => Classical.propDecidable _) Finset.univ := by
  classical
  intro h
  apply h0
  rw [h]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun p => ((if p = point 1 then 1 else 0) + (if p = point 6 then 1 else 0) -
    (if p = point 7 then 1 else 0)), ?_, ?_⟩
  · simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h6, h7]
  · intro i
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', h1, h6, h7, ite_true]
    fin_cases i <;> decide

end PEqualNP.Outside.L_lib_5026

set_option maxRecDepth 4096 in
theorem PEqualNP.Outside.L_lib_5026 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 22, 23, 29, 30, 31, 33, 34, 41, 43, 45, 46, 47, 49, 50, 61, 62, 65, 66, 77, 78, 80, 81, 82, 84, 86, 93, 94, 96, 97, 98, 104, 105, 109, 110, 112, 113, 114, 116, 117, 118, 120, 121, 122, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  apply PEqualNP.Outside.L_lib_5026.separates
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  all_goals decide
