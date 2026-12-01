import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4238

private def hullPoint4238 (n : Nat) (i : Fin 7) : Bool := n.testBit i.val

private theorem hullWitness4238 (R : Finset (Fin 7 → Bool))
    (h0 : hullPoint4238 0 ∈ R) (h2 : hullPoint4238 2 ∈ R) (h50 : hullPoint4238 50 ∈ R)
    (h48 : hullPoint4238 48 ∉ R) :
    ¬ (@Finset.filter (Fin 7 → Bool)
      (fun x => ∃ c : (Fin 7 → Bool) → ZMod 2,
        (∑ p ∈ R, c p) = 1 ∧
        ∀ i, (∑ p ∈ R, c p * (if p i then 1 else 0)) = (if x i then 1 else 0))
      (fun _x => Classical.propDecidable _) Finset.univ) = R := by
  classical
  intro heq
  apply h48
  rw [← heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let delta (a p : Fin 7 → Bool) : ZMod 2 := if p = a then 1 else 0
  refine ⟨fun p => delta (hullPoint4238 0) p + delta (hullPoint4238 2) p + delta (hullPoint4238 50) p, ?_, ?_⟩
  · simp only [delta, Finset.sum_add_distrib, Finset.sum_ite_eq', h0, h2, h50, ite_true]
    decide
  · intro i
    simp only [delta, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', h0, h2, h50, ite_true]
    fin_cases i <;> decide

end PEqualNP.Outside.L_lib_4238

open PEqualNP.Outside.L_lib_4238 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem PEqualNP.Outside.L_lib_4238 :
    ¬ (let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 48, 53, 55, 56, 57, 59, 68, 70, 71, 72, 74, 79, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    hull 2 rel = rel) := by
  apply hullWitness4238
  all_goals simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  all_goals decide
