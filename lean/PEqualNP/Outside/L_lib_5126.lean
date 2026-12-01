import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5126 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 39, 41, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 86, 88, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  let R : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 5, 7, 9, 13, 17, 19, 21, 23, 25, 27, 29, 31, 33, 39, 41, 46, 48, 49, 50, 52, 54, 55, 56, 57, 58, 60, 62, 65, 67, 69, 70, 71, 72, 73, 75, 77, 78, 79, 81, 86, 88, 94, 96, 98, 100, 102, 104, 106, 108, 110, 114, 118, 120, 122, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  let a : Fin 7 → Bool := fun i => Nat.testBit 0 i.val
  have ha : a ∈ R := by
    dsimp only [R, a]
    decide
  let b : Fin 7 → Bool := fun i => Nat.testBit 11 i.val
  have hb : b ∈ R := by
    dsimp only [R, b]
    decide
  let c : Fin 7 → Bool := fun i => Nat.testBit 2 i.val
  have hc : c ∈ R := by
    dsimp only [R, c]
    decide
  let x : Fin 7 → Bool := fun i => Nat.testBit 9 i.val
  have hx : x ∉ R := by
    dsimp only [R, x]
    decide
  apply hx ((Finset.ext_iff.mp h x).mpr ?_)
  apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun p => (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then -1 else 0), ?_, ?_⟩
  · change (∑ p ∈ R, _) = _
    simp [Finset.sum_add_distrib, ha, hb, hc]
  · intro i
    change (∑ p ∈ R, _ * (if p i then (1 : ZMod 3) else 0)) = _
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq, ha, hb, hc, if_true]
    revert i
    dsimp only [a,b,c,x]
    decide
