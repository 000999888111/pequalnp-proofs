import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_5084 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  let R : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 11, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 36, 37, 38, 39, 42, 43, 46, 47, 52, 53, 54, 55, 61, 66, 72, 73, 74, 75, 80, 81, 84, 85, 88, 89, 90, 91, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 116, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
  let a : Fin 7 → Bool := fun i => Nat.testBit 0 i.val
  have ha : a ∈ R := by
    dsimp only [R, a]
    decide
  let b : Fin 7 → Bool := fun i => Nat.testBit 11 i.val
  have hb : b ∈ R := by
    dsimp only [R, b]
    decide
  let c : Fin 7 → Bool := fun i => Nat.testBit 8 i.val
  have hc : c ∈ R := by
    dsimp only [R, c]
    decide
  let x : Fin 7 → Bool := fun i => Nat.testBit 3 i.val
  have hx : x ∉ R := by
    dsimp only [R, x]
    decide
  apply hx ((Finset.ext_iff.mp h x).mpr ?_)
  apply (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨fun p => (if a = p then 1 else 0) + (if b = p then 1 else 0) + (if c = p then -1 else 0), ?_, ?_⟩
  · change (∑ p ∈ R, _) = _
    simp [Finset.sum_add_distrib, ha, hb, hc] <;> decide
  · intro i
    change (∑ p ∈ R, _ * (if p i then (1 : ZMod 3) else 0)) = _
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, neg_one_mul, zero_mul, Finset.sum_ite_eq, ha, hb, hc, if_true]
    revert i
    dsimp only [a,b,c,x]
    decide
