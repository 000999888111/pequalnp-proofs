import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

theorem PEqualNP.Outside.L_lib_5168 :
    ¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
    let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
      ∃ c : (Fin 7 → Bool) → ZMod k,
        (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
    let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
      @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
        Finset.univ
    let rel : Finset (Fin 7 → Bool) :=
      Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
    rel = hull 3 rel) := by
  intro h
  let point (v : Nat) : Fin 7 → Bool := fun i => v.testBit i.val
  let R : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 3, 9, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 59, 68, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 118, 124, 126} : Finset Nat) ↔ (0 : Nat) = 1))
  have ha : point 0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hb : point 5 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hc : point 4 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide +kernel⟩
  have hx : point 1 ∉ R := by
    intro hx
    have bad := (Finset.mem_filter.mp hx).2
    revert bad
    decide +kernel
  apply hx
  change point 1 ∈ _
  rw [show R = _ from h]
  apply (@Finset.mem_filter _ _ (fun v => Classical.propDecidable _) _ _).mpr
  refine ⟨Finset.mem_univ _, fun p =>
    ((if p = point 0 then 1 else 0) + (if p = point 5 then 1 else 0) -
      (if p = point 4 then 1 else 0) : ZMod 3), ?_, ?_⟩
  · change (∑ p ∈ R, _) = _
    simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, ha, hb, hc]
  · intro i
    change (∑ p ∈ R, _ * (if p i then (1 : ZMod 3) else 0)) = _
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', ha, hb, hc, if_true]
    revert i
    decide +kernel
