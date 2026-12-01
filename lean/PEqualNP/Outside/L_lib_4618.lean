import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4618

def bt (v : Bool) : ZMod 4 := if v then 1 else 0

theorem all_of (P : (Fin 5 → Bool) → Prop) (h : ∀ b0 b1 b2 b3 b4 : Bool, P ![b0, b1, b2, b3, b4]) : ∀ x, P x := by
  intro x
  have h1 := h (x 0) (x 1) (x 2) (x 3) (x 4)
  have h2 : x = ![x 0, x 1, x 2, x 3, x 4] := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  exact h1

def px : Fin 5 → Bool := ![false, false, false, false, false]
def q0 : Fin 5 → Bool := ![true, true, false, false, false]
def q1 : Fin 5 → Bool := ![false, false, false, true, false]
def q2 : Fin 5 → Bool := ![true, true, false, true, false]
def cc (p : Fin 5 → Bool) : ZMod 4 := (if p = q0 then 1 else 0) + (if p = q1 then 1 else 0) + (if p = q2 then 3 else 0)

end PEqualNP.Outside.L_lib_4618

theorem PEqualNP.Outside.L_lib_4618 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 5 → Bool) → (Fin 5 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 5 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 5 → Bool) → Finset (Fin 5 → Bool) := fun k R =>
  @Finset.filter (Fin 5 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 5 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 5, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 5, 6, 25, 26, 27, 29, 30, 31} : Finset Nat) ↔ (0 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  extract_lets bit InHull hull rel at h
  have hq0 : PEqualNP.Outside.L_lib_4618.q0 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hq1 : PEqualNP.Outside.L_lib_4618.q1 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hq2 : PEqualNP.Outside.L_lib_4618.q2 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hin : PEqualNP.Outside.L_lib_4618.px ∈ hull 4 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨PEqualNP.Outside.L_lib_4618.cc, ?_, fun i => ?_⟩
    · simp only [PEqualNP.Outside.L_lib_4618.cc, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hq0, if_pos hq1, if_pos hq2]
      decide
    · simp only [PEqualNP.Outside.L_lib_4618.cc, Finset.sum_add_distrib, add_mul, ite_mul, zero_mul, Finset.sum_ite_eq', if_pos hq0, if_pos hq1, if_pos hq2]
      fin_cases i <;> decide
  have hx : PEqualNP.Outside.L_lib_4618.px ∈ rel := h.symm ▸ hin
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  revert hx
  decide
