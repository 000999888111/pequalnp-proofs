import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_4826

def bt (v : Bool) : ZMod 3 := if v then 1 else 0

theorem all_of (P : (Fin 7 → Bool) → Prop) (h : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool, P ![b0, b1, b2, b3, b4, b5, b6]) : ∀ x, P x := by
  intro x
  have h1 := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  have h2 : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i
    fin_cases i <;> rfl
  rw [h2]
  exact h1

def px : Fin 7 → Bool := ![true, true, false, false, false, false, false]
def q0 : Fin 7 → Bool := ![false, false, false, false, false, false, false]
def q1 : Fin 7 → Bool := ![true, false, false, false, false, false, false]
def q2 : Fin 7 → Bool := ![false, true, false, false, false, false, false]
def cc (p : Fin 7 → Bool) : ZMod 3 := (if p = q0 then 2 else 0) + (if p = q1 then 1 else 0) + (if p = q2 then 1 else 0)

end PEqualNP.Outside.L_lib_4826

theorem PEqualNP.Outside.L_lib_4826 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 4, 6, 8, 9, 10, 24, 25, 36, 38, 52, 75, 89, 91, 102, 103, 117, 118, 119, 121, 123, 125, 126, 127} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 3 rel)) := by
  intro h
  extract_lets bit InHull hull rel at h
  have hq0 : PEqualNP.Outside.L_lib_4826.q0 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hq1 : PEqualNP.Outside.L_lib_4826.q1 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hq2 : PEqualNP.Outside.L_lib_4826.q2 ∈ rel := by
    simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and]
    decide
  have hin : PEqualNP.Outside.L_lib_4826.px ∈ hull 3 rel := by
    simp only [hull, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨PEqualNP.Outside.L_lib_4826.cc, ?_, fun i => ?_⟩
    · simp only [PEqualNP.Outside.L_lib_4826.cc, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hq0, if_pos hq1, if_pos hq2]
      decide
    · simp only [PEqualNP.Outside.L_lib_4826.cc, Finset.sum_add_distrib, add_mul, ite_mul, zero_mul, Finset.sum_ite_eq', if_pos hq0, if_pos hq1, if_pos hq2]
      fin_cases i <;> decide
  have hx : PEqualNP.Outside.L_lib_4826.px ∈ rel := h.symm ▸ hin
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  revert hx
  decide
