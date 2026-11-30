import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93713

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- For each pair a < c with c - a at least 2: the OR over a < b < c of the two edges ab and bc,
  then AND with the edge ac; the outputs are ORed in order of c, so the first part with c at most
  3 is the answer on vertices 0 to 3. -/
def witness : Circuit where
  gates := [
    ⟨GateOp.and, [0, 4]⟩,
    ⟨GateOp.and, [1, 10]⟩,
    ⟨GateOp.and, [0, 5]⟩,
    ⟨GateOp.and, [1, 7]⟩,
    ⟨GateOp.or, [12, 13]⟩,
    ⟨GateOp.and, [2, 14]⟩,
    ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.and, [4, 7]⟩,
    ⟨GateOp.and, [5, 17]⟩,
    ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.and, [0, 6]⟩,
    ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [20, 21]⟩,
    ⟨GateOp.or, [23, 22]⟩,
    ⟨GateOp.and, [3, 24]⟩,
    ⟨GateOp.or, [19, 25]⟩,
    ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.and, [5, 9]⟩,
    ⟨GateOp.or, [27, 28]⟩,
    ⟨GateOp.and, [6, 29]⟩,
    ⟨GateOp.or, [26, 30]⟩,
    ⟨GateOp.and, [7, 9]⟩,
    ⟨GateOp.and, [8, 32]⟩,
    ⟨GateOp.or, [31, 33]⟩]
  output := 34

/-- The wire of the answer on all vertices. -/
def wireAll : ℕ := 34

/-- The wire of the answer on vertices 0 to 3. -/
def wireSub : ℕ := 19

end PEqualNP.Outside.L_meta_93713

open PEqualNP.Outside.L_meta_93713 in
theorem PEqualNP.Outside.L_meta_93713 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 25 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 10 + k) ∧ ∃ i j : ℕ, (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD i false = ((x 0 && x 1 && x 4) || (x 0 && x 2 && x 5) || (x 0 && x 3 && x 6) || (x 1 && x 2 && x 7) || (x 1 && x 3 && x 8) || (x 2 && x 3 && x 9) || (x 4 && x 5 && x 7) || (x 4 && x 6 && x 8) || (x 5 && x 6 && x 9) || (x 7 && x 8 && x 9))) ∧ (∀ x : Fin 10 → Bool, (C.wires (List.ofFn x)).getD j false = ((x 0 && x 1 && x 4) || (x 0 && x 2 && x 5) || (x 1 && x 2 && x 7) || (x 4 && x 5 && x 7))) := by
  refine ⟨witness, ?_, by decide, ?_, wireAll, wireSub, ?_, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp
  · intro k g hk a ha
    have hk' : k < 25 := by
      by_contra h
      rw [List.getElem?_eq_none (by simp [witness]; omega)] at hk
      exact absurd hk (by simp)
    interval_cases k <;> simp [witness] at hk <;> subst hk <;> simp at ha <;> omega
  · intro x
    simp [witness, wireAll, PEqualNP.CircuitLowerBounds.Circuit.wires,
      PEqualNP.CircuitLowerBounds.GateOp.eval, List.ofFn_succ]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    constructor <;> intro h <;> aesop
  · intro x
    simp [witness, wireSub, PEqualNP.CircuitLowerBounds.Circuit.wires,
      PEqualNP.CircuitLowerBounds.GateOp.eval, List.ofFn_succ]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true]
    constructor <;> intro h <;> aesop

