import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_153_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def witness : Circuit := {
  gates := [{op := .or, inputs := [5,7]}, {op := .or, inputs := [1,6]}, {op := .or, inputs := [0,7]}, {op := .or, inputs := [2,10]}, {op := .and, inputs := [2,8]}, {op := .or, inputs := [3,12]}, {op := .and, inputs := [9,11]}, {op := .or, inputs := [13,14]}, {op := .and, inputs := [0,8]}, {op := .or, inputs := [1,11]}, {op := .or, inputs := [5,6]}, {op := .and, inputs := [1,18]}, {op := .or, inputs := [4,19]}, {op := .and, inputs := [17,20]}, {op := .or, inputs := [16,21]}]
  output := 22
}
end PEqualNP.Outside.L_clb_153_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

theorem PEqualNP.Outside.L_clb_153 :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ 15 ∧ C.output < 8 + C.size ∧
      ∃ j : Nat, j < 8 + C.size ∧ Represents (fun u v : Fin 4 => (379 : Nat).testBit (4*u.val+v.val)) C ∧
      Represents (fun u v : Fin 4 => !((379 : Nat).testBit (4*u.val+v.val))) { C with output := j } := by
  refine ⟨PEqualNP.Outside.L_clb_153_aux.witness, ?_, by decide, by decide, 15, by decide, by decide, by decide⟩
  simp [Monotone2, PEqualNP.Outside.L_clb_153_aux.witness]

