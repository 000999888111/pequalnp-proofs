import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_66978_aux
def witness : Circuit := {
 gates := [{op := .or, inputs := [0,2]}, {op := .or, inputs := [12,4]}, {op := .or, inputs := [6,11]}, {op := .and, inputs := [13,14]},
 {op := .or, inputs := [0,3]}, {op := .and, inputs := [16,7]}, {op := .or, inputs := [1,5]}, {op := .and, inputs := [18,8]},
 {op := .or, inputs := [1,2]}, {op := .and, inputs := [20,10]}, {op := .or, inputs := [9,11]}, {op := .and, inputs := [5,22]},
 {op := .or, inputs := [15,17]}, {op := .or, inputs := [19,21]}, {op := .or, inputs := [24,25]}, {op := .or, inputs := [26,23]}]
 output := 27
}
end PEqualNP.Outside.L_meta_66978_aux

theorem PEqualNP.Outside.L_meta_66978 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 18 ∧ Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47799014691 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_66978_aux.witness, ?_, ?_, by decide, by decide⟩
  · simp [Monotone2, PEqualNP.Outside.L_meta_66978_aux.witness]
  · decide
