import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace PEqualNP.Outside.L_meta_67708_aux
def witness : Circuit := {
 gates := [{op := .or, inputs := [0,1]},
 {op := .or, inputs := [7,10]},
 {op := .or, inputs := [11,13]},
 {op := .and, inputs := [12,14]},
 {op := .or, inputs := [2,5]},
 {op := .or, inputs := [7,8]},
 {op := .and, inputs := [16,17]},
 {op := .or, inputs := [0,5]},
 {op := .or, inputs := [6,9]},
 {op := .or, inputs := [11,20]},
 {op := .and, inputs := [19,21]},
 {op := .or, inputs := [1,3]},
 {op := .or, inputs := [6,8]},
 {op := .and, inputs := [23,24]},
 {op := .or, inputs := [8,10]},
 {op := .and, inputs := [4,26]},
 {op := .or, inputs := [15,18]},
 {op := .or, inputs := [28,22]},
 {op := .or, inputs := [29,25]},
 {op := .or, inputs := [30,27]}]
 output := 31
}
end PEqualNP.Outside.L_meta_67708_aux
theorem PEqualNP.Outside.L_meta_67708 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 25 ∧ Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50802748923 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67708_aux.witness, ?_, ?_, by decide, by decide⟩
  · simp [Monotone2, PEqualNP.Outside.L_meta_67708_aux.witness]
  · decide
