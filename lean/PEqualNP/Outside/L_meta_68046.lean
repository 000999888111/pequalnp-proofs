import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace PEqualNP.Outside.L_meta_68046_aux
def witness : Circuit := {
 gates := [{op := .or, inputs := [0,2]},
 {op := .or, inputs := [6,7]},
 {op := .or, inputs := [8,10]},
 {op := .or, inputs := [13,14]},
 {op := .and, inputs := [12,15]},
 {op := .or, inputs := [3,4]},
 {op := .or, inputs := [5,17]},
 {op := .or, inputs := [9,10]},
 {op := .and, inputs := [18,19]},
 {op := .or, inputs := [6,11]},
 {op := .and, inputs := [3,21]},
 {op := .or, inputs := [7,9]},
 {op := .and, inputs := [1,23]},
 {op := .and, inputs := [5,8]},
 {op := .or, inputs := [16,20]},
 {op := .or, inputs := [26,22]},
 {op := .or, inputs := [27,24]},
 {op := .or, inputs := [28,25]}]
 output := 29
}
end PEqualNP.Outside.L_meta_68046_aux
theorem PEqualNP.Outside.L_meta_68046 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 12 C ∧ C.size ≤ 19 ∧ Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 30482461335 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_68046_aux.witness, ?_, ?_, by decide, by decide⟩
  · simp [Monotone2, PEqualNP.Outside.L_meta_68046_aux.witness]
  · decide
