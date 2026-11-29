import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace PEqualNP.Outside.L_meta_70464_aux
def witness : Circuit := {
 gates := [{op := .or, inputs := [2,3]},
 {op := .or, inputs := [6,7]},
 {op := .and, inputs := [10,11]},
 {op := .or, inputs := [0,1]},
 {op := .and, inputs := [13,8]},
 {op := .or, inputs := [12,14]},
 {op := .or, inputs := [15,9]},
 {op := .not, inputs := [16]}]
 output := 17
}
end PEqualNP.Outside.L_meta_70464_aux
theorem PEqualNP.Outside.L_meta_70464 : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 8 ∧ Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032999 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_70464_aux.witness, ?_, ?_, by decide, by decide⟩
  · simp [FanInTwo, PEqualNP.Outside.L_meta_70464_aux.witness]
  · decide
