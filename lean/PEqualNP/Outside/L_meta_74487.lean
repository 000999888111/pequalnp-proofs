import PEqualNP.Defs
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
namespace PEqualNP.Outside.L_meta_74487_aux
def witness : Circuit := { gates := [{op := .or, inputs := [2,4]},
{op := .or, inputs := [6,7]},
{op := .or, inputs := [8,11]},
{op := .and, inputs := [10,12]},
{op := .or, inputs := [3,4]},
{op := .and, inputs := [14,9]},
{op := .or, inputs := [0,1]},
{op := .and, inputs := [16,6]},
{op := .or, inputs := [13,5]},
{op := .or, inputs := [18,15]},
{op := .or, inputs := [19,17]}], output := 20 }
end PEqualNP.Outside.L_meta_74487_aux
theorem PEqualNP.Outside.L_meta_74487 : ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 11 ∧ Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33078371 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_74487_aux.witness, ?_, ?_, by decide, by decide⟩
  · simp [Monotone2, PEqualNP.Outside.L_meta_74487_aux.witness]
  · decide
