import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_124644_aux

def witness : Circuit :=
  ⟨[⟨.or, [5, 1]⟩, ⟨.and, [3, 9]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [11, 2]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [8, 12]⟩,
    ⟨.or, [3, 10]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [17, 14]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [20, 19]⟩,
    ⟨.or, [18, 21]⟩], 22⟩

end PEqualNP.Outside.L_meta_124644_aux

theorem PEqualNP.Outside.L_meta_124644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20530637 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_124644_aux.witness, ?_, by decide, by decide, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_124644_aux.witness]
