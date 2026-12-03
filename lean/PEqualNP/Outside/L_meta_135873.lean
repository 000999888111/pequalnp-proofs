import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135873
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 11]⟩], 15⟩
end PEqualNP.Outside.L_meta_135873

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135873 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 10 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (12367038096120742656 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
  ⟨PEqualNP.Outside.L_meta_135873.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135873.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < 10 at hj
       interval_cases j <;> decide,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
