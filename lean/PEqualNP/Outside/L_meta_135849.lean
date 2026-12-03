import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135849_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [2, 14]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [20, 19]⟩, ⟨.and, [18, 21]⟩, ⟨.or, [21, 17]⟩, ⟨.or, [18, 23]⟩, ⟨.not, [24]⟩, ⟨.or, [22, 25]⟩], 26⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135849_aux

open PEqualNP.Outside.L_meta_135849_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135849 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
