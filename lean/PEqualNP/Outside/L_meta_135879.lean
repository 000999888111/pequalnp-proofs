import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135879_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [6, 1]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [19, 12]⟩, ⟨.or, [17, 21]⟩, ⟨.not, [18]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [25, 5]⟩, ⟨.and, [24, 26]⟩], 27⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135879_aux

open PEqualNP.Outside.L_meta_135879_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135879 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8417664589 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
