import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135809_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [0, 17]⟩, ⟨.and, [14, 16]⟩, ⟨.or, [22, 21]⟩, ⟨.not, [23]⟩, ⟨.or, [20, 24]⟩], 25⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_135809_aux

open PEqualNP.Outside.L_meta_135809_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135809 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 8300241409 (6 * i.val + j.val)) C) := by
  refine ⟨witness, basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
