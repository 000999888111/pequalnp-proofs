import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135835

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [8, 16]⟩, ⟨.and, [13, 17]⟩, ⟨.or, [4, 18]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [15, 20]⟩, ⟨.and, [20, 21]⟩, ⟨.not, [23]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [24, 25]⟩], 26⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135835

theorem PEqualNP.Outside.L_meta_135835 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5087861853 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135835.witness, PEqualNP.Outside.L_meta_135835.basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
