import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135853

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [7, 9]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [16, 18]⟩, ⟨.or, [3, 19]⟩, ⟨.or, [16, 17]⟩, ⟨.not, [21]⟩, ⟨.not, [11]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [18, 23]⟩, ⟨.and, [24, 25]⟩], 26⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135853

theorem PEqualNP.Outside.L_meta_135853 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 10661733892 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135853.witness, PEqualNP.Outside.L_meta_135853.basis, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
