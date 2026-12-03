import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_135825

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [18, 23]⟩, ⟨.or, [14, 21]⟩, ⟨.not, [25]⟩, ⟨.or, [24, 26]⟩], 27⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_135825

theorem PEqualNP.Outside.L_meta_135825 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6878070434 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_135825.witness, PEqualNP.Outside.L_meta_135825.basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide
  · unfold PEqualNP.Represents.Represents
    decide +kernel
