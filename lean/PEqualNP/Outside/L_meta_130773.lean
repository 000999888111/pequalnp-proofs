import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket


namespace PEqualNP.Outside.L_meta_130773_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [19, 13]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [17]⟩, ⟨.or, [22, 21]⟩, ⟨.and, [23, 18]⟩, ⟨.or, [24, 20]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_130773_aux

open PEqualNP.Outside.L_meta_130773_aux in
set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_130773 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4808238260 (6 * i.val + j.val)) C)) := by
  refine ⟨witness, basis, ?_, ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
