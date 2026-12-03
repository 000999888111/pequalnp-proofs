import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130739_aux

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.and, [2, 10]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [3, 14]⟩, ⟨.not, [15]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [18, 19]⟩, ⟨.or, [4, 17]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [13, 23]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [24, 25]⟩], 26⟩

private theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_130739_aux

theorem PEqualNP.Outside.L_meta_130739 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1876247781 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130739_aux.witnessCircuit, PEqualNP.Outside.L_meta_130739_aux.witnessFan, PEqualNP.Outside.L_meta_130739_aux.witnessReadsBack, by decide, by decide, ?_⟩
  decide +kernel
