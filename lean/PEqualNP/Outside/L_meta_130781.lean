import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130781_aux

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [6, 15]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 18]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [5, 18]⟩, ⟨.or, [20, 21]⟩, ⟨.not, [22]⟩, ⟨.or, [12, 19]⟩, ⟨.and, [23, 24]⟩], 25⟩

private theorem witnessFan : PEqualNP.MetaComplexity.FanInTwo witnessCircuit := by
  intro g hg
  simp only [witnessCircuit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witnessCircuit := by
  have h : ∀ j : Fin witnessCircuit.gates.length,
      ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witnessCircuit j.val).inputs, i < 12 + j.val := by
    decide
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_130781_aux

theorem PEqualNP.Outside.L_meta_130781 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5213736605 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130781_aux.witnessCircuit, PEqualNP.Outside.L_meta_130781_aux.witnessFan, PEqualNP.Outside.L_meta_130781_aux.witnessReadsBack, by decide, by decide, ?_⟩
  decide +kernel
