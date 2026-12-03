import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130777_aux

private def witnessCircuit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 11]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [12, 17]⟩, ⟨.and, [13, 17]⟩, ⟨.not, [18]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [15, 21]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [4, 19]⟩, ⟨.or, [23, 24]⟩, ⟨.and, [22, 25]⟩], 26⟩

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

end PEqualNP.Outside.L_meta_130777_aux

theorem PEqualNP.Outside.L_meta_130777 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4951766432 (6 * i.val + j.val)) C) := by
  refine ⟨PEqualNP.Outside.L_meta_130777_aux.witnessCircuit, PEqualNP.Outside.L_meta_130777_aux.witnessFan, PEqualNP.Outside.L_meta_130777_aux.witnessReadsBack, by decide, by decide, ?_⟩
  decide +kernel
