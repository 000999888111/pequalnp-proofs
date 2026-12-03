import PEqualNP.Defs
import PEqualNP.Defs.NotBracket

open PEqualNP.CircuitLowerBounds

namespace PEqualNP.Outside.L_meta_130769

def witness130769 : Circuit :=
  ⟨[
    ⟨.or, [11, 7]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [13, 8]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [17, 0]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.or, [7, 19]⟩,
    ⟨.and, [20, 21]⟩,
    ⟨.or, [19, 20]⟩,
    ⟨.not, [22]⟩,
    ⟨.or, [16, 23]⟩,
    ⟨.and, [24, 25]⟩], 26⟩

end PEqualNP.Outside.L_meta_130769

open PEqualNP.Outside.L_meta_130769

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_130769 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4730115335 (6 * i.val + j.val)) C)) := by
  refine ⟨witness130769, ?_, ?_, by decide, by decide, ?_⟩
  · intro g hg
    simp only [witness130769, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin witness130769.gates.length,
        ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness130769 j.val).inputs,
          i < 12 + j.val := by decide +kernel
    intro j hj
    exact h ⟨j, hj⟩
  · decide +kernel
