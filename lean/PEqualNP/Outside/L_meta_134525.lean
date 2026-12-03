import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_134525

-- Wires 0 through 4 are rows, wires 5 through 9 are columns, and wire 23 is the output.
def witness14 : Circuit :=
  ⟨[⟨.and, [8, 0]⟩,
    ⟨.or,  [3, 2]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or,  [5, 1]⟩,
    ⟨.or,  [9, 3]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [13, 15]⟩,
    ⟨.or,  [6, 4]⟩,
    ⟨.or,  [8, 2]⟩,
    ⟨.not, [18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or,  [16, 20]⟩,
    ⟨.or,  [12, 21]⟩,
    ⟨.or,  [10, 22]⟩], 23⟩

end PEqualNP.Outside.L_meta_134525

open PEqualNP.Outside.L_meta_134525

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134525 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24724971 (5 * i.val + j.val)) C := by
  refine ⟨witness14, ?_, ?_, by decide +kernel, ?_⟩
  · intro g hg
    simp only [witness14, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · have h : ∀ j : Fin witness14.gates.length,
        ∀ i ∈ (NestedCover.gateAt witness14 j.val).inputs, i < 10 + j.val := by decide +kernel
    intro j hj
    exact h ⟨j, hj⟩
  · decide +kernel
