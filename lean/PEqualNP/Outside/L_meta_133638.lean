import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133638
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [11, 5]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [14, 13]⟩, ⟨.or, [12, 11]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [18, 15]⟩], 19⟩

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin 10, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_133638

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133638 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160772 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133638.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133638.witness],
    PEqualNP.Outside.L_meta_133638.readsBack, by decide, by decide +kernel⟩
