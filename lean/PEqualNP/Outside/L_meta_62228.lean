import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62228

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

private def candidate : Circuit :=
  ⟨[⟨.or,[2,4]⟩,⟨.or,[10,3]⟩,⟨.or,[10,1]⟩,⟨.or,[3,4]⟩,⟨.and,[11,5]⟩,
    ⟨.and,[12,6]⟩,⟨.and,[13,7]⟩,⟨.or,[14,15]⟩,⟨.or,[17,16]⟩],18⟩

end PEqualNP.Outside.L_meta_62228

open PEqualNP.Outside.L_meta_62228 PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover in
theorem PEqualNP.Outside.L_meta_62228 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507008 (5 * i.val + j.val)) C) := by
  refine ⟨candidate,?_,?_,by decide,by decide +kernel⟩
  · intro g mem
    simp only [candidate,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj i hi
    have small : j < 9 := hj
    interval_cases j <;> simp [gateAt,candidate] at hi <;> omega
