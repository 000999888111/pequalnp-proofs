import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61954
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [17, 16]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_61954

theorem PEqualNP.Outside.L_meta_61954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6458465 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61954.witness,PEqualNP.Outside.L_meta_61954.fit,by decide +kernel,by decide,by decide +kernel⟩
