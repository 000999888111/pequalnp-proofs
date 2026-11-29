import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61884
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [11, 12]⟩, ⟨.or, [14, 13]⟩], 15⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_61884

theorem PEqualNP.Outside.L_meta_61884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5342240 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61884.witness,PEqualNP.Outside.L_meta_61884.fit,by decide +kernel,by decide,by decide +kernel⟩
