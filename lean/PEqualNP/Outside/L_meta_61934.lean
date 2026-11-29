import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61934
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 5]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [16, 15]⟩], 17⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_61934

theorem PEqualNP.Outside.L_meta_61934 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 5378147 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61934.witness,PEqualNP.Outside.L_meta_61934.fit,by decide +kernel,by decide,by decide +kernel⟩
