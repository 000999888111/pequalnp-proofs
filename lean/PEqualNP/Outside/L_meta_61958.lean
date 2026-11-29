import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_61958
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 7]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [18, 17]⟩], 19⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_61958

theorem PEqualNP.Outside.L_meta_61958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 6459491 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_61958.witness,PEqualNP.Outside.L_meta_61958.fit,by decide +kernel,by decide,by decide +kernel⟩
