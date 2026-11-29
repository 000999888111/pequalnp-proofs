import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70516

open PEqualNP.CircuitLowerBounds

-- Column j, for j < 4, accepts all rows except row 3 - j.
def witness : Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.and, [5, 10]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [6, 12]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 14]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 16]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [18, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_70516

open PEqualNP.Outside.L_meta_70516

theorem PEqualNP.Outside.L_meta_70516 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16201063 (5 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
  · intro j hj
    have h : ∀ k : Fin 11, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness k.val).inputs,
        i < 10 + k.val := by decide
    exact h ⟨j, hj⟩
  · decide
  · decide
