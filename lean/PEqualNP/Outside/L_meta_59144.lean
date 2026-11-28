import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_59144

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [4, 5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [10, 15]⟩,
    ⟨.or, [7, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_59144

theorem PEqualNP.Outside.L_meta_59144 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 16 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (6376503 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨PEqualNP.Outside.L_meta_59144.witness, ?_, by decide, ?_⟩
  · intro gate member
    simp only [PEqualNP.Outside.L_meta_59144.witness, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h | h | h | h | h <;> subst gate <;> simp
  · decide +kernel
