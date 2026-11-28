import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57835

open PEqualNP.CircuitLowerBounds

-- The last two OR gates combine x₀ ∧ ¬x₄, (x₂ xor x₃) ∧ ¬(x₄ ∨ x₅), and x₁ ∧ x₄.
def witness : Circuit :=
  ⟨[⟨.not, [4]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩,
    ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [12]⟩,
    ⟨.and, [11, 13]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [15, 16]⟩], 17⟩

end PEqualNP.Outside.L_meta_57835

-- Finite replay pattern from lean/PEqualNP/Outside/L_meta_24157.lean at
-- 81ed04dc1870d35f14ac04049daff2c2c2beea22, adapted to this circuit and six inputs.
theorem PEqualNP.Outside.L_meta_57835 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2115375 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57835.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57835.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
