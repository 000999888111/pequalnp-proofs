import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134456
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit := ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [0, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [8, 5]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [11, 2]⟩,
    ⟨.or, [11, 2]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.or, [1, 15]⟩,
    ⟨.and, [3, 16]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.and, [13, 18]⟩,
    ⟨.or, [12, 19]⟩], 20⟩

end PEqualNP.Outside.L_meta_134456

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem PEqualNP.Outside.L_meta_134456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 15 ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = (18368754481009059968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x) := by
  exact ⟨L_meta_134456.circuit, by simp [Monotone2, L_meta_134456.circuit], by decide, by decide +kernel⟩
