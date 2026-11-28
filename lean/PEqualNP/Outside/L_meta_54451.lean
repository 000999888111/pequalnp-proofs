import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54451
open PEqualNP.CircuitLowerBounds

def grid : Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.or, [12, 9]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [15, 16]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [18, 4]⟩,
    ⟨.or, [14, 17]⟩,
    ⟨.or, [20, 19]⟩]
  output := 21
end PEqualNP.Outside.L_meta_54451

open PEqualNP.Outside.L_meta_54451

theorem PEqualNP.Outside.L_meta_54451 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (327102 : ℕ).testBit (6 * u.val + v.val)) 12 := by
  refine ⟨grid, ?_, by decide, by decide⟩
  intro g hg
  simp [grid] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
