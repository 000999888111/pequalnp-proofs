import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54513
open PEqualNP.CircuitLowerBounds

def grid : Circuit where
  gates := [
    ⟨.or, [0, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.or, [11, 8]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.and, [17, 18]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.or, [20, 19]⟩]
  output := 21
end PEqualNP.Outside.L_meta_54513

open PEqualNP.Outside.L_meta_54513

theorem PEqualNP.Outside.L_meta_54513 : PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (904188 : ℕ).testBit (6 * u.val + v.val)) 12 := by
  refine ⟨grid, ?_, by decide, by decide⟩
  intro g hg
  simp [grid] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h <;> subst g <;> simp
