import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_53636
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
  ⟨.or, [1, 7]⟩,
  ⟨.or, [2, 8]⟩,
  ⟨.and, [10, 11]⟩,
  ⟨.or, [5, 6]⟩,
  ⟨.or, [0, 13]⟩,
  ⟨.or, [9, 10]⟩,
  ⟨.or, [3, 15]⟩,
  ⟨.or, [2, 16]⟩,
  ⟨.and, [14, 17]⟩,
  ⟨.or, [12, 18]⟩,
  ⟨.or, [4, 19]⟩], 20⟩

lemma monotone : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_53636

open PEqualNP.Outside.L_meta_53636 in
theorem PEqualNP.Outside.L_meta_53636 : (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1897961 : ℕ).testBit (6 * u.val + v.val)) 11) := by
  exact ⟨witness, monotone, by decide, by decide +kernel⟩
