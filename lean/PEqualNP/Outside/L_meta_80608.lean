import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80608

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 2]⟩,
    ⟨.or, [12, 1]⟩,
    ⟨.or, [13, 3]⟩,
    ⟨.or, [14, 5]⟩,
    ⟨.and, [15, 7]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.and, [12, 6]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.and, [22, 11]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.or, [16, 20]⟩,
    ⟨.or, [26, 21]⟩,
    ⟨.or, [27, 23]⟩,
    ⟨.or, [28, 24]⟩,
    ⟨.or, [29, 25]⟩], 30⟩

theorem mono : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst g <;> simp

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  decide

end PEqualNP.Outside.L_meta_80608

theorem PEqualNP.Outside.L_meta_80608 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2633643143 (6 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_80608.witness, PEqualNP.Outside.L_meta_80608.mono, PEqualNP.Outside.L_meta_80608.reads, by decide, by decide⟩
