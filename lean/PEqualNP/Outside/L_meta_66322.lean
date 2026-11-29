import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66322_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [12, 3]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.or, [0, 2]⟩,
    ⟨.and, [7, 15]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [9, 17]⟩,
    ⟨.and, [10, 12]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.or, [20, 5]⟩,
    ⟨.and, [11, 21]⟩,
    ⟨.or, [14, 16]⟩,
    ⟨.or, [18, 19]⟩,
    ⟨.or, [23, 24]⟩,
    ⟨.or, [25, 22]⟩
  ], 26⟩

private theorem monotone : Monotone2 witness := by
  have shape : PEqualNP.TopForm.IsAO2 12 witness := by decide +kernel
  intro g hg
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using shape.1 g hg,
    (shape.2.2 g hg).le⟩

set_option maxRecDepth 10000 in
private theorem on_inputs :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34645326370 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_66322_aux

open PEqualNP.Outside.L_meta_66322_aux

theorem PEqualNP.Outside.L_meta_66322 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34645326370 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide +kernel, on_inputs⟩
