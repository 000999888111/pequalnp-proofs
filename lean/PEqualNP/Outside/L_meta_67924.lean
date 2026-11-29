import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67924_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[
    ⟨.or, [8, 11]⟩,
    ⟨.or, [7, 12]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [13, 14]⟩,
    ⟨.and, [15, 0]⟩,
    ⟨.and, [13, 1]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [18, 2]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [20, 3]⟩,
    ⟨.and, [11, 4]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [23, 14]⟩,
    ⟨.and, [24, 5]⟩,
    ⟨.or, [16, 17]⟩,
    ⟨.or, [26, 19]⟩,
    ⟨.or, [27, 21]⟩,
    ⟨.or, [28, 22]⟩,
    ⟨.or, [29, 25]⟩
  ], 30⟩

private theorem monotone : Monotone2 witness := by
  have shape : PEqualNP.TopForm.IsAO2 12 witness := by decide +kernel
  intro g hg
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using shape.1 g hg,
    (shape.2.2 g hg).le⟩

set_option maxRecDepth 10000 in
private theorem on_inputs :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66047719870 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_67924_aux

open PEqualNP.Outside.L_meta_67924_aux

theorem PEqualNP.Outside.L_meta_67924 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 66047719870 (6 * i.val + j.val)) C) := by
  exact ⟨witness, monotone, by decide +kernel, by decide +kernel, on_inputs⟩
