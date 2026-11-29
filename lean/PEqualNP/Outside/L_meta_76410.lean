import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76410

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- The witness and check structure come from lean/PEqualNP/Outside/L_meta_67050.lean
-- at 5c88c049625294b9d2f643d8c6bbef1934a14da1. Its 19 gates satisfy the tighter bound.
private def witness : Circuit :=
  ⟨[
    ⟨.or, [6, 10]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [11, 12]⟩,
    ⟨.and, [14, 0]⟩,
    ⟨.or, [8, 11]⟩,
    ⟨.and, [16, 1]⟩,
    ⟨.or, [8, 9]⟩,
    ⟨.or, [18, 10]⟩,
    ⟨.and, [19, 2]⟩,
    ⟨.or, [7, 13]⟩,
    ⟨.and, [21, 3]⟩,
    ⟨.or, [9, 12]⟩,
    ⟨.and, [23, 4]⟩,
    ⟨.and, [13, 5]⟩,
    ⟨.or, [15, 17]⟩,
    ⟨.or, [26, 20]⟩,
    ⟨.or, [27, 22]⟩,
    ⟨.or, [28, 24]⟩,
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
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22974155057 (6 * i.val + j.val)) witness := by
  decide +kernel

end PEqualNP.Outside.L_meta_76410

open PEqualNP.Outside.L_meta_76410

theorem PEqualNP.Outside.L_meta_76410 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22974155057 (6 * i.val + j.val)) C := by
  exact ⟨witness, monotone, by decide +kernel, by decide +kernel, on_inputs⟩
