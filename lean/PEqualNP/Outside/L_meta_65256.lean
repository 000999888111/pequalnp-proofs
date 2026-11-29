import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65256_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def ckt : Circuit :=
  { gates := [
      { op := GateOp.or, inputs := [2, 9] },
      { op := GateOp.or, inputs := [0, 10] },
      { op := GateOp.or, inputs := [5, 10] },
      { op := GateOp.or, inputs := [6, 11] },
      { op := GateOp.or, inputs := [1, 13] },
      { op := GateOp.or, inputs := [4, 5] },
      { op := GateOp.and, inputs := [14, 15] },
      { op := GateOp.or, inputs := [3, 7] },
      { op := GateOp.or, inputs := [6, 17] },
      { op := GateOp.or, inputs := [8, 18] },
      { op := GateOp.and, inputs := [12, 19] },
      { op := GateOp.or, inputs := [16, 20] }
    ],
    output := 21 }

theorem ckt_mono : Monotone2 ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem ckt_back : NestedCover.ReadsBack 10 ckt := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem ckt_rep : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446817 (5 * i.val + j.val)) ckt := by
  decide +kernel

end PEqualNP.Outside.L_meta_65256_aux

theorem PEqualNP.Outside.L_meta_65256 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19446817 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65256_aux.ckt, PEqualNP.Outside.L_meta_65256_aux.ckt_mono, PEqualNP.Outside.L_meta_65256_aux.ckt_back, by decide, PEqualNP.Outside.L_meta_65256_aux.ckt_rep⟩
