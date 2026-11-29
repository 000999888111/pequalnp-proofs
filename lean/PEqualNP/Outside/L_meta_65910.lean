import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65910_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C10 : Circuit :=
  { gates := [
      ⟨GateOp.or,  [1, 3]⟩,
      ⟨GateOp.or,  [6, 7]⟩,
      ⟨GateOp.and, [10, 11]⟩,
      ⟨GateOp.or,  [6, 9]⟩,
      ⟨GateOp.and, [4, 13]⟩,
      ⟨GateOp.or,  [2, 3]⟩,
      ⟨GateOp.and, [8, 15]⟩,
      ⟨GateOp.or,  [5, 12]⟩,
      ⟨GateOp.or,  [14, 16]⟩,
      ⟨GateOp.or,  [17, 18]⟩
    ]
    output := 19 }

theorem mono_C10 : Monotone2 C10 := by
  intro g hg
  simp only [C10, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rb_C10 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C10 := by
  decide

theorem sz_C10 : C10.size ≤ 11 := by
  decide

theorem rep_C10 :
    Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423905 (5 * i.val + j.val)) C10 := by
  decide

end PEqualNP.Outside.L_meta_65910_aux

theorem PEqualNP.Outside.L_meta_65910 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20423905 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_65910_aux.C10,
    PEqualNP.Outside.L_meta_65910_aux.mono_C10,
    PEqualNP.Outside.L_meta_65910_aux.rb_C10,
    PEqualNP.Outside.L_meta_65910_aux.sz_C10,
    PEqualNP.Outside.L_meta_65910_aux.rep_C10⟩
