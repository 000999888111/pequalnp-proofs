import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70193

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.not, [1]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [6, 12]⟩,
    ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [11, 13]⟩,
    ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770945 (5 * i.val + j.val)) C :=
  ⟨wit, by
    intro g hg
    simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp,
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70193

theorem PEqualNP.Outside.L_meta_70193 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11770945 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70193.main_aux
