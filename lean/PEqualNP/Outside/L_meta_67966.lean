import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67966

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [8, 16]⟩,
    ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.and, [20, 22]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [23, 26]⟩], 27⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main_aux : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21548525612 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67966

theorem PEqualNP.Outside.L_meta_67966 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21548525612 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67966.main_aux
