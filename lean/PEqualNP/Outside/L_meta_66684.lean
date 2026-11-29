import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66684

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.and, [20, 21]⟩,
    ⟨GateOp.or, [13, 22]⟩, ⟨GateOp.and, [2, 15]⟩, ⟨GateOp.or, [9, 23]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.and, [19, 24]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29186124603 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66684

theorem PEqualNP.Outside.L_meta_66684 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29186124603 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66684.main_aux
