import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72697

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [1, 5]⟩, ⟨GateOp.or, [0, 8]⟩,
    ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [11, 12]⟩,
    ⟨GateOp.or, [5, 16]⟩, ⟨GateOp.or, [9, 18]⟩, ⟨GateOp.and, [15, 18]⟩, ⟨GateOp.or, [7, 17]⟩,
    ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [0, 19]⟩, ⟨GateOp.and, [22, 23]⟩], 24⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560295 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72697

theorem PEqualNP.Outside.L_meta_72697 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560295 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72697.main_aux
