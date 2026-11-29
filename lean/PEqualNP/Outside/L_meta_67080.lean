import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67080

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [12, 15]⟩,
    ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [4, 19]⟩, ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [0, 24]⟩, ⟨GateOp.and, [22, 25]⟩, ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.or, [2, 26]⟩, ⟨GateOp.and, [21, 28]⟩, ⟨GateOp.or, [20, 27]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15232570110 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67080

theorem PEqualNP.Outside.L_meta_67080 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15232570110 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67080.main_aux
