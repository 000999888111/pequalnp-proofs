import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67848

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [7, 14]⟩,
    ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [5, 19]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [15, 21]⟩, ⟨GateOp.or, [10, 20]⟩,
    ⟨GateOp.or, [18, 23]⟩, ⟨GateOp.and, [16, 24]⟩, ⟨GateOp.or, [18, 25]⟩, ⟨GateOp.and, [12, 22]⟩,
    ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [22, 29]⟩, ⟨GateOp.and, [28, 30]⟩], 31⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54365943784 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67848

theorem PEqualNP.Outside.L_meta_67848 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54365943784 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67848.main_aux
