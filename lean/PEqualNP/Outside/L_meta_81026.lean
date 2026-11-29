import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81026

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [6, 12]⟩, ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.and, [16, 21]⟩,
    ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [20, 22]⟩, ⟨GateOp.and, [15, 25]⟩,
    ⟨GateOp.or, [24, 26]⟩, ⟨GateOp.or, [8, 23]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [27, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49919915303 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_81026

theorem PEqualNP.Outside.L_meta_81026 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49919915303 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_81026.main_aux
