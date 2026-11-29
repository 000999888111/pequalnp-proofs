import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75935

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [4, 16]⟩,
    ⟨GateOp.and, [1, 15]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [19, 22]⟩,
    ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.and, [13, 23]⟩, ⟨GateOp.or, [9, 21]⟩, ⟨GateOp.or, [20, 25]⟩,
    ⟨GateOp.or, [24, 26]⟩, ⟨GateOp.or, [16, 27]⟩, ⟨GateOp.or, [17, 29]⟩, ⟨GateOp.or, [27, 28]⟩,
    ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [30, 32]⟩, ⟨GateOp.and, [31, 33]⟩], 34⟩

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
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57911076675 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_75935

theorem PEqualNP.Outside.L_meta_75935 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57911076675 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_75935.main_aux
