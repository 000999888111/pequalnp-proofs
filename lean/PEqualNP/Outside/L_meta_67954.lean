import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67954

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [16, 18]⟩,
    ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [14, 21]⟩, ⟨GateOp.or, [15, 22]⟩,
    ⟨GateOp.and, [17, 22]⟩, ⟨GateOp.and, [12, 20]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [23, 25]⟩,
    ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.and, [26, 27]⟩, ⟨GateOp.or, [1, 29]⟩, ⟨GateOp.or, [19, 27]⟩,
    ⟨GateOp.or, [28, 30]⟩, ⟨GateOp.and, [31, 32]⟩], 33⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20353980143 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67954

theorem PEqualNP.Outside.L_meta_67954 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 20353980143 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67954.main_aux
