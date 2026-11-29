import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66770

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [17, 18]⟩,
    ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.and, [1, 21]⟩, ⟨GateOp.or, [4, 7]⟩,
    ⟨GateOp.or, [0, 23]⟩, ⟨GateOp.or, [3, 24]⟩, ⟨GateOp.and, [20, 25]⟩, ⟨GateOp.or, [3, 20]⟩,
    ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [6, 26]⟩, ⟨GateOp.and, [27, 29]⟩, ⟨GateOp.and, [15, 19]⟩,
    ⟨GateOp.or, [22, 31]⟩, ⟨GateOp.or, [28, 30]⟩, ⟨GateOp.or, [32, 33]⟩], 34⟩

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
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6314802653 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66770

theorem PEqualNP.Outside.L_meta_66770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6314802653 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66770.main_aux
