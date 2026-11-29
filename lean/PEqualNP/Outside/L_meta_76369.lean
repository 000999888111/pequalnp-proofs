import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76369

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [6, 13]⟩,
    ⟨GateOp.or, [4, 18]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [5, 21]⟩, ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.and, [9, 22]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.or, [27, 29]⟩, ⟨GateOp.and, [20, 24]⟩,
    ⟨GateOp.or, [28, 31]⟩, ⟨GateOp.or, [4, 30]⟩, ⟨GateOp.and, [32, 33]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67144158583 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76369

theorem PEqualNP.Outside.L_meta_76369 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67144158583 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76369.main_aux
