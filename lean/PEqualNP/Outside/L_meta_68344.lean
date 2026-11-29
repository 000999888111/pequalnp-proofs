import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68344

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [3, 23]⟩, ⟨GateOp.and, [7, 21]⟩, ⟨GateOp.and, [6, 16]⟩, ⟨GateOp.and, [10, 24]⟩,
    ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [25, 29]⟩, ⟨GateOp.or, [17, 30]⟩,
    ⟨GateOp.or, [26, 31]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50319097089 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68344

theorem PEqualNP.Outside.L_meta_68344 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50319097089 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68344.main_aux
