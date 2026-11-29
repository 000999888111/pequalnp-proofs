import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67712

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.and, [8, 17]⟩,
    ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [6, 18]⟩,
    ⟨GateOp.or, [7, 23]⟩, ⟨GateOp.or, [7, 22]⟩, ⟨GateOp.or, [11, 24]⟩, ⟨GateOp.or, [4, 22]⟩,
    ⟨GateOp.and, [26, 27]⟩, ⟨GateOp.and, [25, 27]⟩, ⟨GateOp.or, [21, 28]⟩, ⟨GateOp.or, [2, 29]⟩,
    ⟨GateOp.and, [30, 31]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9784598002 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67712

theorem PEqualNP.Outside.L_meta_67712 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 9784598002 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67712.main_aux
