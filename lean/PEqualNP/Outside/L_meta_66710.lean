import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66710

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [4, 9]⟩,
    ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [4, 21]⟩, ⟨GateOp.and, [8, 13]⟩,
    ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.and, [16, 22]⟩,
    ⟨GateOp.and, [24, 25]⟩, ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.or, [19, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56306129148 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66710

theorem PEqualNP.Outside.L_meta_66710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 56306129148 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66710.main_aux
