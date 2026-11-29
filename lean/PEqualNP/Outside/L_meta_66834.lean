import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66834

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [0, 17]⟩, ⟨GateOp.or, [6, 15]⟩,
    ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [19, 22]⟩,
    ⟨GateOp.or, [16, 23]⟩, ⟨GateOp.and, [18, 24]⟩, ⟨GateOp.or, [14, 25]⟩, ⟨GateOp.or, [2, 24]⟩,
    ⟨GateOp.or, [21, 26]⟩, ⟨GateOp.or, [18, 27]⟩, ⟨GateOp.and, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63379213818 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66834

theorem PEqualNP.Outside.L_meta_66834 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63379213818 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66834.main_aux
