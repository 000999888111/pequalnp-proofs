import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68298

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [6, 11]⟩,
    ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [9, 18]⟩,
    ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [14, 17]⟩, ⟨GateOp.or, [10, 21]⟩,
    ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [3, 20]⟩, ⟨GateOp.and, [13, 25]⟩, ⟨GateOp.or, [19, 26]⟩,
    ⟨GateOp.or, [22, 27]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29290614366 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68298

theorem PEqualNP.Outside.L_meta_68298 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29290614366 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68298.main_aux
