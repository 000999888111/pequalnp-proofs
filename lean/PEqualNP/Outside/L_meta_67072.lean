import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67072

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [2, 11]⟩,
    ⟨GateOp.and, [7, 13]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.and, [19, 20]⟩, ⟨GateOp.or, [2, 21]⟩,
    ⟨GateOp.and, [4, 18]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [6, 19]⟩, ⟨GateOp.and, [23, 26]⟩,
    ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [14, 27]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [22, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58193343159 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67072

theorem PEqualNP.Outside.L_meta_67072 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 58193343159 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67072.main_aux
