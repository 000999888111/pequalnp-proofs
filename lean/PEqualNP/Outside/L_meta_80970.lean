import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80970

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [15, 19]⟩, ⟨GateOp.and, [7, 19]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [9, 16]⟩,
    ⟨GateOp.or, [4, 23]⟩, ⟨GateOp.and, [18, 24]⟩, ⟨GateOp.or, [21, 25]⟩, ⟨GateOp.and, [12, 22]⟩,
    ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38199153817 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80970

theorem PEqualNP.Outside.L_meta_80970 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38199153817 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80970.main_aux
