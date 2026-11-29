import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80940

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [1, 13]⟩,
    ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.or, [11, 17]⟩, ⟨GateOp.and, [21, 24]⟩, ⟨GateOp.and, [0, 22]⟩, ⟨GateOp.or, [20, 26]⟩,
    ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57158305378 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80940

theorem PEqualNP.Outside.L_meta_80940 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57158305378 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80940.main_aux
