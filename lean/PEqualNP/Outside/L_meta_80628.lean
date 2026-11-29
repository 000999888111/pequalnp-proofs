import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80628

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [9, 12]⟩,
    ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.or, [0, 18]⟩,
    ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [1, 20]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [10, 16]⟩,
    ⟨GateOp.or, [19, 22]⟩, ⟨GateOp.or, [17, 24]⟩, ⟨GateOp.or, [21, 23]⟩, ⟨GateOp.and, [13, 26]⟩,
    ⟨GateOp.or, [19, 26]⟩, ⟨GateOp.or, [14, 22]⟩, ⟨GateOp.or, [27, 29]⟩, ⟨GateOp.and, [28, 30]⟩,
    ⟨GateOp.or, [11, 31]⟩, ⟨GateOp.and, [25, 32]⟩], 33⟩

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
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182650728 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80628

theorem PEqualNP.Outside.L_meta_80628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182650728 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80628.main_aux
