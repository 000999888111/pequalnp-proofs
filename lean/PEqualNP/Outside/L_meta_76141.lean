import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76141

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.and, [11, 12]⟩,
    ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [4, 18]⟩,
    ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.and, [21, 22]⟩,
    ⟨GateOp.or, [2, 22]⟩, ⟨GateOp.or, [16, 22]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.or, [23, 26]⟩,
    ⟨GateOp.and, [4, 24]⟩, ⟨GateOp.or, [7, 25]⟩, ⟨GateOp.or, [3, 29]⟩, ⟨GateOp.or, [27, 28]⟩,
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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36058544630 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76141

theorem PEqualNP.Outside.L_meta_76141 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 36058544630 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76141.main_aux
