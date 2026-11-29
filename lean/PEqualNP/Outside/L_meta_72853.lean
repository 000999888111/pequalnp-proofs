import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72853

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [11, 18]⟩, ⟨GateOp.and, [10, 17]⟩, ⟨GateOp.and, [11, 18]⟩,
    ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [23, 24]⟩,
    ⟨GateOp.or, [21, 25]⟩], 26⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608875 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72853

theorem PEqualNP.Outside.L_meta_72853 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21608875 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72853.main_aux
