import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74137

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [2, 3]⟩,
    ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [5, 16]⟩,
    ⟨GateOp.and, [5, 13]⟩, ⟨GateOp.or, [0, 18]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [11, 22]⟩, ⟨GateOp.and, [20, 23]⟩, ⟨GateOp.or, [8, 19]⟩,
    ⟨GateOp.and, [21, 25]⟩, ⟨GateOp.or, [24, 26]⟩], 27⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983875 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_74137

theorem PEqualNP.Outside.L_meta_74137 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983875 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_74137.main_aux
