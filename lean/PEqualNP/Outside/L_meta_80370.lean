import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80370

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [1, 9]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [1, 18]⟩,
    ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [12, 20]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.or, [6, 21]⟩,
    ⟨GateOp.or, [9, 27]⟩, ⟨GateOp.or, [3, 26]⟩, ⟨GateOp.or, [0, 29]⟩, ⟨GateOp.and, [28, 30]⟩,
    ⟨GateOp.or, [22, 31]⟩, ⟨GateOp.or, [3, 21]⟩, ⟨GateOp.and, [32, 33]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51907425205 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80370

theorem PEqualNP.Outside.L_meta_80370 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51907425205 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80370.main_aux
