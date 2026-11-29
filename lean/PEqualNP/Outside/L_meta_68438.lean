import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68438

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [10, 17]⟩, ⟨GateOp.and, [7, 18]⟩,
    ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [3, 11]⟩,
    ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.or, [3, 22]⟩, ⟨GateOp.or, [15, 25]⟩, ⟨GateOp.and, [4, 21]⟩,
    ⟨GateOp.and, [9, 15]⟩, ⟨GateOp.or, [24, 28]⟩, ⟨GateOp.or, [13, 27]⟩, ⟨GateOp.or, [29, 30]⟩,
    ⟨GateOp.and, [26, 31]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49150112140 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68438

theorem PEqualNP.Outside.L_meta_68438 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49150112140 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68438.main_aux
