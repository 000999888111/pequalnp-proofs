import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79972

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [15, 16]⟩, ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [7, 17]⟩,
    ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [18, 20]⟩,
    ⟨GateOp.or, [1, 22]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [19, 25]⟩,
    ⟨GateOp.and, [23, 27]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [26, 28]⟩, ⟨GateOp.and, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21422796927 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_79972

theorem PEqualNP.Outside.L_meta_79972 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21422796927 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_79972.main_aux
