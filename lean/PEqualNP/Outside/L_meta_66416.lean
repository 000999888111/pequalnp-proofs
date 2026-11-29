import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66416

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 16]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [6, 17]⟩,
    ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.and, [2, 12]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.or, [12, 16]⟩,
    ⟨GateOp.or, [13, 23]⟩, ⟨GateOp.and, [14, 22]⟩, ⟨GateOp.and, [18, 24]⟩, ⟨GateOp.or, [19, 22]⟩,
    ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [20, 28]⟩, ⟨GateOp.or, [21, 29]⟩, ⟨GateOp.or, [18, 24]⟩,
    ⟨GateOp.and, [30, 31]⟩, ⟨GateOp.or, [8, 27]⟩, ⟨GateOp.and, [32, 33]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46363585627 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66416

theorem PEqualNP.Outside.L_meta_66416 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 46363585627 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66416.main_aux
