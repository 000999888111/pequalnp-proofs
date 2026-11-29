import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66920

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [4, 10]⟩,
    ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [2, 15]⟩,
    ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [16, 21]⟩,
    ⟨GateOp.or, [13, 23]⟩, ⟨GateOp.or, [5, 22]⟩, ⟨GateOp.or, [20, 24]⟩, ⟨GateOp.or, [14, 26]⟩,
    ⟨GateOp.or, [6, 25]⟩, ⟨GateOp.or, [9, 24]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.and, [27, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66920

theorem PEqualNP.Outside.L_meta_66920 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19526889332 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66920.main_aux
