import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76420

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [4, 12]⟩,
    ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [0, 20]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.and, [5, 21]⟩,
    ⟨GateOp.or, [18, 23]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 25]⟩, ⟨GateOp.or, [17, 22]⟩,
    ⟨GateOp.and, [19, 26]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.or, [13, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76420

theorem PEqualNP.Outside.L_meta_76420 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76420.main_aux
