import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80902

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [13, 19]⟩, ⟨GateOp.or, [3, 21]⟩, ⟨GateOp.or, [8, 20]⟩,
    ⟨GateOp.or, [16, 23]⟩, ⟨GateOp.or, [17, 24]⟩, ⟨GateOp.or, [14, 22]⟩, ⟨GateOp.or, [18, 26]⟩,
    ⟨GateOp.or, [15, 24]⟩, ⟨GateOp.or, [22, 28]⟩, ⟨GateOp.and, [27, 29]⟩, ⟨GateOp.and, [25, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49643490962 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80902

theorem PEqualNP.Outside.L_meta_80902 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49643490962 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80902.main_aux
