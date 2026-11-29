import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68192

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.and, [3, 11]⟩, ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.or, [3, 13]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.and, [4, 18]⟩,
    ⟨GateOp.or, [15, 18]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.and, [2, 12]⟩,
    ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.and, [17, 24]⟩, ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.or, [22, 23]⟩,
    ⟨GateOp.or, [19, 27]⟩, ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7240516300 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68192

theorem PEqualNP.Outside.L_meta_68192 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7240516300 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68192.main_aux
