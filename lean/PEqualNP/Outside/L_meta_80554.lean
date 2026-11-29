import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80554

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [8, 11]⟩,
    ⟨GateOp.or, [9, 15]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [3, 7]⟩, ⟨GateOp.and, [0, 16]⟩,
    ⟨GateOp.or, [2, 19]⟩, ⟨GateOp.and, [12, 20]⟩, ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [4, 18]⟩,
    ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.and, [1, 16]⟩,
    ⟨GateOp.and, [25, 26]⟩, ⟨GateOp.or, [21, 27]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21664234244 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80554

theorem PEqualNP.Outside.L_meta_80554 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 21664234244 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80554.main_aux
