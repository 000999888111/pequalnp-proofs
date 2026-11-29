import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80376

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [1, 16]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [15, 18]⟩,
    ⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.and, [16, 21]⟩, ⟨GateOp.and, [12, 19]⟩,
    ⟨GateOp.or, [22, 23]⟩, ⟨GateOp.and, [6, 17]⟩, ⟨GateOp.or, [24, 25]⟩, ⟨GateOp.and, [9, 14]⟩,
    ⟨GateOp.or, [20, 26]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19372086129 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80376

theorem PEqualNP.Outside.L_meta_80376 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19372086129 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80376.main_aux
