import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67228

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [4, 8]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [0, 13]⟩,
    ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [1, 12]⟩,
    ⟨GateOp.and, [14, 19]⟩, ⟨GateOp.or, [10, 18]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.or, [6, 23]⟩, ⟨GateOp.or, [20, 21]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [14, 26]⟩,
    ⟨GateOp.and, [22, 24]⟩, ⟨GateOp.or, [25, 28]⟩, ⟨GateOp.and, [27, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61711718591 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67228

theorem PEqualNP.Outside.L_meta_67228 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61711718591 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67228.main_aux
