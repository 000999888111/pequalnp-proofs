import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67040

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [4, 6]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [5, 17]⟩, ⟨GateOp.and, [11, 15]⟩,
    ⟨GateOp.and, [1, 16]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.and, [0, 14]⟩,
    ⟨GateOp.or, [20, 23]⟩, ⟨GateOp.or, [12, 22]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40282295109 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67040

theorem PEqualNP.Outside.L_meta_67040 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40282295109 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67040.main_aux
