import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66986

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [0, 9]⟩,
    ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [0, 5]⟩,
    ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [12, 17]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [2, 22]⟩,
    ⟨GateOp.or, [1, 7]⟩, ⟨GateOp.or, [11, 20]⟩, ⟨GateOp.or, [8, 24]⟩, ⟨GateOp.and, [15, 21]⟩,
    ⟨GateOp.or, [15, 26]⟩, ⟨GateOp.and, [14, 23]⟩, ⟨GateOp.or, [24, 29]⟩, ⟨GateOp.or, [17, 28]⟩,
    ⟨GateOp.or, [27, 30]⟩, ⟨GateOp.and, [25, 32]⟩, ⟨GateOp.and, [31, 33]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6629817655 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66986

theorem PEqualNP.Outside.L_meta_66986 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6629817655 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66986.main_aux
