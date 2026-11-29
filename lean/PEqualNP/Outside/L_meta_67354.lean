import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67354

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [8, 13]⟩, ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.and, [10, 18]⟩, ⟨GateOp.or, [7, 16]⟩,
    ⟨GateOp.or, [4, 23]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [17, 25]⟩, ⟨GateOp.or, [24, 26]⟩,
    ⟨GateOp.or, [22, 27]⟩, ⟨GateOp.or, [21, 22]⟩, ⟨GateOp.or, [0, 29]⟩, ⟨GateOp.and, [28, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67354

theorem PEqualNP.Outside.L_meta_67354 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13111227907 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67354.main_aux
