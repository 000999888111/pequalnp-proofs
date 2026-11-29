import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64284

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.and, [1, 13]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [16, 19]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161861 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_64284

theorem PEqualNP.Outside.L_meta_64284 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18161861 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_64284.main_aux
