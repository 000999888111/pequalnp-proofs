import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79948

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [7, 16]⟩, ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.and, [1, 12]⟩,
    ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [10, 21]⟩, ⟨GateOp.or, [12, 20]⟩,
    ⟨GateOp.and, [14, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [19, 21]⟩, ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [25, 27]⟩, ⟨GateOp.or, [15, 26]⟩, ⟨GateOp.and, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16651315966 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_79948

theorem PEqualNP.Outside.L_meta_79948 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 16651315966 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_79948.main_aux
