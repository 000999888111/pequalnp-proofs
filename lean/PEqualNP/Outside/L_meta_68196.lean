import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68196

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [8, 11]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [5, 14]⟩,
    ⟨GateOp.or, [10, 13]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.or, [7, 17]⟩, ⟨GateOp.or, [11, 15]⟩,
    ⟨GateOp.or, [8, 18]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [4, 10]⟩, ⟨GateOp.and, [16, 19]⟩,
    ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.and, [3, 18]⟩, ⟨GateOp.or, [23, 25]⟩,
    ⟨GateOp.or, [26, 27]⟩, ⟨GateOp.and, [7, 14]⟩, ⟨GateOp.or, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64762077093 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68196

theorem PEqualNP.Outside.L_meta_68196 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 64762077093 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68196.main_aux
