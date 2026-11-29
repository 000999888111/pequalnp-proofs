import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76400

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [4, 8]⟩,
    ⟨GateOp.or, [10, 15]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.and, [16, 17]⟩,
    ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [14, 19]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [7, 20]⟩,
    ⟨GateOp.and, [13, 23]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [20, 25]⟩, ⟨GateOp.or, [22, 24]⟩,
    ⟨GateOp.or, [18, 21]⟩, ⟨GateOp.or, [6, 27]⟩, ⟨GateOp.and, [26, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34022446439 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76400

theorem PEqualNP.Outside.L_meta_76400 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34022446439 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76400.main_aux
