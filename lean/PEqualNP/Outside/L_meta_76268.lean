import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76268

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [17, 18]⟩,
    ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.and, [20, 22]⟩,
    ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [16, 19]⟩, ⟨GateOp.or, [11, 25]⟩, ⟨GateOp.and, [21, 26]⟩,
    ⟨GateOp.or, [14, 24]⟩, ⟨GateOp.or, [15, 27]⟩, ⟨GateOp.and, [28, 29]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63379213818 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76268

theorem PEqualNP.Outside.L_meta_76268 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 63379213818 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76268.main_aux
