import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80400

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [7, 9]⟩, ⟨GateOp.or, [10, 14]⟩,
    ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [4, 13]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [0, 15]⟩,
    ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [14, 20]⟩, ⟨GateOp.or, [1, 5]⟩,
    ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [3, 19]⟩, ⟨GateOp.and, [12, 16]⟩,
    ⟨GateOp.and, [22, 25]⟩, ⟨GateOp.or, [21, 26]⟩, ⟨GateOp.or, [27, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80400

theorem PEqualNP.Outside.L_meta_80400 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12180233114 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80400.main_aux
