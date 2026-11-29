import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67994

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [2, 10]⟩,
    ⟨GateOp.or, [6, 14]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.or, [11, 21]⟩, ⟨GateOp.and, [18, 22]⟩,
    ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [18, 22]⟩,
    ⟨GateOp.or, [25, 26]⟩, ⟨GateOp.and, [21, 24]⟩, ⟨GateOp.or, [28, 29]⟩, ⟨GateOp.or, [17, 27]⟩,
    ⟨GateOp.and, [30, 31]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13402806179 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67994

theorem PEqualNP.Outside.L_meta_67994 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13402806179 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67994.main_aux
