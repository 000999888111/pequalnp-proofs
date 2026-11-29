import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76439

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [9, 14]⟩,
    ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [10, 15]⟩,
    ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.and, [13, 21]⟩, ⟨GateOp.or, [13, 20]⟩,
    ⟨GateOp.and, [18, 23]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [19, 25]⟩, ⟨GateOp.or, [4, 25]⟩,
    ⟨GateOp.and, [26, 27]⟩], 28⟩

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
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3088014211 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76439

theorem PEqualNP.Outside.L_meta_76439 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3088014211 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76439.main_aux
