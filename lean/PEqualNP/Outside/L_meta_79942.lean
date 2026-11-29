import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79942

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [14, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [0, 10]⟩,
    ⟨GateOp.or, [2, 17]⟩, ⟨GateOp.or, [15, 20]⟩, ⟨GateOp.or, [14, 21]⟩, ⟨GateOp.or, [1, 18]⟩,
    ⟨GateOp.or, [16, 17]⟩, ⟨GateOp.and, [23, 24]⟩, ⟨GateOp.or, [19, 25]⟩, ⟨GateOp.or, [6, 26]⟩,
    ⟨GateOp.and, [22, 27]⟩, ⟨GateOp.or, [11, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59960663919 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_79942

theorem PEqualNP.Outside.L_meta_79942 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59960663919 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_79942.main_aux
