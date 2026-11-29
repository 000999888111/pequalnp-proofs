import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80404

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.and, [11, 13]⟩,
    ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [3, 12]⟩, ⟨GateOp.or, [4, 18]⟩,
    ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.or, [7, 18]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [19, 20]⟩,
    ⟨GateOp.or, [0, 16]⟩, ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [21, 24]⟩, ⟨GateOp.and, [22, 26]⟩,
    ⟨GateOp.or, [23, 25]⟩, ⟨GateOp.or, [27, 28]⟩], 29⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42217941033 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80404

theorem PEqualNP.Outside.L_meta_80404 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 42217941033 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80404.main_aux
