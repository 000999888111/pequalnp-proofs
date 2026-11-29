import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68090

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 10]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.and, [1, 14]⟩,
    ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [7, 12]⟩,
    ⟨GateOp.and, [5, 7]⟩, ⟨GateOp.and, [18, 19]⟩, ⟨GateOp.or, [13, 17]⟩, ⟨GateOp.or, [15, 21]⟩,
    ⟨GateOp.and, [16, 22]⟩, ⟨GateOp.or, [23, 24]⟩, ⟨GateOp.or, [20, 25]⟩], 26⟩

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
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2685871633 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68090

theorem PEqualNP.Outside.L_meta_68090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 2685871633 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68090.main_aux
