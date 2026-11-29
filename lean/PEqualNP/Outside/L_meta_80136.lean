import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80136

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [0, 5]⟩, ⟨GateOp.or, [2, 8]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.and, [7, 12]⟩,
    ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [10, 13]⟩,
    ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [17, 20]⟩, ⟨GateOp.and, [17, 19]⟩, ⟨GateOp.or, [19, 20]⟩,
    ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [18, 23]⟩, ⟨GateOp.or, [4, 22]⟩, ⟨GateOp.or, [21, 24]⟩,
    ⟨GateOp.or, [15, 25]⟩, ⟨GateOp.or, [6, 26]⟩, ⟨GateOp.or, [14, 29]⟩, ⟨GateOp.and, [27, 30]⟩,
    ⟨GateOp.or, [28, 31]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25450287222 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80136

theorem PEqualNP.Outside.L_meta_80136 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25450287222 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80136.main_aux
