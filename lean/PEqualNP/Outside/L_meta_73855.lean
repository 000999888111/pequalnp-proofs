import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73855

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 12]⟩,
    ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [11, 13]⟩, ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.and, [7, 16]⟩, ⟨GateOp.or, [4, 14]⟩,
    ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [6, 22]⟩, ⟨GateOp.and, [19, 21]⟩, ⟨GateOp.and, [15, 23]⟩,
    ⟨GateOp.or, [24, 25]⟩], 26⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690022 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73855

theorem PEqualNP.Outside.L_meta_73855 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24690022 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73855.main_aux
