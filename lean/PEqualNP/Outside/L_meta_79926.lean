import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_79926

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [4, 9]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [1, 17]⟩, ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [14, 18]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [6, 22]⟩,
    ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.and, [19, 23]⟩, ⟨GateOp.or, [15, 20]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [9, 21]⟩, ⟨GateOp.or, [24, 27]⟩, ⟨GateOp.and, [4, 28]⟩, ⟨GateOp.or, [29, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15003831337 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_79926

theorem PEqualNP.Outside.L_meta_79926 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15003831337 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_79926.main_aux
