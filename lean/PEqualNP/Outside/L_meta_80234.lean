import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80234

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [4, 8]⟩,
    ⟨GateOp.or, [13, 18]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [3, 9]⟩,
    ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [8, 21]⟩, ⟨GateOp.or, [17, 23]⟩, ⟨GateOp.or, [24, 25]⟩,
    ⟨GateOp.and, [26, 27]⟩, ⟨GateOp.or, [22, 28]⟩, ⟨GateOp.or, [15, 27]⟩, ⟨GateOp.or, [9, 30]⟩,
    ⟨GateOp.and, [29, 31]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26941633646 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80234

theorem PEqualNP.Outside.L_meta_80234 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 26941633646 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80234.main_aux
