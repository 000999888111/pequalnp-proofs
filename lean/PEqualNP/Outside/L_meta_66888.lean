import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66888

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 6]⟩, ⟨GateOp.or, [0, 3]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.and, [7, 15]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [2, 20]⟩, ⟨GateOp.and, [14, 21]⟩, ⟨GateOp.or, [10, 17]⟩,
    ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [12, 24]⟩, ⟨GateOp.and, [18, 21]⟩, ⟨GateOp.or, [19, 26]⟩,
    ⟨GateOp.or, [22, 27]⟩, ⟨GateOp.or, [4, 28]⟩, ⟨GateOp.or, [23, 29]⟩, ⟨GateOp.or, [25, 26]⟩,
    ⟨GateOp.or, [20, 28]⟩, ⟨GateOp.or, [31, 32]⟩, ⟨GateOp.and, [30, 33]⟩], 34⟩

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
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18487095099 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66888

theorem PEqualNP.Outside.L_meta_66888 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18487095099 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66888.main_aux
