import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80520

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [12, 14]⟩,
    ⟨GateOp.and, [0, 13]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.or, [1, 14]⟩,
    ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.or, [8, 17]⟩, ⟨GateOp.or, [16, 20]⟩, ⟨GateOp.and, [18, 19]⟩,
    ⟨GateOp.or, [5, 23]⟩, ⟨GateOp.or, [10, 24]⟩, ⟨GateOp.or, [2, 21]⟩, ⟨GateOp.or, [22, 25]⟩,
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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80520

theorem PEqualNP.Outside.L_meta_80520 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15985091105 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80520.main_aux
