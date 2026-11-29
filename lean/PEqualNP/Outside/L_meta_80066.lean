import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_80066

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.and, [3, 6]⟩, ⟨GateOp.or, [13, 14]⟩,
    ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.or, [3, 17]⟩, ⟨GateOp.and, [15, 18]⟩,
    ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.or, [11, 16]⟩, ⟨GateOp.or, [4, 21]⟩, ⟨GateOp.or, [15, 20]⟩,
    ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [22, 24]⟩, ⟨GateOp.or, [15, 25]⟩, ⟨GateOp.or, [15, 21]⟩,
    ⟨GateOp.and, [23, 27]⟩, ⟨GateOp.or, [2, 25]⟩, ⟨GateOp.or, [12, 28]⟩, ⟨GateOp.and, [26, 29]⟩,
    ⟨GateOp.or, [17, 30]⟩, ⟨GateOp.and, [31, 32]⟩], 33⟩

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
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50802748923 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80066

theorem PEqualNP.Outside.L_meta_80066 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50802748923 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80066.main_aux
