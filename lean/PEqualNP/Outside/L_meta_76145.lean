import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76145

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 8]⟩,
    ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.and, [4, 11]⟩, ⟨GateOp.and, [16, 18]⟩, ⟨GateOp.or, [12, 21]⟩, ⟨GateOp.or, [20, 22]⟩,
    ⟨GateOp.or, [2, 19]⟩, ⟨GateOp.and, [17, 24]⟩, ⟨GateOp.or, [23, 25]⟩], 26⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19953681153 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76145

theorem PEqualNP.Outside.L_meta_76145 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 19953681153 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76145.main_aux
