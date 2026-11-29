import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68468

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [7, 11]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [7, 10]⟩,
    ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [6, 15]⟩,
    ⟨GateOp.or, [9, 17]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.or, [18, 20]⟩, ⟨GateOp.or, [14, 21]⟩,
    ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [10, 24]⟩, ⟨GateOp.and, [5, 19]⟩, ⟨GateOp.and, [22, 23]⟩,
    ⟨GateOp.and, [14, 25]⟩, ⟨GateOp.or, [26, 28]⟩, ⟨GateOp.or, [16, 29]⟩, ⟨GateOp.or, [27, 30]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29766043778 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68468

theorem PEqualNP.Outside.L_meta_68468 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 29766043778 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68468.main_aux
