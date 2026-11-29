import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71062

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [10, 11]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [5, 13]⟩,
    ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 14]⟩, ⟨GateOp.and, [1, 8]⟩,
    ⟨GateOp.and, [14, 16]⟩, ⟨GateOp.or, [10, 19]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [1, 21]⟩,
    ⟨GateOp.or, [20, 22]⟩, ⟨GateOp.or, [17, 24]⟩, ⟨GateOp.or, [15, 23]⟩, ⟨GateOp.or, [23, 25]⟩,
    ⟨GateOp.or, [18, 26]⟩, ⟨GateOp.and, [27, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71062

theorem PEqualNP.Outside.L_meta_71062 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3469223224 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71062.main_aux
