import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64884

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [5, 10]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [5, 13]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.or, [14, 16]⟩,
    ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.or, [11, 15]⟩, ⟨GateOp.or, [7, 19]⟩, ⟨GateOp.or, [18, 20]⟩,
    ⟨GateOp.and, [17, 21]⟩], 22⟩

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
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331878 (5 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_64884

theorem PEqualNP.Outside.L_meta_64884 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331878 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_64884.main_aux
