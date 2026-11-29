import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67958

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.and, [1, 8]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.or, [1, 6]⟩,
    ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [3, 16]⟩, ⟨GateOp.and, [2, 16]⟩, ⟨GateOp.or, [12, 17]⟩,
    ⟨GateOp.and, [2, 11]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [13, 20]⟩, ⟨GateOp.or, [14, 21]⟩,
    ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [5, 18]⟩, ⟨GateOp.or, [19, 23]⟩, ⟨GateOp.or, [24, 25]⟩,
    ⟨GateOp.or, [15, 27]⟩, ⟨GateOp.and, [26, 28]⟩], 29⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45785427881 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67958

theorem PEqualNP.Outside.L_meta_67958 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 45785427881 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67958.main_aux
