import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66696

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def wit : Circuit :=
  ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 13]⟩,
    ⟨GateOp.or, [1, 14]⟩, ⟨GateOp.or, [9, 16]⟩, ⟨GateOp.or, [4, 15]⟩, ⟨GateOp.or, [0, 2]⟩,
    ⟨GateOp.or, [0, 15]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [7, 12]⟩, ⟨GateOp.or, [17, 21]⟩,
    ⟨GateOp.and, [18, 22]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [20, 23]⟩, ⟨GateOp.or, [24, 25]⟩,
    ⟨GateOp.or, [19, 27]⟩, ⟨GateOp.or, [16, 28]⟩, ⟨GateOp.and, [3, 8]⟩, ⟨GateOp.or, [24, 30]⟩,
    ⟨GateOp.or, [26, 31]⟩, ⟨GateOp.or, [5, 32]⟩, ⟨GateOp.and, [29, 33]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65560246812 (6 * i.val + j.val)) C :=
  ⟨wit, monoTwoB_sound wit (by decide +kernel),
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack; decide +kernel,
    by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66696

theorem PEqualNP.Outside.L_meta_66696 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65560246812 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66696.main_aux
