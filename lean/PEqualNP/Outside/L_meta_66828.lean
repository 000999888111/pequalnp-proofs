import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66828_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 11]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 12]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [9, 13]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [15, 19]⟩, ⟨.or, [6, 14]⟩, ⟨.or, [13, 20]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [17, 18]⟩, ⟨.and, [22, 24]⟩, ⟨.and, [19, 21]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [27, 30]⟩, ⟨.or, [29, 31]⟩], 32⟩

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

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40287979223 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66828_aux

theorem PEqualNP.Outside.L_meta_66828 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40287979223 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66828_aux.main
