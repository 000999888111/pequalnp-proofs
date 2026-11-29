import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66598_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [11, 16]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [17, 20]⟩, ⟨.and, [16, 18]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [6, 21]⟩, ⟨.and, [12, 19]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 27]⟩, ⟨.or, [28, 29]⟩], 30⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53569082881 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66598_aux

theorem PEqualNP.Outside.L_meta_66598 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53569082881 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66598_aux.main
