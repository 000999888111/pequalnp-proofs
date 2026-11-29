import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67900_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [20, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [25, 8]⟩, ⟨.or, [26, 9]⟩, ⟨.and, [24, 27]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 28]⟩], 32⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54014086105 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67900_aux

theorem PEqualNP.Outside.L_meta_67900 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54014086105 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67900_aux.main
