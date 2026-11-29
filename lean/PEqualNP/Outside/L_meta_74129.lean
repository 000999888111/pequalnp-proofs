import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74129_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [0, 12]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [21, 7]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [24, 16]⟩, ⟨.or, [25, 19]⟩, ⟨.or, [26, 23]⟩], 27⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_74129_aux

theorem PEqualNP.Outside.L_meta_74129 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983786 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_74129_aux.main
