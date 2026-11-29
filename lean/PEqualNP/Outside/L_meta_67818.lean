import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67818_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [5, 21]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [23, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [25, 11]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 27]⟩, ⟨.or, [31, 1]⟩], 32⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40754946006 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67818_aux

theorem PEqualNP.Outside.L_meta_67818 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 40754946006 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67818_aux.main
