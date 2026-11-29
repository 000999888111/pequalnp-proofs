import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74431_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [16, 4]⟩, ⟨.and, [17, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [21, 4]⟩], 22⟩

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
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006755 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_74431_aux

theorem PEqualNP.Outside.L_meta_74431 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33006755 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_74431_aux.main
