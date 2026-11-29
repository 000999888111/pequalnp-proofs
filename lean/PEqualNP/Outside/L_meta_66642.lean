import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66642_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [20, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [22, 6]⟩, ⟨.or, [25, 7]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [24, 27]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [29, 19]⟩, ⟨.or, [30, 23]⟩, ⟨.or, [31, 28]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31061424469 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66642_aux

theorem PEqualNP.Outside.L_meta_66642 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 31061424469 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66642_aux.main
