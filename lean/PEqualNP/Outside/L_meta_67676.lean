import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67676_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [17, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [22, 11]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [25, 9]⟩, ⟨.or, [26, 10]⟩, ⟨.and, [2, 27]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [29, 20]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 28]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59000598972 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67676_aux

theorem PEqualNP.Outside.L_meta_67676 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 59000598972 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67676_aux.main
