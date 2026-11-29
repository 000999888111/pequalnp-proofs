import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67302_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [3, 10]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 3]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [23, 24]⟩, ⟨.or, [12, 16]⟩, ⟨.or, [26, 19]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩], 29⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14534469993 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67302_aux

theorem PEqualNP.Outside.L_meta_67302 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14534469993 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67302_aux.main
