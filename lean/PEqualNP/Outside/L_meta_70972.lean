import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70972_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [0, 20]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [28, 19]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 24]⟩, ⟨.or, [31, 27]⟩], 32⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70972_aux

theorem PEqualNP.Outside.L_meta_70972 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5340740645 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70972_aux.main
