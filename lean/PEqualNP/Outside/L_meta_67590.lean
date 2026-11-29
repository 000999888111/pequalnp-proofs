import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67590_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [7, 10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [4, 13]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [19, 20]⟩, ⟨.and, [2, 7]⟩, ⟨.or, [15, 0]⟩, ⟨.or, [23, 1]⟩, ⟨.and, [24, 11]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [26, 27]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [29, 21]⟩, ⟨.or, [30, 22]⟩, ⟨.or, [31, 25]⟩, ⟨.or, [32, 28]⟩], 33⟩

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
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34150821162 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67590_aux

theorem PEqualNP.Outside.L_meta_67590 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34150821162 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67590_aux.main
