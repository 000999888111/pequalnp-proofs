import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66316_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [23, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [24, 25]⟩, ⟨.or, [24, 17]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 22]⟩, ⟨.or, [32, 26]⟩, ⟨.or, [33, 29]⟩], 34⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57911076675 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66316_aux

theorem PEqualNP.Outside.L_meta_66316 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 57911076675 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66316_aux.main
