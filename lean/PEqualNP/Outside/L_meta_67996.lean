import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67996_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [23, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [25, 8]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 24]⟩, ⟨.or, [29, 26]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34273286162 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67996_aux

theorem PEqualNP.Outside.L_meta_67996 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 34273286162 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67996_aux.main
