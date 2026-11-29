import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67688_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [12, 10]⟩, ⟨.and, [2, 13]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [15, 17]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [21, 10]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [12, 21]⟩, ⟨.or, [25, 9]⟩, ⟨.and, [24, 26]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 27]⟩, ⟨.or, [30, 5]⟩], 31⟩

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
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68492803535 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67688_aux

theorem PEqualNP.Outside.L_meta_67688 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 68492803535 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67688_aux.main
