import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67286_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [0, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [19, 3]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [23, 3]⟩, ⟨.or, [24, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [25, 26]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 22]⟩, ⟨.or, [30, 27]⟩], 31⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60227471207 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67286_aux

theorem PEqualNP.Outside.L_meta_67286 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 60227471207 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67286_aux.main
