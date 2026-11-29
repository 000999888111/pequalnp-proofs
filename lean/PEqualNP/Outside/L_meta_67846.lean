import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67846_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [5, 11]⟩, ⟨.or, [12, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [16, 6]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [18, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [17, 13]⟩, ⟨.and, [21, 20]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [23, 24]⟩, ⟨.or, [25, 22]⟩, ⟨.or, [3, 15]⟩, ⟨.and, [27, 28]⟩, ⟨.or, [29, 26]⟩], 30⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24542076067 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67846_aux

theorem PEqualNP.Outside.L_meta_67846 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24542076067 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67846_aux.main
