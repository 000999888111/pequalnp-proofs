import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67728_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 11]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [18, 8]⟩, ⟨.and, [10, 16]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [23, 6]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 24]⟩], 27⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27198411491 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67728_aux

theorem PEqualNP.Outside.L_meta_67728 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 27198411491 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67728_aux.main
