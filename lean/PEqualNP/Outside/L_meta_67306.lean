import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67306_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [21, 9]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 20]⟩], 24⟩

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
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61386427976 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67306_aux

theorem PEqualNP.Outside.L_meta_67306 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 61386427976 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67306_aux.main
