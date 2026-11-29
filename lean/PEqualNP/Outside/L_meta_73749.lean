import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73749_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [6, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [15, 1]⟩, ⟨.or, [6, 8]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [21, 17]⟩, ⟨.or, [22, 5]⟩, ⟨.or, [23, 20]⟩], 24⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624485 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73749_aux

theorem PEqualNP.Outside.L_meta_73749 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624485 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73749_aux.main
