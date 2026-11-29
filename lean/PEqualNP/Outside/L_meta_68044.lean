import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68044_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [1, 7]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [19, 11]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [22, 18]⟩, ⟨.or, [23, 21]⟩], 24⟩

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
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15146721408 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68044_aux

theorem PEqualNP.Outside.L_meta_68044 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15146721408 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68044_aux.main
