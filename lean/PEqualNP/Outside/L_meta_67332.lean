import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67332_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [11, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 15]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [17, 0]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [19, 12]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [21, 7]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [20, 24]⟩], 25⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14126818152 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67332_aux

theorem PEqualNP.Outside.L_meta_67332 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 14126818152 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67332_aux.main
