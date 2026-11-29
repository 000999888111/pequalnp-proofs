import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72795_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [18, 7]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [0, 20]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [22, 21]⟩], 23⟩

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
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20564527 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72795_aux

theorem PEqualNP.Outside.L_meta_72795 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20564527 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72795_aux.main
