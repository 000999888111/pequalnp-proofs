import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70998_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [2, 16]⟩, ⟨.or, [12, 3]⟩, ⟨.or, [18, 4]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [22, 21]⟩], 23⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 596458999 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70998_aux

theorem PEqualNP.Outside.L_meta_70998 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 596458999 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70998_aux.main
