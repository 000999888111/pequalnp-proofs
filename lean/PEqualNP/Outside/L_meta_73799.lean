import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73799_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [12, 3]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [12, 2]⟩, ⟨.and, [15, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [17, 4]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [20, 16]⟩, ⟨.or, [21, 19]⟩, ⟨.or, [22, 5]⟩], 23⟩

def okB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem okB_sound (C : Circuit) (h : okB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922471 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73799_aux

theorem PEqualNP.Outside.L_meta_73799 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26922471 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73799_aux.main
