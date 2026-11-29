import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73755_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 21]⟩], 24⟩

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
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939435 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73755_aux

theorem PEqualNP.Outside.L_meta_73755 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 25939435 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73755_aux.main
