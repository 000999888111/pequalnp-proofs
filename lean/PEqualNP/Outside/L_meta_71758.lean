import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71758_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [2, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [13, 0]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [18, 14]⟩, ⟨.or, [19, 17]⟩, ⟨.or, [20, 5]⟩], 21⟩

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
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495587 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71758_aux

theorem PEqualNP.Outside.L_meta_71758 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495587 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71758_aux.main
