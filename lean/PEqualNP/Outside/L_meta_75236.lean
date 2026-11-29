import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75236_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.or, [16, 8]⟩, ⟨.and, [0, 17]⟩, ⟨.or, [12, 14]⟩, ⟨.or, [19, 18]⟩, ⟨.or, [20, 4]⟩], 21⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33146415 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_75236_aux

theorem PEqualNP.Outside.L_meta_75236 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33146415 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_75236_aux.main
