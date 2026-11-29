import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73837_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [8, 9]⟩, ⟨.and, [4, 10]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [15, 5]⟩, ⟨.or, [19, 8]⟩, ⟨.and, [18, 20]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [22, 17]⟩, ⟨.or, [23, 21]⟩], 24⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73837_aux

theorem PEqualNP.Outside.L_meta_73837 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26953199 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73837_aux.main
