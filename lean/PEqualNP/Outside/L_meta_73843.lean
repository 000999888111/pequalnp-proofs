import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73843_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 9]⟩, ⟨.and, [3, 22]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [24, 16]⟩, ⟨.or, [25, 20]⟩, ⟨.or, [26, 23]⟩], 27⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955235 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73843_aux

theorem PEqualNP.Outside.L_meta_73843 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955235 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73843_aux.main
