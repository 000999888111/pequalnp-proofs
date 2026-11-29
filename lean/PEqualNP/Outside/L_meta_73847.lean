import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73847_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [3, 20]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 19]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 21]⟩, ⟨.or, [27, 24]⟩], 28⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955239 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73847_aux

theorem PEqualNP.Outside.L_meta_73847 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955239 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73847_aux.main
