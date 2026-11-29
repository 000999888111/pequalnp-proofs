import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_76281_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [10, 4]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [15, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [9, 16]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [20, 14]⟩, ⟨.or, [17, 19]⟩, ⟨.or, [22, 21]⟩, ⟨.or, [12, 18]⟩, ⟨.and, [24, 23]⟩], 25⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76281_aux

theorem PEqualNP.Outside.L_meta_76281 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 688348853 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76281_aux.main
