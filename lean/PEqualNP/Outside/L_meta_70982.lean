import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70982_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [4, 10]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [17, 15]⟩, ⟨.or, [16, 3]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [18, 21]⟩, ⟨.and, [19, 12]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [23, 24]⟩], 25⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39229438976 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_70982_aux

theorem PEqualNP.Outside.L_meta_70982 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 39229438976 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_70982_aux.main
