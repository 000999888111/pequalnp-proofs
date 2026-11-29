import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67938_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [7, 2]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [15, 17]⟩, ⟨.or, [19, 23]⟩, ⟨.or, [18, 22]⟩, ⟨.or, [21, 13]⟩, ⟨.or, [25, 9]⟩, ⟨.and, [26, 24]⟩, ⟨.or, [27, 28]⟩], 29⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43405774524 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67938_aux

theorem PEqualNP.Outside.L_meta_67938 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 43405774524 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67938_aux.main
