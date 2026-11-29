import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71064_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [3, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [23, 7]⟩, ⟨.or, [24, 18]⟩, ⟨.or, [25, 22]⟩], 26⟩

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
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3132927218 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71064_aux

theorem PEqualNP.Outside.L_meta_71064 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3132927218 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71064_aux.main
