import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73417_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [1, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [13, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [19, 12]⟩, ⟨.or, [20, 14]⟩, ⟨.or, [21, 18]⟩], 22⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616067 (5 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_73417_aux

theorem PEqualNP.Outside.L_meta_73417 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616067 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_73417_aux.main
