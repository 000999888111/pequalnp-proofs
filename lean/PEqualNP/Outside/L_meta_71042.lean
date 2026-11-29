import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71042_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 16]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [21, 4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [23, 10]⟩, ⟨.and, [22, 24]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [26, 17]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 25]⟩], 29⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17680966037 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71042_aux

theorem PEqualNP.Outside.L_meta_71042 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 17680966037 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71042_aux.main
