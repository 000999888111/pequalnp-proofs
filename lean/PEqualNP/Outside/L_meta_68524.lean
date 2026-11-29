import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68524_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [5, 18]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [7, 21]⟩, ⟨.and, [8, 22]⟩, ⟨.and, [9, 20]⟩, ⟨.and, [10, 19]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [23, 29]⟩, ⟨.or, [28, 30]⟩, ⟨.or, [26, 31]⟩, ⟨.or, [27, 32]⟩], 33⟩

def monoTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem monoTwoB_sound (C : Circuit) (h : monoTwoB C = true) : Monotone2 C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65756949408 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68524_aux

theorem PEqualNP.Outside.L_meta_68524 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 65756949408 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68524_aux.main
