import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68216_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [1, 17]⟩, ⟨.or, [4, 13]⟩, ⟨.and, [6, 16]⟩, ⟨.and, [7, 20]⟩, ⟨.and, [8, 19]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [22, 23]⟩, ⟨.or, [21, 25]⟩, ⟨.or, [26, 28]⟩, ⟨.or, [24, 29]⟩, ⟨.or, [27, 30]⟩], 31⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28030049067 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68216_aux

theorem PEqualNP.Outside.L_meta_68216 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 28030049067 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_68216_aux.main
