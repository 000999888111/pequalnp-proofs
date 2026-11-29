import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63662_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [14, 15]⟩, ⟨.and, [12, 17]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [18, 21]⟩], 22⟩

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
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16134503 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), by decide, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_63662_aux

theorem PEqualNP.Outside.L_meta_63662 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16134503 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_63662_aux.main
