import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71030_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [15, 16]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [12, 1]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [14, 17]⟩, ⟨.or, [24, 20]⟩, ⟨.or, [25, 23]⟩], 26⟩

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
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71030_aux

theorem PEqualNP.Outside.L_meta_71030 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71030_aux.main
