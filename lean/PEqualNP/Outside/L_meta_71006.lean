import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71006_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [17, 3]⟩, ⟨.and, [18, 9]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 5]⟩, ⟨.and, [21, 7]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [24, 11]⟩, ⟨.and, [23, 25]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [27, 19]⟩, ⟨.or, [28, 22]⟩, ⟨.or, [29, 26]⟩], 30⟩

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
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67316520138 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71006_aux

theorem PEqualNP.Outside.L_meta_71006 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 67316520138 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71006_aux.main
