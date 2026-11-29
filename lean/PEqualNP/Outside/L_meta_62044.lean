import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62044_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [21, 22]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [24, 9]⟩, ⟨.and, [0, 25]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [27, 17]⟩, ⟨.or, [28, 20]⟩, ⟨.or, [29, 23]⟩, ⟨.or, [30, 26]⟩], 31⟩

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
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53329739915 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_62044_aux

theorem PEqualNP.Outside.L_meta_62044 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 53329739915 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_62044_aux.main
