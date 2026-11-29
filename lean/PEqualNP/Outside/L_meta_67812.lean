import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67812_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [14, 6]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [21, 5]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [22, 23]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [25, 9]⟩, ⟨.and, [2, 26]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [19, 9]⟩, ⟨.and, [28, 29]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [31, 17]⟩, ⟨.or, [32, 20]⟩, ⟨.or, [33, 24]⟩, ⟨.or, [34, 27]⟩, ⟨.or, [35, 30]⟩], 36⟩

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
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47698997174 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67812_aux

theorem PEqualNP.Outside.L_meta_67812 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47698997174 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67812_aux.main
