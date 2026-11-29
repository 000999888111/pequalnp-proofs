import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66656_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [17, 18]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [20, 11]⟩, ⟨.and, [4, 21]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [2, 23]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [26, 11]⟩, ⟨.and, [25, 27]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [20, 10]⟩, ⟨.and, [29, 30]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [32, 19]⟩, ⟨.or, [33, 22]⟩, ⟨.or, [34, 24]⟩, ⟨.or, [35, 28]⟩, ⟨.or, [36, 31]⟩], 37⟩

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
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7429580793 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_66656_aux

theorem PEqualNP.Outside.L_meta_66656 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7429580793 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_66656_aux.main
