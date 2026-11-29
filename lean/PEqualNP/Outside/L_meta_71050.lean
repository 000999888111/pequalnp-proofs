import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71050_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [5, 11]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [14, 7]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [6, 10]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [19, 4]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [21, 11]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [12, 13]⟩, ⟨.or, [24, 15]⟩, ⟨.or, [25, 18]⟩, ⟨.or, [26, 23]⟩], 27⟩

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
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35332108347 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71050_aux

theorem PEqualNP.Outside.L_meta_71050 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 35332108347 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71050_aux.main
