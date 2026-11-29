import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67898_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [7, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [5, 13]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [8, 18]⟩, ⟨.and, [19, 14]⟩, ⟨.or, [18, 15]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [16, 22]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [15, 11]⟩, ⟨.or, [21, 4]⟩, ⟨.and, [23, 17]⟩, ⟨.or, [24, 2]⟩, ⟨.or, [25, 28]⟩, ⟨.or, [26, 13]⟩, ⟨.and, [30, 29]⟩, ⟨.or, [27, 31]⟩], 32⟩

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
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10493672291 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67898_aux

theorem PEqualNP.Outside.L_meta_67898 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 23 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10493672291 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67898_aux.main
