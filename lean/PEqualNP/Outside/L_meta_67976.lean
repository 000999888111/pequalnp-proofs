import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67976_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.and, [1, 6]⟩, ⟨.or, [3, 11]⟩, ⟨.and, [1, 12]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [14, 13]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [16, 2]⟩, ⟨.and, [1, 18]⟩, ⟨.or, [18, 0]⟩, ⟨.or, [20, 15]⟩, ⟨.or, [21, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [17, 9]⟩, ⟨.or, [1, 22]⟩, ⟨.and, [25, 24]⟩, ⟨.or, [19, 25]⟩, ⟨.or, [26, 23]⟩, ⟨.and, [19, 27]⟩, ⟨.or, [30, 29]⟩, ⟨.and, [28, 31]⟩], 32⟩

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
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47840017260 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_67976_aux

theorem PEqualNP.Outside.L_meta_67976 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 47840017260 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_67976_aux.main
