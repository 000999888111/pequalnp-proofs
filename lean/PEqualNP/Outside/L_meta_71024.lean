import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71024_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.and, [12, 8]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [0, 14]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [20, 21]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [23, 11]⟩, ⟨.and, [4, 24]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [26, 18]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 25]⟩], 29⟩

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
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24212742939 (6 * i.val + j.val)) C :=
  ⟨C_, okB_sound C_ (by decide +kernel), by decide +kernel, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_71024_aux

theorem PEqualNP.Outside.L_meta_71024 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 24212742939 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_71024_aux.main
