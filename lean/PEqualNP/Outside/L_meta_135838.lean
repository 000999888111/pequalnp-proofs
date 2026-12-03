import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135838

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Witness and monotonicity check from lean/PEqualNP/Outside/L_meta_76420.lean
-- at 63677b5b3df540f0795d6b6553d230b6c09d5df7; count the actual gates at the tighter bound.
def wit : Circuit :=
  ⟨[⟨.or, [6, 10]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 12]⟩,
    ⟨.or, [14, 15]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [14, 15]⟩, ⟨.or, [6, 7]⟩,
    ⟨.or, [3, 8]⟩, ⟨.or, [0, 20]⟩, ⟨.and, [16, 21]⟩, ⟨.and, [5, 21]⟩,
    ⟨.or, [18, 23]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [3, 25]⟩, ⟨.or, [17, 22]⟩,
    ⟨.and, [19, 26]⟩, ⟨.or, [24, 27]⟩, ⟨.or, [13, 28]⟩, ⟨.or, [29, 30]⟩], 31⟩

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

end PEqualNP.Outside.L_meta_135838

theorem PEqualNP.Outside.L_meta_135838 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5577210073 (6 * i.val + j.val)) C) := by
  refine ⟨L_meta_135838.wit, L_meta_135838.monoTwoB_sound _ (by decide +kernel), ?_, ?_, ?_⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide
  · decide +kernel
