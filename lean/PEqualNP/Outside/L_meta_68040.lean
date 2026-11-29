import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68040_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [11, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [2, 16]⟩, ⟨.or, [0, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [14, 18]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [12, 21]⟩, ⟨.and, [5, 19]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [24, 23]⟩, ⟨.and, [17, 15]⟩, ⟨.or, [25, 26]⟩, ⟨.or, [27, 28]⟩], 29⟩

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

theorem reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C_ := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), reads, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_68040_aux

theorem PEqualNP.Outside.L_meta_68040 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 18 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12425954474 (6 * i.val + j.val)) C) := by
  exact PEqualNP.Outside.L_meta_68040_aux.main
