import PEqualNP.Defs

/- The check that a circuit has only AND and OR gates of at most two inputs (monoTwoB and its soundness) follows the merged file PEqualNP/Outside/L_meta_17170.lean. The circuit was found by SAT search over two-level circuits. -/
namespace PEqualNP.Outside.L_meta_72885_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [4, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [7, 16]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [14, 3]⟩, ⟨.and, [15, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [22, 19]⟩, ⟨.or, [23, 20]⟩, ⟨.or, [24, 21]⟩], 25⟩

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

theorem back : NestedCover.ReadsBack 10 C_ := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609861 (5 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), back, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_72885_aux

theorem PEqualNP.Outside.L_meta_72885 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609861 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_72885_aux.main
