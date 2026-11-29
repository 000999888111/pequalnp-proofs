import PEqualNP.Defs

/- The check that a circuit has only AND and OR gates of at most two inputs (monoTwoB and its soundness) follows the merged file PEqualNP/Outside/L_meta_17170.lean. The circuit was found by SAT search over two-level circuits. -/
namespace PEqualNP.Outside.L_meta_76168_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [2, 10]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.or, [6, 16]⟩, ⟨.or, [7, 19]⟩, ⟨.or, [8, 20]⟩, ⟨.or, [5, 22]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [23, 18]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [28, 26]⟩, ⟨.or, [29, 27]⟩], 30⟩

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

theorem back : NestedCover.ReadsBack 12 C_ := by
  unfold NestedCover.ReadsBack
  decide +kernel

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54583244936 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), back, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_76168_aux

theorem PEqualNP.Outside.L_meta_76168 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 54583244936 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_76168_aux.main
