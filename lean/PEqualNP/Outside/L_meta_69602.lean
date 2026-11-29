import PEqualNP.Defs

/- The check that a circuit has only AND and OR gates of at most two inputs (monoTwoB and its soundness) follows the merged file PEqualNP/Outside/L_meta_17170.lean. The circuit was found by SAT search over two-level circuits. -/
namespace PEqualNP.Outside.L_meta_69602_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [0, 16]⟩, ⟨.or, [2, 17]⟩, ⟨.or, [1, 18]⟩, ⟨.and, [10, 18]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 13]⟩, ⟨.and, [11, 14]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [6, 19]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [27, 22]⟩, ⟨.or, [28, 23]⟩, ⟨.or, [29, 24]⟩, ⟨.or, [30, 25]⟩, ⟨.or, [31, 26]⟩], 32⟩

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
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49928425813 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), back, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_69602_aux

theorem PEqualNP.Outside.L_meta_69602 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 49928425813 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_69602_aux.main
