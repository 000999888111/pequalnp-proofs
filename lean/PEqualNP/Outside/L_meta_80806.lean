import PEqualNP.Defs

/- The check that a circuit has only AND and OR gates of at most two inputs (monoTwoB and its soundness) follows the merged file PEqualNP/Outside/L_meta_17170.lean. The circuit was found by SAT search over two-level circuits. -/
namespace PEqualNP.Outside.L_meta_80806_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def C_ : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 11]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [0, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [8, 13]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [11, 15]⟩, ⟨.or, [1, 19]⟩, ⟨.or, [4, 21]⟩, ⟨.or, [1, 22]⟩, ⟨.or, [0, 22]⟩, ⟨.or, [12, 26]⟩, ⟨.and, [6, 12]⟩, ⟨.and, [26, 10]⟩, ⟨.and, [25, 24]⟩, ⟨.and, [16, 20]⟩, ⟨.and, [27, 23]⟩, ⟨.or, [28, 29]⟩, ⟨.or, [33, 30]⟩, ⟨.or, [34, 31]⟩, ⟨.or, [35, 32]⟩], 36⟩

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
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8182164151 (6 * i.val + j.val)) C :=
  ⟨C_, monoTwoB_sound C_ (by decide +kernel), back, by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_80806_aux

theorem PEqualNP.Outside.L_meta_80806 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8182164151 (6 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_80806_aux.main
