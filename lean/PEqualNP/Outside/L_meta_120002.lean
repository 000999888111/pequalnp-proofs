import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120002_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C_ : Circuit := ⟨[⟨.or, [3, 9]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [5, 11]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [6, 13]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [16, 17]⟩], 18⟩

def fanInTwoB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanInTwoB_sound (C : Circuit) (h : fanInTwoB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

def readsBackB (C : Circuit) : Bool :=
  (List.range C.gates.length).all fun j => (NestedCover.gateAt C j).inputs.all fun i => decide (i < 10 + j)

theorem readsBackB_sound (C : Circuit) (h : readsBackB C = true) : NestedCover.ReadsBack 10 C := by
  intro j hj i hi
  have h1 := List.all_eq_true.1 h j (List.mem_range.2 hj)
  have h2 := List.all_eq_true.1 h1 i hi
  exact of_decide_eq_true h2

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem ex_main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163943 (5 * i.val + j.val)) C :=
  ⟨C_, fanInTwoB_sound C_ (by decide +kernel), readsBackB_sound C_ (by decide +kernel), by decide +kernel, by decide +kernel⟩

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163943 (5 * i.val + j.val)) C :=
  ex_main

end PEqualNP.Outside.L_meta_120002_aux

theorem PEqualNP.Outside.L_meta_120002 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧ C.size ≤ 10 ∧ PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163943 (5 * i.val + j.val)) C :=
  PEqualNP.Outside.L_meta_120002_aux.main
