import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74779_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [5, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 13]⟩, ⟨.and, [2, 14]⟩, ⟨.and, [3, 16]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

def fanGate (g : Gate) : Bool :=
  (match g.op with | .and | .or | .not => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem fan_sound (g : Gate) (h : fanGate g = true) :
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp only [fanGate, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  cases ho : g.op <;> simp [ho] at h ⊢

theorem basisC : FanInTwo C := by
  have h : C.gates.all fanGate = true := by decide +kernel
  intro g hg
  exact fan_sound g (List.all_eq_true.mp h g hg)

def rbB : Bool :=
  (List.range C.gates.length).all fun j =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.all fun i => decide (i < 10 + j)

theorem rbC : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C := by
  have h : rbB = true := by decide +kernel
  intro j hj i hi
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa using List.all_eq_true.mp h1 i hi

end PEqualNP.Outside.L_meta_74779_aux

theorem PEqualNP.Outside.L_meta_74779 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983881 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74779_aux.C, PEqualNP.Outside.L_meta_74779_aux.basisC, PEqualNP.Outside.L_meta_74779_aux.rbC, by decide, by decide +kernel⟩
