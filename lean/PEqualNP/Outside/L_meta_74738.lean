import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74738_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [2, 9]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [5, 15]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [18, 16]⟩], 19⟩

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

end PEqualNP.Outside.L_meta_74738_aux

theorem PEqualNP.Outside.L_meta_74738 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983713 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74738_aux.C, PEqualNP.Outside.L_meta_74738_aux.basisC, PEqualNP.Outside.L_meta_74738_aux.rbC, by decide, by decide +kernel⟩
