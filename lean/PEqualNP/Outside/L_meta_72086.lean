import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_72086_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [5, 6]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [6, 14]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [1, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [20, 23]⟩], 24⟩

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

end PEqualNP.Outside.L_meta_72086_aux

theorem PEqualNP.Outside.L_meta_72086 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21609891 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_72086_aux.C, PEqualNP.Outside.L_meta_72086_aux.basisC, PEqualNP.Outside.L_meta_72086_aux.rbC, by decide, by decide +kernel⟩
