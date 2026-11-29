import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73287_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [5, 16]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [18, 21]⟩, ⟨.or, [19, 22]⟩], 23⟩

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

end PEqualNP.Outside.L_meta_73287_aux

theorem PEqualNP.Outside.L_meta_73287 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24622441 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73287_aux.C, PEqualNP.Outside.L_meta_73287_aux.basisC, PEqualNP.Outside.L_meta_73287_aux.rbC, by decide, by decide +kernel⟩
