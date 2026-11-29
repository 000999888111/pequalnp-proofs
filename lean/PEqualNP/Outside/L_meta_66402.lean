import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66402_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [1, 12]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [12, 16]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [10, 15]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [19, 22]⟩, ⟨.or, [20, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

def monoGate (g : Gate) : Bool :=
  (match g.op with | .and | .or => true | _ => false) && decide (g.inputs.length ≤ 2)

theorem mono_sound (g : Gate) (h : monoGate g = true) :
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  simp only [monoGate, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  cases ho : g.op <;> simp [ho] at h ⊢

theorem basisC : Monotone2 C := by
  have h : C.gates.all monoGate = true := by decide +kernel
  intro g hg
  exact mono_sound g (List.all_eq_true.mp h g hg)

def rbB : Bool :=
  (List.range C.gates.length).all fun j =>
    (PEqualNP.MetaComplexity.NestedCover.gateAt C j).inputs.all fun i => decide (i < 12 + j)

theorem rbC : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C := by
  have h : rbB = true := by decide +kernel
  intro j hj i hi
  have h1 := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa using List.all_eq_true.mp h1 i hi

end PEqualNP.Outside.L_meta_66402_aux

theorem PEqualNP.Outside.L_meta_66402 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 25073943560 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_66402_aux.C, PEqualNP.Outside.L_meta_66402_aux.basisC, PEqualNP.Outside.L_meta_66402_aux.rbC, by decide, by decide +kernel⟩
