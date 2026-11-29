import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62154_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [9, 10]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 14]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [9, 17]⟩, ⟨.and, [0, 12]⟩, ⟨.and, [1, 16]⟩, ⟨.and, [2, 18]⟩, ⟨.and, [3, 19]⟩, ⟨.and, [4, 10]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [22, 26]⟩, ⟨.or, [23, 27]⟩, ⟨.or, [24, 28]⟩, ⟨.or, [25, 29]⟩], 30⟩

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

end PEqualNP.Outside.L_meta_62154_aux

theorem PEqualNP.Outside.L_meta_62154 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 15315981784 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62154_aux.C, PEqualNP.Outside.L_meta_62154_aux.basisC, PEqualNP.Outside.L_meta_62154_aux.rbC, by decide, by decide +kernel⟩
