import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_68322_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def C : Circuit :=
  ⟨[⟨.or, [9, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [8, 17]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [19, 20]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [19, 22]⟩, ⟨.and, [0, 21]⟩, ⟨.and, [1, 23]⟩, ⟨.and, [2, 13]⟩, ⟨.and, [3, 14]⟩, ⟨.and, [4, 18]⟩, ⟨.and, [5, 16]⟩, ⟨.or, [24, 25]⟩, ⟨.or, [26, 30]⟩, ⟨.or, [27, 31]⟩, ⟨.or, [28, 32]⟩, ⟨.or, [29, 33]⟩], 34⟩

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

end PEqualNP.Outside.L_meta_68322_aux

theorem PEqualNP.Outside.L_meta_68322 :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 26 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 50833051035 (6 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_68322_aux.C, PEqualNP.Outside.L_meta_68322_aux.basisC, PEqualNP.Outside.L_meta_68322_aux.rbC, by decide, by decide +kernel⟩
