import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65768_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩,
    ⟨GateOp.and, [0, 10]⟩,
    ⟨GateOp.or, [5, 6]⟩,
    ⟨GateOp.or, [12, 7]⟩,
    ⟨GateOp.and, [1, 13]⟩,
    ⟨GateOp.or, [10, 8]⟩,
    ⟨GateOp.and, [2, 15]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.or, [17, 8]⟩,
    ⟨GateOp.and, [3, 18]⟩,
    ⟨GateOp.or, [12, 9]⟩,
    ⟨GateOp.and, [4, 20]⟩,
    ⟨GateOp.or, [11, 14]⟩,
    ⟨GateOp.or, [22, 16]⟩,
    ⟨GateOp.or, [23, 19]⟩,
    ⟨GateOp.or, [24, 21]⟩], 25⟩

def gateOK : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

theorem enabled (op : GateOp) (h : gateOK op = true) :
    op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
  cases op <;> simp_all [gateOK]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem works : Monotone2 circuit ∧ NestedCover.ReadsBack 10 circuit := by
  have legal : circuit.gates.all (fun g =>
      gateOK g.op && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  have earlier : ∀ j : Fin circuit.gates.length,
      (NestedCover.gateAt circuit j.val).inputs.all (fun i => decide (i < 10+j.val)) = true := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp legal g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨enabled g.op h.1, h.2⟩
  · intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (earlier ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_65768_aux

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_65768 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20395237 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_65768_aux.circuit, PEqualNP.Outside.L_meta_65768_aux.works.1,
    PEqualNP.Outside.L_meta_65768_aux.works.2, by decide, ?_⟩
  decide +kernel
