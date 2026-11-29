import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62126_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨GateOp.or, [9, 11]⟩,
    ⟨GateOp.and, [0, 12]⟩,
    ⟨GateOp.or, [7, 8]⟩,
    ⟨GateOp.or, [14, 10]⟩,
    ⟨GateOp.or, [15, 9]⟩,
    ⟨GateOp.or, [16, 11]⟩,
    ⟨GateOp.and, [1, 17]⟩,
    ⟨GateOp.or, [6, 8]⟩,
    ⟨GateOp.or, [19, 10]⟩,
    ⟨GateOp.or, [20, 11]⟩,
    ⟨GateOp.and, [2, 21]⟩,
    ⟨GateOp.or, [20, 9]⟩,
    ⟨GateOp.and, [3, 23]⟩,
    ⟨GateOp.and, [4, 16]⟩,
    ⟨GateOp.and, [5, 14]⟩,
    ⟨GateOp.or, [13, 18]⟩,
    ⟨GateOp.or, [27, 22]⟩,
    ⟨GateOp.or, [28, 24]⟩,
    ⟨GateOp.or, [29, 25]⟩,
    ⟨GateOp.or, [30, 26]⟩], 31⟩

def gateOK : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | _ => false

theorem enabled (op : GateOp) (h : gateOK op = true) :
    op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := by
  cases op <;> simp_all [gateOK]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem works : Monotone2 circuit ∧ NestedCover.ReadsBack 12 circuit := by
  have legal : circuit.gates.all (fun g =>
      gateOK g.op && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  have earlier : ∀ j : Fin circuit.gates.length,
      (NestedCover.gateAt circuit j.val).inputs.all (fun i => decide (i < 12+j.val)) = true := by
    decide +kernel
  refine ⟨?_, ?_⟩
  · intro g hg
    have h := List.all_eq_true.mp legal g hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨enabled g.op h.1, h.2⟩
  · intro j hj i hi
    exact of_decide_eq_true (List.all_eq_true.mp (earlier ⟨j,hj⟩) i hi)

end PEqualNP.Outside.L_meta_62126_aux

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_62126 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 25 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6953590696 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_62126_aux.circuit, PEqualNP.Outside.L_meta_62126_aux.works.1,
    PEqualNP.Outside.L_meta_62126_aux.works.2, by decide, ?_⟩
  decide +kernel
