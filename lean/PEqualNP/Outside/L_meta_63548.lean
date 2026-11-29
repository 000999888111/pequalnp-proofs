import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63548_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circuit : Circuit :=
  ⟨[⟨GateOp.or, [1, 4]⟩,
    ⟨GateOp.or, [10, 0]⟩,
    ⟨GateOp.or, [11, 3]⟩,
    ⟨GateOp.and, [12, 5]⟩,
    ⟨GateOp.or, [6, 7]⟩,
    ⟨GateOp.and, [10, 14]⟩,
    ⟨GateOp.or, [2, 4]⟩,
    ⟨GateOp.or, [16, 3]⟩,
    ⟨GateOp.and, [17, 8]⟩,
    ⟨GateOp.or, [13, 15]⟩,
    ⟨GateOp.or, [19, 18]⟩], 20⟩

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

end PEqualNP.Outside.L_meta_63548_aux

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_63548 :
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
    C.size ≤ 11 ∧
    PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031969 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_63548_aux.circuit, PEqualNP.Outside.L_meta_63548_aux.works.1,
    PEqualNP.Outside.L_meta_63548_aux.works.2, by decide, ?_⟩
  decide +kernel
