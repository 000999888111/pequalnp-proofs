import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67342_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [16, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [17, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [18, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [21, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [22, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [28, 24]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [30, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [31, 27]⟩], 32⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessOk : Monotone2 witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_67342_aux

theorem PEqualNP.Outside.L_meta_67342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 44755283036 (6 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.L_meta_67342_aux.witness, PEqualNP.Outside.L_meta_67342_aux.witnessOk, by decide +kernel, by decide, ?_⟩
  unfold PEqualNP.Represents.Represents
  decide +kernel
