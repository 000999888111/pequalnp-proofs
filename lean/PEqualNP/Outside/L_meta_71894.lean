import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71894_aux

def witness : Circuit :=
  ⟨[⟨.or, [7, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 11]⟩, ⟨.or, [2, 10]⟩, ⟨.or, [2, 10]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [10, 12]⟩, ⟨.or, [15, 16]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 19]⟩, ⟨.not, [20]⟩, ⟨.or, [0, 13]⟩, ⟨.and, [6, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_71894_aux

open PEqualNP.Outside.L_meta_71894_aux in
theorem PEqualNP.Outside.L_meta_71894 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560295 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
