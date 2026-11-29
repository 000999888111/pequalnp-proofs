import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71756_aux

def witness : Circuit :=
  ⟨[⟨.or, [4, 6]⟩, ⟨.and, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [4, 12]⟩, ⟨.and, [6, 14]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [16]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [18, 19]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [20, 22]⟩, ⟨.or, [17, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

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

end PEqualNP.Outside.L_meta_71756_aux

open PEqualNP.Outside.L_meta_71756_aux in
theorem PEqualNP.Outside.L_meta_71756 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495586 (5 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
