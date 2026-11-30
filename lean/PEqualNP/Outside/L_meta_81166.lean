import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_81166

def witness : Circuit :=
  ⟨[⟨.and, [0, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [4, 17]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [5, 19]⟩, ⟨.or, [7, 19]⟩, ⟨.and, [2, 21]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [3, 24]⟩, ⟨.or, [12, 23]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 25]⟩, ⟨.or, [28, 18]⟩, ⟨.or, [29, 20]⟩], 30⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessMono : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem witnessBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_81166

open PEqualNP.Outside.L_meta_81166 in
theorem PEqualNP.Outside.L_meta_81166 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 38908358145 (6 * i.val + j.val)) C := by
  exact ⟨witness, witnessMono, witnessBack, by decide, by decide +kernel⟩
