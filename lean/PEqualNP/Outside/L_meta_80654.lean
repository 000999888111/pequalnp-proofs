import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_80654

def witness : Circuit :=
  ⟨[⟨.or, [7, 9]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [13, 5]⟩, ⟨.and, [14, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [16, 4]⟩, ⟨.or, [17, 5]⟩, ⟨.and, [18, 10]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [20, 4]⟩, ⟨.and, [21, 11]⟩, ⟨.or, [2, 20]⟩, ⟨.or, [23, 3]⟩, ⟨.and, [24, 6]⟩, ⟨.or, [3, 16]⟩, ⟨.or, [26, 4]⟩, ⟨.and, [27, 12]⟩, ⟨.or, [25, 28]⟩, ⟨.or, [29, 15]⟩, ⟨.or, [30, 19]⟩, ⟨.or, [31, 22]⟩], 32⟩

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

end PEqualNP.Outside.L_meta_80654

open PEqualNP.Outside.L_meta_80654 in
theorem PEqualNP.Outside.L_meta_80654 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 22518020475 (6 * i.val + j.val)) C := by
  exact ⟨witness, witnessMono, witnessBack, by decide, by decide +kernel⟩
