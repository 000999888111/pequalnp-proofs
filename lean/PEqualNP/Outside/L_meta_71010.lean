import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_meta_71010_aux

def witness : Circuit :=
  ⟨[⟨.or, [2, 8]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [8, 15]⟩, ⟨.or, [14, 16]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [7, 12]⟩, ⟨.or, [16, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [18, 23]⟩, ⟨.and, [6, 24]⟩, ⟨.and, [9, 23]⟩, ⟨.or, [22, 25]⟩, ⟨.or, [26, 27]⟩], 28⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem witnessFit : Monotone2 witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_71010_aux

open PEqualNP.Outside.L_meta_71010_aux in
theorem PEqualNP.Outside.L_meta_71010 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 17 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6661853679 (6 * i.val + j.val)) C) := by
  exact ⟨witness, witnessFit, by decide, by decide, by decide +kernel⟩
