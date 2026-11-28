import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58872_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.not, [0]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [5, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [2, 13]⟩, ⟨.and, [3, 15]⟩, ⟨.or, [5, 16]⟩, ⟨.not, [17]⟩, ⟨.and, [11, 18]⟩, ⟨.or, [14, 19]⟩], 20⟩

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
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

end PEqualNP.Outside.L_meta_58872_aux

theorem PEqualNP.Outside.L_meta_58872 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2180530 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  exact ⟨PEqualNP.Outside.L_meta_58872_aux.witness, PEqualNP.Outside.L_meta_58872_aux.witnessFit, by decide, by decide +kernel⟩
