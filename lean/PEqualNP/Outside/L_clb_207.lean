import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

namespace PEqualNP.Outside.L_clb_207

def witness : Circuit :=
  ⟨[⟨.or, [5, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [3, 12]⟩,
    ⟨.and, [8, 11]⟩, ⟨.and, [10, 13]⟩, ⟨.or, [14, 15]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [1, 17]⟩,
    ⟨.or, [8, 11]⟩, ⟨.and, [17, 19]⟩, ⟨.or, [6, 20]⟩, ⟨.or, [2, 21]⟩, ⟨.or, [5, 18]⟩,
    ⟨.and, [22, 23]⟩], 24⟩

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

end PEqualNP.Outside.L_clb_207

open PEqualNP.Outside.L_clb_207 in
theorem PEqualNP.Outside.L_clb_207 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 17 ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (4958 : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((4958 : ℕ).testBit (4 * u.val + v.val))) { C with output := j } := by
  exact ⟨witness, witnessMono, by decide, by decide, 16, by decide, by decide +kernel, by decide +kernel⟩
