import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_58536_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- 14 gates of fan-in two, found by SAT search. -/
def C_ : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [13, 15]⟩, ⟨.or, [12, 16]⟩, ⟨.not, [14]⟩, ⟨.or, [17, 18]⟩], 19⟩

def fanB (C : Circuit) : Bool :=
  C.gates.all fun g =>
    (match g.op with | GateOp.and => true | GateOp.or => true | GateOp.not => true | _ => false) &&
    Nat.ble g.inputs.length 2

theorem fanB_sound (C : Circuit) (h : fanB C = true) : FanInTwo C := by
  intro g hg
  have h1 := List.all_eq_true.1 h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq] at h1
  refine ⟨?_, h1.2⟩
  cases hop : g.op <;> simp [hop] at h1 ⊢

theorem main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198196 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  ⟨C_, fanB_sound C_ (by decide +kernel), by decide, by decide +kernel⟩

end PEqualNP.Outside.L_meta_58536_aux

theorem PEqualNP.Outside.L_meta_58536 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2198196 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) :=
  PEqualNP.Outside.L_meta_58536_aux.main
