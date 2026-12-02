import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130785

open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [7, 13]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [16, 17]⟩, ⟨.or, [6, 11]⟩, ⟨.and, [1, 19]⟩, ⟨.and, [12, 14]⟩, ⟨.or, [0, 21]⟩, ⟨.or, [20, 22]⟩, ⟨.or, [17, 23]⟩, ⟨.not, [24]⟩, ⟨.or, [18, 25]⟩], 26⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.FanInTwo C := by
  have legal : C.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1, passed.2⟩

end PEqualNP.Outside.L_meta_130785

open PEqualNP.Outside.L_meta_130785 in
theorem PEqualNP.Outside.L_meta_130785 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 5321848578 (6 * i.val + j.val)) C)) :=
  ⟨C, fit, by decide, by decide, by decide, by decide +kernel⟩
