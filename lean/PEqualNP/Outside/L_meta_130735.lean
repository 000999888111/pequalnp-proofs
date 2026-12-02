import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_130735

open PEqualNP.CircuitLowerBounds

def C : Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.and, [10, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [15]⟩, ⟨.or, [7, 14]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [17, 18]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [16, 21]⟩, ⟨.or, [4, 14]⟩, ⟨.or, [4, 22]⟩, ⟨.and, [20, 24]⟩, ⟨.and, [19, 23]⟩, ⟨.or, [25, 26]⟩], 27⟩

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

end PEqualNP.Outside.L_meta_130735

open PEqualNP.Outside.L_meta_130735 in
theorem PEqualNP.Outside.L_meta_130735 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1465080801 (6 * i.val + j.val)) C)) :=
  ⟨C, fit, by decide, by decide, by decide, by decide +kernel⟩
