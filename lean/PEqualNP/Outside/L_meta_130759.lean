import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket


namespace PEqualNP.Outside.L_meta_130759_aux

def ckt : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 3]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 10]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [1, 11]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [12, 14]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [15, 16]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 6]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 20]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 19]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [18]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [13, 17]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [22, 23]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [24, 25]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 7]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 21]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [23, 27]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [28, 29]⟩,
    ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [26, 30]⟩], 31⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 ckt := by decide

theorem nc : PEqualNP.NotBracket.notCount ckt ≤ 1 := by decide

theorem sz : ckt.size ≤ 20 := by decide

theorem ev : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3180414949 (6 * i.val + j.val)) ckt := by decide

end PEqualNP.Outside.L_meta_130759_aux

theorem PEqualNP.Outside.L_meta_130759 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 3180414949 (6 * i.val + j.val)) C)) := by
  exact ⟨PEqualNP.Outside.L_meta_130759_aux.ckt, PEqualNP.Outside.L_meta_130759_aux.fan, PEqualNP.Outside.L_meta_130759_aux.rb, PEqualNP.Outside.L_meta_130759_aux.nc, PEqualNP.Outside.L_meta_130759_aux.sz, PEqualNP.Outside.L_meta_130759_aux.ev⟩
