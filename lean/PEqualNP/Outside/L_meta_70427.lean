import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70427_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def mkOr (i j : Nat) : Gate := ⟨.or, [i, j]⟩
private def mkAnd (i j : Nat) : Gate := ⟨.and, [i, j]⟩
private def mkNot (i : Nat) : Gate := ⟨.not, [i]⟩

-- The first four columns have rejected row sets {2}, {1,3}, {0,3}, and {0,1,2}.
-- The last column is entirely rejected. Collect these cases, then negate.
def circuit : Circuit :=
  ⟨[mkOr 1 3, mkOr 0 3, mkOr 0 1, mkOr 12 2,
    mkAnd 2 5, mkAnd 10 6, mkAnd 11 7, mkAnd 13 8,
    mkOr 14 15, mkOr 16 17, mkOr 18 19, mkOr 20 9, mkNot 21], 22⟩

lemma circuit_fanin : FanInTwo circuit := by
  simp [FanInTwo, circuit, mkOr, mkAnd, mkNot]

private lemma earlier_on_gate :
    ∀ j : Fin 13, (NestedCover.gateAt circuit j.val).inputs.all
      (fun i => decide (i < 10 + j.val)) = true := by decide

lemma circuit_readsBack : NestedCover.ReadsBack 10 circuit := by
  intro j hj i hi
  have hb : j < 13 := hj
  exact of_decide_eq_true ((List.all_eq_true.mp (earlier_on_gate ⟨j, hb⟩)) i hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma circuit_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029859 (5 * i.val + j.val))
      circuit := by decide

end PEqualNP.Outside.L_meta_70427_aux

theorem PEqualNP.Outside.L_meta_70427 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16029859 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_70427_aux.circuit,
    PEqualNP.Outside.L_meta_70427_aux.circuit_fanin,
    PEqualNP.Outside.L_meta_70427_aux.circuit_readsBack, by decide,
    PEqualNP.Outside.L_meta_70427_aux.circuit_represents⟩
