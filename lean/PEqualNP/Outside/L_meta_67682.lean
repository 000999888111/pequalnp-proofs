import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67682_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def mkOr (i j : Nat) : Gate := ⟨.or, [i, j]⟩
private def mkAnd (i j : Nat) : Gate := ⟨.and, [i, j]⟩

-- Input wires 0–5 are rows and 6–11 are columns. The six row-neighbourhood
-- ORs at addresses 17, 13, 14, 19, 16, 21 share subexpressions. Each is
-- ANDed with its row bit, then the six products are ORed.
def circuit : Circuit :=
  ⟨[mkOr 8 9, mkOr 7 12, mkOr 10 13,
    mkOr 6 8, mkOr 10 15, mkOr 9 16,
    mkOr 9 11, mkOr 6 18, mkOr 7 18, mkOr 10 20,
    mkAnd 0 17, mkAnd 1 13, mkAnd 2 14,
    mkAnd 3 19, mkAnd 4 16, mkAnd 5 21,
    mkOr 22 23, mkOr 24 25, mkOr 26 27, mkOr 28 29, mkOr 31 30], 32⟩

lemma circuit_monotone : Monotone2 circuit := by
  simp [Monotone2, circuit, mkOr, mkAnd]

private lemma earlier_on_gate :
    ∀ j : Fin 21, (NestedCover.gateAt circuit j.val).inputs.all
      (fun i => decide (i < 12 + j.val)) = true := by decide

lemma circuit_readsBack : NestedCover.ReadsBack 12 circuit := by
  intro j hj i hi
  have hb : j < 21 := hj
  exact of_decide_eq_true ((List.all_eq_true.mp (earlier_on_gate ⟨j, hb⟩)) i hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma circuit_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62640219037 (6 * i.val + j.val))
      circuit := by decide

end PEqualNP.Outside.L_meta_67682_aux

theorem PEqualNP.Outside.L_meta_67682 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 25 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 62640219037 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_67682_aux.circuit,
    PEqualNP.Outside.L_meta_67682_aux.circuit_monotone,
    PEqualNP.Outside.L_meta_67682_aux.circuit_readsBack, by decide,
    PEqualNP.Outside.L_meta_67682_aux.circuit_represents⟩
