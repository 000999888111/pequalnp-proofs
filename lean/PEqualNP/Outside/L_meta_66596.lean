import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_66596_aux

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def mkOr (i j : Nat) : Gate := ⟨.or, [i, j]⟩
private def mkAnd (i j : Nat) : Gate := ⟨.and, [i, j]⟩

-- Wires 0–5 are rows and wires 6–11 are columns. Rows 0 and 1 have
-- identical neighborhoods. The column pairs {1,2}, {0,5}, and {2,4}
-- share one OR each across row neighborhoods.
def circuit : Circuit :=
  ⟨[mkOr 7 8, mkOr 12 9, mkOr 6 11, mkOr 12 14,
    mkOr 14 9, mkOr 8 10, mkOr 17 9, mkOr 17 6,
    mkOr 0 1, mkAnd 20 13, mkAnd 2 18, mkAnd 3 15,
    mkAnd 4 16, mkAnd 5 19, mkOr 21 22, mkOr 23 24,
    mkOr 26 27, mkOr 28 25], 29⟩

lemma circuit_monotone : Monotone2 circuit := by
  simp [Monotone2, circuit, mkOr, mkAnd]

private lemma earlier_on_gate :
    ∀ j : Fin 18, (NestedCover.gateAt circuit j.val).inputs.all
      (fun i => decide (i < 12 + j.val)) = true := by decide

lemma circuit_readsBack : NestedCover.ReadsBack 12 circuit := by
  intro j hj i hi
  have hb : j < 18 := hj
  exact of_decide_eq_true ((List.all_eq_true.mp (earlier_on_gate ⟨j, hb⟩)) i hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma circuit_represents :
    PEqualNP.Represents.Represents
      (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23246783374 (6 * i.val + j.val))
      circuit := by decide

end PEqualNP.Outside.L_meta_66596_aux

theorem PEqualNP.Outside.L_meta_66596 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 23246783374 (6 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_66596_aux.circuit,
    PEqualNP.Outside.L_meta_66596_aux.circuit_monotone,
    PEqualNP.Outside.L_meta_66596_aux.circuit_readsBack, by decide,
    PEqualNP.Outside.L_meta_66596_aux.circuit_represents⟩
