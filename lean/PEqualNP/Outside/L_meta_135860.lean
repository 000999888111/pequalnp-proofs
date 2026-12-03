import PEqualNP.Defs
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_135860

-- The gate list is the witness in a6779567374ea82a18093948fa067f752612d28f,
-- lean/PEqualNP/Outside/V_meta_125621__k9.lean. Here we check the additional bounds.
def oneNotWitness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 1]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 6]⟩,
    ⟨.and, [2, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩,
    ⟨.or, [7, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [12, 13]⟩], 14⟩

lemma witnessReadsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 oneNotWitness := by
  intro j hj i hi
  change j < 9 at hj
  interval_cases j <;>
    simp [PEqualNP.MetaComplexity.NestedCover.gateAt, oneNotWitness] at hi <;> omega

end PEqualNP.Outside.L_meta_135860
open PEqualNP.Outside.L_meta_135860 in

theorem PEqualNP.Outside.L_meta_135860 :
∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (14983704525283582176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x := by
  refine ⟨oneNotWitness, ?_, witnessReadsBack, ?_, ?_, ?_⟩
  · simp [oneNotWitness, PEqualNP.MetaComplexity.FanInTwo]
  · decide +kernel
  · decide +kernel
  · decide +kernel
