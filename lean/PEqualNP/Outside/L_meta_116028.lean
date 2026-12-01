import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116028_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Represents

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [1, 11]⟩,
    ⟨.or, [6, 7]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [11, 8]⟩,
    ⟨.or, [5, 14]⟩, ⟨.or, [16, 15]⟩], 17⟩

theorem allowed : FanInTwo witness := by
  simp [FanInTwo, witness]

theorem ordered : ReadsBack 10 witness := by
  intro j hj i hi
  let k : Fin 8 := ⟨j, by simpa [witness] using hj⟩
  have all : ∀ w : Fin 8, (gateAt witness w.val).inputs.all
      (fun r => decide (r < 10 + w.val)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (all k) i hi)

set_option maxHeartbeats 800000 in
theorem correct : Represents (fun (i : Fin 5) (j : Fin 5) =>
    Nat.testBit 16235745 (5 * i.val + j.val)) witness := by decide +kernel

end PEqualNP.Outside.L_meta_116028_aux

theorem PEqualNP.Outside.L_meta_116028 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16235745 (5 * i.val + j.val)) C := by
  exact ⟨PEqualNP.Outside.L_meta_116028_aux.witness, PEqualNP.Outside.L_meta_116028_aux.allowed,
    PEqualNP.Outside.L_meta_116028_aux.ordered, by decide, PEqualNP.Outside.L_meta_116028_aux.correct⟩
