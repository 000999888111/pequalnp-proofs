import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_115562

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def cmp3 : (Fin 6 → Bool) → Bool := fun x : Fin 6 → Bool => decide ((1 * (x 3).toNat + 2 * (x 4).toNat + 4 * (x 5).toNat) < (1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat))

def witness : Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [8, 11]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = cmp3 x := by
  decide +kernel

theorem upper : HasCircuitSize 6 cmp3 12 :=
  ⟨witness, by simp [witness, FanInTwo], by decide, witness_eval⟩

end PEqualNP.Outside.L_meta_115562

theorem PEqualNP.Outside.L_meta_115562 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => decide ((1 * (x 3).toNat + 2 * (x 4).toNat + 4 * (x 5).toNat) < (1 * (x 0).toNat + 2 * (x 1).toNat + 4 * (x 2).toNat))) 12 :=
  PEqualNP.Outside.L_meta_115562.upper
