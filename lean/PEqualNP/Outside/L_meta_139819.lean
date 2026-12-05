import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139819_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0x555555555f5f5f5f : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.or, [2, 5]⟩,⟨.and, [0, 6]⟩,⟨.not, [7]⟩], 8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139819_aux
open PEqualNP.Outside.L_meta_139819_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139819_aux
lemma generated : HasCircuitSize 6 target 4 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139819_aux
theorem PEqualNP.Outside.L_meta_139819 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691404947295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4
) := by
  exact PEqualNP.Outside.L_meta_139819_aux.generated
