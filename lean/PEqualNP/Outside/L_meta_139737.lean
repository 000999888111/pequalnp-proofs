import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139737_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0x1010101010101010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩,⟨.not, [6]⟩,⟨.and, [2, 7]⟩], 8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139737_aux
open PEqualNP.Outside.L_meta_139737_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139737_aux
lemma generated : HasCircuitSize 6 target 4 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139737_aux
theorem PEqualNP.Outside.L_meta_139737 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157442765409226768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4
) := by
  exact PEqualNP.Outside.L_meta_139737_aux.generated
