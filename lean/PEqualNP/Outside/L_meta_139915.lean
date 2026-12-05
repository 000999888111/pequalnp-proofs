import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139915_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0xfefefefeffffffff : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.not, [5]⟩,⟨.or, [0, 2]⟩,⟨.or, [1, 7]⟩,⟨.or, [6, 8]⟩], 9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139915_aux
open PEqualNP.Outside.L_meta_139915_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139915_aux
lemma generated : HasCircuitSize 6 target 6 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139915_aux
theorem PEqualNP.Outside.L_meta_139915 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403900888317951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
) := by
  exact PEqualNP.Outside.L_meta_139915_aux.generated
