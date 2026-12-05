import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139774_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0xaaffaaaaaaffaaaa : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.not, [3]⟩,⟨.and, [4, 6]⟩,⟨.or, [0, 7]⟩], 8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139774_aux
open PEqualNP.Outside.L_meta_139774_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139774_aux
lemma generated : HasCircuitSize 6 target 5 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139774_aux
theorem PEqualNP.Outside.L_meta_139774 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321754755499010730 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5
) := by
  exact PEqualNP.Outside.L_meta_139774_aux.generated
