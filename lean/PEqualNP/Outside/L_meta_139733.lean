import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139733_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0xfafafafac8c8c8c8 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.or, [0, 2]⟩,⟨.or, [1, 5]⟩,⟨.and, [6, 7]⟩], 8⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139733_aux
open PEqualNP.Outside.L_meta_139733_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139733_aux
lemma generated : HasCircuitSize 6 target 4 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139733_aux
theorem PEqualNP.Outside.L_meta_139733 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043208677017800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4
) := by
  exact PEqualNP.Outside.L_meta_139733_aux.generated
