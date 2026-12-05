import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139938_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def target : (Fin 6 → Bool) → Bool := (fun x : Fin 6 → Bool => (0x1010000010100000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))
def witness : Circuit := ⟨[⟨.and, [2, 4]⟩,⟨.or, [0, 1]⟩,⟨.not, [7]⟩,⟨.and, [6, 8]⟩], 9⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fits : FanInTwo witness := by simp [FanInTwo, witness]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma value : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = target x := by decide +kernel
end PEqualNP.Outside.L_meta_139938_aux
open PEqualNP.Outside.L_meta_139938_aux PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
namespace PEqualNP.Outside.L_meta_139938_aux
lemma generated : HasCircuitSize 6 target 5 :=
  ⟨witness, fits, by decide, value⟩

end PEqualNP.Outside.L_meta_139938_aux
theorem PEqualNP.Outside.L_meta_139938 : (
PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157425104503701504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5
) := by
  exact PEqualNP.Outside.L_meta_139938_aux.generated
