import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_99083
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def wit : Circuit := ⟨[⟨.and,[0, 4]⟩, ⟨.or,[0, 3]⟩, ⟨.and,[5, 7]⟩, ⟨.and,[1, 2]⟩, ⟨.and,[8, 9]⟩, ⟨.or,[6, 10]⟩, ⟨.and,[0, 3]⟩, ⟨.or,[1, 2]⟩, ⟨.and,[12, 13]⟩, ⟨.or,[6, 8]⟩, ⟨.or,[15, 14]⟩, ⟨.not,[16]⟩],17⟩
theorem witness : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23925739524282367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16909539409767563264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
  refine ⟨wit, ?_, by decide +kernel, ?_, 17, 11, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro g hg
    simp only [wit,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · intro k g hg
    have hk : k < wit.gates.length := (List.getElem?_eq_some_iff.mp hg).1
    change k < 12 at hk
    interval_cases k <;> simp [wit] at hg <;> subst g <;> decide
end PEqualNP.Outside.L_meta_99083

theorem PEqualNP.Outside.L_meta_99083 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (23925739524282367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (16909539409767563264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  exact PEqualNP.Outside.L_meta_99083.witness
