import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99145_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [2, 1]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [16, 14]⟩, ⟨.not, [17]⟩], 19⟩

def acceptedOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem acceptedOpSound (g : Gate) (ok : acceptedOp g = true) :
    g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [acceptedOp, h] at ok ⊢

theorem fit : PEqualNP.MetaComplexity.FanInTwo witness := by
  have legal : witness.gates.all (fun g => acceptedOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using acceptedOpSound g passed.1,
    passed.2⟩

theorem rd_of_check (gs : List Gate) (n : ℕ)
    (hc : (List.range gs.length).all (fun k => match gs[k]? with
      | some g => g.inputs.all (fun a => decide (a < n + k))
      | none => true) = true) :
    ∀ (k : ℕ) (g : Gate), gs[k]? = some g → ∀ a ∈ g.inputs, a < n + k := by
  intro k g h a ha
  obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.1 h
  have h1 := List.all_eq_true.1 hc k (List.mem_range.2 hk)
  rw [h] at h1
  simpa using List.all_eq_true.1 h1 a ha

theorem rd : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k :=
  rd_of_check _ 6 (by decide +kernel)

end PEqualNP.Outside.L_meta_99145_aux

open PEqualNP.Outside.L_meta_99145_aux in
theorem PEqualNP.Outside.L_meta_99145 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (8726819496738815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18420002854105284608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  exact ⟨witness, fit, by decide, rd, 19, 18, by decide, by decide, by decide +kernel, by decide +kernel⟩
