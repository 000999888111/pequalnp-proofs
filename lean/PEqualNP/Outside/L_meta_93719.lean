import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_93719

def C : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [7, 2]⟩,
  ⟨.or, [9, 5]⟩, ⟨.and, [6, 10]⟩], 11⟩

def o (n : ℕ) : ℕ := if n = 2 then 8 else 11

end PEqualNP.Outside.L_meta_93719

theorem PEqualNP.Outside.L_meta_93719 : ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 6 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 3 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 6 → w < n ∨ (3 ≤ w ∧ w < 3 + n)) ∧ (6 ≤ w → ∀ g ∈ C.gates[w - 6]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 3, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0)) := by
  refine ⟨PEqualNP.Outside.L_meta_93719.C, PEqualNP.Outside.L_meta_93719.o, ?_, by decide, ?_⟩
  · simp [PEqualNP.Outside.L_meta_93719.C, Monotone2]
  · intro n h1 h2
    interval_cases n
    · refine ⟨⟨{8, 6, 7, 0, 1, 3, 4}, ?_, ?_⟩, ?_⟩
      · simp [PEqualNP.Outside.L_meta_93719.o]
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [PEqualNP.Outside.L_meta_93719.C]
      · decide +kernel
    · refine ⟨⟨{11, 6, 10, 9, 7, 0, 1, 2, 3, 4, 5}, ?_, ?_⟩, ?_⟩
      · simp [PEqualNP.Outside.L_meta_93719.o]
      · intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [PEqualNP.Outside.L_meta_93719.C]
      · decide +kernel
