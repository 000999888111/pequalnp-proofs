import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99095 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 13 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (4241911565983743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (12286006702733524992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.or, [2, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [11, 4]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [16, 15]⟩, ⟨.not, [16]⟩], 0⟩, by simp [PEqualNP.MetaComplexity.FanInTwo], by decide, ?_, 18, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  intro k g hk a ha
  match k with
    | 0 => simp at hk; subst hk; simp at ha; omega
    | 1 => simp at hk; subst hk; simp at ha; omega
    | 2 => simp at hk; subst hk; simp at ha; omega
    | 3 => simp at hk; subst hk; simp at ha; omega
    | 4 => simp at hk; subst hk; simp at ha; omega
    | 5 => simp at hk; subst hk; simp at ha; omega
    | 6 => simp at hk; subst hk; simp at ha; omega
    | 7 => simp at hk; subst hk; simp at ha; omega
    | 8 => simp at hk; subst hk; simp at ha; omega
    | 9 => simp at hk; subst hk; simp at ha; omega
    | 10 => simp at hk; subst hk; simp at ha; omega
    | 11 => simp at hk; subst hk; simp at ha; omega
    | 12 => simp at hk; subst hk; simp at ha; omega
    | _ + 13 => simp at hk
