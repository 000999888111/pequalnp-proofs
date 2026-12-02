import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1312

open PEqualNP.CircuitLowerBounds

private theorem max_bound (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 1) :
    xs.foldr max 0 ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact max_le (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem get_bound (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 1) (i : ℕ) :
    xs.getD i 0 ≤ 1 := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

private theorem fold_bound (gs : List Gate) (d : List ℕ)
    (hg : ∀ g ∈ gs, g.op = GateOp.or) (hd : ∀ x ∈ d, x ≤ 1) :
    ∀ x ∈ gs.foldl (fun w g => w ++ [g.lineDegree w]) d, x ≤ 1 := by
  induction gs generalizing d with
  | nil => exact hd
  | cons g gs ih =>
    have hor := hg g (by simp)
    have hne : g.op ≠ GateOp.and := by rw [hor]; intro h; cases h
    have hnew : g.lineDegree d ≤ 1 := by
      rw [Gate.lineDegree, ite_eq_right hne]
      apply max_bound
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact get_bound d hd i
    apply ih
    · exact fun gate hgate => hg gate (by simp [hgate])
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hd x hx
      · simpa using (List.mem_singleton.mp hx ▸ hnew)

end PEqualNP.Outside.L_meta_1312

theorem PEqualNP.Outside.L_meta_1312 : ∀ (n : ℕ) (marked : Finset ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.or) → PEqualNP.CircuitLowerBounds.HasLineDegree n marked C 1 := by
  intro n marked C h
  unfold PEqualNP.CircuitLowerBounds.HasLineDegree PEqualNP.CircuitLowerBounds.Circuit.lineDeg
    PEqualNP.CircuitLowerBounds.Circuit.lineDegrees
  apply L_meta_1312.get_bound _ (L_meta_1312.fold_bound _ _ h ?_)
  intro x hx
  rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
  split <;> simp
