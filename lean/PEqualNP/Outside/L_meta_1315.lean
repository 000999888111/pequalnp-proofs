import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1315

open PEqualNP.CircuitLowerBounds

private theorem sum_mono (is : List ℕ) {d e : List ℕ}
    (h : ∀ i, d.getD i 0 ≤ e.getD i 0) :
    (is.map fun i => d.getD i 0).sum ≤ (is.map fun i => e.getD i 0).sum := by
  induction is with
  | nil => simp
  | cons i is ih => exact Nat.add_le_add (h i) ih

private theorem max_mono (is : List ℕ) {d e : List ℕ}
    (h : ∀ i, d.getD i 0 ≤ e.getD i 0) :
    (is.map fun i => d.getD i 0).foldr max 0 ≤ (is.map fun i => e.getD i 0).foldr max 0 := by
  induction is with
  | nil => simp
  | cons i is ih => exact max_le_max (h i) ih

private theorem fold_mono (gs : List Gate) (d e : List ℕ) (hl : d.length = e.length)
    (h : ∀ i, d.getD i 0 ≤ e.getD i 0) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.lineDegree w]) d).getD i 0 ≤
      (gs.foldl (fun w g => w ++ [g.lineDegree w]) e).getD i 0 := by
  induction gs generalizing d e with
  | nil => exact h
  | cons g gs ih =>
    have hg : g.lineDegree d ≤ g.lineDegree e := by
      unfold Gate.lineDegree
      split_ifs
      · exact sum_mono g.inputs h
      · exact max_mono g.inputs h
    apply ih
    · simp [hl]
    · intro i
      by_cases hi : i < d.length
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (hl ▸ hi)]
        exact h i
      · have hd : d.length ≤ i := Nat.le_of_not_gt hi
        rw [List.getD_append_right _ _ _ _ hd, List.getD_append_right _ _ _ _ (hl ▸ hd), hl]
        cases i - e.length <;> simp [hg]

end PEqualNP.Outside.L_meta_1315

theorem PEqualNP.Outside.L_meta_1315 : ∀ (n : ℕ) (marked marked2 : Finset ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (D : ℕ), PEqualNP.MetaComplexity.Monotone2 C → marked ⊆ marked2 → PEqualNP.CircuitLowerBounds.HasLineDegree n marked2 C D → PEqualNP.CircuitLowerBounds.HasLineDegree n marked C D := by
  intro n marked marked2 C D _ hsub hD
  unfold PEqualNP.CircuitLowerBounds.HasLineDegree PEqualNP.CircuitLowerBounds.Circuit.lineDeg
    PEqualNP.CircuitLowerBounds.Circuit.lineDegrees at hD ⊢
  refine le_trans (L_meta_1315.fold_mono C.gates _ _ (by simp) ?_ C.output) hD
  intro i
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range n)[i]? with
  | none => exact le_rfl
  | some j =>
    change (if j ∈ marked then 1 else 0) ≤ (if j ∈ marked2 then 1 else 0)
    by_cases hj : j ∈ marked
    · simp [hj, hsub hj]
    · simp [hj]
