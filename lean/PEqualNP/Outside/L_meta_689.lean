import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_689

open PEqualNP.CircuitLowerBounds

private theorem gate_mono (g : Gate) (x y : List Bool)
    (hg : g.op = GateOp.and ∨ g.op = GateOp.or)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    g.op.eval (g.inputs.map fun i => x.getD i false) = true →
      g.op.eval (g.inputs.map fun i => y.getD i false) = true := by
  rcases hg with hg | hg
  · simp only [hg, GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    exact fun hx i hi => h i (hx i hi)
  · simp only [hg, GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, hx⟩
    exact ⟨i, hi, h i hx⟩

private theorem fold_mono (gs : List Gate) (x y : List Bool)
    (hg : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) x).getD i false = true →
      (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) y).getD i false = true := by
  induction gs generalizing x y with
  | nil => exact h
  | cons g gs ih =>
    apply ih
    · exact fun gate hgate => hg gate (by simp [hgate])
    · simp [hl]
    · intro i
      by_cases hi : i < x.length
      · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (hl ▸ hi)]
        exact h i
      · have hd : x.length ≤ i := Nat.le_of_not_gt hi
        rw [List.getD_append_right _ _ _ _ hd, List.getD_append_right _ _ _ _ (hl ▸ hd), hl]
        cases i - y.length with
        | zero => exact gate_mono g x y (hg g (by simp)) h
        | succ k => simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_meta_689

theorem PEqualNP.Outside.L_meta_689 : ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit) (x y : Fin n → Bool) (w : ℕ), (∀ g ∈ C.gates, g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) → (∀ q : Fin n, x q = true → y q = true) → (C.wires (List.ofFn x)).getD w false = true → (C.wires (List.ofFn y)).getD w false = true := by
  intro n C x y w hg h
  unfold PEqualNP.CircuitLowerBounds.Circuit.wires
  refine L_meta_689.fold_mono C.gates _ _ hg (by simp) ?_ w
  intro i
  by_cases hi : i < n
  · have hx : i < (List.ofFn x).length := by simpa using hi
    have hy : i < (List.ofFn y).length := by simpa using hi
    rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ hy]
    simpa using h ⟨i, hi⟩
  · simp [hi]
