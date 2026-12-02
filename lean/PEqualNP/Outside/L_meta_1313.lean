import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1313

open PEqualNP.CircuitLowerBounds

private theorem le_sum_of_mem {xs : List ℕ} {a : ℕ} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change a ≤ x + xs.sum
    rcases List.mem_cons.mp h with rfl | hm
    · omega
    · have := ih hm
      omega

private theorem le_max_of_mem {xs : List ℕ} {a : ℕ} (h : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private theorem read_zero (g : Gate) (d : List ℕ) {i : ℕ} (hi : i ∈ g.inputs)
    (h : g.lineDegree d = 0) : d.getD i 0 = 0 := by
  suffices d.getD i 0 ≤ g.lineDegree d by omega
  unfold Gate.lineDegree
  have hm := List.mem_map_of_mem (f := fun j => d.getD j 0) hi
  split
  · exact le_sum_of_mem hm
  · exact le_max_of_mem hm

private def degrees (gs : List Gate) (d : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [g.lineDegree w]) d

private def wireValues (gs : List Gate) (x : List Bool) : List Bool :=
  (⟨gs, 0⟩ : Circuit).wires x

private def agrees (d : List ℕ) (x y : List Bool) : Prop :=
  ∀ i, d.getD i 0 = 0 → x.getD i false = y.getD i false

private theorem fold_agrees (gs : List Gate) (d : List ℕ) (x y : List Bool)
    (hxd : x.length = d.length) (hyd : y.length = d.length) (h : agrees d x y) :
    agrees (degrees gs d) (wireValues gs x) (wireValues gs y) := by
  induction gs generalizing d x y with
  | nil => exact h
  | cons g gs ih =>
    let bx := g.op.eval (g.inputs.map fun j => x.getD j false)
    let byy := g.op.eval (g.inputs.map fun j => y.getD j false)
    change agrees (degrees gs (d ++ [g.lineDegree d]))
      (wireValues gs (x ++ [bx])) (wireValues gs (y ++ [byy]))
    apply ih
    · simp [hxd]
    · simp [hyd]
    · intro i
      by_cases hi : i < d.length
      · rw [List.getD_append _ _ _ _ hi,
          List.getD_append _ _ _ _ (by simpa only [hxd] using hi),
          List.getD_append _ _ _ _ (by simpa only [hyd] using hi)]
        exact h i
      · have hd : d.length ≤ i := Nat.le_of_not_gt hi
        rw [List.getD_append_right _ _ _ _ hd,
          List.getD_append_right _ _ _ _ (by simpa only [hxd] using hd),
          List.getD_append_right _ _ _ _ (by simpa only [hyd] using hd), hxd, hyd]
        cases i - d.length with
        | zero =>
          intro hz
          change g.lineDegree d = 0 at hz
          change bx = byy
          dsimp [bx, byy]
          congr 1
          apply List.map_congr_left
          intro j hj
          exact h j (read_zero g d hj hz)
        | succ k => simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_meta_1313

theorem PEqualNP.Outside.L_meta_1313 : ∀ (n : ℕ) (marked : Finset ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C → PEqualNP.CircuitLowerBounds.HasLineDegree n marked C 0 → ∀ z z2 : Fin n → Bool, (∀ i : Fin n, i.val ∉ marked → z i = z2 i) → PEqualNP.MetaComplexity.circuitFun n C z = PEqualNP.MetaComplexity.circuitFun n C z2 := by
  intro n marked C _ hd z z2 hz
  let d := (List.range n).map fun i => if i ∈ marked then 1 else 0
  have hbase : L_meta_1313.agrees d (List.ofFn z) (List.ofFn z2) := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    by_cases hn : i < n
    · have hl : i < d.length := by simpa [d] using hn
      have hm : i ∉ marked := by
        rw [List.getD_eq_getElem _ _ hl] at hi
        simp only [d, List.getElem_map, List.getElem_range] at hi
        intro hmem
        simp [hmem] at hi
      simpa only [hn, dite_true, Option.getD_some] using hz ⟨i, hn⟩ hm
    · simp [hn]
  exact L_meta_1313.fold_agrees C.gates d _ _ (by simp [d]) (by simp [d]) hbase
    C.output (Nat.eq_zero_of_le_zero hd)
