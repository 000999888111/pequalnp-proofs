import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_1316

open PEqualNP.CircuitLowerBounds

private theorem get_bound (xs : List ℕ) (B : ℕ) (h : ∀ x ∈ xs, x ≤ B) (i : ℕ) :
    xs.getD i 0 ≤ B := by
  by_cases hi : i < xs.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi)]
    exact Nat.zero_le _

private theorem max_le_sum (xs : List ℕ) : xs.foldr max 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change max x (xs.foldr max 0) ≤ x + xs.sum
    exact max_le (by omega) (by omega)

private theorem sum_bound (xs : List ℕ) (B : ℕ) (h : ∀ x ∈ xs, x ≤ B) :
    xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.add_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

private theorem fold_bound (gs : List Gate) (d : List ℕ) (B : ℕ)
    (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) (hd : ∀ x ∈ d, x ≤ B) :
    ∀ x ∈ gs.foldl (fun w g => w ++ [g.lineDegree w]) d, x ≤ B * 2 ^ gs.length := by
  induction gs generalizing d B with
  | nil => simpa using hd
  | cons g gs ih =>
    let xs := g.inputs.map fun i => d.getD i 0
    have hx : ∀ x ∈ xs, x ≤ B := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact get_bound d B hd i
    have hs : xs.sum ≤ B * 2 := by
      have hlen : xs.length ≤ 2 := by simpa [xs] using hg g (by simp)
      exact le_trans (sum_bound xs B hx) (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right B hlen)
    have hnew : g.lineDegree d ≤ B * 2 := by
      unfold Gate.lineDegree
      split
      · exact hs
      · exact le_trans (max_le_sum xs) hs
    have H := ih (d ++ [g.lineDegree d]) (B * 2)
      (fun gate hgate => hg gate (by simp [hgate])) (by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · have := hd x hx
          omega
        · rw [List.mem_singleton.mp hx]
          exact hnew)
    simpa [pow_succ, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using H

end PEqualNP.Outside.L_meta_1316

theorem PEqualNP.Outside.L_meta_1316 : ∀ (n : ℕ) (marked : Finset ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit), PEqualNP.MetaComplexity.Monotone2 C → C.lineDeg n marked ≤ 2 ^ C.size := by
  intro n marked C h
  unfold PEqualNP.CircuitLowerBounds.Circuit.lineDeg
    PEqualNP.CircuitLowerBounds.Circuit.lineDegrees PEqualNP.CircuitLowerBounds.Circuit.size
  have H := L_meta_1316.fold_bound C.gates
    ((List.range n).map fun i => if i ∈ marked then 1 else 0) 1
    (fun g hg => (h g hg).2) (by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      split <;> simp)
  simpa using L_meta_1316.get_bound _ _ H C.output
