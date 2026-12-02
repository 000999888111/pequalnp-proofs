import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7389_aux

private def mark (c : ZMod 6 → Fin 3) (i : ZMod 6) : ℤ :=
  if c (i - 1) = c (i + 1) then 1 else -1

private def corr (c : ZMod 6 → Fin 3) (d : ZMod 6) : ℤ :=
  ∑ i, mark c i * mark c (i + d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem certificate :
    ∀ c : ZMod 6 → Fin 3, (∀ i, c i ≠ c (i + 1)) →
      -2 * corr c 1 + 2 * corr c 2 + corr c 3 = 6 := by
  decide +kernel

private theorem sum_corr {n : ℕ} (cs : Fin n → ZMod 6 → Fin 3)
    (h : ∀ i j, i ≠ j → (∑ k, mark (cs k) i * mark (cs k) j) = 0)
    (d : ZMod 6) (hd : d ≠ 0) : (∑ k, corr (cs k) d) = 0 := by
  unfold corr
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun i _ => h i (i + d) (fun he => hd (by simpa using he.symm)))

end PEqualNP.Outside.L_lib_7389_aux

open PEqualNP.Outside.L_lib_7389_aux in
theorem PEqualNP.Outside.L_lib_7389 :
  ¬ (∃ (n : ℕ) (cs : Fin n → ZMod 6 → Fin 3),
    0 < n ∧
    (∀ k : Fin n, ∀ i : ZMod 6, cs k i ≠ cs k (i + 1)) ∧
    (∀ i : ZMod 6,
      (Finset.univ : Finset (Fin n)).sum (fun k => if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) = 0) ∧
    (∀ i j : ZMod 6, i ≠ j →
      (Finset.univ : Finset (Fin n)).sum (fun k =>
        (if cs k (i - 1) = cs k (i + 1) then (1 : ℤ) else -1) *
        (if cs k (j - 1) = cs k (j + 1) then (1 : ℤ) else -1)) = 0)) := by
  rintro ⟨n, cs, hn, proper, means, pairwise⟩
  have corrOne := sum_corr cs pairwise 1 (by decide)
  have corrTwo := sum_corr cs pairwise 2 (by decide)
  have corrThree := sum_corr cs pairwise 3 (by decide)
  have hz : (∑ k : Fin n, (6 : ℤ)) = 0 := by
    calc
      _ = ∑ k : Fin n, (-2 * corr (cs k) 1 + 2 * corr (cs k) 2 + corr (cs k) 3) := by
        exact Finset.sum_congr rfl fun k _ => (certificate (cs k) (proper k)).symm
      _ = 0 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          corrOne, corrTwo, corrThree, mul_zero, add_zero]
  simp at hz
  omega
