import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7349

lemma sum_even_pairs {R : Type} [CommRing R] (h2 : (2 : R) = 0) (v : ℕ → R) :
    ∀ k : ℕ, (Finset.range k).sum (fun j => v (2 * j) + v (2 * j + 2)) = v 0 + v (2 * k)
  | 0 => by
    simp only [Finset.range_zero, Finset.sum_empty, Nat.mul_zero]
    linear_combination -v 0 * h2
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_even_pairs h2 v k]
    have hm : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [hm]
    linear_combination v (2 * k + 2) * 0 + v (2 * k) * h2

end PEqualNP.Outside.L_lib_7349

theorem PEqualNP.Outside.L_lib_7349 : (∀ {R : Type} [CommRing R], (2 : R) = 0 → ∀ (k : ℕ) (v : ℕ → R), let e : R → R → R := fun a b => a ^ 2 + a * b + b ^ 2; let d : Fin k → R := fun j => v (2 * j.val) + v (2 * j.val + 2); let t : Fin k → R := fun j => v (2 * j.val) + v (2 * j.val + 1) + v (2 * j.val + 2); let ed : Fin k → R := fun j => e (v (2 * j.val)) (v (2 * j.val + 1)) + e (v (2 * j.val + 1)) (v (2 * j.val + 2)); ∀ i : Fin k, (d i + v 0 + v (2 * k)) * (Finset.univ.filter (fun r : Fin k => r ≠ i)).prod (fun r => t r) = (Finset.univ.filter (fun j : Fin k => j ≠ i)).sum (fun j => ed j * (Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j)).prod (fun r => t r)) ∧ (v (2 * k) = v 0 → d i * (Finset.univ.filter (fun r : Fin k => r ≠ i)).prod (fun r => t r) = (Finset.univ.filter (fun j : Fin k => j ≠ i)).sum (fun j => ed j * (Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j)).prod (fun r => t r)))) := by
  intro R _ h2 k v e d t ed i
  have hed : ∀ j : Fin k, ed j = d j * t j := by
    intro j
    dsimp only [ed, e, d, t]
    linear_combination (v (2 * j.val + 1) ^ 2 - v (2 * j.val) * v (2 * j.val + 2)) * h2
  set S : Finset (Fin k) := Finset.univ.filter (fun r : Fin k => r ≠ i)
  have hterm : ∀ j ∈ S, ed j * (Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j)).prod (fun r => t r) =
      d j * S.prod (fun r => t r) := by
    intro j hj
    have hsub : Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j) = S.erase j := by
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    rw [hed j, hsub, mul_assoc, Finset.mul_prod_erase S (fun r => t r) hj]
  have hrhs : S.sum (fun j => ed j * (Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j)).prod (fun r => t r)) =
      S.sum (fun j => d j) * S.prod (fun r => t r) := by
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hSerase : S = Finset.univ.erase i := by
    ext r
    simp [S, and_comm]
  have htot : (Finset.univ : Finset (Fin k)).sum d = v 0 + v (2 * k) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => v (2 * j) + v (2 * j + 2)) k]
    exact PEqualNP.Outside.L_lib_7349.sum_even_pairs h2 v k
  have hadd : d i + S.sum d = v 0 + v (2 * k) := by
    rw [hSerase, Finset.add_sum_erase Finset.univ d (Finset.mem_univ i), htot]
  have hsum : d i + v 0 + v (2 * k) = S.sum d := by
    linear_combination -hadd + d i * h2
  have h1 : (d i + v 0 + v (2 * k)) * S.prod (fun r => t r) =
      S.sum (fun j => ed j * (Finset.univ.filter (fun r : Fin k => r ≠ i ∧ r ≠ j)).prod (fun r => t r)) := by
    rw [hrhs, hsum]
  refine ⟨h1, ?_⟩
  intro hv
  have hd0 : d i = d i + v 0 + v (2 * k) := by
    rw [hv]
    linear_combination -v 0 * h2
  rw [hd0]
  exact h1
