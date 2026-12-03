import Mathlib

namespace PEqualNP.Outside.L_lib_7603

lemma avoid_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
    (π πinv : Fin n → Fin n) (h c : Fin n → ZMod 3)
    (hRight : ∀ u, π (πinv u) = u)
    (hAdj : ∀ u v, adj (π u) (π v) = adj u v)
    (hWeight : ∀ u v, adj u v = true → w (π u) (π v) = w u v + h v - h u) :
    (∀ u v, adj u v = true → c v - c u ≠ w u v) ↔
    (∀ u v, adj u v = true → (c (π v) - h v) - (c (π u) - h u) ≠ w u v) := by
  have edgeEq (u v : Fin n) (ha : adj u v = true) :
      (c (π v) - h v) - (c (π u) - h u) = w u v ↔
        c (π v) - c (π u) = w (π u) (π v) := by
    rw [hWeight u v ha]
    constructor <;> intro he <;> linear_combination he
  constructor
  · intro hc u v ha he
    exact hc (π u) (π v) ((hAdj u v).trans ha) ((edgeEq u v ha).mp he)
  · intro hc u v ha he
    have hp := hAdj (πinv u) (πinv v)
    rw [hRight, hRight] at hp
    have ha' := hp.symm.trans ha
    apply hc (πinv u) (πinv v) ha'
    apply (edgeEq (πinv u) (πinv v) ha').mpr
    simpa only [hRight] using he

lemma sum_differences (a : ℕ → ZMod 3) (L : ℕ) :
    (Finset.range L).sum (fun i => a (i + 1) - a i) = a L - a 0 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      abel

end PEqualNP.Outside.L_lib_7603

theorem PEqualNP.Outside.L_lib_7603 :
    ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (w : Fin n → Fin n → ZMod 3)
        (π πinv : Fin n → Fin n) (h : Fin n → ZMod 3),
      (∀ u : Fin n, πinv (π u) = u) →
      (∀ u : Fin n, π (πinv u) = u) →
      (∀ u v : Fin n, adj (π u) (π v) = adj u v) →
      (∀ u v : Fin n, adj u v = true → w (π u) (π v) = w u v + h v - h u) →
      (∀ c : Fin n → ZMod 3,
        (∀ u v : Fin n, adj u v = true → c v - c u ≠ w u v) ↔
        (∀ u v : Fin n, adj u v = true → (c (π v) - h v) - (c (π u) - h u) ≠ w u v)) ∧
      (∀ (L : ℕ) (cyc : ℕ → Fin n),
        cyc L = cyc 0 →
        (∀ i : ℕ, i < L → adj (cyc i) (cyc (i + 1)) = true) →
        (Finset.range L).sum (fun i => w (π (cyc i)) (π (cyc (i + 1)))) =
        (Finset.range L).sum (fun i => w (cyc i) (cyc (i + 1)))) := by
  intro n adj w π πinv h _ hRight hAdj hWeight
  constructor
  · intro c
    exact PEqualNP.Outside.L_lib_7603.avoid_iff adj w π πinv h c hRight hAdj hWeight
  · intro L cyc hClosed hEdges
    have step (i : ℕ) (hi : i ∈ Finset.range L) :
        w (π (cyc i)) (π (cyc (i + 1))) =
          w (cyc i) (cyc (i + 1)) + (h (cyc (i + 1)) - h (cyc i)) := by
      rw [hWeight _ _ (hEdges i (Finset.mem_range.mp hi))]
      abel
    calc
      _ = (Finset.range L).sum
          (fun i => w (cyc i) (cyc (i + 1)) + (h (cyc (i + 1)) - h (cyc i))) :=
        Finset.sum_congr rfl step
      _ = _ := by
        rw [Finset.sum_add_distrib,
          PEqualNP.Outside.L_lib_7603.sum_differences (fun i => h (cyc i)) L]
        rw [hClosed, sub_self, add_zero]
