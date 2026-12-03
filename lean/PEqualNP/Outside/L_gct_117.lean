import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Combinatorics.Additive.CauchyDavenport

open scoped Pointwise

theorem PEqualNP.Outside.L_gct_117 :
    (∀ (p g : ℕ) (S : Finset (ZMod p)), 
      Nat.Prime p → 1 ≤ g → (0 : ZMod p) ∉ S →
      (∀ m : Multiset (ZMod p), (∀ x ∈ m, x ∈ S) → 0 < Multiset.card m → Multiset.card m ≤ g → m.sum ≠ 0) →
      g * S.card + 1 ≤ p) := by
  classical
  intro p g S hp hg hzero hnosum
  let : NeZero p := ⟨hp.ne_zero⟩
  let A : Finset (ZMod p) := insert 0 S
  have hA0 : (0 : ZMod p) ∈ A := Finset.mem_insert_self _ _
  have hAcard : A.card = S.card + 1 := Finset.card_insert_of_notMem hzero
  let sumset : ℕ → Finset (ZMod p) := Nat.rec {0} (fun _ prev => prev + A)
  have hzero_mem (n : ℕ) : (0 : ZMod p) ∈ sumset n := by
    induction n with
    | zero =>
      change (0 : ZMod p) ∈ ({0} : Finset (ZMod p))
      exact Finset.mem_singleton_self _
    | succ n ih =>
      change (0 : ZMod p) ∈ sumset n + A
      exact Finset.mem_add.mpr ⟨0, ih, 0, hA0, add_zero 0⟩
  have hrepr (n : ℕ) :
      ∀ z ∈ sumset n, ∃ m : Multiset (ZMod p),
        (∀ x ∈ m, x ∈ S) ∧ m.card ≤ n ∧ m.sum = z := by
    induction n with
    | zero =>
      intro z hz
      change z ∈ ({0} : Finset (ZMod p)) at hz
      rw [Finset.mem_singleton] at hz
      subst z
      exact ⟨0, by simp, by simp, by simp⟩
    | succ n ih =>
      intro z hz
      change z ∈ sumset n + A at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨m, hm, hcard, hsum⟩ := ih x hx
      rcases Finset.mem_insert.mp hy with hy | hy
      · subst y
        exact ⟨m, hm, Nat.le_succ_of_le hcard, by simpa using hsum⟩
      · refine ⟨y ::ₘ m, ?_, ?_, ?_⟩
        · intro w hw
          rcases Multiset.mem_cons.mp hw with rfl | hw
          · exact hy
          · exact hm w hw
        · simpa only [Multiset.card_cons] using Nat.succ_le_succ hcard
        · rw [Multiset.sum_cons, hsum, add_comm]
  have hlower (n : ℕ) : min p (n * S.card + 1) ≤ (sumset n).card := by
    induction n with
    | zero =>
      change min p (0 * S.card + 1) ≤ ({0} : Finset (ZMod p)).card
      simpa only [Nat.zero_mul, Nat.zero_add, Finset.card_singleton] using min_le_right p 1
    | succ n ih =>
      change min p (n.succ * S.card + 1) ≤ (sumset n + A).card
      have h := ZMod.cauchy_davenport hp ⟨0, hzero_mem n⟩ ⟨0, hA0⟩
      rw [hAcard] at h
      refine le_trans ?_ h
      rw [Nat.succ_mul]
      omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
  have hdisj : Disjoint (sumset k) (-S) := by
    rw [Finset.disjoint_left]
    intro z hz hneg
    obtain ⟨y, hy, rfl⟩ := Finset.mem_neg.mp hneg
    obtain ⟨m, hm, hcard, hsum⟩ := hrepr k (-y) hz
    have hall : ∀ x ∈ (y ::ₘ m), x ∈ S := by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · exact hy
      · exact hm x hx
    refine hnosum (y ::ₘ m) hall (by simp) ?_ ?_
    · simpa only [Multiset.card_cons] using Nat.succ_le_succ hcard
    · simp [hsum]
  have hupper : (sumset k).card + S.card ≤ p := by
    rw [← Finset.card_neg S, ← Finset.card_union_of_disjoint hdisj]
    simpa only [ZMod.card] using Finset.card_le_univ (sumset k ∪ -S)
  by_cases hempty : S.card = 0
  · simpa [hempty] using hp.one_lt.le
  · have h := hlower k
    rw [Nat.succ_mul]
    omega
