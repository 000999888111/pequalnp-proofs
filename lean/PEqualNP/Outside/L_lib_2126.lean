import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Sigma.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Choose
import Mathlib.Data.Finset.Max

namespace PEqualNP.Outside.L_lib_2126_aux

namespace Counts

open Finset
open scoped BigOperators

variable {V I : Type*} [Fintype V] [DecidableEq V]

def maxCount (c : V → Nat) : Nat := univ.sup c

def secondCount (c : V → Nat) : Nat :=
  (univ : Finset (V × V)).sup fun p => if p.1 ≠ p.2 then min (c p.1) (c p.2) else 0

def gap (c : V → Nat) : Nat := maxCount c - secondCount c

def deficit (E : Nat) (c : V → Nat) : Nat := E + 1 - gap c

def cost (c : V → Nat) (x : V) : Nat := (∑ v, c v) - c x

def minCost (c : V → Nat) : Nat := (∑ v, c v) - maxCount c

def past [Fintype I] (c : I → V → Nat) (x : I → V) : Nat := ∑ i, cost (c i) (x i)

def minPast [Fintype I] (c : I → V → Nat) : Nat := ∑ i, minCost (c i)

omit [DecidableEq V] in
theorem le_maxCount (c : V → Nat) (x : V) : c x ≤ maxCount c :=
  Finset.le_sup (mem_univ x)

omit [DecidableEq V] in
theorem maxCount_le (c : V → Nat) (k : Nat) (h : ∀ x, c x ≤ k) : maxCount c ≤ k :=
  Finset.sup_le fun x _ => h x

theorem min_le_secondCount (c : V → Nat) {x y : V} (hxy : x ≠ y) :
    min (c x) (c y) ≤ secondCount c := by
  unfold secondCount
  exact Finset.le_sup_of_le (mem_univ (x, y)) (by simp [hxy])

theorem secondCount_le (c : V → Nat) (k : Nat)
    (h : ∀ x y, x ≠ y → min (c x) (c y) ≤ k) : secondCount c ≤ k := by
  apply Finset.sup_le
  rintro ⟨x, y⟩ _
  by_cases hxy : x = y
  · simp [hxy]
  · simpa [hxy] using h x y hxy

theorem secondCount_le_maxCount (c : V → Nat) : secondCount c ≤ maxCount c :=
  secondCount_le c _ fun x y _ => (min_le_left (c x) (c y)).trans (le_maxCount c x)

omit [DecidableEq V] in
theorem maxCount_eq (c : V → Nat) (top : V) (htop : ∀ x, c x ≤ c top) :
    maxCount c = c top :=
  le_antisymm (maxCount_le c _ htop) (le_maxCount c top)

theorem secondCount_eq (c : V → Nat) (top runner : V) (hne : top ≠ runner)
    (htop : ∀ x, c x ≤ c top) (hrunner : ∀ x, x ≠ top → c x ≤ c runner) :
    secondCount c = c runner := by
  apply le_antisymm
  · apply secondCount_le
    intro x y hxy
    by_cases hxt : x = top
    · exact (min_le_right (c x) (c y)).trans (hrunner y (by
        intro hyt
        exact hxy (hxt.trans hyt.symm)))
    · exact (min_le_left (c x) (c y)).trans (hrunner x hxt)
  · simpa [min_eq_right (htop runner)] using min_le_secondCount c hne

theorem gap_eq (c : V → Nat) (top runner : V) (hne : top ≠ runner)
    (htop : ∀ x, c x ≤ c top) (hrunner : ∀ x, x ≠ top → c x ≤ c runner) :
    gap c = c top - c runner := by
  rw [gap, maxCount_eq c top htop, secondCount_eq c top runner hne htop hrunner]

omit [DecidableEq V] in
theorem exists_top (c : V → Nat) [Nonempty V] : ∃ x, c x = maxCount c := by
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_sup (univ : Finset V) Finset.univ_nonempty c
  exact ⟨x, hx.symm⟩

theorem exists_top_runner (c : V → Nat) [Nontrivial V] :
    ∃ top runner, top ≠ runner ∧ (∀ x, c x ≤ c top) ∧ ∀ x, x ≠ top → c x ≤ c runner := by
  obtain ⟨top, htop⟩ := exists_top c
  obtain ⟨y, hy⟩ := exists_ne top
  have hs : (univ.erase top : Finset V).Nonempty := ⟨y, mem_erase.mpr ⟨hy, mem_univ y⟩⟩
  obtain ⟨runner, hmem, hrunner⟩ := Finset.exists_mem_eq_sup (univ.erase top) hs c
  refine ⟨top, runner, (mem_erase.mp hmem).1.symm, ?_, ?_⟩
  · intro x
    simpa [htop] using le_maxCount c x
  · intro x hx
    rw [← hrunner]
    exact Finset.le_sup (mem_erase.mpr ⟨hx, mem_univ x⟩)

theorem le_secondCount_of_ne_top (c : V → Nat) {top x : V}
    (htop : c top = maxCount c) (hx : x ≠ top) : c x ≤ secondCount c := by
  have h := le_maxCount c x
  rw [← htop] at h
  simpa [min_eq_left h] using min_le_secondCount c hx

omit [DecidableEq V] in
theorem maxCount_le_sum (c : V → Nat) : maxCount c ≤ ∑ v, c v :=
  maxCount_le c _ fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)

omit [DecidableEq V] in
theorem cost_eq (c : V → Nat) (x : V) : cost c x = minCost c + (maxCount c - c x) := by
  have := maxCount_le_sum c
  have := le_maxCount c x
  unfold cost minCost
  omega

omit [DecidableEq V] in
theorem past_eq [Fintype I] (c : I → V → Nat) (x : I → V) :
    past c x = minPast c + ∑ i, (maxCount (c i) - c i (x i)) := by
  simp only [past, minPast, cost_eq, sum_add_distrib]

omit [DecidableEq V] in
theorem past_eq_minPast [Fintype I] (c : I → V → Nat) (x : I → V)
    (hx : ∀ i, c i (x i) = maxCount (c i)) : past c x = minPast c := by
  simp [past_eq, hx]

theorem unique_of_deficit_zero [Fintype I] (c : I → V → Nat) (e : Nat) (x y : I → V)
    (hx : ∀ i, c i (x i) = maxCount (c i)) (hd : ∀ i, deficit (e - minPast c) (c i) = 0)
    (hy : past c y ≤ e) : y = x := by
  funext i
  by_contra hne
  have hsecond := le_secondCount_of_ne_top (c i) (hx i) hne
  have hsum := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun j => maxCount (c j) - c j (y j)) (mem_univ i)
  rw [past_eq] at hy
  specialize hd i
  unfold deficit gap at hd
  omega

def bump (c : V → Nat) (x : V) (y : V) : Nat := c y + if y = x then 1 else 0

omit [Fintype V] in
@[local simp] theorem bump_same (c : V → Nat) (x : V) : bump c x x = c x + 1 := by simp [bump]

omit [Fintype V] in
theorem bump_other (c : V → Nat) (x y : V) (h : y ≠ x) : bump c x y = c y := by
  simp [bump, h]

omit [Fintype V] in
theorem le_bump (c : V → Nat) (x y : V) : c y ≤ bump c x y := by
  by_cases h : y = x
  · subst y
    simp
  · simp [bump_other c x y h]

omit [Fintype V] in
theorem bump_le_add_one (c : V → Nat) (x y : V) : bump c x y ≤ c y + 1 := by
  by_cases h : y = x
  · subst y
    simp
  · simp [bump_other c x y h]

theorem sum_bump (c : V → Nat) (x : V) : (∑ v, bump c x v) = (∑ v, c v) + 1 := by
  have he : (univ.erase x : Finset V).sum (bump c x) = (univ.erase x : Finset V).sum c := by
    apply sum_congr rfl
    intro v hv
    exact bump_other c x v (mem_erase.mp hv).1
  rw [← sum_erase_add univ (bump c x) (mem_univ x), ← sum_erase_add univ c (mem_univ x), he,
    bump_same, Nat.add_assoc]

theorem maxCount_bump_top (c : V → Nat) (x : V) (hx : c x = maxCount c) :
    maxCount (bump c x) = maxCount c + 1 := by
  apply le_antisymm
  · exact maxCount_le _ _ fun y => (bump_le_add_one c x y).trans
      (Nat.add_le_add_right (le_maxCount c y) 1)
  · simpa [hx] using le_maxCount (bump c x) x

theorem maxCount_bump_other (c : V → Nat) (x : V) (hx : c x < maxCount c) :
    maxCount (bump c x) = maxCount c := by
  apply le_antisymm
  · apply maxCount_le
    intro y
    by_cases hy : y = x
    · subst y
      simpa using Nat.succ_le_of_lt hx
    · rw [bump_other c x y hy]
      exact le_maxCount c y
  · exact maxCount_le c _ fun y => (le_bump c x y).trans (le_maxCount (bump c x) y)

theorem secondCount_le_bump (c : V → Nat) (x : V) :
    secondCount c ≤ secondCount (bump c x) := by
  apply secondCount_le
  intro y z hyz
  exact (min_le_min (le_bump c x y) (le_bump c x z)).trans
    (min_le_secondCount (bump c x) hyz)

theorem secondCount_bump_le (c : V → Nat) (x : V) :
    secondCount (bump c x) ≤ secondCount c + 1 := by
  apply secondCount_le
  intro y z hyz
  have hy := bump_le_add_one c x y
  have hz := bump_le_add_one c x z
  have hh := min_le_secondCount c hyz
  omega

theorem secondCount_bump_top (c : V → Nat) (x : V) (hx : c x = maxCount c) :
    secondCount (bump c x) = secondCount c := by
  apply le_antisymm _ (secondCount_le_bump c x)
  apply secondCount_le
  intro y z hyz
  by_cases hy : y = x
  · subst y
    rw [bump_other c x z hyz.symm]
    exact (min_le_right _ _).trans (le_secondCount_of_ne_top c hx hyz.symm)
  · by_cases hz : z = x
    · subst z
      rw [bump_other c x y hy]
      exact (min_le_left _ _).trans (le_secondCount_of_ne_top c hx hy)
    · rw [bump_other c x y hy, bump_other c x z hz]
      exact min_le_secondCount c hyz

theorem minCost_bump_top (c : V → Nat) (x : V) (hx : c x = maxCount c) :
    minCost (bump c x) = minCost c := by
  rw [minCost, sum_bump, maxCount_bump_top c x hx]
  unfold minCost
  omega

theorem minCost_bump_other (c : V → Nat) (x : V) (hx : c x < maxCount c) :
    minCost (bump c x) = minCost c + 1 := by
  have := maxCount_le_sum c
  rw [minCost, sum_bump, maxCount_bump_other c x hx]
  unfold minCost
  omega

theorem gap_bump_top (c : V → Nat) (x : V) (hx : c x = maxCount c) :
    gap (bump c x) = gap c + 1 := by
  have := secondCount_le_maxCount c
  rw [gap, maxCount_bump_top c x hx, secondCount_bump_top c x hx, gap]
  omega

theorem gap_le_bump_add_one (c : V → Nat) (x : V) : gap c ≤ gap (bump c x) + 1 := by
  by_cases hx : c x = maxCount c
  · rw [gap_bump_top c x hx]
    omega
  · have hlt := lt_of_le_of_ne (le_maxCount c x) hx
    have := secondCount_bump_le c x
    rw [gap, gap, maxCount_bump_other c x hlt]
    omega

theorem cost_bump (c : V → Nat) (x y : V) :
    cost (bump c x) y = cost c y + (if y = x then 0 else 1) := by
  have hsum := (le_maxCount c y).trans (maxCount_le_sum c)
  unfold cost
  rw [sum_bump]
  simp only [bump]
  split <;> omega

def step (c : V → Nat) : Option V → V → Nat
  | none => c
  | some x => bump c x

def batch (c : V → Nat) (rs : List (Option V)) : V → Nat := rs.foldl step c

def erasures (rs : List (Option V)) : Nat := rs.countP Option.isNone

def mismatches (x : V) (rs : List (Option V)) : Nat :=
  rs.countP (fun r => match r with | none => false | some y => decide (x ≠ y))

theorem cost_batch (c : V → Nat) (rs : List (Option V)) (x : V) :
    cost (batch c rs) x = cost c x + mismatches x rs := by
  induction rs generalizing c with
  | nil => simp [batch, mismatches]
  | cons r rs ih =>
    change cost (batch (step c r) rs) x = cost c x + mismatches x (r :: rs)
    rw [ih]
    cases r with
    | none => simp [step, mismatches]
    | some y =>
      simp only [step, cost_bump, mismatches, List.countP_cons]
      by_cases h : x = y
      · simp [h]
      · simp [h]
        omega

theorem batch_bounds (c : V → Nat) (rs : List (Option V)) :
    minCost c ≤ minCost (batch c rs) ∧
      gap c + rs.length ≤ gap (batch c rs) + erasures rs +
        2 * (minCost (batch c rs) - minCost c) := by
  induction rs generalizing c with
  | nil => simp [batch, erasures]
  | cons r rs ih =>
    change minCost c ≤ minCost (batch (step c r) rs) ∧
      gap c + (rs.length + 1) ≤ gap (batch (step c r) rs) + erasures (r :: rs) +
        2 * (minCost (batch (step c r) rs) - minCost c)
    cases r with
    | none =>
      obtain ⟨hm, hg⟩ := ih c
      simp only [step, erasures, List.countP_cons, Option.isNone_none]
      change minCost c ≤ minCost (batch c rs) ∧
        gap c + (rs.length + 1) ≤ gap (batch c rs) + (erasures rs + 1) +
          2 * (minCost (batch c rs) - minCost c)
      exact ⟨hm, by omega⟩
    | some x =>
      obtain ⟨hm, hg⟩ := ih (bump c x)
      simp only [step, erasures, List.countP_cons, Option.isNone_some]
      change minCost c ≤ minCost (batch (bump c x) rs) ∧
        gap c + (rs.length + 1) ≤ gap (batch (bump c x) rs) + erasures rs +
          2 * (minCost (batch (bump c x) rs) - minCost c)
      by_cases hx : c x = maxCount c
      · rw [minCost_bump_top c x hx] at hm hg
        rw [gap_bump_top c x hx] at hg
        exact ⟨hm, by omega⟩
      · have hlt := lt_of_le_of_ne (le_maxCount c x) hx
        rw [minCost_bump_other c x hlt] at hm hg
        have hgap := gap_le_bump_add_one c x
        exact ⟨by omega, by omega⟩

def afterBatch (c : I → V → Nat) (rs : I → List (Option V)) : I → V → Nat :=
  fun i => batch (c i) (rs i)

def batchLoss (c : I → V → Nat) (rs : I → List (Option V)) (i : I) : Nat :=
  minCost (afterBatch c rs i) - minCost (c i)

theorem minPast_afterBatch [Fintype I] (c : I → V → Nat) (rs : I → List (Option V)) :
    minPast (afterBatch c rs) = minPast c + ∑ i, batchLoss c rs i := by
  unfold minPast
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hm := (batch_bounds (c i) (rs i)).1
  change minCost (batch (c i) (rs i)) =
    minCost (c i) + (minCost (batch (c i) (rs i)) - minCost (c i))
  omega

theorem deficit_afterBatch [Fintype I] (c : I → V → Nat) (rs : I → List (Option V))
    (E : Nat) (hlen : ∀ i, (rs i).length = deficit E (c i))
    (hfeasible : (∑ i, batchLoss c rs i) ≤ E) (i : I) :
    deficit (E - ∑ j, batchLoss c rs j) (afterBatch c rs i) ≤
      erasures (rs i) + 2 * batchLoss c rs i - ∑ j, batchLoss c rs j := by
  by_cases hi : deficit E (c i) = 0
  · have hempty : rs i = [] := List.length_eq_zero_iff.mp ((hlen i).trans hi)
    have hgap : gap (afterBatch c rs i) = gap (c i) := by simp [afterBatch, hempty, batch]
    unfold deficit at hi ⊢
    rw [hgap]
    omega
  · have hb := (batch_bounds (c i) (rs i)).2
    change gap (c i) + (rs i).length ≤
      gap (afterBatch c rs i) + erasures (rs i) + 2 * batchLoss c rs i at hb
    rw [hlen] at hb
    unfold deficit at hi hb ⊢
    omega

omit [Fintype V] [DecidableEq V] in
theorem two_le_sum [Fintype I] (l : I → Nat) {i j : I} (hne : i ≠ j) :
    l i + l j ≤ ∑ k, l k := by
  classical
  rw [← sum_erase_add univ l (mem_univ j)]
  exact Nat.add_le_add_right
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne, mem_univ i⟩)) _

omit [Fintype V] [DecidableEq V] in
theorem sum_excess_le [Fintype I] (l : I → Nat) :
    (∑ i, (2 * l i - ∑ j, l j)) ≤ ∑ j, l j := by
  classical
  by_cases hex : ∃ i, (∑ j, l j) < 2 * l i
  · obtain ⟨i, hi⟩ := hex
    rw [← sum_erase_add univ (fun k => 2 * l k - ∑ j, l j) (mem_univ i)]
    have hz : (univ.erase i : Finset I).sum (fun k => 2 * l k - ∑ j, l j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have ht := two_le_sum l (mem_erase.mp hj).1
      omega
    have hl := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (f := l) (mem_univ i)
    omega
  · have hz : (∑ i, (2 * l i - ∑ j, l j)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi : ¬ (∑ j, l j) < 2 * l i := fun hp => hex ⟨i, hp⟩
      omega
    simp [hz]

omit [Fintype V] [DecidableEq V] in
theorem sum_batch_deficits_le [Fintype I] (d h l : I → Nat)
    (hd : ∀ i, d i ≤ h i + 2 * l i - ∑ j, l j) :
    (∑ i, d i) ≤ (∑ i, h i) + ∑ i, l i := by
  have hs : (∑ i, d i) ≤ ∑ i, (h i + (2 * l i - ∑ j, l j)) := by
    apply Finset.sum_le_sum
    intro i _
    have := hd i
    omega
  rw [sum_add_distrib] at hs
  exact hs.trans (Nat.add_le_add_left (sum_excess_le l) _)

omit [Fintype V] [DecidableEq V] in
theorem two_erasures_of_two_survivors [Fintype I] (d h l : I → Nat)
    (hd : ∀ i, d i ≤ h i + 2 * l i - ∑ j, l j)
    {i j : I} (hne : i ≠ j) (hi : 0 < d i) (hj : 0 < d j) :
    2 ≤ ∑ k, h k := by
  have hli := hd i
  have hlj := hd j
  have hl := two_le_sum l hne
  have hh := two_le_sum h hne
  omega

theorem eq_at_inactive [Fintype I] (c : I → V → Nat) (e : Nat) (x : I → V)
    (hy : past c x ≤ e) (i : I) (top : V) (htop : c i top = maxCount (c i))
    (hd : deficit (e - minPast c) (c i) = 0) : x i = top := by
  by_contra hne
  have hsecond := le_secondCount_of_ne_top (c i) htop hne
  have hsum := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun j => maxCount (c j) - c j (x j)) (mem_univ i)
  rw [past_eq] at hy
  unfold deficit gap at hd
  omega

omit [DecidableEq V] in
theorem minPast_le_past [Fintype I] (c : I → V → Nat) (x : I → V) : minPast c ≤ past c x := by
  rw [past_eq]
  omega

theorem two_pasts_lower [Fintype I] (c : I → V → Nat) (x y : I → V) {i : I}
    (hne : x i ≠ y i) : 2 * minPast c + gap (c i) ≤ past c x + past c y := by
  have hx := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun j => maxCount (c j) - c j (x j)) (mem_univ i)
  have hy := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun j => maxCount (c j) - c j (y j)) (mem_univ i)
  have hcx := le_maxCount (c i) (x i)
  have hcy := le_maxCount (c i) (y i)
  have hs := min_le_secondCount (c i) hne
  rw [past_eq c x, past_eq c y]
  unfold gap
  omega

omit [Fintype V] in
theorem distinct_mismatches (x y : V) (hne : x ≠ y) (rs : List (Option V)) :
    rs.length ≤ mismatches x rs + mismatches y rs + erasures rs := by
  induction rs with
  | nil => simp [mismatches, erasures]
  | cons r rs ih =>
    cases r with
    | none =>
      simp only [List.length_cons, mismatches, erasures, List.countP_cons, Option.isNone_none]
      change rs.length + 1 ≤ mismatches x rs + mismatches y rs + (erasures rs + 1)
      omega
    | some v =>
      simp only [List.length_cons, mismatches, erasures, List.countP_cons, Option.isNone_some]
      by_cases hx : x = v
      · have hy : y ≠ v := fun h => hne (hx.trans h.symm)
        simp only [hx, hy, reduceCtorEq, ne_eq, not_true_eq_false, decide_false, not_false_eq_true,
          decide_true]
        subst v
        change rs.length + 1 ≤ mismatches x rs + (mismatches y rs + 1) + erasures rs
        omega
      · by_cases hy : y = v
        · simp only [hy, hx, reduceCtorEq, ne_eq, not_true_eq_false, decide_false, not_false_eq_true,
            decide_true]
          subst v
          change rs.length + 1 ≤ (mismatches x rs + 1) + mismatches y rs + erasures rs
          omega
        · have hdx : decide (x ≠ v) = true := by simp [hx]
          have hdy : decide (y ≠ v) = true := by simp [hy]
          simp only [hdx, hdy]
          change rs.length + 1 ≤ (mismatches x rs + 1) + (mismatches y rs + 1) + erasures rs
          omega

theorem singleSite_resolves [Fintype I] (c : I → V → Nat) (e z : Nat) (i : I)
    (rs : List (Option V))
    (ha : 0 < deficit (e - minPast c) (c i))
    (hi : ∀ j, j ≠ i → deficit (e - minPast c) (c j) = 0)
    (hlen : deficit (e - minPast c) (c i) + (e - minPast c) + z ≤ rs.length)
    (hz : erasures rs ≤ z)
    (x y : I → V)
    (hx : past c x + mismatches (x i) rs ≤ e)
    (hy : past c y + mismatches (y i) rs ≤ e) : x = y := by
  have he := minPast_le_past c x
  funext j
  by_cases hji : j = i
  · subst j
    by_contra hne
    have hcost := two_pasts_lower c x y hne
    have hreads := distinct_mismatches (x i) (y i) hne rs
    unfold deficit at ha hlen
    omega
  · let _ : Nonempty V := ⟨x j⟩
    obtain ⟨top, htop⟩ := exists_top (c j)
    exact (eq_at_inactive c e x (by omega) j top htop (hi j hji)).trans
      (eq_at_inactive c e y (by omega) j top htop (hi j hji)).symm

omit [Fintype V] [DecidableEq V] in
theorem continuation_price_le [Fintype I] (d h l : I → Nat) (E z : Nat)
    (hd : ∀ i, d i ≤ h i + 2 * l i - ∑ j, l j)
    (hE : (∑ j, l j) ≤ E) (hz : (∑ j, h j) ≤ z) :
    (∑ i, d i) + (E - ∑ j, l j) + (z - ∑ j, h j) ≤ E + z := by
  have := sum_batch_deficits_le d h l hd
  omega

omit [Fintype V] [DecidableEq V] in
theorem two_survivors_round_budget [Fintype I] (d h l : I → Nat) (E z : Nat)
    (hd : ∀ i, d i ≤ h i + 2 * l i - ∑ j, l j)
    (hz : (∑ j, h j) ≤ z)
    {i j : I} (hne : i ≠ j) (hi : 0 < d i) (hj : 0 < d j) :
    (z - ∑ j, h j) + (if E - ∑ j, l j = 0 then 0 else 1) + 2 ≤
      z + (if E = 0 then 0 else 1) := by
  have := two_erasures_of_two_survivors d h l hd hne hi hj
  split <;> split <;> omega

theorem batch_truthful (c : V → Nat) (top : V) (rs : List (Option V))
    (htop : c top = maxCount c) (hreads : ∀ r ∈ rs, r = none ∨ r = some top) :
    batch c rs top = maxCount (batch c rs) ∧ minCost (batch c rs) = minCost c ∧
      gap (batch c rs) = gap c + (rs.length - erasures rs) := by
  induction rs generalizing c with
  | nil => simp [batch, erasures, htop]
  | cons r rs ih =>
    have htail : ∀ s ∈ rs, s = none ∨ s = some top :=
      fun s hs => hreads s (List.mem_cons_of_mem r hs)
    have hhead := hreads r List.mem_cons_self
    change batch (step c r) rs top = maxCount (batch (step c r) rs) ∧
      minCost (batch (step c r) rs) = minCost c ∧
      gap (batch (step c r) rs) = gap c + ((rs.length + 1) - erasures (r :: rs))
    rcases hhead with rfl | rfl
    · obtain ⟨hmax, hmin, hgap⟩ := ih c htop htail
      refine ⟨hmax, hmin, ?_⟩
      simp only [step, erasures, List.countP_cons, Option.isNone_none]
      change gap (batch c rs) = gap c + (rs.length + 1 - (erasures rs + 1))
      omega
    · have hbump : bump c top top = maxCount (bump c top) := by
        simp [maxCount_bump_top c top htop, htop]
      obtain ⟨hmax, hmin, hgap⟩ := ih (bump c top) hbump htail
      refine ⟨hmax, hmin.trans (minCost_bump_top c top htop), ?_⟩
      have hle : erasures rs ≤ rs.length := List.countP_le_length
      rw [gap_bump_top c top htop] at hgap
      simp only [step, erasures, List.countP_cons, Option.isNone_some]
      change gap (batch (bump c top) rs) = gap c + (rs.length + 1 - erasures rs)
      omega

theorem past_afterBatch [Fintype I] (c : I → V → Nat) (rs : I → List (Option V))
    (x : I → V) :
    past (afterBatch c rs) x = past c x + ∑ i, mismatches (x i) (rs i) := by
  simp only [past, afterBatch, cost_batch, sum_add_distrib]

omit [DecidableEq V] in
theorem past_replace [Fintype I] [DecidableEq I] (c : I → V → Nat) (top : I → V)
    (i : I) (v : V) (htop : ∀ j, c j (top j) = maxCount (c j)) :
    past c (fun j => if j = i then v else top j) =
      past c top + (maxCount (c i) - c i v) := by
  rw [past_eq c, past_eq_minPast c top htop]
  rw [← sum_erase_add univ (fun j => maxCount (c j) -
    c j (if j = i then v else top j)) (mem_univ i)]
  have hz : (univ.erase i : Finset I).sum (fun j => maxCount (c j) -
      c j (if j = i then v else top j)) = 0 := by
    apply sum_eq_zero
    intro j hj
    simp only [ite_eq_right (mem_erase.mp hj).1, htop j, Nat.sub_self]
  simp [hz]

theorem past_replace_runner [Fintype I] [DecidableEq I] (c : I → V → Nat)
    (top runner : I → V)
    (hmode : ∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
      ∀ v, v ≠ top i → c i v ≤ c i (runner i)) (i : I) :
    past c (fun j => if j = i then runner j else top j) = past c top + gap (c i) := by
  have htop : ∀ j, c j (top j) = maxCount (c j) := fun j =>
    (maxCount_eq (c j) (top j) (hmode j).2.1).symm
  have heq : (fun j => if j = i then runner j else top j) =
      (fun j => if j = i then runner i else top j) := by
    funext j
    by_cases h : j = i
    · subst j
      rfl
    · simp [h]
  rw [heq, past_replace c top i (runner i) htop, ← htop i]
  rw [gap_eq (c i) (top i) (runner i) (hmode i).1 (hmode i).2.1 (hmode i).2.2]

omit [Fintype V] [DecidableEq V] in
theorem erasures_le_length (rs : List (Option V)) : erasures rs ≤ rs.length :=
  List.countP_le_length

theorem minPast_afterTruthful [Fintype I] (c : I → V → Nat) (rs : I → List (Option V))
    (top : I → V) (htop : ∀ i, c i (top i) = maxCount (c i))
    (hreads : ∀ i, ∀ r ∈ rs i, r = none ∨ r = some (top i)) :
    minPast (afterBatch c rs) = minPast c := by
  unfold minPast
  apply sum_congr rfl
  intro i _
  exact (batch_truthful (c i) (top i) (rs i) (htop i) (hreads i)).2.1

theorem truthful_deficit_exact (c : V → Nat) (rs : List (Option V)) (top : V) (E : Nat)
    (htop : c top = maxCount c) (hreads : ∀ r ∈ rs, r = none ∨ r = some top)
    (hlen : rs.length ≤ deficit E c) :
    deficit E c = deficit E (batch c rs) + (rs.length - erasures rs) := by
  have hgap := (batch_truthful c top rs htop hreads).2.2
  unfold deficit at hlen ⊢
  omega

theorem truthful_deficit_pos (c : V → Nat) (rs : List (Option V)) (top : V) (E : Nat)
    (htop : c top = maxCount c) (hreads : ∀ r ∈ rs, r = none ∨ r = some top)
    (hlt : rs.length - erasures rs < deficit E c) :
    0 < deficit E (batch c rs) := by
  have hgap := (batch_truthful c top rs htop hreads).2.2
  unfold deficit at hlt ⊢
  omega

theorem sum_deficit_afterTruthful [Fintype I] (c : I → V → Nat) (rs : I → List (Option V))
    (top : I → V) (E : Nat)
    (htop : ∀ i, c i (top i) = maxCount (c i))
    (hreads : ∀ i, ∀ r ∈ rs i, r = none ∨ r = some (top i))
    (hlen : ∀ i, (rs i).length ≤ deficit E (c i)) :
    (∑ i, deficit E (c i)) =
      (∑ i, deficit E (afterBatch c rs i)) + ∑ i, ((rs i).length - erasures (rs i)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  exact truthful_deficit_exact (c i) (rs i) (top i) E (htop i) (hreads i) (hlen i)

theorem tight_truthful_price [Fintype I] (c : I → V → Nat) (rs : I → List (Option V))
    (top : I → V) (E z : Nat)
    (htop : ∀ i, c i (top i) = maxCount (c i))
    (hreads : ∀ i, ∀ r ∈ rs i, r = none ∨ r = some (top i))
    (hlen : ∀ i, (rs i).length ≤ deficit E (c i))
    (hz : (∑ i, erasures (rs i)) ≤ z) :
    (∑ i, deficit E (afterBatch c rs i)) + E + (z - ∑ i, erasures (rs i)) =
      (∑ i, deficit E (c i)) + E + z - ∑ i, (rs i).length := by
  have hd := sum_deficit_afterTruthful c rs top E htop hreads hlen
  have hqueries : (∑ i, (rs i).length) =
      (∑ i, ((rs i).length - erasures (rs i))) + ∑ i, erasures (rs i) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have := erasures_le_length (rs i)
    omega
  omega

end Counts

namespace Batch

open scoped BigOperators

variable {I V A : Type} [DecidableEq I] [DecidableEq V] [DecidableEq A] [Fintype A] [Fintype I]

def site {W : Type} [Fintype W] (q : W → Option I) (i : I) : Nat :=
  (Finset.univ.filter fun j => q j = some i).card

def asked {W : Type} [Fintype W] (q : W → Option I) : Nat :=
  (Finset.univ.filter fun j => (q j).isSome).card

omit [DecidableEq A] [Fintype A] in
theorem sum_fibers (s : Finset A) (q : A → Option I) :
    (∑ i : I, (s.filter fun a => q a = some i).card) =
      (s.filter fun a => (q a).isSome).card := by
  classical
  have hf := Finset.sum_card_fiberwise_eq_card_filter s
    (Finset.univ.image (Option.some : I → Option I)) q
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hf
  rw [hf]
  congr 1
  ext j
  cases h : q j <;> simp [h]

omit [DecidableEq A] in
theorem sum_site (q : A → Option I) : (∑ i, site q i) = asked q :=
  sum_fibers Finset.univ q

theorem exists_query_vector (d : I → Nat) (w : Nat) (hw : (∑ i, d i) ≤ w) :
    ∃ q : Fin w → Option I, (∀ i, site q i = d i) ∧ asked q = ∑ i, d i := by
  classical
  let n := ∑ i, d i
  have hn : Fintype.card ((i : I) × Fin (d i)) = n := by simp [n]
  let encode := Fintype.equivFinOfCardEq hn
  let q : Fin w → Option I := fun j =>
    if h : j.val < n then some (encode.symm ⟨j.val,h⟩).1 else none
  let emb (i : I) : Fin (d i) ↪ Fin w :=
    ⟨fun k => Fin.castLE hw (encode ⟨i,k⟩), fun x y h => by
      have hv := congrArg (fun p : Fin w => p.val) h
      have h' : encode ⟨i,x⟩ = encode ⟨i,y⟩ := Fin.ext hv
      exact sigma_mk_injective (i := i) (encode.injective h')⟩
  have atEmb (i : I) (k : Fin (d i)) : q (emb i k) = some i := by
    have h : (emb i k).val < n := (encode ⟨i,k⟩).isLt
    have h' : (⟨(emb i k).val,h⟩ : Fin n) = encode ⟨i,k⟩ := Fin.ext rfl
    simp only [q, dite_eq_left h, h', Equiv.symm_apply_apply]
  have cardEach (i : I) : site q i = d i := by
    have he : (Finset.univ.filter fun j : Fin w => q j = some i) =
        Finset.univ.map (emb i) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        by_cases hj : j.val < n
        · rcases htag : encode.symm ⟨j.val,hj⟩ with ⟨r,k⟩
          have hr : r = i := by simpa [q,hj,htag] using h
          subst r
          refine ⟨k, ?_⟩
          apply Fin.ext
          have hval : encode ⟨i,k⟩ = ⟨j.val,hj⟩ := by rw [← htag]; simp
          exact congrArg (fun z : Fin n => z.val) hval
        · simp [q,hj] at h
      · rintro ⟨k,rfl⟩
        exact atEmb i k
    simp [site,he]
  refine ⟨q, cardEach, ?_⟩
  rw [← sum_site q]
  exact Finset.sum_congr rfl (fun i _ => cardEach i)

noncomputable def replies (q : A → Option I) (s : A → Option V) (i : I) : List (Option V) :=
  (Finset.univ.filter fun j => q j = some i).toList.map s

omit [DecidableEq V] [DecidableEq A] [Fintype I] in
theorem length_replies (q : A → Option I) (s : A → Option V) (i : I) :
    (replies q s i).length = site q i := by
  simp [replies,site]

omit [DecidableEq V] [Fintype I] in
theorem count_replies (q : A → Option I) (s : A → Option V) (i : I) (p : Option V → Bool) :
    (replies q s i).countP p = (Finset.univ.filter fun j => q j = some i ∧ p (s j)).card := by
  let S : Finset A := Finset.univ.filter fun j => q j = some i
  have ha := (Finset.nodup_toList S).card_eq_countP (P := fun j => p (s j))
  simpa [replies,S,Finset.filter_filter,Function.comp_def] using ha.symm

omit [DecidableEq V] [DecidableEq A] in
theorem sum_erasures (q : A → Option I) (s : A → Option V) :
    (∑ i, (replies q s i).countP Option.isNone) =
      (Finset.univ.filter fun j => (q j).isSome ∧ (s j).isNone).card := by
  classical
  let F : Finset A := Finset.univ.filter fun j => (s j).isNone
  calc
    (∑ i, (replies q s i).countP Option.isNone) = ∑ i, (F.filter fun j => q j = some i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [count_replies]
      simp [F,Finset.filter_filter,and_comm]
    _ = (F.filter fun j => (q j).isSome).card := sum_fibers F q
    _ = _ := by simp [F,Finset.filter_filter,and_comm]

def wrong (x : V) : Option V → Bool
  | none => false
  | some y => decide (x ≠ y)

theorem wrong_iff (s : Option V) (x : V) : wrong x s ↔ s.isSome ∧ s ≠ some x := by
  cases s <;> simp [wrong,ne_comm]

omit [DecidableEq A] in
theorem sum_wrong (q : A → Option I) (s : A → Option V) (x : I → V) :
    (∑ i, (replies q s i).countP (wrong (x i))) =
      (Finset.univ.filter fun j => (s j).isSome ∧ ∃ i, q j = some i ∧ s j ≠ some (x i)).card := by
  classical
  let F : Finset A := Finset.univ.filter fun j => (s j).isSome ∧ ∃ i, q j = some i ∧ s j ≠ some (x i)
  calc
    (∑ i, (replies q s i).countP (wrong (x i))) = ∑ i, (F.filter fun j => q j = some i).card := by
      apply Finset.sum_congr rfl
      intro i _
      rw [count_replies]
      congr 1
      ext j
      simp only [F,Finset.mem_filter,Finset.mem_univ,true_and,wrong_iff]
      constructor
      · rintro ⟨h,hs,hn⟩
        exact ⟨⟨hs,⟨i,h,hn⟩⟩,h⟩
      · rintro ⟨⟨hs,k,hk,hn⟩,hi⟩
        have he : k = i := Option.some.inj (hk.symm.trans hi)
        exact ⟨hi,hs,he ▸ hn⟩
    _ = (F.filter fun j => (q j).isSome).card := sum_fibers F q
    _ = F.card := by
      rw [Finset.filter_true_of_mem]
      intro j hj
      obtain ⟨i,hi,hn⟩ := (Finset.mem_filter.mp hj).2.2
      simp [hi]

end Batch

namespace Protocol

noncomputable section ProtocolContext

variable {I V A : Type*}

def count [Fintype A] (p : A → Prop) : Nat :=
  (@Finset.filter A p (fun a => Classical.propDecidable (p a)) Finset.univ).card

def queries [Fintype A] (q : A → Option I) : Nat :=
  count (fun j => (q j).isSome)

def erasures [Fintype A] (q : A → Option I) (s : A → Option V) : Nat :=
  count (fun j => (q j).isSome ∧ (s j).isNone)

def mismatches [Fintype A] (q : A → Option I) (s : A → Option V) (x : I → V) : Nat :=
  count (fun j => (s j).isSome ∧ ∃ i, q j = some i ∧ s j ≠ some (x i))

def Legal (q : A → Option I) (s : A → Option V) : Prop :=
  ∀ j, q j = none → s j = none

abbrev Slots (b width : Nat) := Fin b × Fin width
abbrev Transcript (V : Type*) (b width : Nat) := Slots b width → Option V

def Solve (past : (I → V) → Nat) (e z b width budget : Nat) : Prop :=
  ∃ (f : Slots b width → Transcript V b width → Option I)
    (decode : Transcript V b width → I → V),
    (∀ j s t, (∀ h : Slots b width, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t, queries (fun j => f j t) ≤ budget) ∧
    ∀ x t, Legal (fun j => f j t) t →
      erasures (fun j => f j t) t ≤ z →
      past x + mismatches (fun j => f j t) t x ≤ e → decode t = x

variable {b width budget e z : Nat} {past : (I → V) → Nat}

def row {X : Type*} (t : Slots (b + 1) width → X) (k : Fin width) : X := t (0, k)

def tail {X : Type*} (t : Slots (b + 1) width → X) (j : Slots b width) : X :=
  t (j.1.succ, j.2)

def join {X : Type*} (s : Fin width → X) (t : Slots b width → X)
    (j : Slots (b + 1) width) : X :=
  Fin.cases s (fun i k => t (i, k)) j.1 j.2

@[local simp] theorem join_zero {X : Type*} (s : Fin width → X) (t : Slots b width → X)
    (k : Fin width) : join s t (0, k) = s k := rfl

@[local simp] theorem join_succ {X : Type*} (s : Fin width → X) (t : Slots b width → X)
    (j : Slots b width) : join s t (j.1.succ, j.2) = t j := by
  cases j
  rfl

@[local simp] theorem row_join {X : Type*} (s : Fin width → X) (t : Slots b width → X) :
    row (join s t) = s := rfl

@[local simp] theorem tail_join {X : Type*} (s : Fin width → X) (t : Slots b width → X) :
    tail (join s t) = t := funext (join_succ s t)

theorem count_rows (p : Slots (b + 1) width → Prop) :
    count p = count (row p) + count (tail p) := by
  simp only [count, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_succ, row, tail]
  rfl

theorem queries_rows (q : Slots (b + 1) width → Option I) :
    queries q = queries (row q) + queries (tail q) :=
  count_rows _

theorem erasures_rows (q : Slots (b + 1) width → Option I) (s : Transcript V (b + 1) width) :
    erasures q s = erasures (row q) (row s) + erasures (tail q) (tail s) :=
  count_rows _

theorem mismatches_rows (q : Slots (b + 1) width → Option I)
    (s : Transcript V (b + 1) width) (x : I → V) :
    mismatches q s x = mismatches (row q) (row s) x + mismatches (tail q) (tail s) x :=
  count_rows _

theorem legal_rows {q : Slots (b + 1) width → Option I} {s : Transcript V (b + 1) width} :
    Legal q s ↔ Legal (row q) (row s) ∧ Legal (tail q) (tail s) := by
  constructor
  · intro h
    exact ⟨fun k => h (0, k), fun j => h (j.1.succ, j.2)⟩
  · rintro ⟨h0, hs⟩ ⟨i, k⟩
    refine Fin.cases (motive := fun i => q (i, k) = none → s (i, k) = none) (h0 k) ?_ i
    exact fun i => hs (i, k)

theorem of_unique (default : I → V) (h : ∀ x, past x ≤ e → default = x) :
    Solve past e z b width budget := by
  refine ⟨fun _ _ => none, fun _ => default, ?_, ?_, ?_⟩
  · intro j s t hst
    rfl
  · intro t
    simp [queries, count]
  · intro x t hlegal hz he
    exact h x (Nat.le_trans (Nat.le_add_right _ _) he)

theorem zero_iff :
    Solve past e z 0 width budget ↔ ∃ y, ∀ x, past x ≤ e → y = x := by
  constructor
  · rintro ⟨f, decode, _, _, h⟩
    let t : Transcript V 0 width := fun _ => none
    refine ⟨decode t, fun x hx => h x t (fun _ _ => rfl) ?_ ?_⟩
    · simp [erasures, count]
    · simpa [mismatches, count, t] using hx
  · rintro ⟨y, hy⟩
    exact of_unique y hy

theorem weakenBudget {budget' : Nat} (h : Solve past e z b width budget)
    (hle : budget ≤ budget') : Solve past e z b width budget' := by
  obtain ⟨f, decode, hcausal, hqueries, hdecode⟩ := h
  exact ⟨f, decode, hcausal, fun t => (hqueries t).trans hle, hdecode⟩

theorem compose (default : I → V) (q : Fin width → Option I)
    (hq : queries q ≤ budget)
    (hnext : ∀ s : Fin width → Option V, Legal q s → erasures q s ≤ z →
      (∃ x, past x + mismatches q s x ≤ e) →
      Solve (fun x => past x + mismatches q s x) e (z - erasures q s)
        b width (budget - queries q)) :
    Solve past e z (b + 1) width budget := by
  classical
  have branches (s : Fin width → Option V) :
      ∃ (f : Slots b width → Transcript V b width → Option I)
        (decode : Transcript V b width → I → V),
        (∀ j u v, (∀ h : Slots b width, h.1 < j.1 → u h = v h) → f j u = f j v) ∧
        (∀ t, queries (fun j => f j t) ≤ budget - queries q) ∧
        ∀ x t, Legal q s → erasures q s ≤ z → Legal (fun j => f j t) t →
            erasures (fun j => f j t) t ≤ z - erasures q s →
            past x + mismatches q s x + mismatches (fun j => f j t) t x ≤ e →
            decode t = x := by
    by_cases hvalid : Legal q s ∧ erasures q s ≤ z ∧ ∃ x, past x + mismatches q s x ≤ e
    · obtain ⟨hl, hz, hx⟩ := hvalid
      obtain ⟨f, decode, hcausal, hqueries, hdecode⟩ := hnext s hl hz hx
      exact ⟨f, decode, hcausal, hqueries, fun x t _ _ => hdecode x t⟩
    · refine ⟨fun _ _ => none, fun _ => default, fun _ _ _ _ => rfl, ?_, ?_⟩
      · intro t
        simp [queries, count]
      · intro x t hl hz ht he hx
        exact (hvalid ⟨hl, hz, x, (Nat.le_add_right _ _).trans hx⟩).elim
  choose f decode hcausal hqueries hdecode using branches
  let ask (j : Slots (b + 1) width) (t : Transcript V (b + 1) width) :=
    join q (fun j => f (row t) j (tail t)) j
  refine ⟨ask, fun t => decode (row t) (tail t), ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩ s t hst
    refine Fin.cases (motive := fun i =>
      (∀ h : Slots (b + 1) width, h.1 < i → s h = t h) →
        ask (i, k) s = ask (i, k) t) ?_ ?_ i hst
    · intro _
      rfl
    · intro i hi
      have hh : row s = row t := funext (fun k => hi (0, k) (Fin.succ_pos i))
      change f (row s) (i, k) (tail s) = f (row t) (i, k) (tail t)
      rw [hh]
      exact hcausal (row t) (i, k) (tail s) (tail t)
        (fun j hj => hi (j.1.succ, j.2) (Fin.succ_lt_succ_iff.mpr hj))
  · intro t
    rw [queries_rows]
    change queries q + queries (fun j => f (row t) j (tail t)) ≤ budget
    have h := hqueries (row t) (tail t)
    omega
  · intro x t hlegal hz he
    obtain ⟨hl, ht⟩ := legal_rows.mp hlegal
    rw [erasures_rows] at hz
    rw [mismatches_rows] at he
    change erasures q (row t) + erasures (fun j => f (row t) j (tail t)) (tail t) ≤ z at hz
    change past x + (mismatches q (row t) x +
      mismatches (fun j => f (row t) j (tail t)) (tail t) x) ≤ e at he
    exact hdecode (row t) x (tail t) hl (by omega) ht (by omega) (by omega)

def firstQuery (f : Slots (b + 1) width → Transcript V (b + 1) width → Option I) :
    Fin width → Option I := fun k => f (0, k) (fun _ => none)

theorem row_query
    (f : Slots (b + 1) width → Transcript V (b + 1) width → Option I)
    (hcausal : ∀ j u v, (∀ h : Slots (b + 1) width, h.1 < j.1 → u h = v h) →
      f j u = f j v)
    (t : Transcript V (b + 1) width) :
    row (fun j => f j t) = firstQuery f := by
  funext k
  exact hcausal (0, k) t (fun _ => none) (fun j hj => (Fin.not_lt_zero j.1 hj).elim)

theorem firstQueries_le
    (f : Slots (b + 1) width → Transcript V (b + 1) width → Option I)
    (hcausal : ∀ j u v, (∀ h : Slots (b + 1) width, h.1 < j.1 → u h = v h) →
      f j u = f j v)
    (hqueries : ∀ t, queries (fun j => f j t) ≤ budget) :
    queries (firstQuery f) ≤ budget := by
  let t : Transcript V (b + 1) width := fun _ => none
  apply Nat.le_trans (Nat.le_add_right _ _)
  simpa only [queries_rows, row_query f hcausal t] using hqueries t

theorem restrict
    (f : Slots (b + 1) width → Transcript V (b + 1) width → Option I)
    (decode : Transcript V (b + 1) width → I → V)
    (hcausal : ∀ j u v, (∀ h : Slots (b + 1) width, h.1 < j.1 → u h = v h) →
      f j u = f j v)
    (hqueries : ∀ t, queries (fun j => f j t) ≤ budget)
    (hdecode : ∀ x t, Legal (fun j => f j t) t →
      erasures (fun j => f j t) t ≤ z →
      past x + mismatches (fun j => f j t) t x ≤ e → decode t = x)
    (s : Fin width → Option V)
    (hl : Legal (firstQuery f) s) (hz : erasures (firstQuery f) s ≤ z) :
    queries (firstQuery f) ≤ budget ∧
      Solve (fun x => past x + mismatches (firstQuery f) s x) e (z - erasures (firstQuery f) s)
        b width (budget - queries (firstQuery f)) := by
  have hb (t : Transcript V (b + 1) width) :
      queries (firstQuery f) + queries (tail (fun j => f j t)) ≤ budget := by
    simpa only [queries_rows, row_query f hcausal t] using hqueries t
  let ask (j : Slots b width) (t : Transcript V b width) :=
    f (j.1.succ, j.2) (join s t)
  refine ⟨firstQueries_le f hcausal hqueries,
    ask, fun t => decode (join s t), ?_, ?_, ?_⟩
  · rintro ⟨i, k⟩ t u htu
    change f (i.succ, k) (join s t) = f (i.succ, k) (join s u)
    apply hcausal
    rintro ⟨j, l⟩ hj
    refine Fin.cases (motive := fun j => j < i.succ → join s t (j, l) = join s u (j, l))
      (fun _ => rfl) ?_ j hj
    intro j hj
    exact htu (j, l) (Fin.succ_lt_succ_iff.mp hj)
  · intro t
    have := hb (join s t)
    change queries (firstQuery f) + queries (fun j => ask j t) ≤ budget at this
    omega
  · intro x t ht he hx
    apply hdecode x (join s t)
    · rw [legal_rows, row_query f hcausal, row_join, tail_join]
      exact ⟨hl, ht⟩
    · rw [erasures_rows, row_query f hcausal, row_join, tail_join]
      change erasures (firstQuery f) s + erasures (fun j => ask j t) t ≤ z
      omega
    · rw [mismatches_rows, row_query f hcausal, row_join, tail_join]
      change past x + (mismatches (firstQuery f) s x + mismatches (fun j => ask j t) t x) ≤ e
      change past x + mismatches (firstQuery f) s x + mismatches (fun j => ask j t) t x ≤ e at hx
      omega

theorem count_embedding {B : Type*} [Fintype A] [Fintype B]
    (lift : A → B) (hinj : Function.Injective lift)
    {p : A → Prop} {q : B → Prop}
    (hp : ∀ a, p a ↔ q (lift a)) (hq : ∀ b, q b → ∃ a, lift a = b) :
    count q = count p := by
  symm
  unfold count
  apply Finset.card_nbij lift
  · intro a ha
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, ← hp] using ha
  · intro a _ b _ hab
    exact hinj hab
  · intro b hb
    have hb' : q b := by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] using hb
    obtain ⟨a, rfl⟩ := hq b hb'
    refine ⟨a, ?_, rfl⟩
    simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hp] using hb'

theorem solve_iff_posted :
    Solve past e z b width budget ↔
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∃ (f : Slots b width → Transcript V b width → Option I)
       (decode : Transcript V b width → I → V),
       (∀ j s t, (∀ h : Slots b width, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
       (∀ t, (Finset.univ.filter (fun j => (f j t).isSome)).card ≤ budget) ∧
       ∀ x t, (∀ j, f j t = none → t j = none) →
         (Finset.univ.filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
         past x + (Finset.univ.filter (fun j => (t j).isSome ∧
           ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e → decode t = x) :=
  Iff.rfl

end ProtocolContext

end Protocol

namespace Upper

open Finset
noncomputable section UpperContext
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

def rem (c : I → V → Nat) (e : Nat) : Nat := e - Counts.minPast c

def need (c : I → V → Nat) (e : Nat) (i : I) : Nat :=
  Counts.deficit (rem c e) (c i)

def active (c : I → V → Nat) (e : Nat) : Finset I :=
  univ.filter fun i => 0 < need c e i

def price (c : I → V → Nat) (e z : Nat) : Nat :=
  if (active c e).Nonempty then (∑ i, need c e i) + rem c e + z else 0

def debt (E z : Nat) : Nat := z + if E = 0 then 0 else 1

def enoughRounds (c : I → V → Nat) (e z b : Nat) : Prop :=
  active c e = ∅ ∨ 0 < b ∧ ((active c e).card = 1 ∨ debt (rem c e) z ≤ 2 * (b - 1))

omit [DecidableEq I] in
theorem mem_active (c : I → V → Nat) (e : Nat) (i : I) :
    i ∈ active c e ↔ 0 < need c e i := by simp [active]

omit [DecidableEq I] in
theorem inactive_zero (c : I → V → Nat) (e : Nat) (i : I)
    (h : i ∉ active c e) : need c e i = 0 :=
  Nat.eq_zero_of_not_pos fun hp => h ((mem_active c e i).2 hp)

omit [DecidableEq I] in
theorem price_when_nonempty (c : I → V → Nat) (e z : Nat) (h : (active c e).Nonempty) :
    price c e z = (∑ i, need c e i) + rem c e + z := by simp [price,h]

omit [DecidableEq I] in
theorem sum_over_active (c : I → V → Nat) (e : Nat) :
    (active c e).sum (need c e) = ∑ i, need c e i := by
  unfold active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  split <;> omega

omit [DecidableEq I] in
theorem price_le_formula (c : I → V → Nat) (e z : Nat) :
    price c e z ≤ (∑ i, need c e i) + rem c e + z := by
  unfold price
  split <;> omega

theorem count_eq {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    Protocol.count p = (univ.filter p).card := by
  unfold Protocol.count
  congr 1
  ext j
  simp

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem query_eq {A : Type} [Fintype A] (q : A → Option I) :
    Protocol.queries q = Batch.asked q := by
  unfold Protocol.queries Batch.asked
  apply count_eq

omit [Fintype V] [DecidableEq V] in
theorem erasures_eq {A : Type} [Fintype A] (q : A → Option I) (s : A → Option V) :
    Protocol.erasures q s = ∑ i, Counts.erasures (Batch.replies q s i) := by
  unfold Counts.erasures
  rw [Batch.sum_erasures]
  exact count_eq _

omit [Fintype V] in
theorem mismatches_eq {A : Type} [Fintype A] [DecidableEq A] (q : A → Option I)
    (s : A → Option V) (x : I → V) :
    Protocol.mismatches q s x = ∑ i, Counts.mismatches (x i) (Batch.replies q s i) := by
  classical
  change Protocol.mismatches q s x = ∑ i, (Batch.replies q s i).countP (Batch.wrong (x i))
  rw [Batch.sum_wrong]
  exact count_eq _

theorem past_replies {A : Type} [Fintype A] [DecidableEq A] (c : I → V → Nat)
    (q : A → Option I) (s : A → Option V) (x : I → V) :
    Counts.past (Counts.afterBatch c (Batch.replies q s)) x =
      Counts.past c x + Protocol.mismatches q s x := by
  rw [Counts.past_afterBatch, mismatches_eq]

variable [Nonempty V]

def best (c : I → V → Nat) (i : I) : V := (Counts.exists_top (c i)).choose

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem best_top (c : I → V → Nat) (i : I) :
    c i (best c i) = Counts.maxCount (c i) := (Counts.exists_top (c i)).choose_spec

omit [DecidableEq I] in
theorem solve_inactive (c : I → V → Nat) (e z b width budget : Nat)
    (h : active c e = ∅) : Protocol.Solve (Counts.past c) e z b width budget := by
  apply Protocol.of_unique (best c)
  intro x hx
  exact (Counts.unique_of_deficit_zero c e (best c) x (best_top c)
    (fun i => inactive_zero c e i (by simp [h])) hx).symm

theorem solve_single (c : I → V → Nat) (e z b width : Nat) (i : I)
    (ha : active c e = {i}) (hw : price c e z ≤ width) :
    Protocol.Solve (Counts.past c) e z (b + 1) width (price c e z) := by
  have hn : (active c e).Nonempty := by simp [ha]
  have hp : price c e z = need c e i + rem c e + z := by
    rw [price_when_nonempty c e z hn, ← sum_over_active, ha, Finset.sum_singleton]
  let d (j : I) := if j = i then price c e z else 0
  have hd : (∑ j, d j) = price c e z := by simp [d]
  obtain ⟨q,hq,hasked⟩ := Batch.exists_query_vector d width (hd.trans_le hw)
  have hqprice : Protocol.queries q = price c e z :=
    (query_eq q).trans (hasked.trans hd)
  have hlen (s : Fin width → Option V) (j : I) :
      (Batch.replies q s j).length = d j := (Batch.length_replies q s j).trans (hq j)
  refine Protocol.compose (best c) q hqprice.le ?_
  intro s _ hs hfeas
  obtain ⟨x,hx⟩ := hfeas
  apply Protocol.of_unique x
  intro y hy
  rw [mismatches_eq] at hx hy
  rw [erasures_eq] at hs
  apply Counts.singleSite_resolves c e z i (Batch.replies q s i)
  · exact (mem_active c e i).1 (by simp [ha])
  · intro j hj
    exact inactive_zero c e j (by simp [ha, hj])
  · rw [hlen, show d i = price c e z by simp [d], hp]
    exact Nat.le_refl _
  · exact (Finset.single_le_sum (f := fun j => Counts.erasures (Batch.replies q s j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hs
  · exact (Nat.add_le_add_left (Finset.single_le_sum
      (f := fun j => Counts.mismatches (x j) (Batch.replies q s j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _).trans hx
  · exact (Nat.add_le_add_left (Finset.single_le_sum
      (f := fun j => Counts.mismatches (y j) (Batch.replies q s j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) _).trans hy

theorem solve_enough (c : I → V → Nat) (e z b width : Nat)
    (hw : price c e z ≤ width) (hr : enoughRounds c e z b) :
    Protocol.Solve (Counts.past c) e z b width (price c e z) := by
  induction b generalizing c z with
  | zero =>
    exact solve_inactive c e z 0 width _ (hr.resolve_right fun h => Nat.not_lt_zero 0 h.1)
  | succ b ih =>
    obtain hnone | ⟨_, hsingle | hdebt⟩ := hr
    · exact solve_inactive c e z (b + 1) width _ hnone
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp hsingle
      exact solve_single c e z b width i hi hw
    let U := active c e
    by_cases hu : U.Nonempty
    swap
    · exact solve_inactive c e z (b + 1) width _ (Finset.not_nonempty_iff_eq_empty.mp hu)
    let E := rem c e
    let d := need c e
    have hp : price c e z = (∑ i, d i) + E + z := price_when_nonempty c e z hu
    obtain ⟨q,hq,hasked⟩ := Batch.exists_query_vector d width (by omega)
    have hqsum : Protocol.queries q = ∑ i, d i := (query_eq q).trans hasked
    refine Protocol.compose (best c) q (by omega) ?_
    intro s _ hsz hfeas
    let rs := Batch.replies q s
    let next := Counts.afterBatch c rs
    let h := fun i => Counts.erasures (rs i)
    let l := Counts.batchLoss c rs
    have hpast (x : I → V) : Counts.past next x =
        Counts.past c x + Protocol.mismatches q s x := past_replies c q s x
    have hzsum : Protocol.erasures q s = ∑ i, h i := erasures_eq q s
    have hmin : Counts.minPast next = Counts.minPast c + ∑ i, l i :=
      Counts.minPast_afterBatch c rs
    have hsum : Counts.minPast next ≤ e := by
      obtain ⟨x,hx⟩ := hfeas
      exact (Counts.minPast_le_past next x).trans ((hpast x).symm ▸ hx)
    have hL : (∑ i, l i) ≤ E := by dsimp [E, rem]; omega
    have hrem : rem next e = E - ∑ i, l i := by dsimp [E, rem]; omega
    have hlen (i : I) : (rs i).length = d i := (Batch.length_replies q s i).trans (hq i)
    have hdef (i : I) : need next e i ≤ h i + 2 * l i - ∑ j, l j := by
      simpa [need,hrem] using Counts.deficit_afterBatch c rs E hlen hL i
    let z' := z - Protocol.erasures q s
    have hz' : z' = z - ∑ i, h i := by dsimp [z']; rw [hzsum]
    have hz : (∑ i, h i) ≤ z := hzsum ▸ hsz
    have hprice : price next e z' ≤ E + z := by
      apply (price_le_formula next e z').trans
      rw [hrem,hz']
      exact Counts.continuation_price_le (need next e) h l E z hdef hL hz
    have hround : enoughRounds next e z' b := by
      by_cases hempty : active next e = ∅
      · exact Or.inl hempty
      have hn := Finset.nonempty_iff_ne_empty.mpr hempty
      have hpos : 0 < b := by
        by_contra hb
        have hdebt' : debt E z ≤ 2 * b := by simpa [E] using hdebt
        have hz0 : z = 0 := by unfold debt at hdebt'; omega
        have hE0 : E = 0 := by unfold debt at hdebt'; split at hdebt' <;> omega
        obtain ⟨i,hi⟩ := hn
        have hhi := Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have hli := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
        have hdi := hdef i
        have hpi := (mem_active next e i).1 hi
        omega
      refine Or.inr ⟨hpos, ?_⟩
      by_cases hone : (active next e).card = 1
      · exact Or.inl hone
      have hc : 1 < (active next e).card := by
        have hp := Finset.card_pos.mpr hn
        omega
      obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp hc
      have hs := Counts.two_survivors_round_budget (need next e) h l E z hdef hz
        hij ((mem_active next e i).1 hi) ((mem_active next e j).1 hj)
      have hs' : debt (rem next e) z' + 2 ≤ debt E z := by
        simpa [debt,hrem,hz'] using hs
      have ht : debt E z ≤ 2 * b := by simpa [E] using hdebt
      exact Or.inr (by omega)
    have hs := Protocol.weakenBudget (ih next z' (hprice.trans (by omega)) hround)
      (show price next e z' ≤ price c e z - Protocol.queries q by omega)
    rwa [funext hpast] at hs

end UpperContext

end Upper

namespace Lower

open scoped BigOperators

variable {I V : Type*} {r w : Nat}

abbrev Slot (r w : Nat) := Fin r × Fin w
abbrev Transcript (V : Type*) (r w : Nat) := Slot r w → Option V
abbrev Query (I V : Type*) (r w : Nat) := Slot r w → Transcript V r w → Option I

def Causal (f : Query I V r w) : Prop :=
  ∀ j s t, (∀ h, h.1 < j.1 → s h = t h) → f j s = f j t

noncomputable def questions (f : Query I V r w) (t : Transcript V r w) : Finset (Slot r w) := by
  classical exact Finset.univ.filter fun j => (f j t).isSome

noncomputable def site (f : Query I V r w) (t : Transcript V r w) (i : I) : Finset (Slot r w) := by
  classical exact Finset.univ.filter fun j => f j t = some i

noncomputable def erasures (f : Query I V r w) (t : Transcript V r w) : Finset (Slot r w) := by
  classical exact Finset.univ.filter fun j => (f j t).isSome ∧ (t j).isNone

noncomputable def lies (f : Query I V r w) (t : Transcript V r w) (x : I → V) : Finset (Slot r w) := by
  classical exact Finset.univ.filter fun j => (t j).isSome ∧ ∃ i, f j t = some i ∧ t j ≠ some (x i)

variable (f : Query I V r w)

def playPrefix (reply : Slot r w → Transcript V r w → Option V) : Nat → Transcript V r w
  | 0 => fun _ => none
  | n + 1 => fun j => if j.1.val = n then reply j (playPrefix reply n) else playPrefix reply n j

theorem playPrefix_stable (reply : Slot r w → Transcript V r w → Option V)
    {n m : Nat} (hnm : n ≤ m) {j : Slot r w} (hj : j.1.val < n) :
    playPrefix reply m j = playPrefix reply n j := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      have hne : j.1.val ≠ m := by omega
      simpa only [playPrefix, ite_eq_right hne] using ih

def play (reply : Slot r w → Transcript V r w → Option V) : Transcript V r w :=
  playPrefix reply r

theorem play_eq (reply : Slot r w → Transcript V r w → Option V)
    (hreply : ∀ j s t, (∀ h, h.1 < j.1 → s h = t h) → reply j s = reply j t)
    (j : Slot r w) : play reply j = reply j (play reply) := by
  rw [play, playPrefix_stable reply (Nat.succ_le_of_lt j.1.isLt) (Nat.lt_succ_self _)]
  simp only [playPrefix]
  exact hreply j _ _ (fun h hh => (playPrefix_stable reply (Nat.le_of_lt j.1.isLt) hh).symm)

def truthful (top : I → V) (j : Slot r w) (t : Transcript V r w) : Option V :=
  (f j t).map top

theorem truthful_causal (hf : Causal f) (top : I → V) :
    ∀ j s t, (∀ h, h.1 < j.1 → s h = t h) → truthful f top j s = truthful f top j t := by
  intro j s t h
  rw [truthful, truthful, hf j s t h]

def earlier (h j : Slot r w) : Prop := h.1 < j.1 ∨ h.1 = j.1 ∧ h.2 < j.2

private theorem earlier_trans {g h j : Slot r w} (hg : earlier g h) (hh : earlier h j) :
    earlier g j := by
  rcases hg with h₁ | ⟨h₁, h₂⟩ <;> rcases hh with h₃ | ⟨h₃, h₄⟩
  · exact Or.inl (lt_trans h₁ h₃)
  · exact Or.inl (h₃ ▸ h₁)
  · exact Or.inl (h₁.symm ▸ h₃)
  · exact Or.inr ⟨h₁.trans h₃, lt_trans h₂ h₄⟩

private theorem earlier_ne {h j : Slot r w} (he : earlier h j) : h ≠ j := by
  rintro rfl
  simp [earlier] at he

private theorem earlier_total {h j : Slot r w} (hne : h ≠ j) : earlier h j ∨ earlier j h := by
  rcases lt_trichotomy h.1 j.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy h.2 j.2 with hlt | heq₂ | hgt
    · exact Or.inl (Or.inr ⟨heq, hlt⟩)
    · exact False.elim (hne (Prod.ext heq heq₂))
    · exact Or.inr (Or.inr ⟨heq.symm, hgt⟩)
  · exact Or.inr (Or.inl hgt)

noncomputable def rank (s : Finset (Slot r w)) (j : Slot r w) : Nat := by
  classical exact (s.filter fun h => earlier h j).card

private theorem rank_lt_rank {s : Finset (Slot r w)} {h j : Slot r w}
    (hm : h ∈ s) (he : earlier h j) : rank s h < rank s j := by
  classical
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro g hg
    rw [Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, earlier_trans hg.2 he⟩
  · intro heq
    have hmem : h ∈ s.filter (fun g => earlier g j) := Finset.mem_filter.mpr ⟨hm, he⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact earlier_ne hmem.2 rfl

private theorem rank_inj {s : Finset (Slot r w)} {h j : Slot r w}
    (hh : h ∈ s) (hj : j ∈ s) (he : rank s h = rank s j) : h = j := by
  by_contra hne
  obtain hlt | hlt := earlier_total hne
  · exact (rank_lt_rank hh hlt).ne he
  · exact (rank_lt_rank hj hlt).ne he.symm

private theorem card_of_rank_interval {s u : Finset (Slot r w)} (hus : u ⊆ s)
    (l k : Nat) (hrank : ∀ j ∈ u, l ≤ rank s j ∧ rank s j < l + k) : u.card ≤ k := by
  classical
  refine (Finset.card_le_card_of_injOn (fun j => rank s j - l)
    (s := u) (t := Finset.range k) ?_ ?_).trans_eq (Finset.card_range k)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_range]
    have h := hrank j hj
    dsimp only
    omega
  · intro j hj h hh he
    apply rank_inj (hus hj) (hus hh)
    have hj' := (hrank j hj).1
    have hh' := (hrank h hh).1
    dsimp only at he
    omega

private theorem rank_bounds {s : Finset (Slot r w)} {j : Slot r w} (hj : j ∈ s) :
    rank s j < s.card := by
  classical
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have h' : j ∈ s.filter (fun h => earlier h j) := h.symm ▸ hj
  exact earlier_ne (Finset.mem_filter.mp h').2 rfl

noncomputable def targetReply (top runner : I → V) (i : I) (d z E : Nat)
    (j : Slot r w) (t : Transcript V r w) : Option V := by
  classical
  exact if f j t = some i then
    let n := rank (site f t i) j
    if n < d - 1 then some (top i)
    else if n < d - 1 + z then none
    else if n < d - 1 + z + E then some (runner i)
    else some (top i)
  else truthful f top j t

theorem causal_targetReply (hf : Causal f) (top runner : I → V) (i : I) (d z E : Nat) :
    ∀ j s t, (∀ h, h.1 < j.1 → s h = t h) →
      targetReply f top runner i d z E j s = targetReply f top runner i d z E j t := by
  classical
  intro j s t heq
  have hquery : ∀ h, earlier h j ∨ h = j → f h s = f h t := by
    intro h hh
    apply hf
    intro g hg
    apply heq
    rcases hh with (hlt | ⟨he, _⟩) | rfl
    · exact lt_trans hg hlt
    · rwa [← he]
    · exact hg
  have hrank : rank (site f s i) j = rank (site f t i) j := by
    unfold rank
    congr 1
    ext h
    by_cases hh : earlier h j
    · simp [site, hh, hquery h (Or.inl hh)]
    · simp [hh]
  have hj := hquery j (Or.inr rfl)
  simp only [targetReply, hrank, hj, truthful]

def Correct (f : Query I V r w) (decode : Transcript V r w → I → V)
    (past : (I → V) → Nat) (e z : Nat) : Prop :=
  ∀ x t, (∀ j, f j t = none → t j = none) → (erasures f t).card ≤ z →
    past x + (lies f t x).card ≤ e → decode t = x

noncomputable def alternate (top runner : I → V) (i : I) : I → V := by
  classical exact fun h => if h = i then runner h else top h

theorem alternate_ne {top runner : I → V} {i : I} (hne : top i ≠ runner i) :
    top ≠ alternate top runner i := by
  intro he
  apply hne
  simpa [alternate] using congrFun he i

@[local simp] theorem mem_site {t : Transcript V r w} {i : I} {j : Slot r w} :
    j ∈ site f t i ↔ f j t = some i := by
  classical simp [site]

@[local simp] theorem mem_erasures {t : Transcript V r w} {j : Slot r w} :
    j ∈ erasures f t ↔ (f j t).isSome = true ∧ t j = none := by
  classical simp [erasures, Option.isNone_iff_eq_none]

@[local simp] theorem mem_lies {t : Transcript V r w} {x : I → V} {j : Slot r w} :
    j ∈ lies f t x ↔ (t j).isSome ∧ ∃ i, f j t = some i ∧ t j ≠ some (x i) := by
  classical simp [lies]

theorem truthful_enough {top runner : I → V} {i : I} {d e z : Nat} {past : (I → V) → Nat}
    {decode : Transcript V r w → I → V} (hf : Causal f) (hc : Correct f decode past e z)
    (hne : top i ≠ runner i) (hbase : past top ≤ e) (hcost : past (alternate top runner i) + (d-1) ≤ e)
    (hd : 0 < d) : d ≤ (site f (play (truthful f top)) i).card := by
  classical
  let t := play (truthful f top)
  have ht (j) : t j = (f j t).map top := play_eq _ (truthful_causal f hf top) j
  have hn : ∀ j, f j t = none → t j = none := fun j h => by simp [ht j, h]
  have he : erasures f t = ∅ := by
    ext j
    rw [mem_erasures]
    cases h : f j t <;> simp [h, ht j]
  have hl : lies f t top = ∅ := by
    ext j
    rw [mem_lies]
    simp [Finset.notMem_empty, not_and]
    intro _ h hq
    simp [ht j, hq]
  have hdtop : decode t = top := hc top t hn (by simp [he]) (by simpa [hl] using hbase)
  change d ≤ (site f t i).card
  by_contra hfew
  have hle : (lies f t (alternate top runner i)).card ≤ (site f t i).card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨_, a, ha, hval⟩ := (mem_lies f).mp hj
    rw [mem_site]
    by_cases heq : a = i
    · simpa [heq] using ha
    · have h := ht j
      simp [ha, alternate, heq] at hval h
      exact (hval h).elim
  have hdalt : decode t = alternate top runner i := hc _ t hn (by simp [he]) (by omega)
  exact alternate_ne hne (hdtop.symm.trans hdalt)

private theorem target_bounds {top runner : I → V} {i : I} {d z E : Nat} (hf : Causal f) :
    let t := play (targetReply f top runner i d z E)
    (∀ j, f j t = none → t j = none) ∧ (erasures f t).card ≤ z ∧
      (lies f t top).card ≤ E ∧
      ((site f t i).card ≤ d - 1 + z + E → (lies f t (alternate top runner i)).card ≤ d-1) := by
  classical
  dsimp only
  let t := play (targetReply f top runner i d z E)
  let s := site f t i
  let start := d - 1
  have ht (j) : t j = targetReply f top runner i d z E j t := play_eq _ (causal_targetReply f hf top runner i d z E) j
  have hat (j) (h : j ∈ s) : t j =
      (if rank s j < start then some (top i) else
        if rank s j < start + z then none else
        if rank s j < start + z + E then some (runner i) else some (top i)) := by
    have hq := (mem_site f).mp h
    simp [ht j, targetReply, hq, s, start]
  have hout (j) (h : j ∉ s) : t j = (f j t).map top := by
    have hq := (mem_site f).not.mp h
    simp [ht j, targetReply, hq, truthful]
  have hn (j) (h : f j t = none) : t j = none := by
    rw [hout j (by simp [s, h]), h]
    rfl
  refine ⟨hn, ?_, ?_, ?_⟩
  · show (erasures f t).card ≤ z
    have hsub : erasures f t ⊆ s := by
      intro j hj
      obtain ⟨hquery, hnone⟩ := (mem_erasures f).mp hj
      by_contra h
      cases hq : f j t <;> simp [hq, hout j h] at hquery hnone
    apply card_of_rank_interval hsub start z
    intro j hj
    have hnone := ((mem_erasures f).mp hj).2
    rw [hat j (hsub hj)] at hnone
    split at hnone
    · contradiction
    next hstart =>
      split at hnone
      next hlast => exact ⟨by omega, hlast⟩
      · split at hnone <;> contradiction
  · show (lies f t top).card ≤ E
    have hsub : lies f t top ⊆ s := by
      intro j hj
      obtain ⟨_, a, ha, hbad⟩ := (mem_lies f).mp hj
      by_contra h
      simp [hout j h, ha] at hbad
    apply card_of_rank_interval hsub (start + z) E
    intro j hj
    obtain ⟨hsome, a, ha, hbad⟩ := (mem_lies f).mp hj
    have he : a = i := Option.some.inj (ha.symm.trans ((mem_site f).mp (hsub hj)))
    subst a
    rw [hat j (hsub hj)] at hsome hbad
    by_cases hfirst : rank s j < start
    · simp [hfirst] at hbad
    by_cases hsecond : rank s j < start + z
    · simp [hfirst, hsecond] at hsome
    by_cases hlast : rank s j < start + z + E
    · exact ⟨by omega, hlast⟩
    · simp [hfirst, hsecond, hlast] at hbad
  · intro hcap
    show (lies f t (alternate top runner i)).card ≤ start
    have hsub : lies f t (alternate top runner i) ⊆ s := by
      intro j hj
      obtain ⟨_, a, ha, hbad⟩ := (mem_lies f).mp hj
      by_contra h
      have he : a ≠ i := fun he => h ((mem_site f).mpr (he ▸ ha))
      simp [hout j h, ha, alternate, he] at hbad
    apply card_of_rank_interval hsub 0 start
    intro j hj
    obtain ⟨hsome, a, ha, hbad⟩ := (mem_lies f).mp hj
    have he : a = i := Option.some.inj (ha.symm.trans ((mem_site f).mp (hsub hj)))
    subst a
    have hlast : rank s j < start + z + E := (rank_bounds (hsub hj)).trans_le hcap
    rw [hat j (hsub hj)] at hsome hbad
    by_cases hfirst : rank s j < start
    · exact ⟨Nat.zero_le _, by simpa using hfirst⟩
    by_cases hsecond : rank s j < start + z
    · simp [hfirst, hsecond] at hsome
    · simp [hfirst, hsecond, hlast, alternate] at hbad

theorem targeted_enough {top runner : I → V} {i : I} {d e z E : Nat} {past : (I → V) → Nat}
    {decode : Transcript V r w → I → V} (hf : Causal f) (hc : Correct f decode past e z)
    (hne : top i ≠ runner i) (hbase : past top + E ≤ e)
    (hcost : past (alternate top runner i) + (d-1) ≤ e) (hd : 0 < d) :
    d + z + E ≤ (site f (play (targetReply f top runner i d z E)) i).card := by
  classical
  let t := play (targetReply f top runner i d z E)
  obtain ⟨hn, he, hl, ha⟩ := target_bounds f hf (d := d) (z := z) (E := E)
  change (lies f t top).card ≤ E at hl
  change (site f t i).card ≤ d - 1 + z + E → (lies f t (alternate top runner i)).card ≤ d - 1 at ha
  change d + z + E ≤ (site f t i).card
  have hdtop : decode t = top := hc top t hn he (by omega)
  by_contra hcap
  have hfew : (site f t i).card ≤ d - 1 + z + E := by omega
  have hle := ha hfew
  have hdalt : decode t = alternate top runner i := hc _ t hn he (by omega)
  exact alternate_ne hne (hdtop.symm.trans hdalt)

def Cap (f : Query I V r w) (budget : Nat) : Prop :=
  ∀ t, (questions f t).card ≤ budget

noncomputable def through (s : Finset (Slot r w)) (n : Nat) : Finset (Slot r w) :=
  s.filter fun j => j.1.val ≤ n

@[local simp] theorem mem_through {s : Finset (Slot r w)} {n : Nat} {j : Slot r w} :
    j ∈ through s n ↔ j ∈ s ∧ j.1.val ≤ n := Finset.mem_filter

theorem through_mono (s : Finset (Slot r w)) {n m : Nat} (h : n ≤ m) :
    through s n ⊆ through s m := by
  intro j hj
  rw [mem_through] at hj ⊢
  exact ⟨hj.1, hj.2.trans h⟩

private theorem through_full (s : Finset (Slot r w)) : through s r = s := by
  ext j
  simp [Nat.le_of_lt j.1.isLt]

private theorem rank_lt_through {s : Finset (Slot r w)} {j : Slot r w} (hj : j ∈ s) :
    rank s j < (through s j.1.val).card := by
  classical
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro h hh
    rw [Finset.mem_filter] at hh
    rw [mem_through]
    refine ⟨hh.1, ?_⟩
    obtain hlt | ⟨he, _⟩ := hh.2
    · exact le_of_lt hlt
    · exact le_of_eq (congrArg Fin.val he)
  · intro heq
    have hmem : j ∈ through s j.1.val := mem_through.mpr ⟨hj, le_rfl⟩
    rw [← heq, Finset.mem_filter] at hmem
    exact earlier_ne hmem.2 rfl

private theorem play_agrees_before (hf : Causal f) (top runner : I → V) (i : I)
    (d z E cut : Nat)
    (hcut : ∀ n < cut, (through (site f (play (truthful f top)) i) n).card < d) :
    let t₀ := play (truthful f top)
    let t := play (targetReply f top runner i d z E)
    ∀ j : Slot r w, j.1.val < cut → t j = t₀ j := by
  classical
  dsimp only
  let t₀ := play (truthful f top)
  let t := play (targetReply f top runner i d z E)
  have ht₀ (j) : t₀ j = (f j t₀).map top := play_eq _ (truthful_causal f hf top) j
  have ht (j) : t j = targetReply f top runner i d z E j t :=
    play_eq _ (causal_targetReply f hf top runner i d z E) j
  change ∀ j : Slot r w, j.1.val < cut → t j = t₀ j
  have hrows : ∀ n, n < cut → ∀ j : Slot r w, j.1.val = n → t j = t₀ j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn j hj
      have hp : ∀ h : Slot r w, h.1 < j.1 → t h = t₀ h := by
        intro h hh
        change h.1.val < j.1.val at hh
        have hlt : h.1.val < n := hj ▸ hh
        exact ih h.1.val hlt (hlt.trans hn) h rfl
      rw [ht j, causal_targetReply f hf top runner i d z E j t t₀ hp, ht₀ j]
      by_cases hq : f j t₀ = some i
      · have hr := rank_lt_through ((mem_site f).mpr hq)
        have hc := hcut n hn
        rw [← hj] at hc
        change (through (site f t₀ i) j.1.val).card < d at hc
        have hh : rank (site f t₀ i) j < d - 1 := by omega
        simp [targetReply, hq, hh]
      · simp [targetReply, hq, truthful]
  exact fun j hj => hrows j.1.val hj j rfl

theorem play_queries_through (hf : Causal f) (top runner : I → V) (i : I)
    (d z E cut : Nat)
    (hcut : ∀ n < cut, (through (site f (play (truthful f top)) i) n).card < d) :
    let t₀ := play (truthful f top)
    let t := play (targetReply f top runner i d z E)
    ∀ a, through (site f t₀ a) cut = through (site f t a) cut := by
  dsimp only
  intro a
  ext j
  simp only [mem_through, mem_site]
  by_cases hj : j.1.val ≤ cut
  · have hq := hf j _ _ (fun h hh =>
      play_agrees_before f hf top runner i d z E cut hcut h (lt_of_lt_of_le hh hj))
    simp [hq, hj]
  · simp [hj]

theorem sum_site_card_le (t : Transcript V r w) (U : Finset I) :
    U.sum (fun i => (site f t i).card) ≤ (questions f t).card := by
  classical
  calc
    U.sum (fun i => (site f t i).card)
      = (U.image some).sum (fun a => ((Finset.univ : Finset (Slot r w)).filter (fun j => f j t = a)).card) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
        apply Finset.sum_congr rfl
        intro i _
        rfl
    _ = ((Finset.univ : Finset (Slot r w)).filter (fun j => f j t ∈ U.image some)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ (questions f t).card := by
      apply Finset.card_le_card
      intro j hj
      have hn := (Finset.mem_filter.mp hj).2
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hn
      simp [questions, ← ha]

variable [DecidableEq I]

private theorem sum_decompose (U : Finset I) (i : I) (hi : i ∈ U) (g : I → Nat) :
    U.sum g = g i + (U.erase i).sum g := by
  classical
  calc
    U.sum g = (insert i (U.erase i)).sum g := by rw [Finset.insert_erase hi]
    _ = _ := Finset.sum_insert (Finset.notMem_erase i U)

theorem lower_of_cut {top runner : I → V} {i : I} {d e z E budget cut : Nat}
    {past : (I → V) → Nat} {decode : Transcript V r w → I → V} (U : Finset I)
    (hf : Causal f) (hq : Cap f budget) (hc : Correct f decode past e z)
    (hne : top i ≠ runner i) (hbase : past top + E ≤ e)
    (hcost : past (alternate top runner i) + (d-1) ≤ e) (hd : 0 < d) (hi : i ∈ U)
    (hcut : ∀ n < cut, (through (site f (play (truthful f top)) i) n).card < d) :
    d + z + E + (U.erase i).sum (fun a => (through (site f (play (truthful f top)) a) cut).card) ≤ budget := by
  classical
  let t := play (targetReply f top runner i d z E)
  have htarget : d + z + E ≤ (site f t i).card := targeted_enough f hf hc hne hbase hcost hd
  have hagree := play_queries_through f hf top runner i d z E cut hcut
  have hrest : (U.erase i).sum (fun a => (through (site f (play (truthful f top)) a) cut).card) ≤
      (U.erase i).sum (fun a => (site f t a).card) := by
    apply Finset.sum_le_sum
    intro a _
    rw [hagree a]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  calc
    _ ≤ (site f t i).card + (U.erase i).sum (fun a => (site f t a).card) := Nat.add_le_add htarget hrest
    _ = U.sum (fun a => (site f t a).card) := (sum_decompose U i hi (fun a => (site f t a).card)).symm
    _ ≤ (questions f t).card := sum_site_card_le f t U
    _ ≤ budget := hq t

private theorem exists_latest (t : Transcript V r w) (U : Finset I) (d : I → Nat)
    (hcount : ∀ i ∈ U, d i ≤ (site f t i).card) (hU : U.Nonempty) :
    ∃ i ∈ U, ∃ cut : Nat,
      (∀ n < cut, (through (site f t i) n).card < d i) ∧
      (∀ a ∈ U, d a ≤ (through (site f t a) cut).card) := by
  classical
  have hex (i) (hi : i ∈ U) : ∃ n, d i ≤ (through (site f t i) n).card := by
    refine ⟨r, ?_⟩
    rw [through_full]
    exact hcount i hi
  let finish (i : I) := if hi : i ∈ U then Nat.find (hex i hi) else 0
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image U finish hU
  refine ⟨i, hi, finish i, ?_, ?_⟩
  · intro n hn
    have hlt : n < Nat.find (hex i hi) := by simpa [finish, hi] using hn
    exact Nat.lt_of_not_ge (Nat.find_min (hex i hi) hlt)
  · intro a ha
    have hfin : d a ≤ (through (site f t a) (finish a)).card := by
      simpa [finish, ha] using Nat.find_spec (hex a ha)
    exact hfin.trans (Finset.card_le_card (through_mono _ (hmax a ha)))

theorem universal_lower {top runner : I → V} {d : I → Nat} {e z E budget : Nat}
    {past : (I → V) → Nat} {decode : Transcript V r w → I → V} (U : Finset I)
    (hf : Causal f) (hq : Cap f budget) (hc : Correct f decode past e z)
    (hne : ∀ i ∈ U, top i ≠ runner i) (hbase : past top + E ≤ e)
    (hcost : ∀ i ∈ U, past (alternate top runner i) + (d i - 1) ≤ e)
    (hd : ∀ i ∈ U, 0 < d i) (hU : U.Nonempty) : U.sum d + E + z ≤ budget := by
  classical
  let t₀ := play (truthful f top)
  have ht₀ (i) (hi : i ∈ U) : d i ≤ (site f t₀ i).card :=
    truthful_enough f hf hc (hne i hi) (by omega) (hcost i hi) (hd i hi)
  obtain ⟨i, hi, cut, hbefore, hafter⟩ := exists_latest f t₀ U d ht₀ hU
  have hbound := lower_of_cut f U hf hq hc (hne i hi) hbase (hcost i hi) (hd i hi) hi hbefore
  have hsum : (U.erase i).sum d ≤ (U.erase i).sum (fun a => (through (site f t₀ a) cut).card) :=
    Finset.sum_le_sum (fun a ha => hafter a (Finset.mem_of_mem_erase ha))
  change d i + z + E + (U.erase i).sum (fun a => (through (site f t₀ a) cut).card) ≤ budget at hbound
  rw [sum_decompose U i hi d]
  omega

theorem tight_first_row {top runner : I → V} {d : I → Nat} {e z E : Nat}
    {past : (I → V) → Nat} {decode : Transcript V r w → I → V} (U : Finset I)
    (hf : Causal f) (hq : Cap f (U.sum d + E + z)) (hc : Correct f decode past e z)
    (hne : ∀ i ∈ U, top i ≠ runner i) (hbase : past top + E ≤ e)
    (hcost : ∀ i ∈ U, past (alternate top runner i) + (d i - 1) ≤ e)
    (hd : ∀ i ∈ U, 0 < d i) (hU : 2 ≤ U.card) (j : I) :
    (through (site f (play (truthful f top)) j) 0).card ≤ if j ∈ U then d j else 0 := by
  classical
  let t₀ := play (truthful f top)
  let g (a : I) := if a ∈ U then d a else 0
  let S := insert j U
  change (through (site f t₀ j) 0).card ≤ g j
  by_contra hj
  have ht₀ (i) (hi : i ∈ U) : d i ≤ (site f t₀ i).card :=
    truthful_enough f hf hc (hne i hi) (by omega) (hcost i hi) (hd i hi)
  have hnonempty : (U.erase j).Nonempty := by
    apply Finset.card_pos.mp
    have hcard : U.card - 1 ≤ (U.erase j).card := Finset.pred_card_le_card_erase
    omega
  obtain ⟨i, hi', cut, hbefore, hafter⟩ := exists_latest f t₀ (U.erase j) d
    (fun a ha => ht₀ a (Finset.mem_of_mem_erase ha)) hnonempty
  have hi : i ∈ U := Finset.mem_of_mem_erase hi'
  have hij : i ≠ j := (Finset.mem_erase.mp hi').1
  have hiS : i ∈ S := Finset.mem_insert_of_mem hi
  have hjS : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_insert_self _ _⟩
  have hbound := lower_of_cut f S hf hq hc (hne i hi) hbase (hcost i hi) (hd i hi) hiS hbefore
  change d i + z + E + (S.erase i).sum (fun a => (through (site f t₀ a) cut).card) ≤ U.sum d + E + z at hbound
  have hjcut := Finset.card_le_card (through_mono (site f t₀ j) (Nat.zero_le cut))
  have hsum : (S.erase i).sum g < (S.erase i).sum (fun a => (through (site f t₀ a) cut).card) := by
    apply Finset.sum_lt_sum
    · intro a ha
      by_cases heq : a = j
      · subst a
        exact (Nat.le_of_lt (Nat.lt_of_not_ge hj)).trans hjcut
      · have ha' : a ∈ U := (Finset.mem_insert.mp (Finset.mem_of_mem_erase ha)).resolve_left heq
        simpa [g, ha'] using hafter a (Finset.mem_erase.mpr ⟨heq, ha'⟩)
    · exact ⟨j, hjS, (Nat.lt_of_not_ge hj).trans_le hjcut⟩
  have hsum_eq : S.sum g = U.sum d := by
    have hsum_U : U.sum g = U.sum d := Finset.sum_congr rfl (by intro a ha; simp [g, ha])
    by_cases hjU : j ∈ U
    · simpa [S, Finset.insert_eq_of_mem hjU] using hsum_U
    · change (insert j U).sum g = U.sum d
      rw [Finset.sum_insert hjU, hsum_U]
      simp [hjU]
  rw [sum_decompose S i hiS g, show g i = d i by simp [g, hi]] at hsum_eq
  omega

omit [DecidableEq I] in
theorem no_zero_round {top runner : I → V} {i : I} {d e z : Nat} {past : (I → V) → Nat}
    (f₀ : Query I V 0 w) {decode : Transcript V 0 w → I → V}
    (hf : Causal f₀) (hc : Correct f₀ decode past e z)
    (hne : top i ≠ runner i) (hbase : past top ≤ e)
    (hcost : past (alternate top runner i) + (d - 1) ≤ e) (hd : 0 < d) : False := by
  have h := truthful_enough f₀ hf hc hne hbase hcost hd
  have hempty : site f₀ (play (truthful f₀ top)) i = ∅ := by
    ext j
    exact Fin.elim0 j.1
  simp [hempty] at h
  omega

theorem tight_one_round {top runner : I → V} {d : I → Nat} {e z E : Nat}
    {past : (I → V) → Nat} (f₁ : Query I V 1 w) {decode : Transcript V 1 w → I → V} (U : Finset I)
    (hf : Causal f₁) (hq : Cap f₁ (U.sum d + E + z)) (hc : Correct f₁ decode past e z)
    (hne : ∀ i ∈ U, top i ≠ runner i) (hbase : past top + E ≤ e)
    (hcost : ∀ i ∈ U, past (alternate top runner i) + (d i - 1) ≤ e)
    (hd : ∀ i ∈ U, 0 < d i) (hU : 2 ≤ U.card) : z = 0 ∧ E = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
  let t₀ := play (truthful f₁ top)
  let t := play (targetReply f₁ top runner i (d i) z E)
  have hinv : site f₁ t i = through (site f₁ t₀ i) 0 := by
    ext j
    have hz (k : Slot 1 w) : k.1.val = 0 := by have h := k.1.isLt; omega
    have hquery := hf j t t₀ (fun k hk => by
      change k.1.val < j.1.val at hk
      rw [hz k, hz j] at hk
      exact (Nat.lt_irrefl _ hk).elim)
    simp [hquery]
  have hlow : d i + z + E ≤ (site f₁ t i).card :=
    targeted_enough f₁ hf hc (hne i hi) hbase (hcost i hi) (hd i hi)
  rw [hinv] at hlow
  have hupp : (through (site f₁ t₀ i) 0).card ≤ d i := by
    simpa [hi, t₀] using tight_first_row f₁ U hf hq hc hne hbase hcost hd hU i
  omega

end Lower

namespace RoundLower

open scoped BigOperators

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

noncomputable def active (c : I → V → Nat) (E : Nat) : Finset I :=
  Finset.univ.filter (fun i => 0 < Counts.deficit E (c i))

def price (c : I → V → Nat) (E z : Nat) : Nat :=
  (∑ i, Counts.deficit E (c i)) + E + z

omit [DecidableEq I] in
@[local simp] theorem mem_active (c : I → V → Nat) (E : Nat) (i : I) :
    i ∈ active c E ↔ 0 < Counts.deficit E (c i) := by
  simp [active]

omit [DecidableEq I] in
theorem sum_active (c : I → V → Nat) (E : Nat) :
    (active c E).sum (fun i => Counts.deficit E (c i)) = ∑ i, Counts.deficit E (c i) := by
  unfold active
  apply Finset.sum_filter_of_ne
  intro i _ hi
  omega

omit [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] in
theorem protocol_cap {r w budget : Nat} (f : Lower.Query I V r w)
    (h : ∀ t, Protocol.queries (fun j => f j t) ≤ budget) : Lower.Cap f budget := by
  intro t
  have he : (Lower.questions f t).card = Protocol.queries (fun j => f j t) := by
    unfold Lower.questions Protocol.queries Protocol.count
    congr 1
    ext j
    simp
  rw [he]
  exact h t

omit [DecidableEq I] [Fintype I] [Fintype V] in
theorem protocol_correct {r w e z : Nat} {past : (I → V) → Nat}
    (f : Lower.Query I V r w) (decode : Lower.Transcript V r w → I → V)
    (h : ∀ x t, Protocol.Legal (fun j => f j t) t →
      Protocol.erasures (fun j => f j t) t ≤ z →
      past x + Protocol.mismatches (fun j => f j t) t x ≤ e → decode t = x) :
    Lower.Correct f decode past e z := by
  intro x t hl hz hx
  apply h x t hl
  · unfold Protocol.erasures Protocol.count at ⊢
    unfold Lower.erasures at hz
    convert hz using 2
    ext j
    simp
  · unfold Protocol.mismatches Protocol.count at ⊢
    unfold Lower.lies at hx
    convert hx using 3
    ext j
    simp

omit [DecidableEq V] [Fintype I] [Fintype V] in
private theorem first_row_count {r w : Nat} (f : Lower.Query I V (r+1) w) (hf : Lower.Causal f)
    (top : I → V) (i : I) :
    (Lower.through (Lower.site f (Lower.play (Lower.truthful f top)) i) 0).card =
      Batch.site (Protocol.firstQuery f) i := by
  classical
  let t := Lower.play (Lower.truthful f top)
  let p (j : Protocol.Slots (r+1) w) := f j t = some i ∧ j.1.val ≤ 0
  let q (k : Fin w) := Protocol.firstQuery f k = some i
  have h0 (k : Fin w) : f (0,k) t = Protocol.firstQuery f k :=
    congrFun (Protocol.row_query f hf t) k
  have h : Protocol.count p = Protocol.count q := by
    apply Protocol.count_embedding (fun k => (0,k)) (fun _ _ h => congrArg Prod.snd h)
    · intro k
      simp [q, p, h0]
    · rintro ⟨n,k⟩ ⟨_, hn⟩
      refine ⟨k, Prod.ext ?_ rfl⟩
      apply Fin.ext
      exact Nat.le_zero.mp hn |>.symm
  have hp : (Lower.through (Lower.site f t i) 0).card = Protocol.count p := by
    unfold Protocol.count
    congr 1
    ext j
    simp [p, Lower.mem_through, Lower.mem_site]
  have hq : Batch.site (Protocol.firstQuery f) i = Protocol.count q := by
    unfold Batch.site Protocol.count q
    congr 1
    ext k
    simp
  exact hp.trans (h.trans hq.symm)

private theorem ask_count {w : Nat} (q : Fin w → Option I) :
    Protocol.queries q = ∑ i, Batch.site q i := by
  rw [Batch.sum_site]
  unfold Protocol.queries Protocol.count Batch.asked
  congr 1
  ext k
  simp

omit [DecidableEq V] [Fintype V] in
private theorem sum_reply_erasures {w : Nat} (q : Fin w → Option I) (s : Fin w → Option V) :
    (∑ i, Counts.erasures (Batch.replies q s i)) = Protocol.erasures q s := by
  rw [show (∑ i, Counts.erasures (Batch.replies q s i)) =
      ∑ i, (Batch.replies q s i).countP Option.isNone by rfl, Batch.sum_erasures]
  unfold Protocol.erasures Protocol.count
  congr 1
  ext k
  simp

private theorem past_reply {w : Nat} (c : I → V → Nat) (q : Fin w → Option I)
    (s : Fin w → Option V) (x : I → V) :
    Counts.past (Counts.afterBatch c (Batch.replies q s)) x =
      Counts.past c x + Protocol.mismatches q s x := by
  rw [Counts.past_afterBatch]
  congr 1
  rw [show (∑ i, Counts.mismatches (x i) (Batch.replies q s i)) =
      ∑ i, (Batch.replies q s i).countP (Batch.wrong (x i)) by rfl, Batch.sum_wrong]
  unfold Protocol.mismatches Protocol.count
  congr 1
  ext k
  simp

omit [DecidableEq V] [Fintype I] [Fintype V] in
private theorem select_two_erasures {w : Nat} (q : Fin w → Option I)
    (top : I → V) (i j : I) (d : I → Nat)
    (hi : 0 < d i) (hj : 0 < d j) (hlen : ∀ a, Batch.site q a ≤ d a) :
    ∃ s : Fin w → Option V, Protocol.Legal q s ∧ Protocol.erasures q s ≤ 2 ∧
      (∀ a r, r ∈ Batch.replies q s a → r = none ∨ r = some (top a)) ∧
      (Batch.replies q s i).length - Counts.erasures (Batch.replies q s i) < d i ∧
      (Batch.replies q s j).length - Counts.erasures (Batch.replies q s j) < d j := by
  classical
  let pick (a : I) : Finset (Fin w) := if h : ∃ k, q k = some a then {h.choose} else ∅
  let R := pick i ∪ pick j
  let s (k : Fin w) : Option V := if k ∈ R then none else (q k).map top
  have hcard (a : I) : (pick a).card ≤ 1 := by
    simp only [pick]
    split <;> simp
  have hR : R.card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (hcard i) (hcard j))
  have hl : Protocol.Legal q s := by
    intro k hk
    simp [s, hk]
  have he : Protocol.erasures q s ≤ 2 := by
    have heq : Protocol.erasures q s =
        (Finset.univ.filter fun k : Fin w => (q k).isSome ∧ (s k).isNone).card := by
      unfold Protocol.erasures Protocol.count
      congr 1
      ext k
      simp
    rw [heq]
    apply le_trans _ hR
    apply Finset.card_le_card
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    by_contra h
    cases hq : q k <;> simp [s, h, hq] at hk'
  have htruth (a r) (hr : r ∈ Batch.replies q s a) : r = none ∨ r = some (top a) := by
    unfold Batch.replies at hr
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    have hq := (Finset.mem_filter.mp (Finset.mem_toList.mp hk)).2
    by_cases h : k ∈ R <;> simp [s, h, hq]
  have hpreserve (a) (ha : a = i ∨ a = j) (hd : 0 < d a) :
      (Batch.replies q s a).length - Counts.erasures (Batch.replies q s a) < d a := by
    rw [Batch.length_replies]
    by_cases h : ∃ k, q k = some a
    · have hk : h.choose ∈ pick a := by simp [pick, h]
      have hkR : h.choose ∈ R := by
        rcases ha with rfl | rfl
        · exact Finset.mem_union_left _ hk
        · exact Finset.mem_union_right _ hk
      have herr : 0 < Counts.erasures (Batch.replies q s a) := by
        unfold Counts.erasures
        rw [Batch.count_replies]
        apply Finset.card_pos.mpr
        exact ⟨h.choose, by simp [h.choose_spec, s, hkR]⟩
      have := hlen a
      omega
    · have hz : Batch.site q a = 0 := by
        apply Finset.card_eq_zero.mpr
        ext k
        simp [not_exists.mp h k]
      simp [hz, hd]
  exact ⟨s, hl, he, htruth, hpreserve i (Or.inl rfl) hi, hpreserve j (Or.inr rfl) hj⟩

private theorem models [Nontrivial V] (c : I → V → Nat) (e : Nat) (hmin : Counts.minPast c ≤ e) :
    ∃ top runner : I → V,
      (∀ i, c i (top i) = Counts.maxCount (c i)) ∧
      (∀ i, top i ≠ runner i) ∧ Counts.past c top + (e - Counts.minPast c) ≤ e ∧
      ∀ i ∈ active c (e - Counts.minPast c),
        Counts.past c (Lower.alternate top runner i) +
          (Counts.deficit (e - Counts.minPast c) (c i) - 1) ≤ e := by
  classical
  choose top runner hmode using fun i => Counts.exists_top_runner (c i)
  have htop (i : I) : c i (top i) = Counts.maxCount (c i) :=
    (Counts.maxCount_eq (c i) (top i) (hmode i).2.1).symm
  have hpast := Counts.past_eq_minPast c top htop
  refine ⟨top, runner, htop, fun i => (hmode i).1, by omega, ?_⟩
  intro i hi
  have hpos := (mem_active c (e - Counts.minPast c) i).mp hi
  rw [show Lower.alternate top runner i = (fun j => if j = i then runner j else top j) by
    funext j
    by_cases h : j = i <;> simp [Lower.alternate, h]]
  rw [Counts.past_replace_runner c top runner hmode i, hpast]
  unfold Counts.deficit at hpos ⊢
  omega

theorem no_rounds [Nontrivial V] (c : I → V → Nat) (e z width budget : Nat)
    (hmin : Counts.minPast c ≤ e) (hU : (active c (e - Counts.minPast c)).Nonempty)
    (h : Protocol.Solve (Counts.past c) e z 0 width budget) : False := by
  obtain ⟨i, hi⟩ := hU
  obtain ⟨top, runner, _, hne, htop, hcost⟩ := models c e hmin
  obtain ⟨f, decode, hf, _, hc⟩ := h
  exact Lower.no_zero_round f hf (protocol_correct f decode hc) (hne i) (by omega) (hcost i hi)
    ((mem_active c (e - Counts.minPast c) i).mp hi)

theorem rounds_bound [Nontrivial V] (b width e z : Nat) (c : I → V → Nat)
    (hmin : Counts.minPast c ≤ e) (hU : 2 ≤ (active c (e - Counts.minPast c)).card)
    (h : Protocol.Solve (Counts.past c) e z b width (price c (e - Counts.minPast c) z)) :
    0 < b ∧ z + (if e - Counts.minPast c = 0 then 0 else 1) ≤ 2 * (b - 1) := by
  classical
  induction b generalizing z c with
  | zero =>
    have hu : (active c (e - Counts.minPast c)).Nonempty := Finset.card_pos.mp (by omega)
    exact (no_rounds c e z width _ hmin hu h).elim
  | succ b ih =>
    let E := e - Counts.minPast c
    let d (i : I) := Counts.deficit E (c i)
    let U := active c E
    have hd (i) (hi : i ∈ U) : 0 < d i := (mem_active c E i).mp hi
    change 2 ≤ U.card at hU
    change 0 < b + 1 ∧ z + (if E = 0 then 0 else 1) ≤ 2 * (b + 1 - 1)
    refine ⟨Nat.succ_pos b, ?_⟩
    rw [Nat.add_sub_cancel]
    obtain ⟨top, runner, htop, hne, hbase, hcost⟩ := models c e hmin
    obtain ⟨f, decode, hf, hcap, hc⟩ := h
    have hlc := protocol_correct f decode hc
    have hlq : Lower.Cap f (U.sum d + E + z) := by
      rw [show U.sum d = ∑ i, d i from sum_active c E]
      exact protocol_cap f hcap
    by_cases hb : b = 0
    · subst b
      have ⟨hz, hE⟩ := Lower.tight_one_round f U hf hlq hlc (fun i _ => hne i)
        hbase hcost hd hU
      simp [hz, hE]
    by_contra hnot
    have h2 : 2 ≤ z := by
      by_cases hE : E = 0 <;> simp [hE] at hnot <;> omega
    let q := Protocol.firstQuery f
    have hq (a : I) : Batch.site q a ≤ d a := by
      have hb := Lower.tight_first_row f U hf hlq hlc (fun i _ => hne i) hbase hcost hd hU a
      rw [first_row_count f hf] at hb
      by_cases ha : a ∈ U
      · simpa [ha] using hb
      · simpa [ha] using Nat.le_trans (by simpa [ha] using hb : Batch.site q a ≤ 0) (Nat.zero_le (d a))
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
    obtain ⟨s, hs, hz, htruth, hleft, hright⟩ := select_two_erasures q top i j d (hd i hi) (hd j hj) hq
    let rs := Batch.replies q s
    let c' := Counts.afterBatch c rs
    let z' := z - Protocol.erasures q s
    have hlen (a : I) : (rs a).length ≤ Counts.deficit E (c a) := by
      rw [Batch.length_replies]
      exact hq a
    have hmin_eq : Counts.minPast c' = Counts.minPast c := Counts.minPast_afterTruthful c rs top htop htruth
    have hE' : e - Counts.minPast c' = E := by rw [hmin_eq]
    have hboth : 2 ≤ (active c' E).card := by
      apply Finset.one_lt_card.mpr
      refine ⟨i, ?_, j, ?_, hij⟩
      · exact (mem_active c' E i).mpr (Counts.truthful_deficit_pos (c i) (rs i) (top i) E (htop i) (htruth i) hleft)
      · exact (mem_active c' E j).mpr (Counts.truthful_deficit_pos (c j) (rs j) (top j) E (htop j) (htruth j) hright)
    have hzle : Protocol.erasures q s ≤ z := hz.trans h2
    obtain ⟨_, hremain⟩ := Protocol.restrict f decode hf hcap hc s hs hzle
    have hremain' : Protocol.Solve (Counts.past c') e z' b width (price c' E z') := by
      have heq : (fun x => Counts.past c x + Protocol.mismatches q s x) = Counts.past c' :=
        funext (fun x => (past_reply c q s x).symm)
      have hask : (∑ i, (rs i).length) = Protocol.queries q := by
        rw [ask_count]
        apply Finset.sum_congr rfl
        exact fun i _ => Batch.length_replies q s i
      have hprice := Counts.tight_truthful_price c rs top E z htop htruth hlen (by
        rw [sum_reply_erasures]
        exact hzle)
      rw [sum_reply_erasures, hask] at hprice
      have hp : price c' E z' = price c E z - Protocol.queries q := hprice
      change Protocol.Solve (fun x => Counts.past c x + Protocol.mismatches q s x) e z' b width
        (price c E z - Protocol.queries q) at hremain
      rw [heq, ← hp] at hremain
      exact hremain
    have hnext := (ih z' c' (by simpa only [hmin_eq] using hmin)
      (by simpa only [hE'] using hboth) (by simpa only [hE'] using hremain')).2
    rw [hE'] at hnext
    change z - Protocol.erasures q s + (if E = 0 then 0 else 1) ≤ 2 * (b - 1) at hnext
    omega

theorem total_bound [Nontrivial V] (c : I → V → Nat) (e z b width budget : Nat)
    (hmin : Counts.minPast c ≤ e) (hU : (active c (e - Counts.minPast c)).Nonempty)
    (h : Protocol.Solve (Counts.past c) e z b width budget) :
    price c (e - Counts.minPast c) z ≤ budget := by
  obtain ⟨top, runner, _, hne, htop, hcost⟩ := models c e hmin
  obtain ⟨f, decode, hf, hq, hc⟩ := h
  let E := e - Counts.minPast c
  have hl := Lower.universal_lower f (active c E) hf (protocol_cap f hq) (protocol_correct f decode hc)
    (fun i _ => hne i) htop hcost (fun i hi => (mem_active c E i).mp hi) hU
  rw [sum_active c E] at hl
  exact hl

end RoundLower

namespace Posted

open Finset
open scoped BigOperators

variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V] [Nontrivial V]

theorem budget_iff (c : I → V → Nat) (e z n : Nat) (hmin : Counts.minPast c ≤ e) :
    (∃ b, Protocol.Solve (Counts.past c) e z b n n) ↔ Upper.price c e z ≤ n := by
  constructor
  · rintro ⟨b, hb⟩
    by_cases hU : (Upper.active c e).Nonempty
    · rw [Upper.price_when_nonempty c e z hU]
      exact RoundLower.total_bound c e z b n n hmin hU hb
    · simp [Upper.price, hU]
  · intro h
    let b := Upper.debt (Upper.rem c e) z + 1
    have hr : Upper.enoughRounds c e z b := by
      refine Or.inr ⟨by dsimp [b]; omega, Or.inr ?_⟩
      dsimp [b]
      omega
    exact ⟨b, Protocol.weakenBudget (Upper.solve_enough c e z b n h hr) h⟩

theorem rounds_iff (c : I → V → Nat) (e z b : Nat) (hmin : Counts.minPast c ≤ e) :
    let p := Upper.price c e z
    Protocol.Solve (Counts.past c) e z b p p ↔ Upper.enoughRounds c e z b := by
  dsimp only
  refine ⟨?_, Upper.solve_enough c e z b _ (Nat.le_refl _)⟩
  intro h
  by_cases hU : Upper.active c e = ∅
  · exact Or.inl hU
  have hn := Finset.nonempty_iff_ne_empty.mpr hU
  rw [Upper.enoughRounds]
  refine Or.inr ⟨?_, ?_⟩
  · cases b with
    | zero => exact (RoundLower.no_rounds c e z _ _ hmin hn h).elim
    | succ b => exact Nat.succ_pos b
  by_cases hsingle : (Upper.active c e).card = 1
  · exact Or.inl hsingle
  have hcard := Finset.card_pos.mpr hn
  have htwo : 2 ≤ (RoundLower.active c (e - Counts.minPast c)).card := by
    change 2 ≤ (Upper.active c e).card
    omega
  have hprice : Upper.price c e z = RoundLower.price c (e - Counts.minPast c) z :=
    Upper.price_when_nonempty c e z hn
  have h' : Protocol.Solve (Counts.past c) e z b (Upper.price c e z)
      (RoundLower.price c (e - Counts.minPast c) z) := by rw [← hprice]; exact h
  exact Or.inr (RoundLower.rounds_bound b _ e z c hmin htwo h').2

end Posted

end PEqualNP.Outside.L_lib_2126_aux

open PEqualNP.Outside.L_lib_2126_aux in
theorem PEqualNP.Outside.L_lib_2126 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m a e z : Nat, 0 < m → 2 ≤ a →
let I := Fin m
let V := Fin a
let Word := I → V
∀ (c : I → V → Nat) (top runner : Word),
(∀ i, top i ≠ runner i ∧ (∀ v, c i v ≤ c i (top i)) ∧
  ∀ v, v ≠ top i → c i v ≤ c i (runner i)) →
let past := fun x : Word => Finset.univ.sum (fun i : I => Finset.univ.sum (c i) - c i (x i))
past top ≤ e →
let E := e-past top
let gap := fun i => c i (top i)-c i (runner i)
let solve := fun (rounds cap : Nat) =>
  let J := Fin rounds × Fin cap
  let T := J → Option V
  ∃ (f : J → T → Option I) (decode : T → Word),
    (∀ j : J, ∀ s t : T, (∀ h : J, h.1 < j.1 → s h = t h) → f j s = f j t) ∧
    (∀ t : T, ((Finset.univ : Finset J).filter (fun j => (f j t).isSome)).card ≤ cap) ∧
    ∀ x : Word, ∀ t : T, (∀ j, f j t = none → t j = none) →
      ((Finset.univ : Finset J).filter (fun j => (f j t).isSome ∧ (t j).isNone)).card ≤ z →
      past x + ((Finset.univ : Finset J).filter (fun j => (t j).isSome ∧
        ∃ i, f j t = some i ∧ t j ≠ some (x i))).card ≤ e →
      decode t = x
let U := (Finset.univ : Finset I).filter (fun i => gap i ≤ E)
let price := if U.Nonempty then U.sum (fun i => E+1-gap i) + E+z else 0
(∀ n : Nat, (∃ b : Nat, solve b n) ↔ price ≤ n) ∧
∀ b : Nat, solve b price ↔ U = ∅ ∨ 0 < b ∧
  (U.card = 1 ∨ z+(if E=0 then 0 else 1) ≤ 2*(b-1))) := by
  intro m a e z _ ha
  dsimp only
  intro c top runner hmode hfeasible
  have : Nontrivial (Fin a) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let E := e - Counts.past c top
  let g (i : Fin m) := c i (top i) - c i (runner i)
  let U := @Finset.filter (Fin m) (fun i => g i ≤ E)
    (fun _ => Classical.propDecidable _) Finset.univ
  let p := @ite Nat U.Nonempty (Classical.propDecidable _) (U.sum (fun i => E + 1 - g i) + E + z) 0
  let flash := @ite Nat (E = 0) (Classical.propDecidable _) 0 1
  change (∀ n, (∃ b, Protocol.Solve (Counts.past c) e z b n n) ↔ p ≤ n) ∧
    ∀ b, Protocol.Solve (Counts.past c) e z b p p ↔
      U = ∅ ∨ 0 < b ∧ (U.card = 1 ∨ z + flash ≤ 2 * (b - 1))
  have htop (i : Fin m) : c i (top i) = Counts.maxCount (c i) :=
    (Counts.maxCount_eq (c i) (top i) (hmode i).2.1).symm
  have hminpast := Counts.past_eq_minPast c top htop
  have hmin : Counts.minPast c ≤ e := hminpast ▸ hfeasible
  have hE : Upper.rem c e = E := by dsimp [Upper.rem, E]; rw [hminpast]
  have hg (i : Fin m) : Counts.gap (c i) = g i :=
    Counts.gap_eq (c i) (top i) (runner i) (hmode i).1 (hmode i).2.1 (hmode i).2.2
  have hneed (i : Fin m) : Upper.need c e i = E + 1 - g i := by
    rw [Upper.need, Counts.deficit, hE, hg]
  have hU : Upper.active c e = U := by
    ext i
    rw [Upper.mem_active, hneed]
    have hi : i ∈ U ↔ g i ≤ E := by simp [U]
    rw [hi]
    omega
  have hp : Upper.price c e z = p := by
    by_cases h : U.Nonempty
    · have hn : (Upper.active c e).Nonempty := hU.symm ▸ h
      rw [Upper.price_when_nonempty c e z hn, ← Upper.sum_over_active, hU, hE]
      have hs := Finset.sum_congr (s₁ := U) rfl (fun i _ => hneed i)
      simp [p, h, hs]
    · have hn : ¬(Upper.active c e).Nonempty := hU.symm ▸ h
      simp [p, Upper.price, hn, h]
  have hflash : Upper.debt (Upper.rem c e) z = z + flash := by
    rw [hE]
    by_cases h : E = 0 <;> simp [Upper.debt, flash, h]
  constructor
  · intro n
    rw [← hp]
    exact Posted.budget_iff c e z n hmin
  · intro b
    rw [← hp]
    have hr := Posted.rounds_iff c e z b hmin
    dsimp only [Upper.enoughRounds] at hr
    simpa only [hU, hflash] using hr
