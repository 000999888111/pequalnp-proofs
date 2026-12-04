import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Dist

namespace PEqualNP.Outside.L_lib_1475_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open Finset

/-! ## Part 1: the cube, level sets and the edge-isoperimetric inequality (standard instances) -/

def gp (a b : ℕ) : ℕ := (a - b) + (b - a)

def low (n : ℕ) (i : Fin n) : Finset (Finset (Fin n)) := Finset.univ.filter (fun x => i ∉ x)

theorem mem_low {n : ℕ} {i : Fin n} {x : Finset (Fin n)} : x ∈ low n i ↔ i ∉ x := by
  simp [low]

theorem pair_sum {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℕ) :
    ∑ x, f x = ∑ x ∈ low n i, (f x + f (insert i x)) := by
  have h : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x), f x
      + ∑ x ∈ low n i, f x = ∑ x, f x :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Finset (Fin n) => i ∈ x) f
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : Finset (Fin n) => i ∈ x), f x
      = ∑ x ∈ low n i, f (insert i x) := by
    apply Finset.sum_nbij' (fun x => x.erase i) (fun x => insert i x)
    · intro x _; simp [low]
    · intro x _; simp
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact Finset.insert_erase hx
    · intro x hx
      exact Finset.erase_insert (mem_low.mp hx)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.insert_erase hx]
  rw [Finset.sum_add_distrib, ← h, h2, add_comm]

theorem count_le (c N : ℕ) (hc : c ≤ N) :
    ∑ t ∈ Finset.Icc 1 N, (if t ≤ c then 1 else 0) = c := by
  rw [Finset.sum_boole]
  have : (Finset.Icc 1 N).filter (fun t => t ≤ c) = Finset.Icc 1 c := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [this]; simp

theorem coarea (a b N : ℕ) (ha : a ≤ N) (hb : b ≤ N) :
    gp a b = ∑ t ∈ Finset.Icc 1 N, gp (if t ≤ a then 1 else 0) (if t ≤ b then 1 else 0) := by
  rcases le_total a b with h | h
  · have pt : ∀ t ∈ Finset.Icc 1 N, gp (if t ≤ a then 1 else 0) (if t ≤ b then 1 else 0)
        + (if t ≤ a then 1 else 0) = (if t ≤ b then 1 else 0) := by
      intro t _; unfold gp; split_ifs <;> omega
    have e := Finset.sum_congr rfl pt
    rw [Finset.sum_add_distrib, count_le a N ha, count_le b N hb] at e
    have : gp a b = b - a := by unfold gp; omega
    omega
  · have pt : ∀ t ∈ Finset.Icc 1 N, gp (if t ≤ a then 1 else 0) (if t ≤ b then 1 else 0)
        + (if t ≤ b then 1 else 0) = (if t ≤ a then 1 else 0) := by
      intro t _; unfold gp; split_ifs <;> omega
    have e := Finset.sum_congr rfl pt
    rw [Finset.sum_add_distrib, count_le a N ha, count_le b N hb] at e
    have : gp a b = a - b := by unfold gp; omega
    omega

def ind {α : Type} [DecidableEq α] (A : Finset α) (x : α) : ℕ := if x ∈ A then 1 else 0

theorem sum_ind {α : Type} [Fintype α] [DecidableEq α] (A : Finset α) : ∑ x, ind A x = A.card := by
  unfold ind
  rw [Finset.sum_boole]
  simp

def Vd {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℕ) : ℕ :=
  ∑ x ∈ low n i, gp (f x) (f (insert i x))

def Ed {n : ℕ} (i : Fin n) (A : Finset (Finset (Fin n))) : ℕ :=
  ∑ x ∈ low n i, ind A x * ind A (insert i x)

theorem VE {n : ℕ} (i : Fin n) (A : Finset (Finset (Fin n))) :
    Vd i (ind A) + 2 * Ed i A = A.card := by
  rw [← sum_ind A, pair_sum i, Vd, Ed, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold ind gp
  split_ifs <;> omega

/-! ### the real inequality behind the isoperimetric step -/

theorem real_step (p q : ℝ) (hq : 0 ≤ q) (hpq : q ≤ p) :
    p * Real.log p + q * Real.log q + 2 * q * Real.log 2 ≤ (p + q) * Real.log (p + q) := by
  rcases eq_or_lt_of_le hq with h | h
  · subst h; simp
  · have hp : 0 < p := lt_of_lt_of_le h hpq
    have h1 : q * Real.log 2 + q * Real.log q ≤ q * Real.log (p + q) := by
      rw [← mul_add, ← Real.log_mul (by norm_num) h.ne']
      apply mul_le_mul_of_nonneg_left _ hq
      exact Real.log_le_log (by positivity) (by linarith)
    set t := q / p with ht
    have t0 : 0 ≤ t := by positivity
    have t1 : t ≤ 1 := by rw [ht, div_le_one hp]; exact hpq
    have conc := (strictConcaveOn_log_Ioi.concaveOn).2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show (0:ℝ) ≤ 1 - t by linarith) t0
      (show 1 - t + t = (1:ℝ) by ring)
    have e : (1 - t) • (1:ℝ) + t • (2:ℝ) = (p + q) / p := by
      simp only [smul_eq_mul]; rw [ht]; field_simp; ring
    rw [e, Real.log_div (by positivity) hp.ne'] at conc
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at conc
    have h2' := mul_le_mul_of_nonneg_left conc hp.le
    have pt : p * t = q := by rw [ht]; field_simp
    have e2 : p * (t * Real.log 2) = q * Real.log 2 := by rw [← mul_assoc, pt]
    have e3 : p * (Real.log (p + q) - Real.log p) = p * Real.log (p + q) - p * Real.log p := by ring
    have e4 : (p + q) * Real.log (p + q) = p * Real.log (p + q) + q * Real.log (p + q) := by ring
    rw [e2, e3] at h2'
    linarith

theorem nat_step (a b : ℕ) :
    (a:ℝ) * Real.log a + (b:ℝ) * Real.log b + 2 * ((min a b : ℕ) : ℝ) * Real.log 2
      ≤ ((a + b : ℕ) : ℝ) * Real.log ((a + b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [min_eq_right h]; push_cast
    exact real_step a b (by positivity) (by exact_mod_cast h)
  · rw [min_eq_left h]; push_cast
    have := real_step b a (by positivity) (by exact_mod_cast h)
    rw [add_comm (b:ℝ) a] at this
    linarith

theorem iso {n : ℕ} (D : Finset (Fin n)) : ∀ A : Finset (Finset (Fin n)),
    ((2 * ∑ i ∈ D, Ed i A : ℕ) : ℝ) * Real.log 2 ≤ (A.card : ℝ) * Real.log A.card := by
  induction D using Finset.induction_on with
  | empty =>
    intro A
    simp only [Finset.sum_empty, mul_zero, Nat.cast_zero, zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  | @insert j D hj ih =>
    intro A
    set A0 := A.filter (fun x => j ∉ x) with hA0
    set A1 := A.filter (fun x => j ∈ x) with hA1
    have split : ∀ i ∈ D, Ed i A = Ed i A0 + Ed i A1 := by
      intro i hi
      have hji : j ≠ i := fun h => hj (h ▸ hi)
      unfold Ed
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold ind
      by_cases hx : j ∈ x <;> by_cases ha : x ∈ A <;> by_cases hb : insert i x ∈ A <;>
        simp [hA0, hA1, hx, ha, hb, Finset.mem_insert, hji]
    have card : A1.card + A0.card = A.card :=
      Finset.card_filter_add_card_filter_not (s := A) (fun x => j ∈ x)
    have s0 : ∑ x ∈ low n j, ind A x = A0.card := by
      unfold ind; rw [Finset.sum_boole]; simp only [Nat.cast_id]
      congr 1; ext x; simp [low, hA0, and_comm]
    have s1 : ∑ x ∈ low n j, ind A (insert j x) = A1.card := by
      have := pair_sum j (ind A)
      rw [sum_ind, Finset.sum_add_distrib, s0] at this
      omega
    have ej0 : Ed j A ≤ A0.card := by
      rw [← s0]; unfold Ed; apply Finset.sum_le_sum; intro x _; unfold ind; split_ifs <;> omega
    have ej1 : Ed j A ≤ A1.card := by
      rw [← s1]; unfold Ed; apply Finset.sum_le_sum; intro x _; unfold ind; split_ifs <;> omega
    have i0 := ih A0
    have i1 := ih A1
    rw [Finset.sum_insert hj, Finset.sum_congr rfl split, Finset.sum_add_distrib]
    have st := nat_step A0.card A1.card
    rw [show A0.card + A1.card = A.card by omega] at st
    have hmin : Ed j A ≤ min A0.card A1.card := le_min ej0 ej1
    have hmin' : ((Ed j A : ℕ) : ℝ) ≤ ((min A0.card A1.card : ℕ) : ℝ) := by exact_mod_cast hmin
    have l2 : (0:ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hm2 := mul_le_mul_of_nonneg_right hmin' l2
    push_cast at i0 i1 st hm2 ⊢
    nlinarith [hm2, i0, i1, st]

/-! ### internal directions of a set use at most |A| - 1 coordinates -/

theorem dirs {n : ℕ} (A : Finset (Finset (Fin n))) : ∀ D : Finset (Fin n),
    (A.image (fun x => x \ D)).card + (D.filter (fun i => Ed i A ≠ 0)).card ≤ A.card := by
  intro D
  induction D using Finset.induction_on with
  | empty => simp
  | @insert j D hj ih =>
    set B := A.image (fun x => x \ D) with hB
    have himg : A.image (fun x => x \ insert j D) = B.image (fun y => y.erase j) := by
      rw [hB, Finset.image_image]; congr 1; funext x; simp [Finset.sdiff_insert]
    rw [himg, Finset.filter_insert]
    have hjD : j ∉ D.filter (fun i => Ed i A ≠ 0) := fun h => hj (Finset.mem_filter.mp h).1
    split_ifs with hE
    · obtain ⟨x, hxlow, hx⟩ : ∃ x ∈ low n j, ind A x * ind A (insert j x) ≠ 0 := by
        by_contra hc; push_neg at hc; exact hE (Finset.sum_eq_zero hc)
      have hxA : x ∈ A := by by_contra h; simp [ind, h] at hx
      have hxA' : insert j x ∈ A := by by_contra h; simp [ind, h] at hx
      have hjx : j ∉ x := mem_low.mp hxlow
      have hu : x \ D ∈ B := Finset.mem_image_of_mem _ hxA
      have hv : insert j x \ D ∈ B := Finset.mem_image_of_mem _ hxA'
      have hvu : insert j x \ D = insert j (x \ D) := Finset.insert_sdiff_of_notMem _ hj
      have hju : j ∉ x \ D := fun h => hjx (Finset.mem_sdiff.mp h).1
      have hne : x \ D ≠ insert j x \ D := by
        intro h; rw [hvu] at h; exact hju (h ▸ Finset.mem_insert_self j (x \ D))
      have hsub : B.image (fun y => y.erase j) ⊆ (B.erase (insert j x \ D)).image (fun y => y.erase j) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        by_cases hyv : y = insert j x \ D
        · rw [hyv]
          refine Finset.mem_image.mpr ⟨x \ D, Finset.mem_erase.mpr ⟨hne, hu⟩, ?_⟩
          rw [hvu, Finset.erase_insert hju, Finset.erase_eq_of_notMem hju]
        · exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, hy⟩, rfl⟩
      have c1 := Finset.card_le_card hsub
      have c2 := Finset.card_image_le (s := B.erase (insert j x \ D)) (f := fun y => y.erase j)
      have c3 := Finset.card_erase_of_mem hv
      rw [Finset.card_insert_of_notMem hjD]
      have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨_, hu⟩
      omega
    · have c1 := Finset.card_image_le (s := B) (f := fun y => y.erase j)
      omega

theorem dirs_univ {n : ℕ} (A : Finset (Finset (Fin n))) (hA : A.Nonempty) :
    (Finset.univ.filter (fun i => Ed i A ≠ 0)).card + 1 ≤ A.card := by
  have h := dirs A Finset.univ
  have : 1 ≤ (A.image (fun x => x \ Finset.univ)).card := Finset.card_pos.mpr (hA.image _)
  omega

/-! ### one level set: a small side forces boundary above `|A| s` -/

theorem core (n s : ℕ) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1))
    (A : Finset (Finset (Fin n))) (hA : A.Nonempty) (hsize : 2 * A.card ≤ 2^n)
    (hB : ∑ i, Vd i (ind A) ≤ n * s) : A.card * s < ∑ i, Vd i (ind A) := by
  by_contra hcon
  push_neg at hcon
  have hBE : ∑ i, Vd i (ind A) + 2 * ∑ i, Ed i A = n * A.card := by
    have := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => VE i A)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at this
    exact this
  have hiso := iso (Finset.univ : Finset (Fin n)) A
  set a := A.card with ha_def
  set B := ∑ i, Vd i (ind A) with hB_def
  set E := ∑ i, Ed i A with hE_def
  have ha : 0 < a := Finset.card_pos.mpr hA
  have hn : 1 ≤ n := le_trans h0 h1
  have L2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have haR : (0:ℝ) < a := by exact_mod_cast ha
  have hE1 : (n - s) * a ≤ 2 * E := by
    have e1 : (n - s) * a = n * a - s * a := Nat.sub_mul n s a
    have e2 : a * s = s * a := mul_comm a s
    omega
  have hlog : ((n:ℝ) - s) * Real.log 2 ≤ Real.log a := by
    have c1 : (((n - s) * a : ℕ) : ℝ) ≤ ((2 * E : ℕ) : ℝ) := by exact_mod_cast hE1
    push_cast [Nat.cast_sub h1] at c1
    have c2 : ((n:ℝ) - s) * a * Real.log 2 ≤ (a:ℝ) * Real.log a := by
      calc ((n:ℝ) - s) * a * Real.log 2 ≤ (2 * (E:ℝ)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right c1 L2.le
        _ ≤ _ := by push_cast at hiso; exact hiso
    have : (a:ℝ) * (((n:ℝ) - s) * Real.log 2) ≤ (a:ℝ) * Real.log a := by linarith [c2]
    exact le_of_mul_le_mul_left this haR
  have hlogL : Real.log ((2:ℝ)^(n-s)) = ((n:ℝ) - s) * Real.log 2 := by
    rw [Real.log_pow]; push_cast [Nat.cast_sub h1]; ring
  have hlogR : Real.log ((2:ℝ)^(n-1)) = ((n:ℝ) - 1) * Real.log 2 := by
    rw [Real.log_pow]; push_cast [Nat.cast_sub hn]; ring
  have hL : (2:ℝ)^(n-s) ≤ a := by
    have : Real.log ((2:ℝ)^(n-s)) ≤ Real.log a := by rw [hlogL]; exact hlog
    exact (Real.log_le_log_iff (by positivity) haR).mp this
  have hR : (a:ℝ) ≤ (2:ℝ)^(n-1) := by
    have h22 : 2 * 2^(n-1) = 2^n := by rw [← pow_succ']; rw [Nat.sub_add_cancel hn]
    have : a ≤ 2^(n-1) := by omega
    exact_mod_cast this
  have Lgt : (n:ℝ) < (2:ℝ)^(n-s) := by exact_mod_cast h2
  have Rgt : (n:ℝ) * s < (2:ℝ)^(n-1) := by exact_mod_cast h3
  have sR : (0:ℝ) < s := by exact_mod_cast h0
  have phiL : (n:ℝ) * Real.log 2 * (2:ℝ)^(n-s) + Real.negMulLog ((2:ℝ)^(n-s))
      > n * s * Real.log 2 := by
    rw [Real.negMulLog, hlogL]
    have := mul_pos (mul_pos (sub_pos.mpr Lgt) sR) L2
    nlinarith [this]
  have phiR : (n:ℝ) * Real.log 2 * (2:ℝ)^(n-1) + Real.negMulLog ((2:ℝ)^(n-1))
      > n * s * Real.log 2 := by
    rw [Real.negMulLog, hlogR]
    have := mul_pos (sub_pos.mpr Rgt) L2
    nlinarith [this]
  have phia : (n:ℝ) * Real.log 2 * a + Real.negMulLog a ≤ n * s * Real.log 2 := by
    rw [Real.negMulLog]
    have c1 : (B:ℝ) + 2 * E = n * a := by exact_mod_cast hBE
    have c2 : (B:ℝ) ≤ n * s := by exact_mod_cast hB
    have c3 : 2 * (E:ℝ) * Real.log 2 ≤ a * Real.log a := by push_cast at hiso; linarith [hiso]
    have c1' : ((B:ℝ) + 2 * E) * Real.log 2 = n * a * Real.log 2 := by rw [c1]
    have c2' := mul_le_mul_of_nonneg_right c2 L2.le
    nlinarith [c1', c2', c3]
  have lin : ConcaveOn ℝ (Set.Ici (0:ℝ)) (fun x : ℝ => ((n:ℝ) * Real.log 2) • id x) :=
    (concaveOn_id (convex_Ici (0:ℝ))).smul (by positivity)
  have key := (lin.add Real.concaveOn_negMulLog).min_le_of_mem_Icc
    (x := (2:ℝ)^(n-s)) (y := (2:ℝ)^(n-1)) (z := (a:ℝ))
    (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by positivity)) ⟨hL, hR⟩
  simp only [Pi.add_apply, smul_eq_mul, id] at key
  rcases min_le_iff.mp key with k | k <;> linarith

/-! ### assembling the first equivalence -/

theorem forward (n s : ℕ) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1))
    (w : Finset (Fin n) → ℕ) (hV : ∀ i : Fin n, Vd i w ≤ s) : ∃ k : ℕ, ∑ x, gp (w x) k ≤ s := by
  set N := ∑ x, w x with hN
  have wle : ∀ x, w x ≤ N := fun x =>
    Finset.single_le_sum (f := w) (fun y _ => Nat.zero_le (w y)) (Finset.mem_univ x)
  set U : ℕ → Finset (Finset (Fin n)) := fun t => Finset.univ.filter (fun x => t ≤ w x) with hU
  set P : ℕ → Prop := fun t => 2^n < 2 * (U t).card with hP
  set k := Nat.findGreatest P N with hk_def
  set A : ℕ → Finset (Finset (Fin n)) := fun t => if t ≤ k then (U t)ᶜ else U t with hA
  have hk : k ≤ N := Nat.findGreatest_le N
  have ptgap : ∀ t x y, gp (if t ≤ w x then 1 else 0) (if t ≤ w y then 1 else 0)
      = gp (ind (A t) x) (ind (A t) y) := by
    intro t x y; unfold ind gp
    by_cases ht : t ≤ k <;> by_cases hx : t ≤ w x <;> by_cases hy : t ≤ w y <;>
      simp [hA, hU, ht, hx, hy] <;> split_ifs <;> omega
  have Vsplit : ∀ i, Vd i w = ∑ t ∈ Finset.Icc 1 N, Vd i (ind (A t)) := by
    intro i
    unfold Vd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [coarea (w x) (w (insert i x)) N (wle _) (wle _)]
    apply Finset.sum_congr rfl
    intro t _
    exact ptgap t x (insert i x)
  have Tsplit : ∑ x, gp (w x) k = ∑ t ∈ Finset.Icc 1 N, (A t).card := by
    have : ∀ x, gp (w x) k = ∑ t ∈ Finset.Icc 1 N, ind (A t) x := by
      intro x
      rw [coarea (w x) k N (wle x) hk]
      apply Finset.sum_congr rfl; intro t _
      unfold ind gp
      by_cases ht : t ≤ k <;> by_cases hx : t ≤ w x <;> simp [hA, hU, ht, hx]
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_comm]
    apply Finset.sum_congr rfl; intro t _; exact sum_ind (A t)
  have hcardU : ∀ t, (U t).card ≤ 2^n := fun t => by
    have := Finset.card_le_univ (U t); simpa [Fintype.card_finset] using this
  have hsize : ∀ t ∈ Finset.Icc 1 N, 2 * (A t).card ≤ 2^n := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htN : t ≤ N := (Finset.mem_Icc.mp ht).2
    by_cases htk : t ≤ k
    · have hPk : P k := Nat.findGreatest_of_ne_zero hk_def.symm (by omega)
      have hsub : U k ⊆ U t := by
        intro x hx
        simp only [hU, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact le_trans htk hx
      have hc1 := Finset.card_le_card hsub
      have hc : (A t).card = 2^n - (U t).card := by
        simp only [hA]
        rw [if_pos htk, Finset.card_compl, Fintype.card_finset, Fintype.card_fin]
      simp only [hP] at hPk
      have := hcardU t
      omega
    · have hnP : ¬ P t := Nat.findGreatest_is_greatest (by omega) htN
      simp only [hP, not_lt] at hnP
      simp only [hA]; rw [if_neg htk]; exact hnP
  refine ⟨k, ?_⟩
  rw [Tsplit]
  set T := ∑ t ∈ Finset.Icc 1 N, (A t).card with hT_def
  by_cases hT : T = 0
  · omega
  have total : ∑ i, Vd i w ≤ n * s := by
    calc ∑ i, Vd i w ≤ ∑ _i : Fin n, s := Finset.sum_le_sum (fun i _ => hV i)
      _ = n * s := by simp
  have total' : ∑ i, Vd i w = ∑ t ∈ Finset.Icc 1 N, ∑ i, Vd i (ind (A t)) := by
    rw [Finset.sum_congr rfl (fun i _ => Vsplit i), Finset.sum_comm]
  have each : ∀ t ∈ Finset.Icc 1 N, ∑ i, Vd i (ind (A t)) ≤ n * s := by
    intro t ht
    calc ∑ i, Vd i (ind (A t)) ≤ ∑ t' ∈ Finset.Icc 1 N, ∑ i, Vd i (ind (A t')) :=
          Finset.single_le_sum (f := fun t' => ∑ i, Vd i (ind (A t'))) (fun _ _ => Nat.zero_le _) ht
      _ = ∑ i, Vd i w := total'.symm
      _ ≤ n * s := total
  obtain ⟨t0, ht0, hne0⟩ : ∃ t ∈ Finset.Icc 1 N, (A t).Nonempty := by
    by_contra hc
    push_neg at hc
    apply hT
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.card_eq_zero]
    exact hc t ht
  have hTs : T * s < n * s := by
    calc T * s = ∑ t ∈ Finset.Icc 1 N, (A t).card * s := Finset.sum_mul _ _ _
      _ < ∑ t ∈ Finset.Icc 1 N, ∑ i, Vd i (ind (A t)) := by
        apply Finset.sum_lt_sum
        · intro t ht
          rcases (A t).eq_empty_or_nonempty with he | hne
          · rw [he]; simp
          · exact (core n s h0 h1 h2 h3 (A t) hne (hsize t ht) (each t ht)).le
        · exact ⟨t0, ht0, core n s h0 h1 h2 h3 (A t0) hne0 (hsize t0 ht0) (each t0 ht0)⟩
      _ = ∑ i, Vd i w := total'.symm
      _ ≤ n * s := total
  have hTn : T < n := Nat.lt_of_mul_lt_mul_right hTs
  set Dir := (Finset.Icc 1 N).biUnion (fun t => Finset.univ.filter (fun i => Ed i (A t) ≠ 0))
    with hDir
  have hdir_t : ∀ t ∈ Finset.Icc 1 N,
      (Finset.univ.filter (fun i => Ed i (A t) ≠ 0)).card ≤ (A t).card := by
    intro t _
    rcases (A t).eq_empty_or_nonempty with he | hne
    · have : Finset.univ.filter (fun i => Ed i (A t) ≠ 0) = ∅ := by
        apply Finset.filter_false_of_mem; intro i _; simp [Ed, he, ind]
      rw [this, he]; simp
    · have := dirs_univ (A t) hne; omega
  have hdirlt : Dir.card < n := by
    calc Dir.card ≤ ∑ t ∈ Finset.Icc 1 N, (Finset.univ.filter (fun i => Ed i (A t) ≠ 0)).card :=
          Finset.card_biUnion_le
      _ < T := Finset.sum_lt_sum hdir_t ⟨t0, ht0, by have := dirs_univ (A t0) hne0; omega⟩
      _ < n := hTn
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i ∉ Dir := by
    by_contra hc
    push_neg at hc
    have : Dir = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hdirlt
    omega
  have hEi : ∀ t ∈ Finset.Icc 1 N, Ed i (A t) = 0 := by
    intro t ht
    by_contra hc
    apply hi
    exact Finset.mem_biUnion.mpr ⟨t, ht, by simp [hc]⟩
  have hVT : Vd i w = T := by
    rw [Vsplit i]
    apply Finset.sum_congr rfl
    intro t ht
    have := VE i (A t)
    rw [hEi t ht] at this
    omega
  have := hV i
  omega

theorem P1std (n s : ℕ) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1))
    (w : Finset (Fin n) → ℕ) :
    (∀ i : Fin n, Vd i w ≤ s) ↔ ∃ k : ℕ, ∑ x, gp (w x) k ≤ s := by
  constructor
  · exact forward n s h0 h1 h2 h3 w
  · rintro ⟨k, hk⟩ i
    unfold Vd
    calc ∑ x ∈ low n i, gp (w x) (w (insert i x))
        ≤ ∑ x ∈ low n i, (gp (w x) k + gp (w (insert i x)) k) := by
          apply Finset.sum_le_sum; intro x _; unfold gp; omega
      _ = ∑ x, gp (w x) k := (pair_sum i (fun x => gp (w x) k)).symm
      _ ≤ s := hk

/-! ## Part 2: monotone circuits built gate by gate -/

def val (x : List Bool) (g : List Gate) (w : ℕ) : Bool :=
  ((⟨g, 0⟩ : Circuit).wires x).getD w false

def Ok (n : ℕ) (g : List Gate) : Prop :=
  (∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or) ∧ h.inputs.length ≤ 2) ∧
  (∀ j (hj : j < g.length), ∀ i ∈ (g[j]).inputs, i < n + j)

def Ext (n : ℕ) (g g' : List Gate) : Prop :=
  Ok n g' ∧ g.length ≤ g'.length ∧ ∀ x : List Bool, x.length = n → ∀ w < n + g.length, val x g' w = val x g w

lemma wires_snoc (x : List Bool) (g : List Gate) (h : Gate) :
    (⟨g ++ [h], 0⟩ : Circuit).wires x =
      (⟨g, 0⟩ : Circuit).wires x ++ [h.op.eval (h.inputs.map fun i => val x g i)] := by
  simp [Circuit.wires, val, List.foldl_append]

lemma wires_length (x : List Bool) (g : List Gate) : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := by
  induction g using List.reverseRecOn with
  | nil => simp [Circuit.wires]
  | append_singleton g h ih => rw [wires_snoc]; simp [ih]; omega

lemma Ext.refl {n g} (h : Ok n g) : Ext n g g := ⟨h, le_rfl, fun _ _ _ _ => rfl⟩

lemma Ext.trans {n g g' g''} (a : Ext n g g') (b : Ext n g' g'') : Ext n g g'' :=
  ⟨b.1, a.2.1.trans b.2.1, fun x hx w hw => by
    rw [b.2.2 x hx w (by have := a.2.1; omega), a.2.2 x hx w hw]⟩

lemma add_gate {n g} (hg : Ok n g) (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (a b : ℕ)
    (ha : a < n + g.length) (hb : b < n + g.length) :
    Ext n g (g ++ [⟨op, [a, b]⟩]) ∧ n + g.length < n + (g ++ [(⟨op, [a, b]⟩ : Gate)]).length ∧
      ∀ x : List Bool, x.length = n → val x (g ++ [⟨op, [a, b]⟩]) (n + g.length) = op.eval [val x g a, val x g b] := by
  refine ⟨⟨⟨?_, ?_⟩, by simp, ?_⟩, by simp, ?_⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact hg.1 h hh
    · rw [List.mem_singleton.1 hh]; exact ⟨hop, by simp⟩
  · intro j hj i hi
    by_cases hlt : j < g.length
    · rw [List.getElem_append_left hlt] at hi
      exact hg.2 j hlt i hi
    · have : j = g.length := by simp at hj; omega
      subst this
      simp at hi
      rcases hi with rfl | rfl <;> assumption
  · intro x hx w hw
    unfold val
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length, hx]; exact hw)]
  · intro x hx
    have hl : ((⟨g, 0⟩ : Circuit).wires x).length = n + g.length := by rw [wires_length, hx]
    unfold val
    rw [wires_snoc, List.getD_append_right _ _ _ _ (by rw [hl])]
    simp [hl, val]

lemma chain_and {n g} (hg : Ok n g) (acc : ℕ) (l : List ℕ) (ha : acc < n + g.length) (hl : ∀ i ∈ l, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → val x g' w = (val x g acc && l.all (fun i => val x g i)) := by
  induction l generalizing g acc with
  | nil => exact ⟨g, acc, Ext.refl hg, ha, fun x _ => by simp⟩
  | cons i l ih =>
    have hi : i < n + g.length := by have := hl i (by simp); omega
    obtain ⟨e, hw, hv⟩ := add_gate hg GateOp.and (Or.inl rfl) acc i ha hi
    obtain ⟨g', w, e', hw', hv'⟩ := ih e.1 (n + g.length) hw (fun j hj => hl j (by simp [hj]))
    refine ⟨g', w, e.trans e', hw', fun x hx => ?_⟩
    rw [hv' x hx, hv x hx]
    have : l.all (fun j => val x (g ++ [⟨GateOp.and, [acc, i]⟩]) j) = l.all (fun j => val x g j) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H j hj
      · rw [← e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
      · rw [e.2.2 x hx j (by have := hl j (by simp [hj]); omega)]; exact H j hj
    rw [this]
    simp [GateOp.eval, Bool.and_assoc]

def dnf (x : List Bool) (T : List (List ℕ)) : Bool := T.any (fun t => t.all (fun i => x.getD i false))

lemma val_input (x : List Bool) (g : List Gate) (i : ℕ) (hi : i < x.length) : val x g i = x.getD i false := by
  induction g using List.reverseRecOn with
  | nil => simp [val, Circuit.wires]
  | append_singleton g h ih =>
    unfold val at ih ⊢
    rw [wires_snoc, List.getD_append _ _ _ _ (by rw [wires_length]; omega)]
    exact ih

lemma build_dnf {n g} (hg : Ok n g) (f t : ℕ) (hf : f < n) (ht : t < n) (T : List (List ℕ))
    (hT : ∀ term ∈ T, ∀ i ∈ term, i < n) :
    ∃ g' w, Ext n g g' ∧ w < n + g'.length ∧
      ∀ x : List Bool, x.length = n → x.getD f false = false → x.getD t false = true → val x g' w = dnf x T := by
  induction T generalizing g with
  | nil =>
    refine ⟨g, f, Ext.refl hg, by omega, fun x hx h0 _ => ?_⟩
    rw [val_input x g f (by omega), h0]; simp [dnf]
  | cons term T ih =>
    obtain ⟨g1, r, e1, hr, hv1⟩ := ih hg (fun s hs => hT s (by simp [hs]))
    obtain ⟨g2, a, e2, ha, hv2⟩ := chain_and e1.1 t term (by omega) (hT term (by simp))
    have hr2 : r < n + g2.length := by have := e2.2.1; omega
    obtain ⟨e3, hw, hv3⟩ := add_gate e2.1 GateOp.or (Or.inr rfl) a r ha hr2
    refine ⟨_, _, (e1.trans e2).trans e3, hw, fun x hx h0 h1 => ?_⟩
    have hterm : term.all (fun i => val x g1 i) = term.all (fun i => x.getD i false) := by
      rw [Bool.eq_iff_iff]
      simp only [List.all_eq_true]
      constructor <;> intro H i hi
      · rw [← val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
      · rw [val_input x g1 i (by have := hT term (by simp) i hi; omega)]; exact H i hi
    rw [hv3 x hx, hv2 x hx, e2.2.2 x hx r hr, hv1 x hx h0 h1, hterm, val_input x g1 t (by omega), h1]
    simp [GateOp.eval, dnf]
lemma circuit_mono (g : List Gate) (hg : ∀ h ∈ g, (h.op = GateOp.and ∨ h.op = GateOp.or))
    (x y : List Bool) (hl : x.length = y.length) (hxy : ∀ w, x.getD w false = true → y.getD w false = true) :
    ∀ w, val x g w = true → val y g w = true := by
  induction g using List.reverseRecOn with
  | nil => simpa [val, Circuit.wires] using hxy
  | append_singleton g h ih =>
    have ih' := ih (fun k hk => hg k (by simp [hk]))
    intro w hw
    have lx : ((⟨g, 0⟩ : Circuit).wires x).length = x.length + g.length := wires_length x g
    have ly : ((⟨g, 0⟩ : Circuit).wires y).length = x.length + g.length := by rw [wires_length, hl]
    unfold val at hw ⊢
    rw [wires_snoc] at hw ⊢
    by_cases hlt : w < x.length + g.length
    · rw [List.getD_append _ _ _ _ (by omega)] at hw ⊢
      exact ih' w hw
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hw ⊢
      rw [lx] at hw
      rw [ly]
      cases hk : w - (x.length + g.length) with
      | succ k => rw [hk] at hw; simp at hw
      | zero =>
        rw [hk] at hw
        simp only [List.getD_cons_zero] at hw ⊢
        rcases hg h (by simp) with hop | hop
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq] at hw ⊢
          rintro b ⟨i, hi, rfl⟩
          exact ih' i (hw _ ⟨i, hi, rfl⟩)
        · rw [hop] at hw ⊢
          simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hw ⊢
          obtain ⟨b, ⟨i, hi, rfl⟩, hb⟩ := hw
          exact ⟨_, ⟨i, hi, rfl⟩, ih' i hb⟩

lemma reads_of_ok' {n : ℕ} {g : List Gate} (h : Ok n g) (o : ℕ) : ReadsBack n ⟨g, o⟩ := by
  intro j hj i hi
  have e : gateAt ⟨g, o⟩ j = g[j] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [e] at hi
  exact h.2 j hj i hi

open Finset

/-! ## Part 3: erasures of a sample (standard instances) -/

def multS {n m : ℕ} (row : Fin m → Finset (Fin n)) (x : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun k => row k = x)).card

def Cmin {n : ℕ} (i : Fin n) (f : Finset (Fin n) → ℕ) : ℕ :=
  ∑ x ∈ low n i, min (f x) (f (insert i x))

def Robust {n m : ℕ} (d : ℕ) (row : Fin m → Finset (Fin n)) (i : Fin n) : Prop :=
  ∀ lost : Finset (Fin m), lost.card ≤ d →
    ∃ k1 k2, k1 ∉ lost ∧ k2 ∉ lost ∧ i ∉ row k1 ∧ row k2 = insert i (row k1)

theorem multS_sum {n m : ℕ} (row : Fin m → Finset (Fin n)) : ∑ x, multS row x = m := by
  have := Finset.card_eq_sum_card_fiberwise (f := row) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem CV {n m : ℕ} (row : Fin m → Finset (Fin n)) (i : Fin n) :
    2 * Cmin i (multS row) + Vd i (multS row) = m := by
  calc 2 * Cmin i (multS row) + Vd i (multS row)
      = ∑ x ∈ low n i, (multS row x + multS row (insert i x)) := by
        rw [Vd, Cmin, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; unfold gp; omega
    _ = ∑ x, multS row x := (pair_sum i _).symm
    _ = m := multS_sum row

theorem robust_iff {n m : ℕ} (d : ℕ) (row : Fin m → Finset (Fin n)) (i : Fin n) :
    Robust d row i ↔ d < Cmin i (multS row) := by
  constructor
  · intro hR
    by_contra hC
    push_neg at hC
    set lost := (low n i).biUnion (fun x => if multS row x ≤ multS row (insert i x)
        then Finset.univ.filter (fun k => row k = x)
        else Finset.univ.filter (fun k => row k = insert i x)) with hlost
    have hcard : lost.card ≤ d := by
      calc lost.card ≤ ∑ x ∈ low n i, (if multS row x ≤ multS row (insert i x)
            then Finset.univ.filter (fun k => row k = x)
            else Finset.univ.filter (fun k => row k = insert i x)).card :=
            Finset.card_biUnion_le
        _ = Cmin i (multS row) := by
            unfold Cmin; apply Finset.sum_congr rfl; intro x _
            split_ifs with h
            · rw [min_eq_left h]; rfl
            · rw [min_eq_right (by omega)]; rfl
        _ ≤ d := hC
    obtain ⟨k1, k2, hk1, hk2, hik, hrow⟩ := hR lost hcard
    have hx : row k1 ∈ low n i := mem_low.mpr hik
    by_cases h : multS row (row k1) ≤ multS row (insert i (row k1))
    · apply hk1
      exact Finset.mem_biUnion.mpr ⟨row k1, hx, by rw [if_pos h]; simp⟩
    · apply hk2
      exact Finset.mem_biUnion.mpr ⟨row k1, hx, by rw [if_neg h]; simp [hrow]⟩
  · intro hC lost hlost
    by_contra hno
    push_neg at hno
    have hpt : ∀ x ∈ low n i, min (multS row x) (multS row (insert i x)) ≤
        (lost.filter (fun k => row k = x)).card + (lost.filter (fun k => row k = insert i x)).card := by
      intro x hx
      have hix : i ∉ x := mem_low.mp hx
      by_cases hA : Finset.univ.filter (fun k => row k = x) ⊆ lost
      · have : lost.filter (fun k => row k = x) = Finset.univ.filter (fun k => row k = x) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨hA (by simp [h]), h⟩
        rw [this]; unfold multS; omega
      · have hB : Finset.univ.filter (fun k => row k = insert i x) ⊆ lost := by
          intro k2 hk2
          by_contra hk2'
          obtain ⟨k1, hk1, hk1'⟩ := Finset.not_subset.mp hA
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
          exact hno k1 k2 hk1' hk2' (by rw [hk1]; exact hix) (by rw [hk2, hk1])
        have : lost.filter (fun k => row k = insert i x)
            = Finset.univ.filter (fun k => row k = insert i x) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨hB (by simp [h]), h⟩
        rw [this]; unfold multS; omega
    have hsum : ∑ x, (lost.filter (fun k => row k = x)).card = lost.card :=
      (Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)).symm
    have : Cmin i (multS row) ≤ lost.card := by
      rw [← hsum, pair_sum i]
      exact Finset.sum_le_sum hpt
    omega

theorem P2b {n : ℕ} (d s : ℕ) (row : Fin (2*(d+1)+s) → Finset (Fin n)) (i : Fin n) :
    Robust d row i ↔ Vd i (multS row) ≤ s := by
  rw [robust_iff]
  have := CV row i
  omega

theorem getD_map_lt {α : Type} (L : List (α → Bool)) (u : α) (idx : ℕ) (h : idx < L.length) :
    (L.map (fun g => g u)).getD idx false = L[idx] u := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem getD_map_ge {α : Type} (L : List (α → Bool)) (u : α) (idx : ℕ) (h : L.length ≤ idx) :
    (L.map (fun g => g u)).getD idx false = false := by
  rw [List.getD_eq_default _ _ (by simpa using h)]

theorem getD_mono {α : Type} (L : List (α → Bool)) (u v : α)
    (h : ∀ g ∈ L, g u = true → g v = true) :
    ∀ idx, (L.map (fun g => g u)).getD idx false = true →
      (L.map (fun g => g v)).getD idx false = true := by
  intro idx hidx
  by_cases hi : idx < L.length
  · rw [getD_map_lt L u idx hi] at hidx
    rw [getD_map_lt L v idx hi]
    exact h _ (List.getElem_mem hi) hidx
  · rw [getD_map_ge L u idx (by omega)] at hidx
    exact absurd hidx (by simp)

/-! ## Part 4: the statement's objects, with the classical instance inlined -/

def Keeps (n d m : Nat) (row : Fin m → Finset (Fin n)) : Prop :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ (lost : Finset (Fin m)), lost.card ≤ d → ∀ (S : Finset (Fin n)) (p : Nat),
      let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
      let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ

noncomputable def mult {n m : Nat} (row : Fin m → Finset (Fin n)) (x : Finset (Fin n)) : Nat :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (Finset.univ.filter (fun k => row k = x)).card

noncomputable def bitF (n : ℕ) (i : Fin n) (x : Finset (Fin n)) : Bool :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  decide (i ∈ x)

noncomputable def negF (n : ℕ) (i : Fin n) (x : Finset (Fin n)) : Bool := !(bitF n i x)

noncomputable def rawF (n : ℕ) : Finset (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  {fun _ => false, fun _ => true} ∪ Finset.univ.image (bitF n)

noncomputable def Lst (n : ℕ) (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  (rawF n ∪ S.image (negF n)).toList

theorem keeps_iff (n d m : ℕ) (row : Fin m → Finset (Fin n)) :
    Keeps n d m row ↔ ∀ (lost : Finset (Fin m)), lost.card ≤ d → ∀ (S : Finset (Fin n)) (p : Nat),
      (∃ C : Circuit, Monotone2 C ∧ ReadsBack (Lst n S).length C ∧
        C.output < (Lst n S).length + C.size ∧ C.size ≤ p ∧
        ∀ i : Fin n, ∃ j < (Lst n S).length + C.size,
          ∀ k : Fin m, k ∉ lost →
            (C.wires ((Lst n S).map (fun g => g (row k)))).getD j false = negF n i (row k)) ↔
        S = Finset.univ := Iff.rfl

theorem mem_Lst (n : ℕ) (S : Finset (Fin n)) (g : Finset (Fin n) → Bool) :
    g ∈ Lst n S ↔ g = (fun _ => false) ∨ g = (fun _ => true) ∨ (∃ j, bitF n j = g) ∨
      (∃ j ∈ S, negF n j = g) := by
  simp only [Lst, rawF, Finset.mem_toList, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  tauto

theorem lst_mono (n : ℕ) (S : Finset (Fin n)) (u v : Finset (Fin n)) (huv : u ⊆ v)
    (hS : ∀ j ∈ S, j ∈ v → j ∈ u) : ∀ g ∈ Lst n S, g u = true → g v = true := by
  intro g hg hgu
  rcases (mem_Lst n S g).mp hg with rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
  · simp at hgu
  · rfl
  · simp only [bitF, decide_eq_true_eq] at hgu ⊢; exact huv hgu
  · simp only [negF, bitF] at hgu ⊢
    simp at hgu ⊢
    exact fun h => hgu (hS j hj h)

theorem negF_true (n : ℕ) (i : Fin n) (x : Finset (Fin n)) : negF n i x = true ↔ i ∉ x := by
  simp [negF, bitF]

theorem P2a (n d m : ℕ) (row : Fin m → Finset (Fin n)) :
    Keeps n d m row ↔ ∀ i, Robust d row i := by
  rw [keeps_iff]
  constructor
  · intro hK i lost hlost
    by_contra hno
    push_neg at hno
    set S := Finset.univ.erase i with hSdef
    set L := Lst n S with hL
    have hf : (fun _ => false) ∈ L := (mem_Lst n S _).mpr (Or.inl rfl)
    have ht : (fun _ => true) ∈ L := (mem_Lst n S _).mpr (Or.inr (Or.inl rfl))
    obtain ⟨f0, hf0, ef0⟩ := List.mem_iff_getElem.mp hf
    obtain ⟨t0, ht0, et0⟩ := List.mem_iff_getElem.mp ht
    set xs : Finset (Fin n) → List Bool := fun u => L.map (fun g => g u) with hxs
    set term : Finset (Fin n) → List ℕ :=
      fun u => (List.range L.length).filter (fun idx => (xs u).getD idx false) with hterm
    set sv : List (Fin m) := (Finset.univ.filter (fun k => k ∉ lost ∧ i ∉ row k)).toList with hsv
    set T : List (List ℕ) := sv.map (fun k => term (row k)) with hT
    have hTb : ∀ tm ∈ T, ∀ idx ∈ tm, idx < L.length := by
      intro tm htm idx hidx
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp htm
      exact List.mem_range.mp (List.mem_filter.mp hidx).1
    have ok0 : Ok L.length [] := ⟨by simp, by simp⟩
    obtain ⟨g', w, hext, hw, hval⟩ := build_dnf ok0 f0 t0 hf0 ht0 T hTb
    have hord : ∀ u v, (term u).all (fun idx => (xs v).getD idx false) = true ↔
        ∀ g ∈ L, g u = true → g v = true := by
      intro u v
      rw [List.all_eq_true]
      constructor
      · intro H g hg hgu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
        have hmem : idx ∈ term u := by
          refine List.mem_filter.mpr ⟨List.mem_range.mpr hidx, ?_⟩
          simp only [hxs]; rw [getD_map_lt L u idx hidx]; simpa using hgu
        have := H idx hmem
        simp only [hxs] at this; rw [getD_map_lt L _ idx hidx] at this; exact this
      · intro H idx hidx
        obtain ⟨hr, hidx'⟩ := List.mem_filter.mp hidx
        have hr' := List.mem_range.mp hr
        simp only [hxs] at hidx' ⊢
        rw [getD_map_lt L _ idx hr'] at hidx' ⊢
        exact H _ (List.getElem_mem hr') (by simpa using hidx')
    have hdnf : ∀ k, k ∉ lost → dnf (xs (row k)) T = negF n i (row k) := by
      intro k hk
      apply Bool.eq_iff_iff.mpr
      rw [negF_true]
      simp only [dnf, List.any_eq_true, hT, List.mem_map]
      constructor
      · rintro ⟨tm, ⟨k', hk', rfl⟩, hall⟩
        have hk'' := Finset.mem_toList.mp hk'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk''
        obtain ⟨hk'lost, hik'⟩ := hk''
        have ho := (hord (row k') (row k)).mp hall
        intro hik
        apply hno k' k hk'lost hk hik'
        ext j
        constructor
        · intro hj
          by_cases hji : j = i
          · rw [hji]; exact Finset.mem_insert_self _ _
          · have hnegj : negF n j ∈ L :=
              (mem_Lst n S _).mpr (Or.inr (Or.inr (Or.inr ⟨j, by simp [hSdef, hji], rfl⟩)))
            have h1 := ho (negF n j) hnegj
            by_contra hj'
            simp only [Finset.mem_insert, not_or] at hj'
            have h2 := h1 ((negF_true n j (row k')).mpr hj'.2)
            exact (negF_true n j (row k)).mp h2 hj
        · intro hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hik
          · have hbitj : bitF n j ∈ L := (mem_Lst n S _).mpr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
            have := ho (bitF n j) hbitj
            simpa [bitF] using this (by simpa [bitF] using hj)
      · intro hik
        refine ⟨term (row k), ⟨k, ?_, rfl⟩, (hord (row k) (row k)).mpr (fun g _ h => h)⟩
        rw [hsv, Finset.mem_toList]
        simp [hk, hik]
    have hmono : Monotone2 ⟨g', w⟩ := by
      intro h hh
      obtain ⟨hop, hlen⟩ := hext.1.1 h hh
      refine ⟨?_, hlen⟩
      rcases hop with hop | hop <;> simp [hop]
    have hcomp : ∀ i' : Fin n, ∃ j < L.length + Circuit.size ⟨g', w⟩,
        ∀ k : Fin m, k ∉ lost →
          (Circuit.wires ⟨g', w⟩ (L.map (fun g => g (row k)))).getD j false = negF n i' (row k) := by
      intro i'
      rcases eq_or_ne i' i with rfl | hii
      · refine ⟨w, hw, fun k hk => ?_⟩
        have hx1 : (xs (row k)).length = L.length := by simp [hxs]
        have hx2 : (xs (row k)).getD f0 false = false := by
          simp only [hxs]; rw [getD_map_lt L _ f0 hf0, ef0]
        have hx3 : (xs (row k)).getD t0 false = true := by
          simp only [hxs]; rw [getD_map_lt L _ t0 ht0, et0]
        have := hval (xs (row k)) hx1 hx2 hx3
        show val (xs (row k)) g' w = _
        rw [this, hdnf k hk]
      · have hneg : negF n i' ∈ L :=
          (mem_Lst n S _).mpr (Or.inr (Or.inr (Or.inr ⟨i', by simp [hSdef, hii], rfl⟩)))
        obtain ⟨idx, hidx, eidx⟩ := List.mem_iff_getElem.mp hneg
        refine ⟨idx, by simp only [Circuit.size]; omega, fun k hk => ?_⟩
        show val (xs (row k)) g' idx = _
        rw [val_input (xs (row k)) g' idx (by simp [hxs]; exact hidx)]
        simp only [hxs]; rw [getD_map_lt L _ idx hidx, eidx]
    have hcirc := (hK lost hlost S g'.length).mp
      ⟨⟨g', w⟩, hmono, reads_of_ok' hext.1 w, hw, le_rfl, hcomp⟩
    have hi : i ∈ S := by rw [hcirc]; exact Finset.mem_univ i
    simp [hSdef] at hi
  · intro hR lost hlost S p
    constructor
    · rintro ⟨C, hmono, -, -, -, hall⟩
      by_contra hS
      obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
        by_contra h
        push_neg at h
        exact hS (Finset.eq_univ_of_forall h)
      obtain ⟨k1, k2, hk1, hk2, hik, hrow⟩ := hR i lost hlost
      obtain ⟨j, -, hval⟩ := hall i
      have v1 : val ((Lst n S).map (fun g => g (row k1))) C.gates j = negF n i (row k1) :=
        hval k1 hk1
      have v2 : val ((Lst n S).map (fun g => g (row k2))) C.gates j = negF n i (row k2) :=
        hval k2 hk2
      have hops : ∀ h ∈ C.gates, h.op = GateOp.and ∨ h.op = GateOp.or := by
        intro h hh
        have := (hmono h hh).1
        simpa using this
      have hsub : row k1 ⊆ row k2 := by rw [hrow]; exact Finset.subset_insert _ _
      have hSS : ∀ j ∈ S, j ∈ row k2 → j ∈ row k1 := by
        intro j hj hj2
        rw [hrow, Finset.mem_insert] at hj2
        rcases hj2 with rfl | h
        · exact absurd hj hi
        · exact h
      have hm := circuit_mono C.gates hops ((Lst n S).map (fun g => g (row k1)))
        ((Lst n S).map (fun g => g (row k2))) (by simp)
        (getD_mono (Lst n S) (row k1) (row k2) (lst_mono n S _ _ hsub hSS)) j
      rw [v1, v2] at hm
      have t1 : negF n i (row k1) = true := (negF_true n i _).mpr hik
      have t2 := hm t1
      rw [negF_true, hrow] at t2
      exact t2 (Finset.mem_insert_self _ _)
    · rintro rfl
      have hne : (fun _ => false) ∈ Lst n Finset.univ := (mem_Lst n _ _).mpr (Or.inl rfl)
      have hpos : 0 < (Lst n Finset.univ).length := List.length_pos_of_mem hne
      refine ⟨⟨[], 0⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro g hg
        simp at hg
      · intro j hj
        simp at hj
      · simpa [Circuit.size] using hpos
      · simp [Circuit.size]
      · intro i
        have hneg : negF n i ∈ Lst n Finset.univ :=
          (mem_Lst n _ _).mpr (Or.inr (Or.inr (Or.inr ⟨i, Finset.mem_univ _, rfl⟩)))
        obtain ⟨idx, hidx, eidx⟩ := List.mem_iff_getElem.mp hneg
        refine ⟨idx, by simp only [Circuit.size, List.length_nil]; omega, fun k _ => ?_⟩
        show ((Lst n Finset.univ).map (fun g => g (row k))).getD idx false = _
        rw [getD_map_lt _ _ idx hidx, eidx]

theorem mult_eq {n m : ℕ} (row : Fin m → Finset (Fin n)) : mult row = multS row := by
  funext x
  unfold mult multS
  congr 1
  ext k
  simp

theorem sum_bridge (n : ℕ) (i : Fin n) (w : Finset (Fin n) → ℕ)
    (dp : DecidablePred (fun x : Finset (Fin n) => i ∉ x)) (de : DecidableEq (Fin n)) :
    (∑ x ∈ @Finset.filter _ (fun x => i ∉ x) dp Finset.univ,
      ((w x - w (@insert _ _ (@Finset.instInsert _ de) i x))
        + (w (@insert _ _ (@Finset.instInsert _ de) i x) - w x))) = Vd i w := by
  obtain rfl : dp = (fun x => instDecidableNot) := Subsingleton.elim _ _
  obtain rfl : de = instDecidableEqFin n := Subsingleton.elim _ _
  rfl

theorem P1 (n s : Nat) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1))
    (w : Finset (Fin n) → Nat) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    (∀ i : Fin n, (∑ x ∈ (Finset.univ.filter (fun x : Finset (Fin n) => i ∉ x)),
      ((w x - w (insert i x)) + (w (insert i x) - w x))) ≤ s) ↔
    ∃ k : Nat, (∑ x : Finset (Fin n), ((w x - k) + (k - w x))) ≤ s := by
  simp only [sum_bridge]
  exact P1std n s h0 h1 h2 h3 w

theorem P2 (n s d : Nat) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1))
    (row : Fin (2*(d+1)+s) → Finset (Fin n)) :
    Keeps n d (2*(d+1)+s) row ↔
      ∃ k : Nat, (∑ x : Finset (Fin n), ((mult row x - k) + (k - mult row x))) ≤ s := by
  rw [P2a, mult_eq]
  have := P1std n s h0 h1 h2 h3 (multS row)
  simp only [gp] at this
  rw [← this]
  exact forall_congr' (fun i => P2b d s row i)

theorem count_lt (N r : ℕ) (hr : r ≤ N) :
    ∑ y : Fin N, (if y.val < r then 1 else 0) = r := by
  rw [Fin.sum_univ_eq_sum_range (fun y => if y < r then 1 else 0) N, Finset.sum_boole]
  have : (Finset.range N).filter (fun y => y < r) = Finset.range r := by
    ext y; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp

theorem P3 (n s d : Nat) (h0 : 0 < s) (h1 : s ≤ n) (h2 : n < 2^(n-s)) (h3 : n*s < 2^(n-1)) :
    (∃ row : Fin (2*(d+1)+s) → Finset (Fin n), Keeps n d (2*(d+1)+s) row) ↔
      ∃ j : Nat, j ≤ s ∧ 2^(n-1) ∣ (d+1+j) := by
  have hn : 1 ≤ n := le_trans h0 h1
  have hN : 2^n = 2 * 2^(n-1) := by rw [← pow_succ']; rw [Nat.sub_add_cancel hn]
  have hcardW : Fintype.card (Finset (Fin n)) = 2^n := by simp [Fintype.card_finset]
  constructor
  · rintro ⟨row, hK⟩
    obtain ⟨k, hk⟩ := (P2 n s d h0 h1 h2 h3 row).mp hK
    rw [mult_eq] at hk
    have hsum := multS_sum row
    have up : ∑ x, multS row x ≤ ∑ x : Finset (Fin n), (k + ((multS row x - k) + (k - multS row x))) :=
      Finset.sum_le_sum (fun x _ => by omega)
    have dn : ∑ _x : Finset (Fin n), k ≤ ∑ x, (multS row x + ((multS row x - k) + (k - multS row x))) :=
      Finset.sum_le_sum (fun x _ => by omega)
    rw [Finset.sum_add_distrib] at up dn
    simp only [Finset.sum_const, Finset.card_univ, hcardW, smul_eq_mul] at up dn
    have e : 2^n * k = 2 * (2^(n-1) * k) := by rw [hN]; ring
    refine ⟨2^(n-1) * k - (d+1), ?_, ?_⟩
    · omega
    · have : d + 1 + (2^(n-1) * k - (d+1)) = 2^(n-1) * k := by omega
      rw [this]
      exact Dvd.intro k rfl
  · rintro ⟨j, hj, c, hc⟩
    have hNpos : 0 < 2^n := by positivity
    set N := 2^n with hNdef
    set M := 2*(d+1)+s with hMdef
    let e : Finset (Fin n) ≃ Fin N := Fintype.equivFinOfCardEq hcardW
    let row : Fin M → Finset (Fin n) := fun k => e.symm ⟨k.val % N, Nat.mod_lt _ hNpos⟩
    refine ⟨row, (P2 n s d h0 h1 h2 h3 row).mpr ?_⟩
    rw [mult_eq]
    have hmult : ∀ x, multS row x = M / N + (if (e x).val < M % N then 1 else 0) := by
      intro x
      unfold multS
      have h1' : (Finset.univ.filter (fun k : Fin M => row k = x))
          = Finset.univ.filter (fun k : Fin M => k.val % N = (e x).val) := by
        ext k
        simp [row, Equiv.symm_apply_eq, Fin.ext_iff]
      rw [h1', Finset.card_filter,
        Fin.sum_univ_eq_sum_range (fun k => if k % N = (e x).val then 1 else 0) M,
        ← Finset.card_filter, ← Nat.count_eq_card_filter_range]
      have hc2 := Nat.count_modEq_card (r := N) M hNpos ((e x).val)
      rw [Nat.mod_eq_of_lt (e x).isLt] at hc2
      rw [← hc2]
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      ext y
      simp [Nat.ModEq, Nat.mod_eq_of_lt (e x).isLt]
    set q := M / N with hq
    set r0 := M % N with hr0
    have hdiv : N * q + r0 = M := Nat.div_add_mod M N
    have hr0N : r0 < N := Nat.mod_lt _ hNpos
    have hsN : s < N := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n s)))
    have hNc : N * c = 2 * (2^(n-1) * c) := by rw [hN]; ring
    have hMc : M + 2 * j = N * c + s := by omega
    have key : r0 ≤ s ∨ N - r0 ≤ s := by
      rcases lt_trichotomy q c with hqc | hqc | hqc
      · rcases Nat.lt_or_ge (q + 1) c with h' | h'
        · have hle : N * (q + 2) ≤ N * c := Nat.mul_le_mul_left N h'
          have e1 : N * (q + 2) = N * q + 2 * N := by ring
          omega
        · have hc' : c = q + 1 := by omega
          rw [hc'] at hMc
          have e1 : N * (q + 1) = N * q + N := by ring
          right; omega
      · rw [hqc] at hdiv; left; omega
      · have hle : N * (c + 1) ≤ N * q := Nat.mul_le_mul_left N hqc
        have e1 : N * (c + 1) = N * c + N := by ring
        omega
    have hsum1 : ∑ x : Finset (Fin n), (if (e x).val < r0 then 1 else 0) = r0 := by
      rw [Equiv.sum_comp e (fun y : Fin N => if y.val < r0 then 1 else 0)]
      exact count_lt N r0 hr0N.le
    have hsum2 : ∑ x : Finset (Fin n), (if (e x).val < r0 then 0 else 1) = N - r0 := by
      have hall : ∑ x : Finset (Fin n), ((if (e x).val < r0 then 1 else 0) + (if (e x).val < r0 then 0 else 1))
          = N := by
        rw [Finset.sum_congr rfl (fun x _ => show (if (e x).val < r0 then 1 else 0) + (if (e x).val < r0 then 0 else 1) = 1 by split_ifs <;> rfl)]
        simp [hcardW, hNdef]
      rw [Finset.sum_add_distrib, hsum1] at hall
      omega
    rcases key with hk | hk
    · refine ⟨q, ?_⟩
      calc ∑ x, (multS row x - q + (q - multS row x))
          = ∑ x : Finset (Fin n), (if (e x).val < r0 then 1 else 0) := by
            apply Finset.sum_congr rfl; intro x _; rw [hmult x]; split_ifs <;> omega
        _ = r0 := hsum1
        _ ≤ s := hk
    · refine ⟨q + 1, ?_⟩
      calc ∑ x, (multS row x - (q + 1) + (q + 1 - multS row x))
          = ∑ x : Finset (Fin n), (if (e x).val < r0 then 0 else 1) := by
            apply Finset.sum_congr rfl; intro x _; rw [hmult x]; split_ifs <;> omega
        _ = N - r0 := hsum2
        _ ≤ s := hk


end PEqualNP.Outside.L_lib_1475_aux

theorem PEqualNP.Outside.L_lib_1475 : ∀ (n s d : Nat), 0 < s → s ≤ n → n < 2^(n-s) → n*s < 2^(n-1) →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let D := d+1
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card ≤ d → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let M := 2*D+s
  let gap := fun x y : Nat => (x-y)+(y-x)
  let near := fun (w : W → Nat) => ∃ k : Nat, (∑ x : W, gap (w x) k) ≤ s
  (∀ w : W → Nat, (∀ i : Fin n,
    (∑ x ∈ (Finset.univ.filter (fun x : W => i ∉ x)), gap (w x) (w (insert i x))) ≤ s) ↔ near w) ∧
  (∀ row : Fin M → W, keeps M row ↔ near (fun x => (Finset.univ.filter (fun k => row k = x)).card)) ∧
  ((∃ row : Fin M → W, keeps M row) ↔ ∃ j : Nat, j ≤ s ∧ 2^(n-1) ∣ (D+j)) := by
  intro n s d h0 h1 h2 h3 W D keeps M gap near
  exact ⟨fun w => PEqualNP.Outside.L_lib_1475_aux.P1 n s h0 h1 h2 h3 w,
    fun row => PEqualNP.Outside.L_lib_1475_aux.P2 n s d h0 h1 h2 h3 row,
    PEqualNP.Outside.L_lib_1475_aux.P3 n s d h0 h1 h2 h3⟩
