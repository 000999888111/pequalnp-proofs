import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_576

open Finset

lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-! ### Part 1: Elementary Inequalities (Hölder, Log-Sum, Stirling, Brégman) -/

/-- Power-sum Hölder inequality via convexity of `x ↦ x^s` for `s > 1`. -/
lemma sum_rpow_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i)
    {s : ℝ} (hs : 1 < s) :
    (∑ i ∈ S, f i) ^ s ≤ (S.card : ℝ) ^ (s - 1) * ∑ i ∈ S, (f i) ^ s := by
  by_cases hS : S.Nonempty
  · have hM_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hconv := convexOn_rpow (le_of_lt hs)
    have hmap := hconv.map_sum_le (t := S) (w := fun _ => (1 : ℝ) / (S.card : ℝ)) (p := f)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
      (fun i hi => Set.mem_Ici.mpr (hf i hi))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hmap
    have hsum_nn : 0 ≤ ∑ i ∈ S, f i := Finset.sum_nonneg hf
    have hdiv : ((1 : ℝ) / (S.card : ℝ) * ∑ i ∈ S, f i) ^ s =
        (S.card : ℝ) ^ (-s) * (∑ i ∈ S, f i) ^ s := by
      rw [Real.mul_rpow (by positivity) hsum_nn, one_div, Real.inv_rpow (le_of_lt hM_pos),
        Real.rpow_neg (le_of_lt hM_pos)]
    rw [hdiv] at hmap
    have hmul := mul_le_mul_of_nonneg_left hmap (Real.rpow_nonneg (le_of_lt hM_pos) s)
    have h1 : (S.card : ℝ) ^ s * ((S.card : ℝ) ^ (-s) * (∑ i ∈ S, f i) ^ s) =
        (∑ i ∈ S, f i) ^ s := by
      rw [← mul_assoc, ← Real.rpow_add hM_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    have h2 : (S.card : ℝ) ^ s * (1 / (S.card : ℝ) * ∑ i ∈ S, f i ^ s) =
        (S.card : ℝ) ^ (s - 1) * ∑ i ∈ S, f i ^ s := by
      rw [← mul_assoc, one_div, Real.rpow_sub hM_pos, Real.rpow_one, div_eq_mul_inv]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp [Real.zero_rpow (by linarith : s ≠ 0)]

/-- Log-sum inequality in multiplicative form: `((∑ x_j) / |J|)^(∑ x_j) ≤ ∏ x_j^{x_j}`. -/
lemma prod_pow_self_ge {β : Type*} [DecidableEq β] (J : Finset β) (hJ : J.Nonempty) (x : β → ℕ) :
    ((∑ j ∈ J, x j : ℕ) / (J.card : ℝ)) ^ (∑ j ∈ J, x j) ≤
      ∏ j ∈ J, ((x j : ℝ) ^ (x j)) := by
  set T : ℕ := ∑ j ∈ J, x j
  by_cases hT : T = 0
  · rw [hT, pow_zero]
    have h0 : ∀ j ∈ J, x j = 0 := (Finset.sum_eq_zero_iff).mp hT
    rw [Finset.prod_eq_one]
    intro j hj
    rw [h0 j hj, pow_zero]
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hm_pos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
    set μ : ℝ := (T : ℝ) / (J.card : ℝ)
    have hμ_pos : 0 < μ := div_pos hT_pos hm_pos
    set Jp : Finset β := J.filter (fun j => 0 < x j)
    have hsum_log : ∑ j ∈ Jp, (x j : ℝ) * Real.log (μ / (x j : ℝ)) ≤ 0 := by
      have hle : ∑ j ∈ Jp, (x j : ℝ) * Real.log (μ / (x j : ℝ)) ≤
          ∑ j ∈ Jp, (μ - (x j : ℝ)) := by
        apply Finset.sum_le_sum
        intro j hj
        have hxj_pos : (0 : ℝ) < (x j : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
        have h1 := Real.log_le_sub_one_of_pos (div_pos hμ_pos hxj_pos)
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hxj_pos)
        have h3 : (x j : ℝ) * (μ / (x j : ℝ) - 1) = μ - (x j : ℝ) := by field_simp
        linarith
      have hle2 : ∑ j ∈ Jp, (μ - (x j : ℝ)) ≤ ∑ j ∈ J, (μ - (x j : ℝ)) := by
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun j => 0 < x j) J)]
        have hnn : 0 ≤ ∑ j ∈ J \ Jp, (μ - (x j : ℝ)) := by
          apply Finset.sum_nonneg
          intro j hj
          have hmem := Finset.mem_sdiff.mp hj
          have hxj0 : x j = 0 := by
            have := hmem.2
            simp only [Jp, Finset.mem_filter, hmem.1, true_and, not_lt, Nat.le_zero] at this
            exact this
          rw [hxj0, Nat.cast_zero, sub_zero]
          exact le_of_lt hμ_pos
        linarith
      have hzero : ∑ j ∈ J, (μ - (x j : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hcast : (∑ j ∈ J, (x j : ℝ)) = (T : ℝ) := by
          simp [T, Nat.cast_sum]
        rw [hcast]
        dsimp only [μ]
        field_simp
        ring
      linarith
    have hexp : ∏ j ∈ Jp, (μ / (x j : ℝ)) ^ (x j) ≤ 1 := by
      have hprod_eq : ∏ j ∈ Jp, (μ / (x j : ℝ)) ^ (x j) =
          Real.exp (∑ j ∈ Jp, (x j : ℝ) * Real.log (μ / (x j : ℝ))) := by
        rw [Real.exp_sum]
        apply Finset.prod_congr rfl
        intro j hj
        have hxj_pos : (0 : ℝ) < (x j : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
        rw [← Real.log_pow, Real.exp_log (pow_pos (div_pos hμ_pos hxj_pos) _)]
      rw [hprod_eq]
      exact (Real.exp_le_exp.mpr hsum_log).trans (by simp)
    have hprod_x_pos : 0 < ∏ j ∈ Jp, ((x j : ℝ) ^ (x j)) := by
      apply Finset.prod_pos
      intro j hj
      exact pow_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2) _
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hprod_x_pos)
    rw [one_mul, ← Finset.prod_mul_distrib] at hmul
    have hlhs : ∏ j ∈ Jp, ((μ / (x j : ℝ)) ^ (x j) * (x j : ℝ) ^ (x j)) = μ ^ T := by
      have h1 : ∀ j ∈ Jp, (μ / (x j : ℝ)) ^ (x j) * (x j : ℝ) ^ (x j) = μ ^ (x j) := by
        intro j hj
        have hxj_ne : (x j : ℝ) ≠ 0 :=
          ne_of_gt (Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2)
        rw [← mul_pow, div_mul_cancel₀ _ hxj_ne]
      rw [Finset.prod_congr rfl h1, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum_eq : ∑ j ∈ Jp, x j = ∑ j ∈ J, x j := by
        rw [← Finset.sum_sdiff (Finset.filter_subset (fun j => 0 < x j) J)]
        have h0 : ∑ j ∈ J \ Jp, x j = 0 := Finset.sum_eq_zero fun j hj => by
          have hmem := Finset.mem_sdiff.mp hj
          have := hmem.2
          simp only [Jp, Finset.mem_filter, hmem.1, true_and, not_lt, Nat.le_zero] at this
          exact this
        rw [h0, zero_add]
      exact hsum_eq
    have hrhs : ∏ j ∈ Jp, ((x j : ℝ) ^ (x j)) = ∏ j ∈ J, ((x j : ℝ) ^ (x j)) := by
      rw [← Finset.prod_sdiff (Finset.filter_subset (fun j => 0 < x j) J)]
      have h1 : ∏ j ∈ J \ Jp, ((x j : ℝ) ^ (x j)) = 1 := Finset.prod_eq_one fun j hj => by
        have hmem := Finset.mem_sdiff.mp hj
        have := hmem.2
        simp only [Jp, Finset.mem_filter, hmem.1, true_and, not_lt, Nat.le_zero] at this
        rw [this, pow_zero]
      rw [h1, one_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul

/-- Brégman row factor `g(d) = (d!)^{1/d}` for `d ≥ 1`, `g(0) = 0`. -/
noncomputable def g (d : ℕ) : ℝ :=
  if d = 0 then 0 else ((d.factorial : ℝ)) ^ ((1 : ℝ) / (d : ℝ))

lemma g_nonneg (d : ℕ) : 0 ≤ g d := by
  unfold g
  split_ifs
  · exact le_refl 0
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma g_pos {d : ℕ} (hd : 0 < d) : 0 < g d := by
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  simp only [g, hd0, ↓reduceIte]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos d)) _

lemma g_pow_self {d : ℕ} (hd : 0 < d) : (g d) ^ d = (d.factorial : ℝ) := by
  have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp hd
  simp only [g, hd0, ↓reduceIte]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [one_div_mul_cancel hd_ne, Real.rpow_one]

lemma g_schrijver_id {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) :
    (g (d - 1)) ^ (d - 1) * (g d) ^ (n - d) = (g d) ^ n / (d : ℝ) := by
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : (g (d - 1)) ^ (d - 1) = ((d - 1).factorial : ℝ) := by
    by_cases h : d = 1
    · subst h; simp
    · exact g_pow_self (by omega)
  have hfact : (d.factorial : ℝ) = (d : ℝ) * ((d - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp [Nat.factorial_succ]
  have hpow : (g d) ^ n = (g d) ^ d * (g d) ^ (n - d) := by
    rw [← pow_add, Nat.add_sub_of_le hdn]
  rw [hpow, g_pow_self hd_pos, hfact, h1]
  field_simp

/-- Schrijver's inductive proof of Brégman's permanent bound for 0-1 matrices. -/
lemma bregman_aux : ∀ (n : ℕ) {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (_hα : Fintype.card α = n) (_hβ : Fintype.card β = n)
    (B : α → β → Bool),
    ((Finset.univ.filter (fun e : α ≃ β => ∀ i, B i (e i) = true)).card : ℝ) ≤
      ∏ i : α, g ((Finset.univ.filter (fun j : β => B i j = true)).card) := by
  intro n
  induction n with
  | zero =>
    intro α β _ _ _ _ hα hβ B
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    have : IsEmpty β := Fintype.card_eq_zero_iff.mp hβ
    have hprod : (∏ i : α, g ((Finset.univ.filter (fun j : β => B i j = true)).card)) = 1 :=
      Finset.prod_eq_one fun i _ => IsEmpty.elim ‹IsEmpty α› i
    rw [hprod]
    have hcard : (Finset.univ.filter (fun e : α ≃ β => ∀ i, B i (e i) = true)).card ≤ 1 := by
      have : Subsingleton (α ≃ β) := ⟨fun e1 e2 => Equiv.ext fun i => IsEmpty.elim ‹IsEmpty α› i⟩
      exact (Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
    exact_mod_cast hcard
  | succ n ih =>
    intro α β _ _ _ _ hα hβ B
    classical
    set S : Finset (α ≃ β) := Finset.univ.filter (fun e : α ≃ β => ∀ i, B i (e i) = true)
    set deg : α → ℕ := fun i => (Finset.univ.filter (fun j : β => B i j = true)).card
    by_cases hS0 : S.card = 0
    · rw [hS0, Nat.cast_zero]
      exact Finset.prod_nonneg fun i _ => g_nonneg (deg i)
    have ht_pos : 0 < S.card := Nat.pos_of_ne_zero hS0
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp ht_pos
    have hdeg_pos : ∀ i : α, 1 ≤ deg i := by
      intro i
      have hmem : e₀ i ∈ Finset.univ.filter (fun j : β => B i j = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he₀).2 i⟩
      exact Finset.card_pos.mpr ⟨e₀ i, hmem⟩
    have hdeg_le : ∀ i : α, deg i ≤ n + 1 := by
      intro i
      exact (Finset.card_le_univ _).trans (le_of_eq hβ)
    -- Restricted matching count when row `i` is matched to column `j`
    let subS (i : α) (j : β) : Finset ({k : α // k ≠ i} ≃ {l : β // l ≠ j}) :=
      Finset.univ.filter (fun e' => ∀ k : {k : α // k ≠ i}, B k.1 (e' k).1 = true)
    let c (i : α) (j : β) : ℕ := (subS i j).card
    -- Bijection between `{e ∈ S | e i = j}` and `subS i j` when `B i j = true`
    have hc_eq : ∀ i : α, ∀ j : β, B i j = true →
        (S.filter (fun e => e i = j)).card = c i j := by
      intro i j hBij
      refine Finset.card_bij
        (fun e he =>
          { toFun := fun k => ⟨e k.1, fun h => k.2 (e.injective (h.trans (Finset.mem_filter.mp he).2.symm))⟩
            invFun := fun l => ⟨e.symm l.1, fun h => l.2 (by
              calc l.1 = e (e.symm l.1) := (e.apply_symm_apply l.1).symm
                _ = e i := by rw [h]
                _ = j := (Finset.mem_filter.mp he).2)⟩
            left_inv := fun k => Subtype.ext (e.symm_apply_apply k.1)
            right_inv := fun l => Subtype.ext (e.apply_symm_apply l.1) })
        ?_ ?_ ?_
      · intro e he
        have heS := (Finset.mem_filter.mp he).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => (Finset.mem_filter.mp heS).2 k.1⟩
      · intro e1 he1 e2 he2 h
        ext k
        by_cases hk : k = i
        · rw [hk, (Finset.mem_filter.mp he1).2, (Finset.mem_filter.mp he2).2]
        · have := congrArg (fun f : {k : α // k ≠ i} ≃ {l : β // l ≠ j} => (f ⟨k, hk⟩).1) h
          exact this
      · intro e' he'
        let f : α → β := fun k => if hk : k = i then j else (e' ⟨k, hk⟩).1
        let f_inv : β → α := fun l => if hl : l = j then i else (e'.symm ⟨l, hl⟩).1
        have hleft : Function.LeftInverse f_inv f := by
          intro k
          by_cases hk : k = i
          · simp [f, f_inv, hk]
          · have hne : (e' ⟨k, hk⟩).1 ≠ j := (e' ⟨k, hk⟩).2
            simp [f, f_inv, hk, hne]
        have hright : Function.RightInverse f_inv f := by
          intro l
          by_cases hl : l = j
          · simp [f, f_inv, hl]
          · have hne : (e'.symm ⟨l, hl⟩).1 ≠ i := (e'.symm ⟨l, hl⟩).2
            simp [f, f_inv, hl, hne]
        let e : α ≃ β := ⟨f, f_inv, hleft, hright⟩
        have he_mem : e ∈ S.filter (fun e => e i = j) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k => ?_⟩, ?_⟩
          · by_cases hk : k = i
            · subst hk; simp [e, f, hBij]
            · simp [e, f, hk, (Finset.mem_filter.mp he').2 ⟨k, hk⟩]
          · simp [e, f]
        refine ⟨e, he_mem, ?_⟩
        ext k
        simp [e, f, k.2]
    -- Lower bound on double product via `prod_pow_self_ge`
    have hlower : ∀ i : α,
        ((S.card : ℝ) / (deg i : ℝ)) ^ S.card ≤ ∏ e ∈ S, (c i (e i) : ℝ) := by
      intro i
      set Ji : Finset β := Finset.univ.filter (fun j : β => B i j = true)
      have hJi_ne : Ji.Nonempty := Finset.card_pos.mp (hdeg_pos i)
      have hmaps : ∀ e ∈ S, e i ∈ Ji := fun e he =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2 i⟩
      have hsum_c : ∑ j ∈ Ji, c i j = S.card := by
        have h1 : ∑ j ∈ Ji, (S.filter (fun e => e i = j)).card = S.card :=
          Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
            rw [Finset.filter_true_of_mem hmaps])
        rw [← h1]
        exact Finset.sum_congr rfl fun j hj => (hc_eq i j (Finset.mem_filter.mp hj).2).symm
      have hprod_c : ∏ e ∈ S, (c i (e i) : ℝ) = ∏ j ∈ Ji, (c i j : ℝ) ^ (c i j) := by
        rw [← Finset.prod_fiberwise_of_maps_to hmaps (fun e => (c i (e i) : ℝ))]
        apply Finset.prod_congr rfl
        intro j hj
        have hconst : ∏ e ∈ S.filter (fun e => e i = j), (c i (e i) : ℝ) =
            ∏ _e ∈ S.filter (fun e => e i = j), (c i j : ℝ) :=
          Finset.prod_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
        rw [hconst, Finset.prod_const, hc_eq i j (Finset.mem_filter.mp hj).2]
      rw [hprod_c]
      have hge := prod_pow_self_ge Ji hJi_ne (c i)
      rwa [hsum_c] at hge
    -- Upper bound on `c i (e i)` via induction hypothesis
    have hupper_each : ∀ e ∈ S,
        ∏ i : α, (c i (e i) : ℝ) ≤ ∏ k : α, ((g (deg k)) ^ (n + 1) / (deg k : ℝ)) := by
      intro e he
      have hih : ∀ i : α, (c i (e i) : ℝ) ≤
          ∏ k ∈ Finset.univ.erase i, g (if B k (e i) = true then deg k - 1 else deg k) := by
        intro i
        have hα' : Fintype.card {k : α // k ≠ i} = n := by
          have h1 : Fintype.card {x : α // x = i} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hα, h1]; omega
        have hβ' : Fintype.card {l : β // l ≠ e i} = n := by
          have h1 : Fintype.card {x : β // x = e i} = 1 := Fintype.card_unique
          rw [Fintype.card_subtype_compl, hβ, h1]; omega
        have hsub := ih hα' hβ' (fun (k : {k : α // k ≠ i}) (l : {l : β // l ≠ e i}) => B k.1 l.1)
        refine hsub.trans_eq ?_
        refine Finset.prod_bij (fun k _ => k.1)
          (fun k _ => Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩)
          (fun k1 _ k2 _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) ?_
        intro k _
        congr 1
        have hcard_eq : (Finset.univ.filter (fun l : {l : β // l ≠ e i} => B k.1 l.1 = true)).card =
            ((Finset.univ.filter (fun l : β => B k.1 l = true)).erase (e i)).card := by
          refine Finset.card_bij (fun l _ => l.1) ?_ ?_ ?_
          · intro l hl
            exact Finset.mem_erase.mpr ⟨l.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩⟩
          · intro l1 _ l2 _ h; exact Subtype.ext h
          · intro l hl
            have h1 := Finset.mem_erase.mp hl
            exact ⟨⟨l, h1.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h1.2).2⟩, rfl⟩
        rw [hcard_eq]
        by_cases hB : B k.1 (e i) = true
        · have hmem : e i ∈ Finset.univ.filter (fun l : β => B k.1 l = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩
          simp [hB, Finset.card_erase_of_mem hmem, deg]
        · simp [hB, deg]
      have h1 : ∏ i : α, (c i (e i) : ℝ) ≤
          ∏ i : α, ∏ k ∈ Finset.univ.erase i,
            g (if B k (e i) = true then deg k - 1 else deg k) :=
        prod_le_prod_of_nonneg Finset.univ (fun i _ => Nat.cast_nonneg _) (fun i _ => hih i)
      refine h1.trans_eq ?_
      -- Swap `i` and `k` in the double product over `i ≠ k`
      have hswap : ∏ i : α, ∏ k ∈ Finset.univ.erase i,
            g (if B k (e i) = true then deg k - 1 else deg k) =
          ∏ k : α, ∏ i ∈ Finset.univ.erase k,
            g (if B k (e i) = true then deg k - 1 else deg k) := by
        let F (i k : α) : ℝ := if k = i then 1 else g (if B k (e i) = true then deg k - 1 else deg k)
        have hL : ∀ i : α, ∏ k ∈ Finset.univ.erase i,
            g (if B k (e i) = true then deg k - 1 else deg k) = ∏ k : α, F i k := by
          intro i
          rw [← Finset.mul_prod_erase Finset.univ (F i) (Finset.mem_univ i)]
          simp only [F, ite_true, one_mul]
          exact Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        have hR : ∀ k : α, ∏ i ∈ Finset.univ.erase k,
            g (if B k (e i) = true then deg k - 1 else deg k) = ∏ i : α, F i k := by
          intro k
          rw [← Finset.mul_prod_erase Finset.univ (fun i => F i k) (Finset.mem_univ k)]
          simp only [F, ite_true, one_mul]
          exact Finset.prod_congr rfl fun i hi => by simp [Ne.symm (Finset.mem_erase.mp hi).1]
        simp_rw [hL, hR]
        exact Finset.prod_comm
      rw [hswap]
      apply Finset.prod_congr rfl
      intro k _
      -- Reindex `i ∈ univ.erase k` by `j = e i ∈ univ.erase (e k)`
      have hreidx : ∏ i ∈ Finset.univ.erase k,
            g (if B k (e i) = true then deg k - 1 else deg k) =
          ∏ j ∈ Finset.univ.erase (e k),
            g (if B k j = true then deg k - 1 else deg k) := by
        refine Finset.prod_bij (fun i _ => e i) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi
          exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1 (e.injective h), Finset.mem_univ _⟩
        · intro i1 _ i2 _ h; exact e.injective h
        · intro j hj
          exact ⟨e.symm j, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hj).1 (by rw [← h, Equiv.apply_symm_apply]), Finset.mem_univ _⟩, Equiv.apply_symm_apply e j⟩
      rw [hreidx]
      -- Split `univ.erase (e k)` into `B k j = true` and `B k j = false`
      have hBkek : B k (e k) = true := (Finset.mem_filter.mp he).2 k
      set Jt := (Finset.univ.erase (e k)).filter (fun j => B k j = true)
      set Jf := (Finset.univ.erase (e k)).filter (fun j => ¬ B k j = true)
      have hsplit : ∏ j ∈ Finset.univ.erase (e k),
            g (if B k j = true then deg k - 1 else deg k) =
          (∏ _j ∈ Jt, g (deg k - 1)) * (∏ _j ∈ Jf, g (deg k)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase (e k)) (fun j => B k j = true)]
        congr 1
        · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        · exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hsplit, Finset.prod_const, Finset.prod_const]
      have hJt_card : Jt.card = deg k - 1 := by
        have hJt_eq : Jt = (Finset.univ.filter (fun j : β => B k j = true)).erase (e k) := by
          ext j; simp [Jt, and_comm]
        have hmem : e k ∈ Finset.univ.filter (fun j : β => B k j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBkek⟩
        rw [hJt_eq, Finset.card_erase_of_mem hmem]
      have hJf_card : Jf.card = n + 1 - deg k := by
        have htot : Jt.card + Jf.card = (Finset.univ.erase (e k)).card :=
          Finset.card_filter_add_card_filter_not (s := Finset.univ.erase (e k)) (p := fun j => B k j = true)
        have herase : (Finset.univ.erase (e k)).card = n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hβ]; omega
        have hdk1 := hdeg_pos k
        have hdkn := hdeg_le k
        omega
      rw [hJt_card, hJf_card]
      exact g_schrijver_id (hdeg_pos k) (hdeg_le k)
    -- Combine lower and upper bounds over all `i : α` and `e ∈ S`
    have hL_all : ∏ i : α, ((S.card : ℝ) / (deg i : ℝ)) ^ S.card ≤
        ∏ i : α, ∏ e ∈ S, (c i (e i) : ℝ) :=
      prod_le_prod_of_nonneg Finset.univ (fun i _ => by positivity) (fun i _ => hlower i)
    have hR_all : ∏ e ∈ S, ∏ i : α, (c i (e i) : ℝ) ≤
        ∏ _e ∈ S, ∏ k : α, ((g (deg k)) ^ (n + 1) / (deg k : ℝ)) :=
      prod_le_prod_of_nonneg S (fun e _ => Finset.prod_nonneg fun i _ => Nat.cast_nonneg _)
        (fun e he => hupper_each e he)
    rw [Finset.prod_comm] at hL_all
    have hcomb := hL_all.trans hR_all
    rw [Finset.prod_const] at hcomb
    -- Simplify both sides
    have hD_pos : (0 : ℝ) < ∏ i : α, (deg i : ℝ) :=
      Finset.prod_pos fun i _ => Nat.cast_pos.mpr (by have := hdeg_pos i; omega)
    have hLHS_simp : ∏ i : α, ((S.card : ℝ) / (deg i : ℝ)) ^ S.card =
        ((S.card : ℝ) ^ (n + 1) / ∏ i : α, (deg i : ℝ)) ^ S.card := by
      rw [Finset.prod_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hα]
    have hRHS_simp : (∏ k : α, ((g (deg k)) ^ (n + 1) / (deg k : ℝ))) ^ S.card =
        ((∏ k : α, g (deg k)) ^ (n + 1) / ∏ k : α, (deg k : ℝ)) ^ S.card := by
      rw [Finset.prod_div_distrib, Finset.prod_pow]
    rw [hLHS_simp, hRHS_simp] at hcomb
    have hdiv_le : (S.card : ℝ) ^ (n + 1) / ∏ i : α, (deg i : ℝ) ≤
        (∏ k : α, g (deg k)) ^ (n + 1) / ∏ k : α, (deg k : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hnonneg : (0 : ℝ) ≤ (∏ k : α, g (deg k)) ^ (n + 1) / ∏ k : α, (deg k : ℝ) :=
        div_nonneg (pow_nonneg (Finset.prod_nonneg fun k _ => g_nonneg (deg k)) _) (le_of_lt hD_pos)
      have := pow_lt_pow_left₀ hlt hnonneg (Nat.pos_iff_ne_zero.mp ht_pos)
      linarith
    have hpow_le : (S.card : ℝ) ^ (n + 1) ≤ (∏ k : α, g (deg k)) ^ (n + 1) :=
      (div_le_div_iff_of_pos_right hD_pos).mp hdiv_le
    by_contra hlt
    push Not at hlt
    have := pow_lt_pow_left₀ hlt (Finset.prod_nonneg fun k _ => g_nonneg (deg k)) (Nat.succ_ne_zero n)
    exact not_lt.mpr hpow_le this

/-- Brégman's bound specialized to `Equiv.Perm (Fin n)`. -/
lemma bregman_perm (n : ℕ) (B : Fin n → Fin n → Bool) :
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ) ≤
      ∏ i : Fin n, g ((Finset.univ.filter (fun j : Fin n => B i j = true)).card) := by
  convert bregman_aux n (Fintype.card_fin n) (Fintype.card_fin n) B

/-! ### Part 2: Stirling Upper Bound on `g(d)` and Independent Thinning + AM-GM -/

lemma exp_le_one_add_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    pow_zero, pow_one, div_one] at h
  have h3 : (3 : ℕ).factorial = 6 := by decide
  rw [h3] at h
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have : x ^ 3 = x ^ 2 * x := by ring
    rw [this]
    nlinarith [sq_nonneg x]
  have h4 : x ^ 3 * ((3 : ℝ) + 1) / ((6 : ℝ) * 3) ≤ (1 / 2) * x ^ 2 := by
    nlinarith [sq_nonneg x]
  linarith

lemma stirling_upper_fact (d : ℕ) (hd : 1 ≤ d) :
    (d.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hanti
  unfold Stirling.stirlingSeq at hanti
  have hdenom_pos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  have hmul := (div_le_iff₀ hdenom_pos).mp hanti
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt] at hmul
  have hrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  calc ((m + 1).factorial : ℝ)
      ≤ Real.exp 1 / Real.sqrt 2 *
          (Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := hmul
    _ = Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        field_simp

/-- Linear-in-`d` upper bound on `e * g(d)` for all `0 ≤ d ≤ n` (`1 ≤ n`). -/
lemma exp_one_mul_g_le {n d : ℕ} (hn : 1 ≤ n) (hdn : d ≤ n) :
    Real.exp 1 * g d ≤ (d : ℝ) + (1 / 2) * Real.log (n : ℝ) + 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases hd0 : d = 0
  · subst hd0
    simp only [g, ite_true, mul_zero, Nat.cast_zero, zero_add]
    linarith
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
  have hlog_le : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hd_pos (by exact_mod_cast hdn)
  -- Take `(1/d)`-th power of `stirling_upper_fact`
  have hfact := stirling_upper_fact d hd1
  have hrhs_pos : 0 < Real.exp 1 * Real.sqrt (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d := by positivity
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hfact (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ))
  have hg_eq : g d = (d.factorial : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    simp only [g, hd0, ↓reduceIte]
  rw [← hg_eq] at hrpow
  have hsplit : (Real.exp 1 * Real.sqrt (d : ℝ) * ((d : ℝ) / Real.exp 1) ^ d) ^ ((1 : ℝ) / (d : ℝ)) =
      (Real.exp 1 * Real.sqrt (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * ((d : ℝ) / Real.exp 1) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    rw [mul_one_div_cancel hd_ne, Real.rpow_one]
  rw [hsplit] at hrpow
  have he_mul : Real.exp 1 * g d ≤
      (d : ℝ) * (Real.exp 1 * Real.sqrt (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hrpow (le_of_lt (Real.exp_pos 1))
    have h2 : Real.exp 1 * ((Real.exp 1 * Real.sqrt (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) * ((d : ℝ) / Real.exp 1)) =
        (d : ℝ) * (Real.exp 1 * Real.sqrt (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
      have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp
    linarith
  -- Express `(e * √d)^(1/d)` as `exp x` with `x = (1 + (1/2) log d) / d`
  set x : ℝ := (1 + (1 / 2) * Real.log (d : ℝ)) / (d : ℝ)
  have hexp_eq : (Real.exp 1 * Real.sqrt (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) = Real.exp x := by
    have hpos : 0 < Real.exp 1 * Real.sqrt (d : ℝ) := by positivity
    rw [Real.rpow_def_of_pos hpos, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (ne_of_gt (Real.sqrt_pos.mpr hd_pos)),
      Real.log_exp, Real.log_sqrt (le_of_lt hd_pos)]
    congr 1
    dsimp only [x]
    ring
  rw [hexp_eq] at he_mul
  have hx0 : 0 ≤ x := by dsimp only [x]; positivity
  -- Bound `1 + (1/2) log d ≤ √d` using `log(√d) ≤ √d - 1`
  have hsqrt_ge : 1 + (1 / 2) * Real.log (d : ℝ) ≤ Real.sqrt (d : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hd_pos)
    rw [Real.log_sqrt (le_of_lt hd_pos)] at h1
    linarith
  have hx1 : x ≤ 1 := by
    dsimp only [x]
    rw [div_le_one hd_pos]
    have hsq : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith [Real.sq_sqrt (le_of_lt hd_pos), Real.sqrt_nonneg (d : ℝ)]
    linarith
  have hdx2 : (d : ℝ) * x ^ 2 ≤ 1 := by
    dsimp only [x]
    have hnum_nn : 0 ≤ 1 + (1 / 2) * Real.log (d : ℝ) := by linarith
    have hsq_le : (1 + (1 / 2) * Real.log (d : ℝ)) ^ 2 ≤ (d : ℝ) := by
      have := mul_le_mul hsqrt_ge hsqrt_ge hnum_nn (Real.sqrt_nonneg (d : ℝ))
      rw [Real.mul_self_sqrt (le_of_lt hd_pos)] at this
      linarith
    have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
    calc (d : ℝ) * ((1 + (1 / 2) * Real.log (d : ℝ)) / (d : ℝ)) ^ 2
        = (1 + (1 / 2) * Real.log (d : ℝ)) ^ 2 / (d : ℝ) := by field_simp
      _ ≤ (d : ℝ) / (d : ℝ) := div_le_div_of_nonneg_right hsq_le (le_of_lt hd_pos)
      _ = 1 := div_self hd_ne
  have hexp_le := exp_le_one_add_sq hx0 hx1
  have hdx : (d : ℝ) * x = 1 + (1 / 2) * Real.log (d : ℝ) := by
    dsimp only [x]; field_simp
  have hfinal : Real.exp 1 * g d ≤ (d : ℝ) * (1 + x + x ^ 2) :=
    he_mul.trans (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hd_pos))
  nlinarith

/-- Independent thinning weight for a single row. -/
noncomputable def rowWeight {n : ℕ} (A : Fin n → Fin n → Bool) (p : ℝ)
    (i : Fin n) (r : Fin n → Bool) : ℝ :=
  ∏ j : Fin n, if A i j then (if r j then 1 else 0) else (if r j then p else 1 - p)

lemma rowWeight_nonneg {n : ℕ} (A : Fin n → Fin n → Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i : Fin n) (r : Fin n → Bool) : 0 ≤ rowWeight A p i r := by
  apply Finset.prod_nonneg
  intro j _
  split_ifs <;> linarith

lemma sum_rowWeight {n : ℕ} (A : Fin n → Fin n → Bool) (p : ℝ) (i : Fin n) :
    ∑ r : Fin n → Bool, rowWeight A p i r = 1 := by
  unfold rowWeight
  have hps := Fintype.prod_sum (fun (j : Fin n) (b : Bool) =>
    if A i j = true then (if b = true then (1 : ℝ) else 0) else (if b = true then p else 1 - p))
  rw [← hps]
  apply Finset.prod_eq_one
  intro j _
  cases A i j <;> simp

lemma sum_rowWeight_hit {n : ℕ} (A : Fin n → Fin n → Bool) (p : ℝ) (i j₀ : Fin n) :
    ∑ r : Fin n → Bool, rowWeight A p i r * (if r j₀ = true then 1 else 0) =
      if A i j₀ then 1 else p := by
  let f : Fin n → Bool → ℝ := fun j b =>
    if j = j₀ then
      (if A i j = true then (if b = true then 1 else 0) else (if b = true then p else 0))
    else
      (if A i j = true then (if b = true then 1 else 0) else (if b = true then p else 1 - p))
  have hrew : ∀ r : Fin n → Bool,
      rowWeight A p i r * (if r j₀ = true then 1 else 0) = ∏ j : Fin n, f j (r j) := by
    intro r
    unfold rowWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => f j (r j)) (Finset.mem_univ j₀)]
    have hrest : ∏ j ∈ Finset.univ.erase j₀, f j (r j) =
        ∏ j ∈ Finset.univ.erase j₀,
          (if A i j = true then (if r j = true then 1 else 0) else (if r j = true then p else 1 - p)) :=
      Finset.prod_congr rfl fun j hj => by simp only [f, ite_eq_right_iff]; intro h; exact absurd h (Finset.mem_erase.mp hj).1
    rw [hrest]
    have h0 : (if A i j₀ = true then if r j₀ = true then (1 : ℝ) else 0 else if r j₀ = true then p else 1 - p) *
        (if r j₀ = true then 1 else 0) = f j₀ (r j₀) := by
      simp only [f, ↓reduceIte]
      cases A i j₀ <;> cases r j₀ <;> simp
    calc (if A i j₀ = true then if r j₀ = true then (1 : ℝ) else 0 else if r j₀ = true then p else 1 - p) *
          (∏ j ∈ Finset.univ.erase j₀, if A i j = true then if r j = true then 1 else 0 else if r j = true then p else 1 - p) *
          (if r j₀ = true then 1 else 0)
        = ((if A i j₀ = true then if r j₀ = true then (1 : ℝ) else 0 else if r j₀ = true then p else 1 - p) *
          (if r j₀ = true then 1 else 0)) *
          (∏ j ∈ Finset.univ.erase j₀, if A i j = true then if r j = true then 1 else 0 else if r j = true then p else 1 - p) := by ring
      _ = _ := by rw [h0]
  simp_rw [hrew]
  rw [← Fintype.prod_sum f]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ∑ b : Bool, f j b) (Finset.mem_univ j₀)]
  have h1 : ∏ j ∈ Finset.univ.erase j₀, ∑ b : Bool, f j b = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
    simp only [f, hne, ↓reduceIte]
    cases A i j <;> simp
  rw [h1, mul_one]
  simp only [f, ↓reduceIte]
  cases A i j₀ <;> simp

lemma sum_rowWeight_deg {n : ℕ} (A : Fin n → Fin n → Bool) (p : ℝ) (i : Fin n) :
    ∑ r : Fin n → Bool, rowWeight A p i r * ((Finset.univ.filter (fun j : Fin n => r j = true)).card : ℝ) =
      ((Finset.univ.filter (fun j : Fin n => A i j = true)).card : ℝ) +
        (n - (Finset.univ.filter (fun j : Fin n => A i j = true)).card : ℕ) * p := by
  have hcard : ∀ r : Fin n → Bool,
      ((Finset.univ.filter (fun j : Fin n => r j = true)).card : ℝ) =
        ∑ j : Fin n, (if r j = true then (1 : ℝ) else 0) := by
    intro r
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _; cases r j <;> simp
  simp_rw [hcard, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [sum_rowWeight_hit]
  set rA := (Finset.univ.filter (fun j : Fin n => A i j = true)).card
  have hsum : ∑ j : Fin n, (if A i j = true then (1 : ℝ) else p) =
      (rA : ℝ) * 1 + ((Finset.univ.filter (fun j : Fin n => ¬ A i j = true)).card : ℝ) * p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => A i j = true)]
    congr 1
    · have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => A i j = true),
          (if A i j = true then (1 : ℝ) else p) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n => A i j = true), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    · have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ A i j = true),
          (if A i j = true then (1 : ℝ) else p) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin n => ¬ A i j = true), p :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [h2, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, mul_one]
  have htot : rA + (Finset.univ.filter (fun j : Fin n => ¬ A i j = true)).card = n := by
    simpa [rA, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun j => A i j = true)
  have hsub : (Finset.univ.filter (fun j : Fin n => ¬ A i j = true)).card = n - rA := by omega
  rw [hsub, ← hcard (A i)]

/-- Number of hits of a permutation `σ` on a Boolean board `A`. -/
def boardHits {n : ℕ} (A : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => A i (σ i) = true)).card

/-- Thinning + Brégman upper bound for a single board `A` at real tilt `t ≥ 1`. -/
lemma single_board_thinning_bound {n : ℕ} (_hn : 1 ≤ n) (A : Fin n → Fin n → Bool)
    {t : ℝ} (ht : 1 ≤ t) :
    ∑ σ : Equiv.Perm (Fin n), t ^ (boardHits A σ) ≤
      ∏ i : Fin n, (t * ∑ r : Fin n → Bool,
        rowWeight A t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) := by
  have ht_pos : 0 < t := by linarith
  have hp0 : 0 ≤ t⁻¹ := by positivity
  have hp1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  set p : ℝ := t⁻¹
  -- Step 1: exact thinning identity `t^(-n) * ∑ σ, t^(hits A σ) = ∑ B, W(B) * perm(B)`
  have hthin : p ^ n * ∑ σ : Equiv.Perm (Fin n), t ^ (boardHits A σ) =
      ∑ B : Fin n → Fin n → Bool,
        (∏ i : Fin n, rowWeight A p i (B i)) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ) := by
    have hRHS : ∑ B : Fin n → Fin n → Bool,
        (∏ i : Fin n, rowWeight A p i (B i)) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ) =
        ∑ σ : Equiv.Perm (Fin n), ∑ B : Fin n → Fin n → Bool,
          (∏ i : Fin n, rowWeight A p i (B i)) * (if ∀ i, B i (σ i) = true then (1 : ℝ) else 0) := by
      have hcard : ∀ B : Fin n → Fin n → Bool,
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ) =
            ∑ σ : Equiv.Perm (Fin n), if ∀ i, B i (σ i) = true then (1 : ℝ) else 0 := by
        intro B
        rw [Finset.card_filter, Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro σ _; split_ifs <;> simp
      simp_rw [hcard, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hRHS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hprod_ind : ∀ B : Fin n → Fin n → Bool,
        (∏ i : Fin n, rowWeight A p i (B i)) * (if ∀ i, B i (σ i) = true then (1 : ℝ) else 0) =
          ∏ i : Fin n, (rowWeight A p i (B i) * (if B i (σ i) = true then (1 : ℝ) else 0)) := by
      intro B
      rw [Finset.prod_mul_distrib]
      congr 1
      by_cases h : ∀ i, B i (σ i) = true
      · simp [h]
      · simp only [h, ↓reduceIte]
        push Not at h
        obtain ⟨i₀, hi₀⟩ := h
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
    simp_rw [hprod_ind]
    have hps := Fintype.prod_sum (fun (i : Fin n) (r : Fin n → Bool) =>
      rowWeight A p i r * (if r (σ i) = true then (1 : ℝ) else 0))
    rw [← hps]
    simp_rw [sum_rowWeight_hit]
    -- `∏ i, (if A i (σ i) then 1 else p) = p ^ (n - boardHits A σ) = p ^ n * t ^ (boardHits A σ)`
    have hprod_eval : ∏ i : Fin n, (if A i (σ i) = true then (1 : ℝ) else p) =
        p ^ (n - boardHits A σ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => A i (σ i) = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i => A i (σ i) = true),
          (if A i (σ i) = true then (1 : ℝ) else p) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [(Finset.mem_filter.mp hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i => ¬ A i (σ i) = true),
          (if A i (σ i) = true then (1 : ℝ) else p) =
          p ^ (Finset.univ.filter (fun i => ¬ A i (σ i) = true)).card := by
        have h2' : ∏ i ∈ Finset.univ.filter (fun i => ¬ A i (σ i) = true),
            (if A i (σ i) = true then (1 : ℝ) else p) =
            ∏ _i ∈ Finset.univ.filter (fun i => ¬ A i (σ i) = true), p :=
          Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
        rw [h2', Finset.prod_const]
      rw [h1, one_mul, h2]
      congr 1
      have htot : boardHits A σ + (Finset.univ.filter (fun i => ¬ A i (σ i) = true)).card = n := by
        simpa [boardHits, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => A i (σ i) = true)
      omega
    rw [hprod_eval]
    have hle : boardHits A σ ≤ n := by
      simpa [boardHits, Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin n => A i (σ i) = true))
    have hsplit : p ^ n = p ^ (n - boardHits A σ) * p ^ (boardHits A σ) := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hsplit, mul_assoc, ← mul_pow]
    have hpt : p * t = 1 := inv_mul_cancel₀ (ne_of_gt ht_pos)
    rw [hpt, one_pow, mul_one]
  -- Step 2: apply Brégman pointwise and factor over rows
  have hbreg : ∑ B : Fin n → Fin n → Bool,
        (∏ i : Fin n, rowWeight A p i (B i)) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ) ≤
      ∏ i : Fin n, ∑ r : Fin n → Bool,
        rowWeight A p i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card) := by
    calc ∑ B : Fin n → Fin n → Bool,
          (∏ i : Fin n, rowWeight A p i (B i)) *
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, B i (σ i) = true)).card : ℝ)
        ≤ ∑ B : Fin n → Fin n → Bool,
          (∏ i : Fin n, rowWeight A p i (B i)) *
          (∏ i : Fin n, g ((Finset.univ.filter (fun j : Fin n => B i j = true)).card)) := by
            apply Finset.sum_le_sum
            intro B _
            exact mul_le_mul_of_nonneg_left (bregman_perm n B)
              (Finset.prod_nonneg fun i _ => rowWeight_nonneg A hp0 hp1 i (B i))
      _ = ∑ B : Fin n → Fin n → Bool,
          ∏ i : Fin n, (rowWeight A p i (B i) * g ((Finset.univ.filter (fun j : Fin n => B i j = true)).card)) := by
            apply Finset.sum_congr rfl; intro B _; rw [← Finset.prod_mul_distrib]
      _ = ∏ i : Fin n, ∑ r : Fin n → Bool,
          rowWeight A p i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card) :=
            (Fintype.prod_sum (fun (i : Fin n) (r : Fin n → Bool) =>
              rowWeight A p i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card))).symm
  have hcomb := hthin.le.trans hbreg
  -- Multiply both sides by `t ^ n`
  have hmul := mul_le_mul_of_nonneg_left hcomb (pow_nonneg (le_of_lt ht_pos) n)
  have hL : t ^ n * (p ^ n * ∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ) =
      ∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt ht_pos), one_pow, one_mul]
  have hR : t ^ n * ∏ i : Fin n, ∑ r : Fin n → Bool,
        rowWeight A p i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card) =
      ∏ i : Fin n, (t * ∑ r : Fin n → Bool,
        rowWeight A p i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linarith

/-- Complementary hit-sum bound via thinning, Brégman, Stirling, and row-factor AM-GM. -/
lemma complementary_hit_bound {n : ℕ} (hn : 2 ≤ n) (A : Fin n → Fin n → Bool)
    {t : ℝ} (ht : 1 ≤ t) :
    Real.sqrt ((∑ σ : Equiv.Perm (Fin n), t ^ (boardHits A σ)) *
      (∑ σ : Equiv.Perm (Fin n), t ^ (boardHits (fun i j => !(A i j)) σ))) ≤
      81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((t + 1) / 2) ^ n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : 0 < t := by linarith
  have hp0 : 0 ≤ t⁻¹ := by positivity
  have hp1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  let A' : Fin n → Fin n → Bool := fun i j => !(A i j)
  let F : Fin n → ℝ := fun i => t * ∑ r : Fin n → Bool,
    rowWeight A t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)
  let F' : Fin n → ℝ := fun i => t * ∑ r : Fin n → Bool,
    rowWeight A' t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)
  have hF_nn : ∀ i, 0 ≤ F i := fun i => mul_nonneg (le_of_lt ht_pos)
    (Finset.sum_nonneg fun r _ => mul_nonneg (rowWeight_nonneg A hp0 hp1 i r) (g_nonneg _))
  have hF'_nn : ∀ i, 0 ≤ F' i := fun i => mul_nonneg (le_of_lt ht_pos)
    (Finset.sum_nonneg fun r _ => mul_nonneg (rowWeight_nonneg A' hp0 hp1 i r) (g_nonneg _))
  have hS1 := single_board_thinning_bound hn1 A ht
  have hS2 := single_board_thinning_bound hn1 A' ht
  have hS1_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hS2_nn : 0 ≤ ∑ σ : Equiv.Perm (Fin n), t ^ boardHits A' σ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hprod_le : (∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ) *
      (∑ σ : Equiv.Perm (Fin n), t ^ boardHits A' σ) ≤
      ∏ i : Fin n, (F i * F' i) := by
    rw [Finset.prod_mul_distrib]
    exact mul_le_mul hS1 hS2 hS2_nn (Finset.prod_nonneg fun i _ => hF_nn i)
  -- Per-row bound on `e * F i` and `e * F' i`
  have hrow_bd : ∀ (B : Fin n → Fin n → Bool) (i : Fin n),
      Real.exp 1 * (t * ∑ r : Fin n → Bool,
        rowWeight B t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) ≤
      ((Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℝ) * t +
        ((n - (Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℕ) : ℝ) +
        t * ((1 / 2) * Real.log (n : ℝ) + 2) := by
    intro B i
    have hstep1 : Real.exp 1 * ∑ r : Fin n → Bool,
        rowWeight B t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card) ≤
        ∑ r : Fin n → Bool, rowWeight B t⁻¹ i r *
          (((Finset.univ.filter (fun j : Fin n => r j = true)).card : ℝ) +
            ((1 / 2) * Real.log (n : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      have hdeg_le : (Finset.univ.filter (fun j : Fin n => r j = true)).card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun j : Fin n => r j = true))
      have hg := exp_one_mul_g_le hn1 hdeg_le
      have hrew : Real.exp 1 * (rowWeight B t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) =
          rowWeight B t⁻¹ i r * (Real.exp 1 * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (by linarith) (rowWeight_nonneg B hp0 hp1 i r)
    have hstep2 : ∑ r : Fin n → Bool, rowWeight B t⁻¹ i r *
          (((Finset.univ.filter (fun j : Fin n => r j = true)).card : ℝ) +
            ((1 / 2) * Real.log (n : ℝ) + 2)) =
        ((Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℝ) +
          ((n - (Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℕ) : ℝ) * t⁻¹ +
          ((1 / 2) * Real.log (n : ℝ) + 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_rowWeight, one_mul,
        sum_rowWeight_deg]
    rw [hstep2] at hstep1
    have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt ht_pos)
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    calc Real.exp 1 * (t * ∑ r : Fin n → Bool,
            rowWeight B t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card))
        = t * (Real.exp 1 * ∑ r : Fin n → Bool,
            rowWeight B t⁻¹ i r * g ((Finset.univ.filter (fun j : Fin n => r j = true)).card)) := by ring
      _ ≤ t * (((Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℝ) +
            ((n - (Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℕ) : ℝ) * t⁻¹ +
            ((1 / 2) * Real.log (n : ℝ) + 2)) := hmul
      _ = ((Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℝ) * t +
            ((n - (Finset.univ.filter (fun j : Fin n => B i j = true)).card : ℕ) : ℝ) +
            t * ((1 / 2) * Real.log (n : ℝ) + 2) := by field_simp
  -- Per-row AM-GM
  have hrow_amgm : ∀ i : Fin n,
      Real.sqrt (F i * F' i) ≤ ((t + 1) / 2) * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) := by
    intro i
    have h1 := hrow_bd A i
    have h2 := hrow_bd A' i
    set rA := (Finset.univ.filter (fun j : Fin n => A i j = true)).card
    set rA' := (Finset.univ.filter (fun j : Fin n => A' i j = true)).card
    have hcomp : rA + rA' = n := by
      have : Finset.univ.filter (fun j : Fin n => A' i j = true) =
          Finset.univ.filter (fun j : Fin n => ¬ A i j = true) := by
        ext j; simp [A']
      rw [show rA' = (Finset.univ.filter (fun j : Fin n => ¬ A i j = true)).card by rw [← this]]
      simpa [rA, Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun j => A i j = true)
    have hsub1 : n - rA = rA' := by omega
    have hsub2 : n - rA' = rA := by omega
    have hcast_sum : (rA : ℝ) + (rA' : ℝ) = (n : ℝ) := by exact_mod_cast hcomp
    have hsum_e : Real.exp 1 * (F i + F' i) ≤ (n : ℝ) * (t + 1) + 2 * t * ((1 / 2) * Real.log (n : ℝ) + 2) := by
      have h1' : Real.exp 1 * F i ≤ (rA : ℝ) * t + (rA' : ℝ) + t * ((1 / 2) * Real.log (n : ℝ) + 2) := by
        simpa [F, rA, hsub1] using h1
      have h2' : Real.exp 1 * F' i ≤ (rA' : ℝ) * t + (rA : ℝ) + t * ((1 / 2) * Real.log (n : ℝ) + 2) := by
        simpa [F', rA', hsub2] using h2
      nlinarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hsum_e2 : Real.exp 1 * ((F i + F' i) / 2) ≤
        ((t + 1) / 2) * ((n : ℝ) + Real.log (n : ℝ) + 4) := by
      have hlt : t * ((1 / 2) * Real.log (n : ℝ) + 2) ≤ ((t + 1) / 2) * (Real.log (n : ℝ) + 4) := by
        nlinarith
      nlinarith
    have hamgm : Real.sqrt (F i * F' i) ≤ (F i + F' i) / 2 := by
      have hsq : F i * F' i ≤ ((F i + F' i) / 2) ^ 2 := by
        nlinarith [sq_nonneg (F i - F' i)]
      have hnn : 0 ≤ (F i + F' i) / 2 := by linarith [hF_nn i, hF'_nn i]
      calc Real.sqrt (F i * F' i) ≤ Real.sqrt (((F i + F' i) / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (F i + F' i) / 2 := Real.sqrt_sq hnn
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    calc Real.sqrt (F i * F' i)
        ≤ (F i + F' i) / 2 := hamgm
      _ ≤ ((t + 1) / 2) * ((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1 :=
          (le_div_iff₀' he_pos).mpr hsum_e2
      _ = ((t + 1) / 2) * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) := by ring
  -- Take square root and multiply over `i : Fin n`
  have hsqrt_prod : Real.sqrt (∏ i : Fin n, (F i * F' i)) = ∏ i : Fin n, Real.sqrt (F i * F' i) := by
    have hsq : (∏ i : Fin n, Real.sqrt (F i * F' i)) ^ 2 = ∏ i : Fin n, (F i * F' i) := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      exact Real.sq_sqrt (mul_nonneg (hF_nn i) (hF'_nn i))
    rw [← hsq, Real.sqrt_sq (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _)]
  have hmain1 : Real.sqrt ((∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ) *
      (∑ σ : Equiv.Perm (Fin n), t ^ boardHits A' σ)) ≤
      ((t + 1) / 2) ^ n * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) ^ n := by
    calc Real.sqrt ((∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ) *
            (∑ σ : Equiv.Perm (Fin n), t ^ boardHits A' σ))
        ≤ Real.sqrt (∏ i : Fin n, (F i * F' i)) := Real.sqrt_le_sqrt hprod_le
      _ = ∏ i : Fin n, Real.sqrt (F i * F' i) := hsqrt_prod
      _ ≤ ∏ _i : Fin n, (((t + 1) / 2) * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1)) :=
            prod_le_prod_of_nonneg Finset.univ (fun i _ => Real.sqrt_nonneg _) (fun i _ => hrow_amgm i)
      _ = ((t + 1) / 2) ^ n * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  -- Bound `((n + log n + 4) / e)^n ≤ (n / e)^n * n * e^4 ≤ 81 * √n * n!`
  have hexp_step : (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) ^ n ≤
      ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ) * (Real.exp 1) ^ 4 := by
    have hfac : ((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1 =
        ((n : ℝ) / Real.exp 1) * (1 + (Real.log (n : ℝ) + 4) / (n : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp; ring
    rw [hfac, mul_pow]
    have h1 : 1 + (Real.log (n : ℝ) + 4) / (n : ℝ) ≤ Real.exp ((Real.log (n : ℝ) + 4) / (n : ℝ)) := by
      linarith [Real.add_one_le_exp ((Real.log (n : ℝ) + 4) / (n : ℝ))]
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have h2 : (1 + (Real.log (n : ℝ) + 4) / (n : ℝ)) ^ n ≤
        (Real.exp ((Real.log (n : ℝ) + 4) / (n : ℝ))) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    have h3 : (Real.exp ((Real.log (n : ℝ) + 4) / (n : ℝ))) ^ n = (n : ℝ) * (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have : (n : ℝ) * ((Real.log (n : ℝ) + 4) / (n : ℝ)) = Real.log (n : ℝ) + (4 : ℕ) * (1 : ℝ) := by
        field_simp; norm_num
      rw [this, Real.exp_add, Real.exp_log hn_pos, Real.exp_nat_mul]
    rw [h3] at h2
    calc ((n : ℝ) / Real.exp 1) ^ n * (1 + (Real.log (n : ℝ) + 4) / (n : ℝ)) ^ n
        ≤ ((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) * (Real.exp 1) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ) * (Real.exp 1) ^ 4 := by ring
  -- Stirling lower bound `√n * (n / e)^n ≤ n!`
  have hstirling : Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
    have h := Stirling.le_factorial_stirling n
    have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans h
  have he4 : (Real.exp 1) ^ 4 ≤ 81 := by
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) he3 4
      _ = 81 := by norm_num
  have hfinal_fac : ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ) * (Real.exp 1) ^ 4 ≤
      81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) := by
    have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hn_pos)
    have h1 : ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ) ≤ Real.sqrt (n : ℝ) * (n.factorial : ℝ) := by
      calc ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ)
          = ((n : ℝ) / Real.exp 1) ^ n * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hsqn]
        _ = Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
        _ ≤ Real.sqrt (n : ℝ) * (n.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hstirling (Real.sqrt_nonneg _)
    calc ((n : ℝ) / Real.exp 1) ^ n * (n : ℝ) * (Real.exp 1) ^ 4
        ≤ (Real.sqrt (n : ℝ) * (n.factorial : ℝ)) * 81 :=
          mul_le_mul h1 he4 (by positivity) (by positivity)
      _ = 81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) := by ring
  calc Real.sqrt ((∑ σ : Equiv.Perm (Fin n), t ^ boardHits A σ) *
          (∑ σ : Equiv.Perm (Fin n), t ^ boardHits A' σ))
      ≤ ((t + 1) / 2) ^ n * (((n : ℝ) + Real.log (n : ℝ) + 4) / Real.exp 1) ^ n := hmain1
    _ ≤ ((t + 1) / 2) ^ n * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (hexp_step.trans hfinal_fac) (by positivity)
    _ = 81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((t + 1) / 2) ^ n := by ring

/-! ### Part 3: Signed Distributive Lattice Size Bound `|L|^3 ≤ 2^{v + 1}` -/

lemma signed_lattice_card_bound {α : Type*} [DecidableEq α]
    (O : Finset α) (sz : α → ℕ) (isOdd : α → Bool)
    (hsz2 : ∀ c ∈ O, 2 ≤ sz c)
    (hsz3 : ∀ c ∈ O, isOdd c = false → 3 ≤ sz c)
    (L : Finset (Finset α))
    (hLsub : ∀ X ∈ L, X ⊆ O)
    (hLbot : ∅ ∈ L) (hLtop : O ∈ L)
    (hLinter : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L)
    (hLunion : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L)
    (hmono : ∀ X ∈ L, ∀ Y ∈ L, X ⊆ Y →
      (X.filter (fun c => isOdd c = true)).card % 2 ≤
      (Y.filter (fun c => isOdd c = true)).card % 2) :
    L.card ^ 3 ≤ 2 ^ (O.sum sz + 1) := by
  classical
  let key : α → Finset (Finset α) := fun c => L.filter (fun X => c ∈ X)
  let K : Finset (Finset (Finset α)) := O.image key
  let cls : Finset (Finset α) → Finset α := fun k => O.filter (fun c => key c = k)
  let par : Finset α → ℕ := fun X => (X.filter (fun c => isOdd c = true)).card % 2
  -- Step 1: `L.card ≤ 2 ^ K.card`
  have hL_le : L.card ≤ 2 ^ K.card := by
    rw [← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun X => K.filter (fun k => X ∈ k))
      (fun _ _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)) ?_
    intro X hX Y hY heq
    have hX' : X ∈ L := hX
    have hY' : Y ∈ L := hY
    ext c
    by_cases hc : c ∈ O
    · have hk : key c ∈ K := Finset.mem_image_of_mem key hc
      have h := Finset.ext_iff.mp heq (key c)
      simp only [Finset.mem_filter, hk, true_and, key, hX', hY'] at h
      exact h
    · constructor
      · intro h; exact absurd (hLsub X hX' h) hc
      · intro h; exact absurd (hLsub Y hY' h) hc
  -- Step 2: For each `k ∈ K`, define the minimal element `T k ∈ L` in `k`
  have hk_top : ∀ k ∈ K, O ∈ k := by
    intro k hk
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_filter.mpr ⟨hLtop, hc⟩
  have hk_ne : ∀ k ∈ K, k.Nonempty := fun k hk => ⟨O, hk_top k hk⟩
  have hk_sub_L : ∀ k ∈ K, k ⊆ L := by
    intro k hk
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.filter_subset _ _
  have hinf_mem : ∀ {M : Finset (Finset α)}, M.Nonempty → M ⊆ L →
      ∃ T ∈ L, (∀ X ∈ M, T ⊆ X) ∧ ∀ Y ∈ L, (∀ X ∈ M, Y ⊆ X) → Y ⊆ T := by
    intro M hM hML
    induction M using Finset.induction_on with
    | empty => exact absurd hM Finset.not_nonempty_empty
    | insert A M' hA ih =>
      by_cases hM' : M'.Nonempty
      · obtain ⟨T', hT'L, hT'sub, hT'max⟩ := ih hM' (fun X hX => hML (Finset.mem_insert_of_mem hX))
        refine ⟨A ∩ T', hLinter _ (hML (Finset.mem_insert_self _ _)) _ hT'L, ?_, ?_⟩
        · intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · exact Finset.inter_subset_left
          · exact Finset.inter_subset_right.trans (hT'sub X hX')
        · intro Y hYL hYsub
          exact Finset.subset_inter (hYsub A (Finset.mem_insert_self _ _))
            (hT'max Y hYL fun X hX' => hYsub X (Finset.mem_insert_of_mem hX'))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hM']
        exact ⟨A, hML (Finset.mem_insert_self _ _),
          fun X hX => by rw [Finset.mem_singleton.mp hX],
          fun Y _ hY => hY A (Finset.mem_singleton_self A)⟩
  have hT_ex : ∀ k ∈ K, ∃ T ∈ L, (∀ X ∈ k, T ⊆ X) ∧ ∀ Y ∈ L, (∀ X ∈ k, Y ⊆ X) → Y ⊆ T :=
    fun k hk => hinf_mem (hk_ne k hk) (hk_sub_L k hk)
  choose Tf hTf using hT_ex
  -- Key property of `Tf k`: for `c ∈ O`, `c ∈ Tf k ↔ k ⊆ key c`
  have hTf_mem : ∀ k (hk : k ∈ K), ∀ c ∈ O, c ∈ Tf k hk ↔ k ⊆ key c := by
    intro k hk c hc
    obtain ⟨hTL, hTsub, hTmax⟩ := hTf k hk
    obtain ⟨c₀, hc₀O, rfl⟩ := Finset.mem_image.mp hk
    have hc₀_in_T : c₀ ∈ Tf (key c₀) hk := by
      -- Since `Tf` is the intersection of `key c₀`, let's show `c₀ ∈ Tf`!
      -- Wait: `hTsub` gives `T ⊆ X` for all `X ∈ key c₀`, while we need `c₀ ∈ T`!
      -- Actually `key c₀` is closed under `∩`, so `min_card` element of `key c₀` equals `Tf`!
      obtain ⟨M, hMk, hMmin⟩ := (key c₀).exists_min_image Finset.card ⟨O, hk_top _ hk⟩
      have hM_sub : ∀ X ∈ key c₀, M ⊆ X := by
        intro X hX
        have hMX : M ∩ X ∈ key c₀ := by
          simp only [key, Finset.mem_filter] at hMk hX ⊢
          exact ⟨hLinter _ hMk.1 _ hX.1, Finset.mem_inter.mpr ⟨hMk.2, hX.2⟩⟩
        have heq : M ∩ X = M := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hMmin _ hMX)
        rw [← heq]; exact Finset.inter_subset_right
      have hMT : M ⊆ Tf (key c₀) hk := hTmax M (hk_sub_L _ hk hMk) hM_sub
      exact hMT (Finset.mem_filter.mp hMk).2
    constructor
    · intro hcT X hX
      have hXL : X ∈ L := hk_sub_L _ hk hX
      exact Finset.mem_filter.mpr ⟨hXL, hTsub X hX hcT⟩
    · intro hsub
      have hT_in_keyc₀ : Tf (key c₀) hk ∈ key c₀ := Finset.mem_filter.mpr ⟨hTL, hc₀_in_T⟩
      exact (Finset.mem_filter.mp (hsub hT_in_keyc₀)).2
  -- Step 3: For any downset `I ⊆ K` (`∀ k ∈ I, ∀ k' ∈ K, k ⊆ k' → k' ∈ I`),
  -- `U(I) := O.filter (fun c => key c ∈ I)` belongs to `L`!
  let isDown (I : Finset (Finset (Finset α))) : Prop :=
    I ⊆ K ∧ ∀ k ∈ I, ∀ k' ∈ K, k ⊆ k' → k' ∈ I
  let U (I : Finset (Finset (Finset α))) : Finset α := O.filter (fun c => key c ∈ I)
  have hU_mem : ∀ I, isDown I → U I ∈ L := by
    intro I ⟨hIK, hIdown⟩
    have hU_eq : U I = I.attach.biUnion (fun k => Tf k.1 (hIK k.2)) := by
      ext c
      simp only [U, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro ⟨hcO, hkeyI⟩
        exact ⟨key c, hkeyI, (hTf_mem (key c) (hIK hkeyI) c hcO).mpr (Subset.refl _)⟩
      · rintro ⟨k, hkI, hcT⟩
        have hcO : c ∈ O := hLsub _ (hTf k (hIK hkI)).1 hcT
        have hsub : k ⊆ key c := (hTf_mem k (hIK hkI) c hcO).mp hcT
        exact ⟨hcO, hIdown k hkI (key c) (Finset.mem_image_of_mem key hcO) hsub⟩
    rw [hU_eq]
    have hbiUnion_mem : ∀ (J : Finset {k // k ∈ I}), J.biUnion (fun k => Tf k.1 (hIK k.2)) ∈ L := by
      intro J
      induction J using Finset.induction_on with
      | empty => simpa using hLbot
      | insert a s _ ih =>
        rw [Finset.biUnion_insert]
        exact hLunion _ (hTf a.1 (hIK a.2)).1 _ ih
    exact hbiUnion_mem I.attach
  -- Step 4: Strong induction on `(K \ I).card` shows `(K_odd \ I).card + par (U I) ≤ 1`
  let K_odd : Finset (Finset (Finset α)) := K.filter (fun k => par (cls k) = 1)
  have hinv : ∀ m : ℕ, ∀ I : Finset (Finset (Finset α)),
      isDown I → (K \ I).card = m → (K_odd \ I).card + par (U I) ≤ 1 := by
    intro m
    induction m with
    | zero =>
      intro I hI hcard0
      have hKI : K \ I = ∅ := Finset.card_eq_zero.mp hcard0
      have hKoddI : K_odd \ I = ∅ :=
        Finset.subset_empty.mp ((Finset.sdiff_subset_sdiff (Finset.filter_subset _ K) (Subset.refl I)).trans (le_of_eq hKI))
      rw [hKoddI, Finset.card_empty, zero_add]
      have : par (U I) < 2 := Nat.mod_lt _ (by norm_num)
      omega
    | succ m ih =>
      intro I hI hcard
      have hne : (K \ I).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k, hk_mem, hk_max⟩ := (K \ I).exists_max_image Finset.card hne
      have hkK : k ∈ K := (Finset.mem_sdiff.mp hk_mem).1
      have hknI : k ∉ I := (Finset.mem_sdiff.mp hk_mem).2
      let I' := insert k I
      have hI'_down : isDown I' := by
        refine ⟨Finset.insert_subset hkK hI.1, fun a ha k' hk' hak' => ?_⟩
        rcases Finset.mem_insert.mp ha with haeq | haI
        · rw [haeq] at hak'
          by_cases heq : k' = k
          · exact heq ▸ Finset.mem_insert_self _ _
          · by_contra hnot
            have hk'nI : k' ∉ I := fun h => hnot (Finset.mem_insert_of_mem h)
            have hk'_sdiff : k' ∈ K \ I := Finset.mem_sdiff.mpr ⟨hk', hk'nI⟩
            have hlt : k.card < k'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hak', Ne.symm heq⟩)
            have hle := hk_max k' hk'_sdiff
            omega
        · exact Finset.mem_insert_of_mem (hI.2 a haI k' hk' hak')
      have hcard' : (K \ I').card = m := by
        have : K \ I' = (K \ I).erase k := by
          ext x; simp only [I', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
        rw [this, Finset.card_erase_of_mem hk_mem, hcard]; omega
      have hIH := ih I' hI'_down hcard'
      have hU_disj : Disjoint (U I) (cls k) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        have h1 := (Finset.mem_filter.mp hc1).2
        have h2 := (Finset.mem_filter.mp hc2).2
        rw [h2] at h1
        exact hknI h1
      have hU_eq : U I' = U I ∪ cls k := by
        ext c
        simp only [U, cls, I', Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
        tauto
      have hpar_add : par (U I') = (par (U I) + par (cls k)) % 2 := by
        dsimp only [par]
        rw [hU_eq, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hU_disj),
          Nat.add_mod]
      have hmono' : par (U I) ≤ par (U I') :=
        hmono (U I) (hU_mem I hI) (U I') (hU_mem I' hI'_down) (hU_eq ▸ Finset.subset_union_left)
      by_cases hk_odd : k ∈ K_odd
      · have hpk : par (cls k) = 1 := (Finset.mem_filter.mp hk_odd).2
        have h1 : par (U I) < 2 := Nat.mod_lt _ (by norm_num)
        have hpar0 : par (U I) = 0 := by omega
        have hpar1 : par (U I') = 1 := by omega
        have hKodd_card : (K_odd \ I').card + 1 = (K_odd \ I).card := by
          have : K_odd \ I' = (K_odd \ I).erase k := by
            ext x; simp only [I', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
          rw [this, Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨hk_odd, hknI⟩)]
        omega
      · have hpk0 : par (cls k) = 0 := by
          have hlt : par (cls k) < 2 := Nat.mod_lt _ (by norm_num)
          have hne1 : par (cls k) ≠ 1 := fun h => hk_odd (Finset.mem_filter.mpr ⟨hkK, h⟩)
          omega
        have hpar_eq : par (U I') = par (U I) := by
          have : par (U I) < 2 := Nat.mod_lt _ (by norm_num)
          omega
        have hKodd_eq : K_odd \ I' = K_odd \ I := by
          ext x
          simp only [I', Finset.mem_sdiff, Finset.mem_insert, not_or]
          constructor
          · rintro ⟨hx1, _, hx3⟩; exact ⟨hx1, hx3⟩
          · rintro ⟨hx1, hx2⟩; exact ⟨hx1, fun h => hk_odd (h ▸ hx1), hx2⟩
        rw [hKodd_eq, hpar_eq] at hIH
        exact hIH
  have hKodd_le : K_odd.card ≤ 1 := by
    have h := hinv K.card ∅ ⟨Finset.empty_subset _, fun _ ha => by cases ha⟩ (by simp)
    have hU0 : U ∅ = ∅ := by ext c; simp [U]
    have hpar0 : par (U ∅) = 0 := by rw [hU0]; simp [par]
    simp only [Finset.sdiff_empty, hpar0, add_zero] at h
    exact h
  -- Step 5: Lower bound `O.sum sz` by `3 * K.card - 1`
  have hcls_ne : ∀ k ∈ K, (cls k).Nonempty := by
    intro k hk
    obtain ⟨c, hcO, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨c, Finset.mem_filter.mpr ⟨hcO, rfl⟩⟩
  have hcls_ge2 : ∀ k ∈ K, 2 ≤ (cls k).sum sz := by
    intro k hk
    obtain ⟨c, hc⟩ := hcls_ne k hk
    have hcO : c ∈ O := (Finset.mem_filter.mp hc).1
    exact (hsz2 c hcO).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc)
  have hcls_ge3 : ∀ k ∈ K \ K_odd, 3 ≤ (cls k).sum sz := by
    intro k hk
    have hkK : k ∈ K := (Finset.mem_sdiff.mp hk).1
    have hknodd : k ∉ K_odd := (Finset.mem_sdiff.mp hk).2
    by_cases hcard2 : 2 ≤ (cls k).card
    · have h1 : 2 * (cls k).card ≤ (cls k).sum sz := by
        have := Finset.sum_le_sum (s := cls k) (f := fun _ => 2) (g := sz)
          (fun c hc => hsz2 c (Finset.mem_filter.mp hc).1)
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
      omega
    · have hcard1 : (cls k).card = 1 := by
        have hpos := (hcls_ne k hkK).card_pos
        omega
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard1
      have hc_mem : c ∈ cls k := hc_eq ▸ Finset.mem_singleton_self c
      have hcO : c ∈ O := (Finset.mem_filter.mp hc_mem).1
      have hfalse : isOdd c = false := by
        by_contra h
        have htrue : isOdd c = true := by cases hc' : isOdd c <;> simp_all
        have hpar1 : par (cls k) = 1 := by
          dsimp only [par]
          simp only [hc_eq, Finset.filter_singleton, htrue, ↓reduceIte, Finset.card_singleton]
        exact hknodd (Finset.mem_filter.mpr ⟨hkK, hpar1⟩)
      rw [hc_eq, Finset.sum_singleton]
      exact hsz3 c hcO hfalse
  have hOsum : O.sum sz = ∑ k ∈ K, (cls k).sum sz := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := key) (t := K)
      (fun c hc => Finset.mem_image_of_mem key hc)]
  have h3K : 3 * K.card ≤ O.sum sz + 1 := by
    have hsplit : ∑ k ∈ K, (cls k).sum sz =
        (∑ k ∈ K_odd, (cls k).sum sz) + (∑ k ∈ K \ K_odd, (cls k).sum sz) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ K)]
    have h1 : 2 * K_odd.card ≤ ∑ k ∈ K_odd, (cls k).sum sz := by
      have := Finset.sum_le_sum (s := K_odd) (f := fun _ => 2) (g := fun k => (cls k).sum sz)
        (fun k hk => hcls_ge2 k (Finset.mem_filter.mp hk).1)
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h2 : 3 * (K \ K_odd).card ≤ ∑ k ∈ K \ K_odd, (cls k).sum sz := by
      have := Finset.sum_le_sum (s := K \ K_odd) (f := fun _ => 3) (g := fun k => (cls k).sum sz)
        hcls_ge3
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have hcard_split : K_odd.card + (K \ K_odd).card = K.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ K)]
    omega
  calc L.card ^ 3 ≤ (2 ^ K.card) ^ 3 := Nat.pow_le_pow_left hL_le 3
    _ = 2 ^ (3 * K.card) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ (O.sum sz + 1) := Nat.pow_le_pow_right (by norm_num) h3K

/-! ### Part 4: Cycle-Factor Lemmas and Fiber Analysis -/

lemma mem_cf {α : Type*} [Fintype α] [DecidableEq α] (ρ τ : Equiv.Perm α)
    (h : ∀ i, ρ i = i ∨ ρ i = τ i) (c : Equiv.Perm α) (hc : c ∈ τ.cycleFactorsFinset)
    (i : α) (hi : i ∈ c.support) (hρ : ρ i = τ i) : c ∈ ρ.cycleFactorsFinset := by
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
  obtain ⟨hcyc, hag⟩ := hc
  refine ⟨hcyc, fun x hx => ?_⟩
  have hτi : τ i ≠ i := by
    rw [← hag i hi]; exact Equiv.Perm.mem_support.1 hi
  have inv : ∀ k : ℕ, ρ ((τ ^ k) i) = τ ((τ ^ k) i) ∧ τ ((τ ^ k) i) ≠ (τ ^ k) i := by
    intro k
    induction k with
    | zero => exact ⟨hρ, hτi⟩
    | succ k ih =>
      have e : (τ ^ (k + 1)) i = τ ((τ ^ k) i) := by rw [pow_succ', Equiv.Perm.mul_apply]
      rw [e]
      have hne : τ (τ ((τ ^ k) i)) ≠ τ ((τ ^ k) i) := fun h' => ih.2 (τ.injective h')
      refine ⟨?_, hne⟩
      rcases h (τ ((τ ^ k) i)) with h1 | h1
      · exact absurd (ρ.injective (h1.trans ih.1.symm)) ih.2
      · exact h1
  have hsc : c.SameCycle i x :=
    hcyc.sameCycle (Equiv.Perm.mem_support.1 hi) (Equiv.Perm.mem_support.1 hx)
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have pw : ∀ k : ℕ, (c ^ k) i = (τ ^ k) i ∧ (c ^ k) i ∈ c.support := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hi⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      refine ⟨?_, Equiv.Perm.apply_mem_support.2 ih.2⟩
      rw [hag _ ih.2, ih.1]
  have ex : (τ ^ k) i = x := (pw k).1.symm.trans hk
  rw [hag x hx, ← ex]
  exact (inv k).1.symm

lemma cf_sub {α : Type*} [Fintype α] [DecidableEq α] (ρ τ : Equiv.Perm α)
    (h : ∀ i, ρ i = i ∨ ρ i = τ i) :
    ρ.cycleFactorsFinset ⊆ τ.cycleFactorsFinset := by
  intro c hc
  rw [Equiv.Perm.mem_cycleFactorsFinset_iff] at hc ⊢
  refine ⟨hc.1, fun x hx => ?_⟩
  have e := hc.2 x hx
  rcases h x with h1 | h1
  · exact absurd (e.trans h1) (Equiv.Perm.mem_support.1 hx)
  · exact e.trans h1

lemma sign_prod {α : Type*} [Fintype α] [DecidableEq α] (ρ : Equiv.Perm α) :
    Equiv.Perm.sign ρ = (-1) ^ (ρ.cycleFactorsFinset.filter
      (fun c => Equiv.Perm.sign c = -1)).card := by
  have h1 : Equiv.Perm.sign ρ = ∏ c ∈ ρ.cycleFactorsFinset, Equiv.Perm.sign c := by
    conv_lhs => rw [← ρ.cycleFactorsFinset_noncommProd]
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod]
    rfl
  rw [h1, ← prod_const, prod_filter]
  refine prod_congr rfl fun c _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign c) with h | h
  · simp [h]
  · simp [h]

lemma neg_one_pow_eq_neg_one_iff (k : ℕ) : ((-1 : ℤˣ) ^ k = -1) ↔ k % 2 = 1 := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow]
    have := Nat.even_iff.1 h
    constructor
    · intro h'; exact absurd h' (by decide)
    · omega
  · rw [h.neg_one_pow]
    have := Nat.odd_iff.1 h
    simp [this]

open Classical in
/-- Signed fiber summary for a fixed deletion pattern `Z ∈ pats`. -/
lemma fiber_summary (n N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Option (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread_ex : ∀ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
       (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
       I ⊆ C ∧ Disjoint O C) →
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1))
    (Z : Finset (Fin N))
    (hZ : ∃ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
       (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
       I ⊆ C ∧ Disjoint O C) ∧ C ∩ D = Z) :
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
      (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
    let FZ := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)
    let A : Fin n → Fin n → Bool := fun i j => decide (p (some (i, j)) ∈ S)
    ∃ σ0 ∈ FZ, ∃ σ1 ∈ FZ, ∃ v : ℕ,
      v + n = boardHits A σ0 + boardHits (fun i j => !(A i j)) σ1 ∧
      FZ.card ^ 3 ≤ 2 ^ (v + 1) := by
  intro cov sel reads FZ A
  -- Step 1: Closure of `{C | sel C ∧ C ∩ D = Z}` under signed meet and join
  have hmix : ∀ C1 C2 : Finset (Fin N), sel C1 → C1 ∩ D = Z → sel C2 → C2 ∩ D = Z →
      let Cm := ((C1 ∩ C2) \ S) ∪ ((C1 ∪ C2) ∩ S)
      let Cj := ((C1 ∪ C2) \ S) ∪ ((C1 ∩ C2) ∩ S)
      sel Cm ∧ Cm ∩ D = Z ∧ sel Cj ∧ Cj ∩ D = Z := by
    intro C1 C2 h1 hD1 h2 hD2 Cm Cj
    have hmem_m : ∀ x, x ∈ Cm ↔ (x ∈ S ∧ (x ∈ C1 ∨ x ∈ C2)) ∨ (x ∉ S ∧ x ∈ C1 ∧ x ∈ C2) := by
      intro x; simp only [Cm, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hmem_j : ∀ x, x ∈ Cj ↔ (x ∈ S ∧ x ∈ C1 ∧ x ∈ C2) ∨ (x ∉ S ∧ (x ∈ C1 ∨ x ∈ C2)) := by
      intro x; simp only [Cj, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hD_agree : ∀ x ∈ D, x ∈ C1 ↔ x ∈ C2 := by
      intro x hx
      have h1x : x ∈ C1 ↔ x ∈ Z := by
        rw [← hD1, Finset.mem_inter]; exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      have h2x : x ∈ C2 ↔ x ∈ Z := by
        rw [← hD2, Finset.mem_inter]; exact ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      exact h1x.trans h2x.symm
    have hCmD : Cm ∩ D = Z := by
      ext x
      rw [Finset.mem_inter, hmem_m, ← hD1, Finset.mem_inter]
      constructor
      · rintro ⟨hm, hxD⟩
        have hag := hD_agree x hxD
        tauto
      · rintro ⟨hx1, hxD⟩
        have hx2 := (hD_agree x hxD).mp hx1
        by_cases hxS : x ∈ S <;> tauto
    have hCjD : Cj ∩ D = Z := by
      ext x
      rw [Finset.mem_inter, hmem_j, ← hD1, Finset.mem_inter]
      constructor
      · rintro ⟨hj, hxD⟩
        have hag := hD_agree x hxD
        tauto
      · rintro ⟨hx1, hxD⟩
        have hx2 := (hD_agree x hxD).mp hx1
        by_cases hxS : x ∈ S <;> tauto
    have hcov_m : cov Cm := by
      intro e he
      have hc1 := h1.1 e he
      have hc2 := h2.1 e he
      by_cases h11 : e.1 ∈ C1 ∧ e.1 ∈ C2
      · left; rw [hmem_m]
        by_cases hS : e.1 ∈ S
        · exact Or.inl ⟨hS, Or.inl h11.1⟩
        · exact Or.inr ⟨hS, h11.1, h11.2⟩
      by_cases h22 : e.2 ∈ C1 ∧ e.2 ∈ C2
      · right; rw [hmem_m]
        by_cases hS : e.2 ∈ S
        · exact Or.inl ⟨hS, Or.inl h22.1⟩
        · exact Or.inr ⟨hS, h22.1, h22.2⟩
      have he1u : e.1 ∈ C1 ∨ e.1 ∈ C2 := by
        rcases hc1 with h | h
        · exact Or.inl h
        · rcases hc2 with h' | h'
          · exact Or.inr h'
          · exact absurd ⟨h, h'⟩ h22
      have he2u : e.2 ∈ C1 ∨ e.2 ∈ C2 := by
        rcases hc1 with h | h
        · rcases hc2 with h' | h'
          · exact absurd ⟨h, h'⟩ h11
          · exact Or.inr h'
        · exact Or.inl h
      have he1nD : e.1 ∉ D := fun hD => by
        rcases he1u with h | h
        · exact h11 ⟨h, (hD_agree e.1 hD).mp h⟩
        · exact h11 ⟨(hD_agree e.1 hD).mpr h, h⟩
      have he2nD : e.2 ∉ D := fun hD => by
        rcases he2u with h | h
        · exact h22 ⟨h, (hD_agree e.2 hD).mp h⟩
        · exact h22 ⟨(hD_agree e.2 hD).mpr h, h⟩
      have hb := hbip e he he1nD he2nD
      by_cases hS : e.1 ∈ S
      · left; rw [hmem_m]; exact Or.inl ⟨hS, he1u⟩
      · right; rw [hmem_m]
        have h2S : e.2 ∈ S := by by_contra hn; exact hS (hb.mpr hn)
        exact Or.inl ⟨h2S, he2u⟩
    have hcov_j : cov Cj := by
      intro e he
      have hc1 := h1.1 e he
      have hc2 := h2.1 e he
      by_cases h11 : e.1 ∈ C1 ∧ e.1 ∈ C2
      · left; rw [hmem_j]
        by_cases hS : e.1 ∈ S
        · exact Or.inl ⟨hS, h11.1, h11.2⟩
        · exact Or.inr ⟨hS, Or.inl h11.1⟩
      by_cases h22 : e.2 ∈ C1 ∧ e.2 ∈ C2
      · right; rw [hmem_j]
        by_cases hS : e.2 ∈ S
        · exact Or.inl ⟨hS, h22.1, h22.2⟩
        · exact Or.inr ⟨hS, Or.inl h22.1⟩
      have he1u : e.1 ∈ C1 ∨ e.1 ∈ C2 := by
        rcases hc1 with h | h
        · exact Or.inl h
        · rcases hc2 with h' | h'
          · exact Or.inr h'
          · exact absurd ⟨h, h'⟩ h22
      have he2u : e.2 ∈ C1 ∨ e.2 ∈ C2 := by
        rcases hc1 with h | h
        · rcases hc2 with h' | h'
          · exact absurd ⟨h, h'⟩ h11
          · exact Or.inr h'
        · exact Or.inl h
      have he1nD : e.1 ∉ D := fun hD => by
        rcases he1u with h | h
        · exact h11 ⟨h, (hD_agree e.1 hD).mp h⟩
        · exact h11 ⟨(hD_agree e.1 hD).mpr h, h⟩
      have he2nD : e.2 ∉ D := fun hD => by
        rcases he2u with h | h
        · exact h22 ⟨h, (hD_agree e.2 hD).mp h⟩
        · exact h22 ⟨(hD_agree e.2 hD).mpr h, h⟩
      have hb := hbip e he he1nD he2nD
      by_cases hS : e.1 ∈ S
      · right; rw [hmem_j]; exact Or.inr ⟨hb.mp hS, he2u⟩
      · left; rw [hmem_j]; exact Or.inr ⟨hS, he1u⟩
    have hsum_eq : Cm.sum w + Cj.sum w = C1.sum w + C2.sum w := by
      have hrew : ∀ X : Finset (Fin N), X.sum w = ∑ x : Fin N, if x ∈ X then w x else 0 :=
        fun X => by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew Cm, hrew Cj, hrew C1, hrew C2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx1 : x ∈ C1 <;> by_cases hx2 : x ∈ C2 <;> by_cases hxS : x ∈ S <;>
        simp [hmem_m, hmem_j, hx1, hx2, hxS]
    have hmin_m : ∀ B, cov B → Cm.sum w ≤ B.sum w := by
      have h1le : C1.sum w ≤ Cm.sum w := h1.2.1 Cm hcov_m
      have h2le : C2.sum w ≤ Cj.sum w := h2.2.1 Cj hcov_j
      have h12 : C1.sum w = C2.sum w := le_antisymm (h1.2.1 C2 h2.1) (h2.2.1 C1 h1.1)
      intro B hB
      have := h1.2.1 B hB
      omega
    have hmin_j : ∀ B, cov B → Cj.sum w ≤ B.sum w := by
      have h1le : C1.sum w ≤ Cm.sum w := h1.2.1 Cm hcov_m
      have h2le : C2.sum w ≤ Cj.sum w := h2.2.1 Cj hcov_j
      have h12 : C1.sum w = C2.sum w := le_antisymm (h1.2.1 C2 h2.1) (h2.2.1 C1 h1.1)
      intro B hB
      have := h1.2.1 B hB
      omega
    have hIm : I ⊆ Cm := fun x hx => by
      rw [hmem_m]; have hx1 := h1.2.2.1 hx; have hx2 := h2.2.2.1 hx
      by_cases hxS : x ∈ S <;> tauto
    have hIj : I ⊆ Cj := fun x hx => by
      rw [hmem_j]; have hx1 := h1.2.2.1 hx; have hx2 := h2.2.2.1 hx
      by_cases hxS : x ∈ S <;> tauto
    have hOm : Disjoint O Cm := Finset.disjoint_left.mpr fun x hxO hxCm => by
      rw [hmem_m] at hxCm
      have hn1 := Finset.disjoint_left.mp h1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp h2.2.2.2 hxO
      tauto
    have hOj : Disjoint O Cj := Finset.disjoint_left.mpr fun x hxO hxCj => by
      rw [hmem_j] at hxCj
      have hn1 := Finset.disjoint_left.mp h1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp h2.2.2.2 hxO
      tauto
    exact ⟨⟨hcov_m, hmin_m, hIm, hOm⟩, hCmD, ⟨hcov_j, hmin_j, hIj, hOj⟩, hCjD⟩
  -- Step 2: Project `FZ` to flipped port subsets `Φ(σ) : Finset (Option (Fin n × Fin n))`
  let Port := Option (Fin n × Fin n)
  let Q : Finset Port := Finset.univ.filter (fun q => p q ∈ S)
  let portSet (σ : Equiv.Perm (Fin n)) : Finset Port :=
    Finset.univ.filter (fun q => match q with
      | some (i, j) => σ i = j
      | none => Equiv.Perm.sign σ = -1)
  let Φ (σ : Equiv.Perm (Fin n)) : Finset Port := symmDiff (portSet σ) Q
  have hΦ_mem : ∀ σ q, q ∈ Φ σ ↔ (q ∈ portSet σ ↔ q ∉ Q) := by
    intro σ q
    simp only [Φ, Finset.mem_symmDiff]
    by_cases hp : q ∈ portSet σ <;> by_cases hq : q ∈ Q <;> simp [hp, hq]
  have hΦ_inj : Function.Injective Φ := by
    intro σ1 σ2 heq
    apply Equiv.ext
    intro i
    have h := Finset.ext_iff.mp heq (some (i, σ1 i))
    rw [hΦ_mem, hΦ_mem] at h
    have h1 : some (i, σ1 i) ∈ portSet σ1 := by simp [portSet]
    have h2 : some (i, σ1 i) ∈ portSet σ2 := by
      by_cases hQ : some (i, σ1 i) ∈ Q
      · by_contra hn; exact ((h.mpr ⟨fun h' => absurd h' hn, fun h' => absurd hQ h'⟩).mp h1) hQ
      · exact (h.mp ⟨fun _ => hQ, fun _ => h1⟩).mpr hQ
    have h2' : σ2 i = σ1 i := by simpa [portSet] using h2
    exact h2'.symm
  have hreads_port : ∀ C σ, reads C σ → ∀ q : Port, q ∈ portSet σ ↔ p q ∈ C := by
    intro C σ hr q
    cases q with
    | none => simpa [portSet] using hr.2.symm
    | some ij => simpa [portSet] using (hr.1 ij.1 ij.2).symm
  let ΦF : Finset (Finset Port) := FZ.image Φ
  have hFZ_ne : FZ.Nonempty := by
    obtain ⟨C, hsel, hCD⟩ := hZ
    obtain ⟨σ, hread⟩ := hread_ex C hsel
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hsel, hCD, hread⟩⟩
  have hΦF_ne : ΦF.Nonempty := hFZ_ne.image Φ
  have hΦF_inter : ∀ X ∈ ΦF, ∀ Y ∈ ΦF, X ∩ Y ∈ ΦF := by
    intro X hX Y hY
    obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨C1, hsel1, hD1, hr1⟩ := (Finset.mem_filter.mp hσ1).2
    obtain ⟨C2, hsel2, hD2, hr2⟩ := (Finset.mem_filter.mp hσ2).2
    obtain ⟨hsel_m, hDm, _, _⟩ := hmix C1 C2 hsel1 hD1 hsel2 hD2
    obtain ⟨σm, hrm⟩ := hread_ex _ hsel_m
    have hσm_mem : σm ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hsel_m, hDm, hrm⟩
    have hΦm : Φ σm = Φ σ1 ∩ Φ σ2 := by
      ext q
      rw [Finset.mem_inter, hΦ_mem, hΦ_mem, hΦ_mem,
        hreads_port _ _ hrm q, hreads_port _ _ hr1 q, hreads_port _ _ hr2 q]
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hS : p q ∈ S <;> by_cases h1 : p q ∈ C1 <;> by_cases h2 : p q ∈ C2 <;>
        simp [hS, h1, h2]
    rw [← hΦm]
    exact Finset.mem_image_of_mem Φ hσm_mem
  have hΦF_union : ∀ X ∈ ΦF, ∀ Y ∈ ΦF, X ∪ Y ∈ ΦF := by
    intro X hX Y hY
    obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σ2, hσ2, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨C1, hsel1, hD1, hr1⟩ := (Finset.mem_filter.mp hσ1).2
    obtain ⟨C2, hsel2, hD2, hr2⟩ := (Finset.mem_filter.mp hσ2).2
    obtain ⟨_, _, hsel_j, hDj⟩ := hmix C1 C2 hsel1 hD1 hsel2 hD2
    obtain ⟨σj, hrj⟩ := hread_ex _ hsel_j
    have hσj_mem : σj ∈ FZ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hsel_j, hDj, hrj⟩
    have hΦj : Φ σj = Φ σ1 ∪ Φ σ2 := by
      ext q
      rw [Finset.mem_union, hΦ_mem, hΦ_mem, hΦ_mem,
        hreads_port _ _ hrj q, hreads_port _ _ hr1 q, hreads_port _ _ hr2 q]
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hS : p q ∈ S <;> by_cases h1 : p q ∈ C1 <;> by_cases h2 : p q ∈ C2 <;>
        simp [hS, h1, h2]
    rw [← hΦj]
    exact Finset.mem_image_of_mem Φ hσj_mem
  -- Step 3: Minimum `σ0` and maximum `σ1` in `FZ` under `Φ`
  obtain ⟨X0, hX0, hX0min⟩ := ΦF.exists_min_image Finset.card hΦF_ne
  obtain ⟨X1, hX1, hX1max⟩ := ΦF.exists_max_image Finset.card hΦF_ne
  obtain ⟨σ0, hσ0, rfl⟩ := Finset.mem_image.mp hX0
  obtain ⟨σ1, hσ1, rfl⟩ := Finset.mem_image.mp hX1
  have hbot : ∀ σ ∈ FZ, Φ σ0 ⊆ Φ σ := by
    intro σ hσ
    have hinter := hΦF_inter _ (Finset.mem_image_of_mem Φ hσ0) _ (Finset.mem_image_of_mem Φ hσ)
    have heq : Φ σ0 ∩ Φ σ = Φ σ0 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (hX0min _ hinter)
    rw [← heq]; exact Finset.inter_subset_right
  have htop : ∀ σ ∈ FZ, Φ σ ⊆ Φ σ1 := by
    intro σ hσ
    have hunion := hΦF_union _ (Finset.mem_image_of_mem Φ hσ1) _ (Finset.mem_image_of_mem Φ hσ)
    have heq : Φ σ1 = Φ σ1 ∪ Φ σ :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (hX1max _ hunion)
    rw [heq]; exact Finset.subset_union_right
  -- Helper: consequences of `Φ σ ⊆ Φ ρ`
  have hle_props : ∀ σ ρ : Equiv.Perm (Fin n), Φ σ ⊆ Φ ρ →
      (∀ i, σ i ≠ ρ i → A i (σ i) = true ∧ A i (ρ i) = false) := by
    intro σ ρ hsub i hne
    have h1 : A i (σ i) = true := by
      by_contra h
      have hnQ : some (i, σ i) ∉ Q := by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hS; exact h (by simp [A, hS])
      have hmem1 : some (i, σ i) ∈ Φ σ := (hΦ_mem σ _).mpr ⟨fun _ => hnQ, fun _ => by simp [portSet]⟩
      have hmem2 := (hΦ_mem ρ _).mp (hsub hmem1)
      have heq : ρ i = σ i := by simpa [portSet] using hmem2.mpr hnQ
      exact hne heq.symm
    have h2 : A i (ρ i) = false := by
      by_contra h
      have htrue : A i (ρ i) = true := Bool.eq_true_of_not_eq_false h
      have hQ : some (i, ρ i) ∈ Q := by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [A] using htrue
      have hnot2 : some (i, ρ i) ∉ Φ ρ := by
        rw [hΦ_mem]; intro hiff; exact hiff.mp (by simp [portSet]) hQ
      have hnot1 : some (i, ρ i) ∉ Φ σ := fun h1 => hnot2 (hsub h1)
      rw [hΦ_mem] at hnot1
      have hmem1 : some (i, ρ i) ∈ portSet σ := by
        by_contra hnm; exact hnot1 ⟨fun h => absurd h hnm, fun h => absurd hQ h⟩
      have heq : σ i = ρ i := by simpa [portSet] using hmem1
      exact hne heq
    exact ⟨h1, h2⟩
  -- Step 4: Moved rows `v = (σ0⁻¹ * σ1).support.card` and hit difference
  let τ : Equiv.Perm (Fin n) := σ0⁻¹ * σ1
  let v : ℕ := τ.support.card
  have hτ_supp : ∀ i : Fin n, i ∈ τ.support ↔ σ0 i ≠ σ1 i := by
    intro i
    rw [Equiv.Perm.mem_support]
    simp only [τ, Equiv.Perm.mul_apply, ne_eq]
    constructor
    · intro h heq; apply h; rw [← heq]; exact σ0.symm_apply_apply i
    · intro h heq; apply h; calc σ0 i = σ0 (σ0⁻¹ (σ1 i)) := by rw [heq]
        _ = σ1 i := σ0.apply_symm_apply (σ1 i)
  have hhits_eq : v + n = boardHits A σ0 + boardHits (fun i j => !(A i j)) σ1 := by
    have h01 : Φ σ0 ⊆ Φ σ1 := hbot σ1 hσ1
    have hsub : Finset.univ.filter (fun i : Fin n => A i (σ1 i) = true) ⊆
        Finset.univ.filter (fun i : Fin n => A i (σ0 i) = true) := by
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases heq : σ0 i = σ1 i
      · rwa [heq]
      · exact (hle_props σ0 σ1 h01 i heq).1
    have hsdiff : (Finset.univ.filter (fun i : Fin n => A i (σ0 i) = true)) \
        (Finset.univ.filter (fun i : Fin n => A i (σ1 i) = true)) = τ.support := by
      ext i
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, hτ_supp]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hA0, hA1⟩ heq; rw [heq] at hA0; exact hA1 hA0
      · intro hne
        obtain ⟨hA0, hA1⟩ := hle_props σ0 σ1 h01 i hne
        exact ⟨hA0, by simp [hA1]⟩
    have hcard_diff : boardHits A σ0 = boardHits A σ1 + v := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [hsdiff] at h1
      dsimp only [boardHits, v]
      omega
    have hcomp : boardHits A σ1 + boardHits (fun i j => !(A i j)) σ1 = n := by
      have hfilt : Finset.univ.filter (fun i : Fin n => (!A i (σ1 i)) = true) =
          Finset.univ.filter (fun i : Fin n => ¬ A i (σ1 i) = true) := by
        ext i; cases A i (σ1 i) <;> simp
      dsimp only [boardHits]
      rw [hfilt]
      simpa [Fintype.card_fin] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => A i (σ1 i) = true)
    omega
  -- Step 5: Map `FZ` injectively into a signed lattice of subsets of `τ.cycleFactorsFinset`
  have hchoice : ∀ σ ∈ FZ, ∀ i : Fin n, (σ0⁻¹ * σ) i = i ∨ (σ0⁻¹ * σ) i = τ i := by
    intro σ hσ i
    by_cases h : σ i = σ0 i
    · left; simp [Equiv.Perm.mul_apply, h]
    · right
      have hA_false := (hle_props σ0 σ (hbot σ hσ) i (Ne.symm h)).2
      have hσ1_eq : σ i = σ1 i := by
        by_contra hne
        have hA_true := (hle_props σ σ1 (htop σ hσ) i hne).1
        rw [hA_false] at hA_true; exact Bool.false_ne_true hA_true
      simp [τ, Equiv.Perm.mul_apply, hσ1_eq]
  let O_cyc := τ.cycleFactorsFinset
  let toL (σ : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) := (σ0⁻¹ * σ).cycleFactorsFinset
  let L := FZ.image toL
  have htoL_mem : ∀ σ ∈ FZ, ∀ c ∈ O_cyc, ∀ i ∈ c.support,
      c ∈ toL σ ↔ some (i, σ1 i) ∈ Φ σ := by
    intro σ hσ c hc i hi
    have hci_τ : i ∈ τ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc hi
    have hne01 : σ0 i ≠ σ1 i := (hτ_supp i).mp hci_τ
    have hA1 : A i (σ1 i) = false := (hle_props σ0 σ1 (hbot σ1 hσ1) i hne01).2
    have hnQ : some (i, σ1 i) ∉ Q := by
      simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hS; have : A i (σ1 i) = true := by simp [A, hS]
      rw [hA1] at this; exact Bool.false_ne_true this
    have hΦ_iff : some (i, σ1 i) ∈ Φ σ ↔ σ i = σ1 i := by
      rw [hΦ_mem]
      simp [portSet, hnQ]
    rw [hΦ_iff]
    constructor
    · intro hcσ
      have h1 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcσ).2 i hi
      have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 i hi
      have h3 : (σ0⁻¹ * σ) i = τ i := h1.symm.trans h2
      simp only [τ, Equiv.Perm.mul_apply] at h3
      exact σ0⁻¹.injective h3
    · intro heq
      apply mem_cf (σ0⁻¹ * σ) τ (hchoice σ hσ) c hc i hi
      simp [τ, Equiv.Perm.mul_apply, heq]
  have htoL_inj : Set.InjOn toL (FZ : Set (Equiv.Perm (Fin n))) := by
    intro σa hσa σb hσb heq
    have hσa' : σa ∈ FZ := hσa
    have hσb' : σb ∈ FZ := hσb
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ τ.support
    · let c := τ.cycleOf i
      have hc : c ∈ O_cyc := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hi
      have hic : i ∈ c.support := Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.refl _ _, hi⟩
      have hiff : c ∈ toL σa ↔ c ∈ toL σb := by rw [heq]
      have ha := htoL_mem σa hσa' c hc i hic
      have hb := htoL_mem σb hσb' c hc i hic
      have hσa_ch := hchoice σa hσa' i
      have hσb_ch := hchoice σb hσb' i
      have ha' : c ∈ toL σa ↔ σa i = σ1 i := by
        rw [ha, hΦ_mem]
        have hne01 := (hτ_supp i).mp hi
        have hA1 := (hle_props σ0 σ1 (hbot σ1 hσ1) i hne01).2
        have hnQ : some (i, σ1 i) ∉ Q := by
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hS; have : A i (σ1 i) = true := by simp [A, hS]
          rw [hA1] at this; exact Bool.false_ne_true this
        simp [portSet, hnQ]
      have hb' : c ∈ toL σb ↔ σb i = σ1 i := by
        rw [hb, hΦ_mem]
        have hne01 := (hτ_supp i).mp hi
        have hA1 := (hle_props σ0 σ1 (hbot σ1 hσ1) i hne01).2
        have hnQ : some (i, σ1 i) ∉ Q := by
          simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
          intro hS; have : A i (σ1 i) = true := by simp [A, hS]
          rw [hA1] at this; exact Bool.false_ne_true this
        simp [portSet, hnQ]
      by_cases h1 : σa i = σ1 i
      · exact h1.trans (hb'.mp (hiff.mp (ha'.mpr h1))).symm
      · have h2 : σb i ≠ σ1 i := fun h => h1 (ha'.mp (hiff.mpr (hb'.mpr h)))
        have ha0 : σa i = σ0 i := by
          rcases hσa_ch with h | h
          · exact σ0⁻¹.injective (by simpa [Equiv.Perm.mul_apply] using h)
          · exact absurd (σ0⁻¹.injective (by simpa [τ, Equiv.Perm.mul_apply] using h)) h1
        have hb0 : σb i = σ0 i := by
          rcases hσb_ch with h | h
          · exact σ0⁻¹.injective (by simpa [Equiv.Perm.mul_apply] using h)
          · exact absurd (σ0⁻¹.injective (by simpa [τ, Equiv.Perm.mul_apply] using h)) h2
        exact ha0.trans hb0.symm
    · have h01 : σ0 i = σ1 i := by by_contra h; exact hi ((hτ_supp i).mpr h)
      have ha0 : σa i = σ0 i := by
        rcases hchoice σa hσa' i with h | h
        · exact σ0⁻¹.injective (by simpa [Equiv.Perm.mul_apply] using h)
        · exact (σ0⁻¹.injective (by simpa [τ, Equiv.Perm.mul_apply] using h)).trans h01.symm
      have hb0 : σb i = σ0 i := by
        rcases hchoice σb hσb' i with h | h
        · exact σ0⁻¹.injective (by simpa [Equiv.Perm.mul_apply] using h)
        · exact (σ0⁻¹.injective (by simpa [τ, Equiv.Perm.mul_apply] using h)).trans h01.symm
      exact ha0.trans hb0.symm
  have hLsub : ∀ X ∈ L, X ⊆ O_cyc := by
    intro X hX
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hX
    exact cf_sub (σ0⁻¹ * σ) τ (hchoice σ hσ)
  have hLbot : ∅ ∈ L := by
    have : toL σ0 = ∅ := by simp [toL]
    rw [← this]; exact Finset.mem_image_of_mem toL hσ0
  have hLtop : O_cyc ∈ L := Finset.mem_image_of_mem toL hσ1
  have hLinter : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L := by
    intro X hX Y hY
    obtain ⟨σa, hσa, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σb, hσb, rfl⟩ := Finset.mem_image.mp hY
    have hinter := hΦF_inter _ (Finset.mem_image_of_mem Φ hσa) _ (Finset.mem_image_of_mem Φ hσb)
    obtain ⟨σm, hσm, hΦm⟩ := Finset.mem_image.mp hinter
    have heq : toL σm = toL σa ∩ toL σb := by
      ext c
      by_cases hc : c ∈ O_cyc
      · obtain ⟨i, hi_ne, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have hi : i ∈ c.support := Equiv.Perm.mem_support.mpr hi_ne
        rw [Finset.mem_inter, htoL_mem σm hσm c hc i hi, htoL_mem σa hσa c hc i hi,
          htoL_mem σb hσb c hc i hi, hΦm, Finset.mem_inter]
      · constructor
        · intro h; exact absurd (cf_sub _ _ (hchoice σm hσm) h) hc
        · intro h; exact absurd (cf_sub _ _ (hchoice σa hσa) (Finset.mem_inter.mp h).1) hc
    rw [← heq]; exact Finset.mem_image_of_mem toL hσm
  have hLunion : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L := by
    intro X hX Y hY
    obtain ⟨σa, hσa, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σb, hσb, rfl⟩ := Finset.mem_image.mp hY
    have hunion := hΦF_union _ (Finset.mem_image_of_mem Φ hσa) _ (Finset.mem_image_of_mem Φ hσb)
    obtain ⟨σj, hσj, hΦj⟩ := Finset.mem_image.mp hunion
    have heq : toL σj = toL σa ∪ toL σb := by
      ext c
      by_cases hc : c ∈ O_cyc
      · obtain ⟨i, hi_ne, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have hi : i ∈ c.support := Equiv.Perm.mem_support.mpr hi_ne
        rw [Finset.mem_union, htoL_mem σj hσj c hc i hi, htoL_mem σa hσa c hc i hi,
          htoL_mem σb hσb c hc i hi, hΦj, Finset.mem_union]
      · constructor
        · intro h; exact absurd (cf_sub _ _ (hchoice σj hσj) h) hc
        · rintro h
          rcases Finset.mem_union.mp h with h1 | h2
          · exact absurd (cf_sub _ _ (hchoice σa hσa) h1) hc
          · exact absurd (cf_sub _ _ (hchoice σb hσb) h2) hc
    rw [← heq]; exact Finset.mem_image_of_mem toL hσj
  -- Monotonicity of odd-cycle parity on `L`
  let isOdd (c : Equiv.Perm (Fin n)) : Bool := decide (Equiv.Perm.sign c = -1)
  have hmono : ∀ X ∈ L, ∀ Y ∈ L, X ⊆ Y →
      (X.filter (fun c => isOdd c = true)).card % 2 ≤
      (Y.filter (fun c => isOdd c = true)).card % 2 := by
    intro X hX Y hY hXY
    obtain ⟨σa, hσa, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σb, hσb, rfl⟩ := Finset.mem_image.mp hY
    -- First show `Φ σa ⊆ Φ σb` using `toL σm = toL σa ∩ toL σb = toL σa`
    have hinter := hΦF_inter _ (Finset.mem_image_of_mem Φ hσa) _ (Finset.mem_image_of_mem Φ hσb)
    obtain ⟨σm, hσm, hΦm⟩ := Finset.mem_image.mp hinter
    have htoLm : toL σm = toL σa := by
      ext c
      by_cases hc : c ∈ O_cyc
      · obtain ⟨i, hi_ne, _⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
        have hi : i ∈ c.support := Equiv.Perm.mem_support.mpr hi_ne
        rw [htoL_mem σm hσm c hc i hi, hΦm, Finset.mem_inter, ← htoL_mem σa hσa c hc i hi,
          ← htoL_mem σb hσb c hc i hi]
        exact ⟨fun h => h.1, fun h => ⟨h, hXY h⟩⟩
      · constructor
        · intro h; exact absurd (cf_sub _ _ (hchoice σm hσm) h) hc
        · intro h; exact absurd (cf_sub _ _ (hchoice σa hσa) h) hc
    have hσma : σm = σa := htoL_inj hσm hσa htoLm
    have hΦsub : Φ σa ⊆ Φ σb := by
      rw [← hσma, hΦm]; exact Finset.inter_subset_right
    -- Check `none` bit in `Φ σ0 ⊆ Φ σa ⊆ Φ σb`
    have hsign_eq : ∀ σ : Equiv.Perm (Fin n),
        Equiv.Perm.sign σ = Equiv.Perm.sign σ0 * (-1) ^ ((toL σ).filter (fun c => isOdd c = true)).card := by
      intro σ
      have hmul : σ = σ0 * (σ0⁻¹ * σ) := by simp
      conv_lhs => rw [hmul]
      rw [map_mul, sign_prod (σ0⁻¹ * σ)]
      congr 2
    have hpar_iff : ∀ σ,
        ((toL σ).filter (fun c => isOdd c = true)).card % 2 = 1 ↔
          Equiv.Perm.sign σ ≠ Equiv.Perm.sign σ0 := by
      intro σ
      rw [hsign_eq σ]
      have hne1 : (-1 : ℤˣ) ≠ 1 := by decide
      rw [← neg_one_pow_eq_neg_one_iff]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ ((toL σ).filter (fun c => isOdd c = true)).card) with h | h
      · rw [h, mul_one]; simp [hne1.symm]
      · rw [h]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h0 | h0 <;> simp [h0]
    have h0a := hbot σa hσa
    by_cases ha1 : ((toL σa).filter (fun c => isOdd c = true)).card % 2 = 1
    · have hnea : Equiv.Perm.sign σa ≠ Equiv.Perm.sign σ0 := (hpar_iff σa).mp ha1
      -- Show `Equiv.Perm.sign σb ≠ Equiv.Perm.sign σ0` using `Φ σ0 ⊆ Φ σa ⊆ Φ σb` at `none`
      have hneb : Equiv.Perm.sign σb ≠ Equiv.Perm.sign σ0 := by
        intro heq
        have hnone0a : none ∈ Φ σ0 → none ∈ Φ σa := fun h => h0a h
        have hnoneab : none ∈ Φ σa → none ∈ Φ σb := fun h => hΦsub h
        rw [hΦ_mem, hΦ_mem] at hnone0a hnoneab
        simp only [portSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnone0a hnoneab
        have hne1 : (1 : ℤˣ) ≠ -1 := by decide
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ0) with h0 | h0 <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign σa) with ha | ha <;>
          by_cases hQ : none ∈ Q <;>
          simp only [heq, h0, ha, hQ, hne1, not_true_eq_false, not_false_eq_true, iff_true, iff_false] at hnea hnone0a hnoneab
        all_goals first | exact hnea rfl | exact hnone0a trivial | exact hnoneab trivial
      have hb1 : ((toL σb).filter (fun c => isOdd c = true)).card % 2 = 1 := (hpar_iff σb).mpr hneb
      omega
    · have ha0 : ((toL σa).filter (fun c => isOdd c = true)).card % 2 = 0 := by
        have := Nat.mod_lt ((toL σa).filter (fun c => isOdd c = true)).card (by norm_num : 0 < 2)
        omega
      omega
  -- Apply `signed_lattice_card_bound`!
  have hsz2 : ∀ c ∈ O_cyc, 2 ≤ c.support.card := by
    intro c hc
    exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
  have hsz3 : ∀ c ∈ O_cyc, isOdd c = false → 3 ≤ c.support.card := by
    intro c hc hfalse
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hge2 := hcyc.two_le_card_support
    have hsign := hcyc.sign
    have hne : Equiv.Perm.sign c ≠ -1 := by
      intro h; simp [isOdd, h] at hfalse
    rcases Nat.even_or_odd c.support.card with hev | hodd
    · exfalso; apply hne
      rw [hsign, hev.neg_one_pow]
    · obtain ⟨k, hk⟩ := hodd
      omega
  have hOsum : O_cyc.sum (fun c => c.support.card) = v := by
    have h := Equiv.Perm.sum_cycleType τ
    rw [Equiv.Perm.cycleType_def] at h
    simpa [O_cyc, v, Finset.sum_map, Function.comp] using h
  have hLbound := signed_lattice_card_bound O_cyc (fun c => c.support.card) isOdd
    hsz2 hsz3 L hLsub hLbot hLtop hLinter hLunion hmono
  have hcard_eq : L.card = FZ.card := Finset.card_image_of_injOn htoL_inj
  rw [hcard_eq, hOsum] at hLbound
  exact ⟨σ0, hσ0, σ1, hσ1, v, hhits_eq, hLbound⟩

end PEqualNP.Outside.L_pcx_576

theorem PEqualNP.Outside.L_pcx_576 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n N : Nat, 2 ≤ n →
  let V := Fin n
  let Port := Option (V × V)
  ∀ (G : Finset (Fin N × Fin N)) (w : Fin N → Nat) (p : Port → Fin N)
    (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
    (∀ C, sel C → ∃ σ, reads C σ) →
    let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
    let μ := fun (σ : Equiv.Perm V) => (pats.filter (fun Z =>
      ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card
    ∀ b : Nat, (∀ σ, μ σ ≤ b) → ∀ s : ℝ, 1 < s →
      let a := (2 : ℝ)^(s/3)
      ((Finset.univ.sum μ : Nat) : ℝ)^s ≤ (pats.card : ℝ)^(s-1) *
        (b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) *
        a * ((a + a⁻¹)/2)^n := by
  classical
  intro n N hn
  dsimp only
  intro G w p D S I O hbip hread_ex b hb s hs
  let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel := fun (C : Finset (Fin N)) =>
    cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
  let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
    (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
  let pats := D.powerset.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z)
  let μ := fun (σ : Equiv.Perm (Fin n)) => (pats.filter (fun Z =>
    ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card
  let a : ℝ := (2 : ℝ) ^ (s / 3)
  have ha_gt1 : 1 < a := by
    dsimp only [a]
    exact Real.one_lt_rpow (by norm_num) (by linarith)
  have ha_pos : 0 < a := by linarith
  have hs_pos : 0 < s := by linarith
  have hs1_pos : 0 < s - 1 := by linarith
  -- Edge cases: `pats.card = 0` or `b = 0`
  by_cases hzero : Finset.univ.sum μ = 0
  · have hLHS : ((Finset.univ.sum μ : ℕ) : ℝ) ^ s = 0 := by
      rw [hzero, Nat.cast_zero, Real.zero_rpow (ne_of_gt hs_pos)]
    have hRHS_nn : 0 ≤ (pats.card : ℝ) ^ (s - 1) * (b : ℝ) * (n.factorial : ℝ) * 81 *
        Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by
      positivity
    have h0 : ((Finset.univ.sum μ : ℕ) : ℝ) ^ s ≤
        (pats.card : ℝ) ^ (s - 1) * (b : ℝ) * (n.factorial : ℝ) * 81 *
          Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by
      rw [hLHS]; exact hRHS_nn
    convert h0
  -- Main case: `∑ μ > 0`
  let FZ (Z : Finset (Fin N)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)
  let A : Fin n → Fin n → Bool := fun i j => decide (p (some (i, j)) ∈ S)
  let A' : Fin n → Fin n → Bool := fun i j => !(A i j)
  -- Double counting: `∑ σ, μ σ = ∑ Z ∈ pats, (FZ Z).card`
  have hdouble : Finset.univ.sum μ = ∑ Z ∈ pats, (FZ Z).card := by
    simp_rw [μ, FZ, Finset.card_filter]
    rw [Finset.sum_comm]
  -- Extract endpoints `(σ0 Z, σ1 Z, v Z)` for every `Z ∈ pats`
  have hread_ex' : ∀ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
       (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
       I ⊆ C ∧ Disjoint O C) →
      ∃ σ : Equiv.Perm (Fin n),
        (∀ i j, p (some (i, j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1) := by
    intro C hC; convert hread_ex C hC
  have hex : ∀ Z ∈ pats, ∃ σ0 ∈ FZ Z, ∃ σ1 ∈ FZ Z, ∃ v : ℕ,
      v + n = PEqualNP.Outside.L_pcx_576.boardHits A σ0 +
        PEqualNP.Outside.L_pcx_576.boardHits A' σ1 ∧
      (FZ Z).card ^ 3 ≤ 2 ^ (v + 1) := by
    intro Z hZ
    have hZex := (Finset.mem_filter.mp hZ).2
    convert PEqualNP.Outside.L_pcx_576.fiber_summary n N G w p D S I O hbip hread_ex' Z hZex
  -- Define total functions `σ0, σ1, v` on `pats` via `Classical.choose`
  let σ0 : Finset (Fin N) → Equiv.Perm (Fin n) := fun Z =>
    if hZ : Z ∈ pats then (hex Z hZ).choose else 1
  let σ1 : Finset (Fin N) → Equiv.Perm (Fin n) := fun Z =>
    if hZ : Z ∈ pats then (hex Z hZ).choose_spec.2.choose else 1
  let v : Finset (Fin N) → ℕ := fun Z =>
    if hZ : Z ∈ pats then (hex Z hZ).choose_spec.2.choose_spec.2.choose else 0
  have hσ0_mem : ∀ Z ∈ pats, σ0 Z ∈ FZ Z := fun Z hZ => by
    simp only [σ0, hZ, ↓reduceDIte]; exact (hex Z hZ).choose_spec.1
  have hσ1_mem : ∀ Z ∈ pats, σ1 Z ∈ FZ Z := fun Z hZ => by
    simp only [σ1, hZ, ↓reduceDIte]; exact (hex Z hZ).choose_spec.2.choose_spec.1
  have hv_hits : ∀ Z ∈ pats, v Z + n =
      PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) +
      PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) := fun Z hZ => by
    simp only [σ0, σ1, v, hZ, ↓reduceDIte]
    exact (hex Z hZ).choose_spec.2.choose_spec.2.choose_spec.1
  have hv_card : ∀ Z ∈ pats, (FZ Z).card ^ 3 ≤ 2 ^ (v Z + 1) := fun Z hZ => by
    simp only [v, hZ, ↓reduceDIte]
    exact (hex Z hZ).choose_spec.2.choose_spec.2.choose_spec.2
  -- Step 1: Hölder across patterns
  have hholder : ((Finset.univ.sum μ : ℕ) : ℝ) ^ s ≤
      (pats.card : ℝ) ^ (s - 1) * ∑ Z ∈ pats, ((FZ Z).card : ℝ) ^ s := by
    rw [hdouble, Nat.cast_sum]
    exact PEqualNP.Outside.L_pcx_576.sum_rpow_le pats (fun Z => ((FZ Z).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) hs
  -- Step 2: Bound `((FZ Z).card : ℝ) ^ s ≤ a * a^(-n) * a^(h_+ (σ0 Z)) * a^(h_- (σ1 Z))`
  have hterm : ∀ Z ∈ pats, ((FZ Z).card : ℝ) ^ s ≤
      a * a⁻¹ ^ n *
      (a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
       a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z)) := by
    intro Z hZ
    have hc3 : ((FZ Z).card : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (v Z + 1) := by
      exact_mod_cast hv_card Z hZ
    have hc_le : ((FZ Z).card : ℝ) ≤ (2 : ℝ) ^ (((v Z + 1 : ℕ) : ℝ) / 3) := by
      have h1 := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) 3) hc3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast ((FZ Z).card : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)] at h1
      norm_num at h1
      simpa [div_eq_mul_inv] using h1
    have hcs : ((FZ Z).card : ℝ) ^ s ≤ a ^ (v Z + 1) := by
      calc ((FZ Z).card : ℝ) ^ s
          ≤ ((2 : ℝ) ^ (((v Z + 1 : ℕ) : ℝ) / 3)) ^ s :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hc_le (le_of_lt hs_pos)
        _ = (2 : ℝ) ^ ((((v Z + 1 : ℕ) : ℝ) / 3) * s) :=
            (Real.rpow_mul (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ ((s / 3) * ((v Z + 1 : ℕ) : ℝ)) := by congr 1; ring
        _ = ((2 : ℝ) ^ (s / 3)) ^ ((v Z + 1 : ℕ) : ℝ) := Real.rpow_mul (by norm_num) _ _
        _ = a ^ (v Z + 1) := Real.rpow_natCast a (v Z + 1)
    refine hcs.trans_eq ?_
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have hhits := hv_hits Z hZ
    have hpow_hits : a ^ (v Z + n) =
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) := by
      rw [hhits, pow_add]
    calc a ^ (v Z + 1)
        = a * a ^ (v Z) := by rw [pow_succ, mul_comm]
      _ = a * (a⁻¹ ^ n * (a ^ (v Z) * a ^ n)) := by
          rw [← mul_assoc (a⁻¹ ^ n), mul_comm (a⁻¹ ^ n), mul_assoc, ← mul_pow,
            inv_mul_cancel₀ ha_ne, one_pow, mul_one]
      _ = a * a⁻¹ ^ n * (a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
          a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z)) := by
          rw [← pow_add, hpow_hits, mul_assoc]
  -- Step 3: Cauchy-Schwarz on the two endpoint sums
  have hcauchy : ∑ Z ∈ pats,
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) ≤
      Real.sqrt ((∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z)) *
        (∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z))) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq pats
      (fun Z => a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z))
      (fun Z => a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z))
    have hpow_swap : ∀ (m : ℕ), (a ^ m) ^ 2 = (a ^ 2) ^ m := fun m => by
      rw [← pow_mul, ← pow_mul, mul_comm]
    simp_rw [hpow_swap] at hcs
    have hsum_nn : 0 ≤ ∑ Z ∈ pats,
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
        a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) :=
      Finset.sum_nonneg fun _ _ => by positivity
    rw [← Real.sqrt_sq hsum_nn]
    exact Real.sqrt_le_sqrt hcs
  -- Step 4: Cap each endpoint multiplicity by `b`
  have hb' : ∀ σ : Equiv.Perm (Fin n),
      (pats.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card ≤ b := by
    intro σ; convert hb σ
  have hcap0 : ∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) ≤
      (b : ℝ) * ∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := σ0) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    have hconst : ∑ Z ∈ pats.filter (fun Z => σ0 Z = σ),
        (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) =
        ((pats.filter (fun Z => σ0 Z = σ)).card : ℝ) *
          (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ := by
      rw [Finset.sum_congr rfl (fun Z hZ => by rw [(Finset.mem_filter.mp hZ).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : pats.filter (fun Z => σ0 Z = σ) ⊆
        pats.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) := by
      intro Z hZ
      have ⟨hZp, hEq⟩ := Finset.mem_filter.mp hZ
      have hmem := hσ0_mem Z hZp
      rw [hEq] at hmem
      exact Finset.mem_filter.mpr ⟨hZp, (Finset.mem_filter.mp hmem).2⟩
    have hcard_le : (pats.filter (fun Z => σ0 Z = σ)).card ≤ b :=
      (Finset.card_le_card hsub).trans (hb' σ)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  have hcap1 : ∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) ≤
      (b : ℝ) * ∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := σ1) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    have hconst : ∑ Z ∈ pats.filter (fun Z => σ1 Z = σ),
        (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) =
        ((pats.filter (fun Z => σ1 Z = σ)).card : ℝ) *
          (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ := by
      rw [Finset.sum_congr rfl (fun Z hZ => by rw [(Finset.mem_filter.mp hZ).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : pats.filter (fun Z => σ1 Z = σ) ⊆
        pats.filter (fun Z => ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ) := by
      intro Z hZ
      have ⟨hZp, hEq⟩ := Finset.mem_filter.mp hZ
      have hmem := hσ1_mem Z hZp
      rw [hEq] at hmem
      exact Finset.mem_filter.mpr ⟨hZp, (Finset.mem_filter.mp hmem).2⟩
    have hcard_le : (pats.filter (fun Z => σ1 Z = σ)).card ≤ b :=
      (Finset.card_le_card hsub).trans (hb' σ)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
  -- Step 5: Complementary hit bound at `t = a^2 ≥ 1`
  have ha2_ge1 : (1 : ℝ) ≤ a ^ 2 := by nlinarith
  have hcomp := PEqualNP.Outside.L_pcx_576.complementary_hit_bound hn A ha2_ge1
  have hsqrt_cap : Real.sqrt ((∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z)) *
        (∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z))) ≤
      (b : ℝ) * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((a ^ 2 + 1) / 2) ^ n) := by
    have hmul := mul_le_mul hcap0 hcap1
      (Finset.sum_nonneg fun _ _ => by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
    have hrew : ((b : ℝ) * ∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ) *
        ((b : ℝ) * ∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ) =
        (b : ℝ) ^ 2 * ((∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ) *
          (∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ)) := by ring
    rw [hrew] at hmul
    calc Real.sqrt ((∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z)) *
            (∑ Z ∈ pats, (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z)))
        ≤ Real.sqrt ((b : ℝ) ^ 2 * ((∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ) *
            (∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ))) :=
          Real.sqrt_le_sqrt hmul
      _ = (b : ℝ) * Real.sqrt ((∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A σ) *
            (∑ σ : Equiv.Perm (Fin n), (a ^ 2) ^ PEqualNP.Outside.L_pcx_576.boardHits A' σ)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      _ ≤ (b : ℝ) * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((a ^ 2 + 1) / 2) ^ n) :=
          mul_le_mul_of_nonneg_left hcomp (Nat.cast_nonneg _)
  -- Step 6: Combine all bounds and rewrite `a⁻¹ ^ n * ((a^2 + 1) / 2)^n = ((a + a⁻¹) / 2)^n`
  have hsum_Z : ∑ Z ∈ pats, ((FZ Z).card : ℝ) ^ s ≤
      (b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by
    have h1 : ∑ Z ∈ pats, ((FZ Z).card : ℝ) ^ s ≤
        a * a⁻¹ ^ n * ∑ Z ∈ pats,
          a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
          a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have h2 : a * a⁻¹ ^ n * ∑ Z ∈ pats,
          a ^ PEqualNP.Outside.L_pcx_576.boardHits A (σ0 Z) *
          a ^ PEqualNP.Outside.L_pcx_576.boardHits A' (σ1 Z) ≤
        a * a⁻¹ ^ n * ((b : ℝ) * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((a ^ 2 + 1) / 2) ^ n)) :=
      mul_le_mul_of_nonneg_left (hcauchy.trans hsqrt_cap) (by positivity)
    have hsimp : a * a⁻¹ ^ n * ((b : ℝ) * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((a ^ 2 + 1) / 2) ^ n)) =
        (b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by
      have ha_ne : a ≠ 0 := ne_of_gt ha_pos
      have hpow_eq : a⁻¹ ^ n * ((a ^ 2 + 1) / 2) ^ n = ((a + a⁻¹) / 2) ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp
      calc a * a⁻¹ ^ n * ((b : ℝ) * (81 * Real.sqrt (n : ℝ) * (n.factorial : ℝ) * ((a ^ 2 + 1) / 2) ^ n))
          = (b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) * a * (a⁻¹ ^ n * ((a ^ 2 + 1) / 2) ^ n) := by ring
        _ = (b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by rw [hpow_eq]
    linarith
  have hfinal : ((Finset.univ.sum μ : ℕ) : ℝ) ^ s ≤
      (pats.card : ℝ) ^ (s - 1) * (b : ℝ) * (n.factorial : ℝ) * 81 *
        Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by
    calc ((Finset.univ.sum μ : ℕ) : ℝ) ^ s
        ≤ (pats.card : ℝ) ^ (s - 1) * ∑ Z ∈ pats, ((FZ Z).card : ℝ) ^ s := hholder
      _ ≤ (pats.card : ℝ) ^ (s - 1) *
          ((b : ℝ) * (n.factorial : ℝ) * 81 * Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n) :=
          mul_le_mul_of_nonneg_left hsum_Z (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (pats.card : ℝ) ^ (s - 1) * (b : ℝ) * (n.factorial : ℝ) * 81 *
          Real.sqrt (n : ℝ) * a * ((a + a⁻¹) / 2) ^ n := by ring
  convert hfinal
