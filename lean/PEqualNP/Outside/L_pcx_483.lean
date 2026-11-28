import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_483_aux

open Finset

lemma sum_mul_log_div_le {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (hT : T.Nonempty) (hf : ∀ x ∈ T, 0 < f x) :
    ∑ x ∈ T, f x * Real.log ((∑ y ∈ T, f y) / f x) ≤
      (∑ y ∈ T, f y) * Real.log (T.card : ℝ) := by
  set A := ∑ y ∈ T, f y
  have hA : 0 < A := sum_pos hf hT
  have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hT.card_pos
  have hpt : ∀ x ∈ T, f x * Real.log (A / f x) - f x * Real.log (T.card : ℝ) ≤
      A / (T.card : ℝ) - f x := by
    intro x hx
    have hfx := hf x hx
    have hpos : 0 < A / ((T.card : ℝ) * f x) := div_pos hA (mul_pos hTpos hfx)
    have hlog_eq : Real.log (A / ((T.card : ℝ) * f x)) =
        Real.log (A / f x) - Real.log (T.card : ℝ) := by
      rw [show A / ((T.card : ℝ) * f x) = (A / f x) / (T.card : ℝ) by ring]
      exact Real.log_div (div_pos hA hfx).ne' hTpos.ne'
    have hle := Real.log_le_sub_one_of_pos hpos
    rw [hlog_eq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hfx.le
    have hr : f x * (A / ((T.card : ℝ) * f x) - 1) = A / (T.card : ℝ) - f x := by
      field_simp [hfx.ne', hTpos.ne']
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul] at hsum
  have hcancel : (T.card : ℝ) * (A / (T.card : ℝ)) = A := mul_div_cancel₀ A hTpos.ne'
  rw [hcancel, sub_self] at hsum
  linarith

lemma chain_aux {X Y : Type*} [DecidableEq X] [DecidableEq Y] (m : ℕ) (Ω : Finset X)
    (f : X → Fin m → Y) (hinj : Set.InjOn f Ω) (B : X → Fin m → ℕ)
    (hB : ∀ x ∈ Ω, ∀ k : Fin m,
      ((Ω.filter (fun x' => ∀ l : Fin m, l < k → f x' l = f x l)).image
        (fun x' => f x' k)).card ≤ B x k) :
    ∀ d k, k + d = m → ∀ F ⊆ Ω, (∀ x ∈ F, ∀ y ∈ F, ∀ l : Fin m, l.val < k → f x l = f y l) →
      (F.card : ℝ) * Real.log F.card ≤
        ∑ x ∈ F, ∑ l ∈ univ.filter (fun l : Fin m => k ≤ l.val), Real.log (B x l) := by
  intro d
  induction d with
  | zero =>
    intro k hk F hF hagree
    have hc : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      apply hinj (hF hx) (hF hy)
      funext l
      exact hagree x hx y hy l (by omega)
    have : (F.card : ℝ) * Real.log F.card = 0 := by
      interval_cases h : F.card <;> simp
    rw [this]
    exact sum_nonneg fun x _ => sum_nonneg fun l _ => Real.log_natCast_nonneg _
  | succ d ih =>
    intro k hk F hF hagree
    rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp
    obtain ⟨x0, hx0⟩ := hFne
    let kk : Fin m := ⟨k, by omega⟩
    set Yset := F.image (fun x => f x kk) with hYset
    have hGsum : ∑ y ∈ Yset, ((F.filter (fun x => f x kk = y)).card : ℝ) = F.card := by
      have := card_eq_sum_card_image (fun x => f x kk) F
      exact_mod_cast this.symm
    have hGpos : ∀ y ∈ Yset, (0:ℝ) < (F.filter (fun x => f x kk = y)).card := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact Nat.cast_pos.2 (card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩)
    have hYne : Yset.Nonempty := ⟨_, mem_image_of_mem _ hx0⟩
    have hj := sum_mul_log_div_le Yset (fun y => ((F.filter (fun x => f x kk = y)).card : ℝ))
      hYne hGpos
    rw [hGsum] at hj
    have hIH : ∀ y ∈ Yset, ((F.filter (fun x => f x kk = y)).card : ℝ) *
        Real.log (F.filter (fun x => f x kk = y)).card ≤
        ∑ x ∈ F.filter (fun x => f x kk = y),
          ∑ l ∈ univ.filter (fun l : Fin m => k + 1 ≤ l.val), Real.log (B x l) := by
      intro y hy
      refine ih (k+1) (by omega) _ ((filter_subset _ _).trans hF) ?_
      intro x hx x' hx' l hl
      have hx1 := mem_filter.1 hx
      have hx1' := mem_filter.1 hx'
      by_cases hlk : l.val < k
      · exact hagree x hx1.1 x' hx1'.1 l hlk
      · have : l = kk := Fin.ext (by simp [kk]; omega)
        rw [this, hx1.2, hx1'.2]
    have hYB : ∀ x ∈ F, Yset.card ≤ B x kk := by
      intro x hx
      refine le_trans (card_le_card ?_) (hB x (hF hx) kk)
      intro y hy
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hy
      exact mem_image.2 ⟨x', mem_filter.2 ⟨hF hx', fun l hl =>
        hagree x' hx' x hx l (Fin.lt_def.mp hl)⟩, rfl⟩
    have hYlog : (F.card : ℝ) * Real.log Yset.card ≤ ∑ x ∈ F, Real.log (B x kk) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      exact Real.log_le_log (Nat.cast_pos.2 hYne.card_pos) (Nat.cast_le.2 (hYB x hx))
    have hsplit : (F.card : ℝ) * Real.log F.card =
        ∑ y ∈ Yset, (((F.filter (fun x => f x kk = y)).card : ℝ) *
          Real.log (F.filter (fun x => f x kk = y)).card +
          ((F.filter (fun x => f x kk = y)).card : ℝ) *
          Real.log ((F.card : ℝ) / (F.filter (fun x => f x kk = y)).card)) := by
      rw [← hGsum, sum_mul]
      refine sum_congr rfl fun y hy => ?_
      rw [hGsum, Real.log_div (Nat.cast_pos.2 (card_pos.2 ⟨x0, hx0⟩)).ne' (hGpos y hy).ne', ← mul_add]
      ring_nf
    have hfib : ∑ y ∈ Yset, ∑ x ∈ F.filter (fun x => f x kk = y),
          ∑ l ∈ univ.filter (fun l : Fin m => k + 1 ≤ l.val), Real.log (B x l) =
        ∑ x ∈ F, ∑ l ∈ univ.filter (fun l : Fin m => k + 1 ≤ l.val), Real.log (B x l) :=
      sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem _ hx) _
    have hins : univ.filter (fun l : Fin m => k ≤ l.val) =
        insert kk (univ.filter (fun l : Fin m => k + 1 ≤ l.val)) := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, kk, Fin.ext_iff]
      omega
    have hnot : kk ∉ univ.filter (fun l : Fin m => k + 1 ≤ l.val) := by
      simp [kk]
    rw [hsplit, sum_add_distrib]
    have e2 : ∑ x ∈ F, ∑ l ∈ univ.filter (fun l : Fin m => k ≤ l.val), Real.log (B x l) =
        ∑ x ∈ F, Real.log (B x kk) +
          ∑ x ∈ F, ∑ l ∈ univ.filter (fun l : Fin m => k + 1 ≤ l.val), Real.log (B x l) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [hins, sum_insert hnot]
    rw [e2]
    have := sum_le_sum hIH
    linarith

lemma chain {X Y : Type*} [DecidableEq X] [DecidableEq Y] (m : ℕ) (Ω : Finset X)
    (f : X → Fin m → Y) (hinj : Set.InjOn f Ω) (B : X → Fin m → ℕ)
    (hB : ∀ x ∈ Ω, ∀ k : Fin m,
      ((Ω.filter (fun x' => ∀ l : Fin m, l < k → f x' l = f x l)).image
        (fun x' => f x' k)).card ≤ B x k) :
    (Ω.card : ℝ) * Real.log Ω.card ≤ ∑ x ∈ Ω, ∑ l : Fin m, Real.log (B x l) := by
  have := chain_aux m Ω f hinj B hB m 0 (by omega) Ω subset_rfl (by intro x _ y _ l hl; omega)
  simpa using this

lemma card_mulLeft (n : ℕ) (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (π : Equiv.Perm (Fin n)) :
    (univ.filter (fun τ => Q (π * τ))).card = (univ.filter Q).card := by
  rw [card_filter, card_filter]
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun τ => if Q τ then 1 else 0)

lemma symm_swap_mul {n : ℕ} (a b x : Fin n) (τ : Equiv.Perm (Fin n)) :
    (Equiv.swap a b * τ).symm x = τ.symm (Equiv.swap a b x) := by
  simp [Equiv.Perm.mul_def, Equiv.symm_trans_apply]

lemma cardN (n : ℕ) (i p : Fin n) :
    (univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i = p)).card = (n-1).factorial := by
  have hconst : ∀ i', (univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i' = p)).card =
      (univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i = p)).card := by
    intro i'
    rw [← card_mulLeft n (fun τ => τ.symm i = p) (Equiv.swap i i')]
    congr 1; ext τ; simp [symm_swap_mul]
  have hsum : ∑ i' : Fin n, (univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i' = p)).card
      = n.factorial := by
    have := card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin n) => τ p)
      (s := univ) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin] at this
    rw [this]; refine sum_congr rfl fun i' _ => ?_
    congr 1; ext τ; simp only [mem_filter, mem_univ, true_and]
    rw [Equiv.symm_apply_eq]; exact eq_comm
  rw [sum_congr rfl (fun i' _ => hconst i'), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have hn : 0 < n := Fin.pos i
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [Nat.factorial_succ] at hsum
  simp only [Nat.add_sub_cancel]
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

lemma avg_lemma (n : ℕ) (hn : 2 ≤ n) (i : Fin n) (β : Fin n → ℝ) (hβ : ∀ u, 0 ≤ β u)
    (hβi : 0 < β i) (S : ℝ) (hS : β i ≤ S) (p : Fin n) :
    ∑ τ ∈ univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i = p),
      Real.log (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u) ≤
    ((n-1).factorial : ℝ) *
      Real.log ((S * p + ((n:ℝ) - 1 - p) * ∑ u, β u) / ((n:ℝ) - 1)) := by
  set T := univ.filter (fun τ : Equiv.Perm (Fin n) => τ.symm i = p) with hTdef
  set R := ∑ u, β u with hR
  have hN : (T.card : ℝ) = (n-1).factorial := by exact_mod_cast cardN n i p
  have hpn : (p : ℕ) < n := p.isLt
  have hp : (p : ℝ) ≤ n - 1 := by
    have : ((p:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast hpn
    linarith
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  have hn1 : (1:ℝ) ≤ n - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hRi : β i ≤ R := single_le_sum (fun u _ => hβ u) (mem_univ i)
  let d : Fin n → ℕ := fun u => (T.filter (fun τ => p ≤ τ.symm u)).card
  have hW : ∑ τ ∈ T, ∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u =
      ∑ u, β u * d u := by
    calc _ = ∑ τ ∈ T, ∑ u, if p ≤ τ.symm u then β u else 0 := by
          refine sum_congr rfl fun τ hτ => ?_
          rw [sum_filter, (mem_filter.1 hτ).2]
      _ = ∑ u, ∑ τ ∈ T, if p ≤ τ.symm u then β u else 0 := sum_comm
      _ = _ := by
          refine sum_congr rfl fun u _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hdi : d i = T.card := by
    simp only [d]
    congr 1; apply filter_true_of_mem; intro τ hτ; rw [(mem_filter.1 hτ).2]
  have hdconst : ∀ u u', u ≠ i → u' ≠ i → d u = d u' := by
    intro u u' hu hu'
    simp only [d, hTdef, filter_filter]
    rw [← card_mulLeft n (fun τ => τ.symm i = p ∧ p ≤ τ.symm u') (Equiv.swap u u')]
    congr 1; ext τ
    simp [symm_swap_mul, Equiv.swap_apply_of_ne_of_ne hu.symm hu'.symm]
  have hdsum : ∑ u, d u = T.card * (n - p) := by
    have h1 : ∑ u, d u = ∑ τ ∈ T, (univ.filter (fun u => p ≤ τ.symm u)).card := by
      simp only [d, card_filter]
      exact sum_comm
    have h2 : ∀ τ : Equiv.Perm (Fin n), (univ.filter (fun u => p ≤ τ.symm u)).card = n - p := by
      intro τ
      rw [card_filter, Equiv.sum_comp τ.symm (fun q => if p ≤ q then 1 else 0), ← card_filter,
        filter_le_eq_Ici, Fin.card_Ici]
    rw [h1, sum_congr rfl (fun τ _ => h2 τ), sum_const, smul_eq_mul]
  haveI : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨u0, hu0⟩ := exists_ne i
  have hsplitd : ∑ u, d u = d i + (n - 1) * d u0 := by
    rw [← add_sum_erase _ _ (mem_univ i)]
    congr 1
    rw [sum_congr rfl (fun u hu => hdconst u u0 (ne_of_mem_erase hu) hu0), sum_const,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have hsplitβ : ∑ u, β u * d u = β i * d i + d u0 * (R - β i) := by
    rw [← add_sum_erase _ _ (mem_univ i), hR, ← add_sum_erase _ _ (mem_univ i)]
    rw [sum_congr rfl (fun u hu => by rw [hdconst u u0 (ne_of_mem_erase hu) hu0]), ← sum_mul]
    ring
  have hDreal : ((n:ℝ) - 1) * (d u0 : ℝ) = T.card * ((n:ℝ) - 1 - p) := by
    have := hsplitd
    rw [hdsum, hdi] at this
    have h3 : ((T.card * (n - p) : ℕ) : ℝ) = ((T.card + (n - 1) * d u0 : ℕ) : ℝ) := by
      rw [this]
    push_cast [Nat.cast_sub hpn.le, Nat.cast_sub (by omega : 1 ≤ n)] at h3
    linarith
  have hTpos : (0:ℝ) ≤ T.card := Nat.cast_nonneg _
  set h := (S * p + ((n:ℝ) - 1 - p) * R) / ((n:ℝ) - 1) with hh
  have hnum : β i * ((n:ℝ) - 1) ≤ S * p + ((n:ℝ) - 1 - p) * R := by
    nlinarith [mul_le_mul_of_nonneg_right hS hp0,
      mul_le_mul_of_nonneg_left hRi (by linarith : (0:ℝ) ≤ (n:ℝ) - 1 - p)]
  have hhpos : 0 < h := by
    rw [hh]; apply div_pos _ (by linarith); nlinarith
  have hsumW : ∑ τ ∈ T, ∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u ≤ T.card * h := by
    rw [hW, hsplitβ, hdi, hh, mul_div_assoc', le_div_iff₀ (by linarith)]
    have : (d u0 : ℝ) * (R - β i) * ((n:ℝ) - 1) = T.card * ((n:ℝ) - 1 - p) * (R - β i) := by
      rw [← hDreal]; ring
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hp0) hTpos]
  have hWpos : ∀ τ ∈ T, 0 < ∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u := by
    intro τ _
    exact lt_of_lt_of_le hβi (single_le_sum (fun u _ => hβ u) (by simp))
  have hpt : ∀ τ ∈ T, Real.log (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u) ≤
      Real.log h + (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u) / h - 1 := by
    intro τ hτ
    have hl := Real.log_le_sub_one_of_pos (div_pos (hWpos τ hτ) hhpos)
    rw [Real.log_div (hWpos τ hτ).ne' hhpos.ne'] at hl
    linarith
  have hs := sum_le_sum hpt
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← sum_div, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at hs
  rw [← hN]
  have : (∑ τ ∈ T, ∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), β u) / h ≤ T.card := by
    rw [div_le_iff₀ hhpos]; linarith
  linarith

def bw {n : ℕ} (P : Finset (Fin n × Fin n)) (s : ℕ) (i j : Fin n) : ℕ :=
  if (i, j) ∈ P then s else 1

def Om (n s : ℕ) (P : Finset (Fin n × Fin n)) :
    Finset (Equiv.Perm (Fin n) × (Fin n → Fin s)) :=
  univ.filter (fun x => ∀ i, (i, x.1 i) ∉ P → (x.2 i).val = 0)

lemma card_labels {n s : ℕ} (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (i j : Fin n) :
    (univ.filter (fun a : Fin s => (i, j) ∉ P → a.val = 0)).card = bw P s i j := by
  unfold bw
  split_ifs with h
  · simp [h]
  · simp only [h, not_false_eq_true, forall_const]
    rw [card_eq_one]; exact ⟨⟨0, hs⟩, by ext a; simp [Fin.ext_iff]⟩

lemma card_Om {n s : ℕ} (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) :
    (Om n s P).card = ∑ σ : Equiv.Perm (Fin n), ∏ i, bw P s i (σ i) := by
  unfold Om
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun σ _ => ?_
  have : univ.filter (fun c : Fin n → Fin s => ∀ i, (i, σ i) ∉ P → (c i).val = 0) =
      Fintype.piFinset (fun i => univ.filter (fun a : Fin s => (i, σ i) ∉ P → a.val = 0)) := by
    ext c; simp [Fintype.mem_piFinset]
  calc _ = (univ.filter (fun c : Fin n → Fin s => ∀ i, (i, σ i) ∉ P → (c i).val = 0)).card := by
        rw [card_filter]
    _ = _ := by
        rw [this, Fintype.card_piFinset]
        exact prod_congr rfl fun i _ => card_labels hs P i (σ i)

def ff {n s : ℕ} (τ : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n) × (Fin n → Fin s))
    (l : Fin n) : Fin n × Fin s := (x.1 (τ l), x.2 (τ l))

def BB {n s : ℕ} (P : Finset (Fin n × Fin n)) (τ : Equiv.Perm (Fin n))
    (x : Equiv.Perm (Fin n) × (Fin n → Fin s)) (k : Fin n) : ℕ :=
  ∑ l ∈ univ.filter (fun l => k ≤ l), bw P s (τ k) (x.1 (τ l))

lemma hB_lemma {n s : ℕ} (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (τ : Equiv.Perm (Fin n)) :
    ∀ x ∈ Om n s P, ∀ k : Fin n,
      (((Om n s P).filter (fun x' => ∀ l : Fin n, l < k → ff τ x' l = ff τ x l)).image
        (fun x' => ff τ x' k)).card ≤ BB P τ x k := by
  intro x _ k
  let T := (univ.filter (fun l => k ≤ l)).biUnion (fun l =>
    (univ.filter (fun a : Fin s => (τ k, x.1 (τ l)) ∉ P → a.val = 0)).image
      (fun a => (x.1 (τ l), a)))
  have hsub : ((Om n s P).filter (fun x' => ∀ l : Fin n, l < k → ff τ x' l = ff τ x l)).image
        (fun x' => ff τ x' k) ⊆ T := by
    intro y hy
    obtain ⟨x', hx', rfl⟩ := mem_image.1 hy
    obtain ⟨hx'Ω, hagree⟩ := mem_filter.1 hx'
    have hx'Ω' := (mem_filter.1 hx'Ω).2
    set l := τ.symm (x.1.symm (x'.1 (τ k))) with hl
    have hxl : x.1 (τ l) = x'.1 (τ k) := by simp [hl]
    have hkl : k ≤ l := by
      by_contra hlt
      push_neg at hlt
      have h1 := hagree l hlt
      simp only [ff, Prod.mk.injEq] at h1
      have h2 : x'.1 (τ l) = x'.1 (τ k) := h1.1.trans hxl
      have : l = k := τ.injective (x'.1.injective h2)
      rw [this] at hlt; exact lt_irrefl _ hlt
    refine mem_biUnion.2 ⟨l, mem_filter.2 ⟨mem_univ _, hkl⟩, mem_image.2 ⟨x'.2 (τ k), ?_, ?_⟩⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [hxl]; exact hx'Ω' (τ k)
    · simp [ff, hxl]
  refine le_trans (card_le_card hsub) (le_trans card_biUnion_le ?_)
  unfold BB
  refine sum_le_sum fun l _ => ?_
  rw [← card_labels hs P (τ k) (x.1 (τ l))]
  exact card_image_le

lemma ff_inj {n s : ℕ} (τ : Equiv.Perm (Fin n)) (Ω : Finset (Equiv.Perm (Fin n) × (Fin n → Fin s))) :
    Set.InjOn (ff (s := s) τ) Ω := by
  intro x _ y _ h
  have h' : ∀ l, ff τ x l = ff τ y l := fun l => congrFun h l
  have h1 : ∀ i, x.1 i = y.1 i ∧ x.2 i = y.2 i := by
    intro i
    have := h' (τ.symm i)
    simp only [ff, Equiv.apply_symm_apply, Prod.mk.injEq] at this
    exact this
  exact Prod.ext (Equiv.ext fun i => (h1 i).1) (funext fun i => (h1 i).2)

lemma BB_rewrite {n s : ℕ} (P : Finset (Fin n × Fin n)) (τ : Equiv.Perm (Fin n))
    (x : Equiv.Perm (Fin n) × (Fin n → Fin s)) :
    ∑ k : Fin n, Real.log (BB P τ x k : ℝ) =
      ∑ i : Fin n, Real.log (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u),
        (bw P s i (x.1 u) : ℝ)) := by
  rw [← Equiv.sum_comp τ.symm]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  unfold BB
  push_cast
  simp only [Equiv.apply_symm_apply]
  rw [sum_filter, sum_filter, ← Equiv.sum_comp τ
    (fun a => if τ.symm i ≤ τ.symm a then (bw P s i (x.1 a) : ℝ) else 0)]
  simp

lemma per_tau {n s : ℕ} (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (τ : Equiv.Perm (Fin n)) :
    ((Om n s P).card : ℝ) * Real.log (Om n s P).card ≤
      ∑ x ∈ Om n s P, ∑ i : Fin n, Real.log (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u),
        (bw P s i (x.1 u) : ℝ)) := by
  have := chain n (Om n s P) (ff τ) (ff_inj τ _) (BB P τ) (hB_lemma hs P τ)
  simpa only [BB_rewrite] using this

lemma concave_rows (n : ℕ) (A C D : ℝ) (hC : 0 ≤ C) (hD : 0 < D) (R : Fin n → ℝ) (Rs : ℝ)
    (hRs : ∑ i, R i ≤ n * Rs) (hpos : ∀ i, 0 < (A + C * R i) / D)
    (hapos : 0 < (A + C * Rs) / D) :
    ∑ i, Real.log ((A + C * R i) / D) ≤ n * Real.log ((A + C * Rs) / D) := by
  set a := (A + C * Rs) / D with ha
  have hpt : ∀ i, Real.log ((A + C * R i) / D) ≤
      Real.log a + ((A + C * R i) / D) / a - 1 := by
    intro i
    have hl := Real.log_le_sub_one_of_pos (div_pos (hpos i) hapos)
    rw [Real.log_div (hpos i).ne' hapos.ne'] at hl
    linarith
  have hs := sum_le_sum fun i (_ : i ∈ univ) => hpt i
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, ← sum_div] at hs
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hs
  have hsum : ∑ i, (A + C * R i) / D ≤ n * a := by
    rw [← sum_div, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, div_le_iff₀ hD, ha, mul_div_assoc', div_mul_cancel₀ _ hD.ne']
    nlinarith [mul_le_mul_of_nonneg_left hRs hC]
  have : (∑ i, (A + C * R i) / D) / a ≤ n := by rw [div_le_iff₀ hapos]; linarith
  linarith

lemma sum_bw (n s : ℕ) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n)) (hP : 2 * P.card ≤ n^2) :
    ∑ i : Fin n, ∑ j : Fin n, (bw P s i j : ℝ) ≤ n * ((n:ℝ) * (s+1) / 2) := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (bw P s i j : ℝ) =
      ∑ x : Fin n × Fin n, (1 + ((s:ℝ) - 1) * if x ∈ P then 1 else 0) := by
    rw [← Fintype.sum_prod_type']
    refine sum_congr rfl fun x _ => ?_
    unfold bw; split_ifs <;> simp
  rw [h1, sum_add_distrib, ← mul_sum, sum_boole]
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have : (univ.filter (fun x : Fin n × Fin n => x ∈ P)).card = P.card := by simp
  rw [this]
  have hP' : 2 * (P.card:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hP
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  push_cast
  nlinarith

noncomputable def Wf {n : ℕ} (P : Finset (Fin n × Fin n)) (s : ℕ) (σ τ : Equiv.Perm (Fin n))
    (i : Fin n) : ℝ :=
  Real.log (∑ u ∈ univ.filter (fun u => τ.symm i ≤ τ.symm u), (bw P s i (σ u) : ℝ))

noncomputable def Hf {n : ℕ} (P : Finset (Fin n × Fin n)) (s : ℕ) (p i : Fin n) : ℝ :=
  Real.log (((s:ℝ) * p + ((n:ℝ) - 1 - p) * ∑ j, (bw P s i j : ℝ)) / ((n:ℝ) - 1))

lemma upper_real (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n))
    (hP : 2 * P.card ≤ n^2) :
    ((Om n s P).card : ℝ) ≤ ∏ p : Fin n,
      ((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) / ((n:ℝ) - 1) := by
  set Ω := Om n s P with hΩ
  set a : Fin n → ℝ := fun p =>
    ((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) / ((n:ℝ) - 1) with ha
  have hn1 : (1:ℝ) ≤ n - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hbw1 : ∀ i j, (1:ℝ) ≤ bw P s i j := by
    intro i j; unfold bw; split_ifs <;> simp [hs1]
  have hbws : ∀ i j, (bw P s i j : ℝ) ≤ s := by
    intro i j; unfold bw; split_ifs <;> simp [hs1]
  have hpp : ∀ p : Fin n, (p:ℝ) ≤ n - 1 := by
    intro p
    have : ((p:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
    linarith
  have hapos : ∀ p, 0 < a p := by
    intro p; simp only [ha]; apply div_pos _ (by linarith)
    have h0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
    have h1 : (p:ℝ) ≤ s * p := by nlinarith
    have h2 : ((n:ℝ)-1-p) * 1 ≤ ((n:ℝ)-1-p) * (n*(s+1)/2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith [hpp p])
    linarith
  have hΩpos : (0:ℝ) < Ω.card := by
    have : ((1 : Equiv.Perm (Fin n)), (fun _ => ⟨0, hs⟩ : Fin n → Fin s)) ∈ Ω := by
      simp [hΩ, Om]
    exact Nat.cast_pos.2 (card_pos.2 ⟨_, this⟩)
  have hRs := sum_bw n s hs P hP
  have hxi : ∀ x ∈ Ω, ∀ i : Fin n, ∑ τ : Equiv.Perm (Fin n), Wf P s x.1 τ i ≤
      ((n-1).factorial : ℝ) * ∑ p : Fin n, Hf P s p i := by
    intro x _ i
    rw [← sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm (Fin n) => τ.symm i) (t := univ)
      (fun _ _ => mem_univ _), mul_sum]
    refine sum_le_sum fun p _ => ?_
    have hR : ∑ u, (bw P s i (x.1 u) : ℝ) = ∑ j, (bw P s i j : ℝ) :=
      Equiv.sum_comp x.1 (fun j => (bw P s i j : ℝ))
    have := avg_lemma n hn i (fun u => (bw P s i (x.1 u) : ℝ))
      (fun u => by linarith [hbw1 i (x.1 u)]) (by linarith [hbw1 i (x.1 i)]) s (hbws _ _) p
    rw [hR] at this
    exact this
  have hrow : ∀ p : Fin n, ∑ i, Hf P s p i ≤ n * Real.log (a p) := by
    intro p
    have hRi : ∀ i, (1:ℝ) ≤ ∑ j, (bw P s i j : ℝ) := fun i =>
      le_trans (hbw1 i i) (single_le_sum (f := fun j => (bw P s i j : ℝ))
        (fun j _ => by linarith [hbw1 i j]) (mem_univ i))
    exact concave_rows n _ _ _ (by linarith [hpp p]) (by linarith)
      (fun i => ∑ j, (bw P s i j : ℝ)) _ hRs
      (fun i => by
        apply div_pos _ (by linarith)
        have h0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
        have h1 : (p:ℝ) ≤ s * p := by nlinarith
        have h2 : ((n:ℝ)-1-p) * 1 ≤ ((n:ℝ)-1-p) * (∑ j, (bw P s i j : ℝ)) :=
          mul_le_mul_of_nonneg_left (hRi i) (by linarith [hpp p])
        linarith) (hapos p)
  have hfact : ((n-1).factorial : ℝ) * n = n.factorial := by
    have := Nat.mul_factorial_pred (by omega : n ≠ 0)
    rw [mul_comm]; exact_mod_cast this
  have hmain : ((Ω.card : ℝ) * n.factorial) * Real.log Ω.card ≤
      ((Ω.card : ℝ) * n.factorial) * ∑ p, Real.log (a p) := by
    have h1 := sum_le_sum fun τ (_ : τ ∈ (univ : Finset (Equiv.Perm (Fin n)))) => per_tau hs P τ
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : ∑ τ : Equiv.Perm (Fin n), ∑ x ∈ Ω, ∑ i : Fin n, Wf P s x.1 τ i ≤
        ∑ x ∈ Ω, ((n-1).factorial : ℝ) * ∑ p : Fin n, ∑ i, Hf P s p i := by
      rw [sum_comm]
      refine sum_le_sum fun x hx => ?_
      rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun p i => Hf P s p i), mul_sum]
      exact sum_le_sum fun i _ => hxi x hx i
    have h3 : ∑ x ∈ Ω, ((n-1).factorial : ℝ) * ∑ p : Fin n, ∑ i, Hf P s p i ≤
        ∑ x ∈ Ω, ((n-1).factorial : ℝ) * ∑ p : Fin n, n * Real.log (a p) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hrow p)
        (by positivity)
    have h4 : ∑ x ∈ Ω, ((n-1).factorial : ℝ) * ∑ p : Fin n, n * Real.log (a p) =
        ((Ω.card : ℝ) * n.factorial) * ∑ p, Real.log (a p) := by
      rw [sum_const, nsmul_eq_mul, ← hfact, ← mul_sum]; ring
    rw [h4] at h3
    have h1' : (n.factorial : ℝ) * ((Ω.card : ℝ) * Real.log Ω.card) ≤
        ∑ τ : Equiv.Perm (Fin n), ∑ x ∈ Ω, ∑ i : Fin n, Wf P s x.1 τ i := h1
    nlinarith
  have hlog : Real.log Ω.card ≤ ∑ p, Real.log (a p) :=
    le_of_mul_le_mul_left hmain (by positivity)
  rw [← Real.log_prod (fun p _ => (hapos p).ne')] at hlog
  exact (Real.log_le_log_iff hΩpos (prod_pos fun p _ => hapos p)).1 hlog

lemma Gprod : ∀ n : ℕ, (∏ p : Fin n, ((n:ℝ) - p + 2)) * 2 = ((n+2).factorial : ℝ)
  | 0 => by simp [Nat.factorial]
  | n + 1 => by
    rw [Fin.prod_univ_succ]
    have h : ∏ p : Fin n, (((n+1 : ℕ):ℝ) - ((p.succ : Fin (n+1)) : ℕ) + 2) =
        ∏ p : Fin n, ((n:ℝ) - p + 2) := by
      refine prod_congr rfl fun p _ => ?_
      simp only [Fin.val_succ]; push_cast; ring
    rw [h, mul_assoc, Gprod n, Nat.factorial_succ (n+2)]
    simp only [Fin.val_zero]
    push_cast; ring

lemma upper_num (n s : ℕ) (hn : 2 ≤ n) :
    (2:ℝ)^n * ∏ p : Fin n,
      ((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) / ((n:ℝ) - 1) ≤
    ((n:ℝ)+1)^8 * n.factorial * ((s:ℝ)+1)^n := by
  have hn1 : (1:ℝ) ≤ n - 1 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hpp : ∀ p : Fin n, (p:ℝ) ≤ n - 1 := by
    intro p
    have : ((p:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast p.isLt
    linarith
  have h1 : (2:ℝ)^n * ∏ p : Fin n,
      ((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) / ((n:ℝ) - 1) =
      ∏ p : Fin n, (2 * (((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) / ((n:ℝ) - 1))) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h2 : ∏ p : Fin n, (2 * (((s:ℝ) * p + ((n:ℝ) - 1 - p) * ((n:ℝ) * (s+1) / 2)) /
      ((n:ℝ) - 1))) ≤ ∏ p : Fin n, (((s:ℝ)+1) * ((n:ℝ) - p + 2)) := by
    refine prod_le_prod₀ (fun p _ => ?_) (fun p _ => ?_)
    · have h0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
      apply mul_nonneg (by norm_num); apply div_nonneg _ (by linarith)
      have := mul_nonneg (sub_nonneg.2 (hpp p)) (by positivity : (0:ℝ) ≤ (n:ℝ) * (s+1) / 2)
      nlinarith
    · rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      have h0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
      have hA : (0:ℝ) ≤ ((s:ℝ)+1) * (2 * n - p - 2) := mul_nonneg (by linarith)
        (by linarith [hpp p])
      nlinarith
  have hG := Gprod n
  have hfac : ((n+2).factorial : ℝ) = (n+2) * (n+1) * n.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpoly : ((n:ℝ)+2) * (n+1) ≤ 2 * ((n:ℝ)+1)^8 := by
    have h1' : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith
    have h2' : ((n:ℝ)+1)^2 ≤ ((n:ℝ)+1)^8 := pow_le_pow_right₀ h1' (by norm_num)
    nlinarith
  have hf0 : (0:ℝ) ≤ n.factorial := Nat.cast_nonneg _
  have hsp : (0:ℝ) ≤ ((s:ℝ)+1)^n := by positivity
  rw [h1]
  refine le_trans h2 ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hGv : ∏ p : Fin n, ((n:ℝ) - p + 2) = ((n:ℝ)+2) * (n+1) * n.factorial / 2 := by
    rw [← hfac, ← hG]; ring
  rw [hGv]
  have := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hf0 hsp)
  nlinarith

lemma pow_hits {n : ℕ} (P : Finset (Fin n × Fin n)) (s : ℕ) (σ : Equiv.Perm (Fin n))
    [inst : DecidablePred (fun i : Fin n => (i, σ i) ∈ P)] :
    s ^ (univ.filter (fun i : Fin n => (i, σ i) ∈ P)).card = ∏ i, bw P s i (σ i) := by
  rw [← prod_const, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  unfold bw; split_ifs <;> simp_all

lemma upper_nat (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) (P : Finset (Fin n × Fin n))
    (hP : 2 * P.card ≤ n^2) :
    2 ^ n * ∑ σ : Equiv.Perm (Fin n), ∏ i, bw P s i (σ i) ≤
      (n + 1) ^ 8 * n.factorial * (s + 1) ^ n := by
  have h1 := upper_real n s hn hs P hP
  have h2 := upper_num n s hn
  rw [card_Om hs] at h1
  have h3 : ((2 ^ n * ∑ σ : Equiv.Perm (Fin n), ∏ i, bw P s i (σ i) : ℕ) : ℝ) ≤
      (((n + 1) ^ 8 * n.factorial * (s + 1) ^ n : ℕ) : ℝ) := by
    push_cast at h1 ⊢
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2^n)
    linarith
  exact_mod_cast h3

def arow (n : ℕ) (i : Fin n) : ℕ := if i.val < n/2 then (n+1)/2 else n/2

lemma card_half (n : ℕ) : (univ.filter (fun i : Fin n => i.val < n/2)).card = n/2 := by
  rw [Fin.card_filter_val_lt]; omega

lemma card_half_not (n : ℕ) :
    (univ.filter (fun i : Fin n => ¬ i.val < n/2)).card = n - n/2 := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i : Fin n => i.val < n/2)
  rw [card_half, card_univ, Fintype.card_fin] at this
  omega

lemma prod_arow (n : ℕ) (f : ℕ → ℝ) :
    ∏ i : Fin n, f (arow n i) = f ((n+1)/2) ^ (n/2) * f (n/2) ^ (n - n/2) := by
  unfold arow
  simp_rw [apply_ite f]
  rw [prod_ite, prod_const, prod_const, card_half, card_half_not]

lemma sum_arow (n : ℕ) :
    ∑ i : Fin n, arow n i = (n/2) * ((n+1)/2) + (n - n/2) * (n/2) := by
  unfold arow
  rw [sum_ite, sum_const, sum_const, card_half, card_half_not, smul_eq_mul, smul_eq_mul]

lemma key_odd (m : ℕ) (hm : 1 ≤ m) (X t : ℝ) (hX : 0 < X) (ht : 0 ≤ t)
    (htX : (2*m+1) * t ≤ X) :
    X^(2*m+1) ≤ 2 * ((X+t)^m * (X-t)^(m+1)) := by
  set x := t / X with hx
  have htx : t = x * X := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := div_nonneg ht hX.le
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hxle : (2*m+1) * x ≤ 1 := by
    rw [hx, mul_div_assoc', div_le_one hX]; exact htX
  have heq : (X+t)^m * (X-t)^(m+1) = X^(2*m+1) * (((1+x)*(1-x))^m * (1-x)) := by
    have e1 : X + x * X = X * (1 + x) := by ring
    have e2 : X - x * X = X * (1 - x) := by ring
    rw [htx, e1, e2, mul_pow, mul_pow, mul_pow]; ring
  have hb : 1 + (m:ℝ) * (-(x^2)) ≤ (1 + -(x^2))^m := by
    apply one_add_mul_le_pow
    nlinarith
  have hb' : 1 - (m:ℝ) * x^2 ≤ ((1+x)*(1-x))^m := by
    have : (1+x)*(1-x) = 1 + -(x^2) := by ring
    rw [this]; linarith
  have hmx : (m:ℝ) * x ≤ 1/2 := by nlinarith
  have h3x : 3 * x ≤ 1 := by nlinarith
  have hfin : (1:ℝ)/2 ≤ (1 - (m:ℝ) * x^2) * (1 - x) := by
    have : (m:ℝ) * x^2 ≤ x / 2 := by nlinarith
    nlinarith
  have h1x : (0:ℝ) ≤ 1 - x := by linarith
  have hfin2 : (1:ℝ)/2 ≤ ((1+x)*(1-x))^m * (1-x) :=
    le_trans hfin (mul_le_mul_of_nonneg_right hb' h1x)
  rw [heq]
  have hXp : 0 < X^(2*m+1) := by positivity
  nlinarith

lemma lower_num (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) :
    ((s:ℝ)+1)^n * (n:ℝ)^n ≤
      2 * 2^n * ∏ i : Fin n, ((n:ℝ) + (arow n i : ℝ) * ((s:ℝ) - 1)) := by
  rw [prod_arow n (fun a => (n:ℝ) + (a:ℝ) * ((s:ℝ) - 1))]
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2*m+1)/2 = m := by omega
    have h2 : (2*m)/2 = m := by omega
    have h3 : 2*m - m = m := by omega
    rw [h1, h2, h3]
    set A := ((2*m : ℕ):ℝ) + (m:ℝ) * ((s:ℝ) - 1) with hA
    have hA2 : 2 * A = ((s:ℝ)+1) * ((2*m : ℕ):ℝ) := by rw [hA]; push_cast; ring
    have : 2 * 2^(2*m) * (A^m * A^m) = 2 * (((s:ℝ)+1) * ((2*m : ℕ):ℝ))^(2*m) := by
      rw [← hA2]; ring
    rw [this, mul_pow]
    have : (0:ℝ) ≤ ((s:ℝ)+1)^(2*m) * ((2*m : ℕ):ℝ)^(2*m) := by positivity
    linarith
  · have hm : 1 ≤ m := by omega
    have h1 : (2*m+1+1)/2 = m+1 := by omega
    have h2 : (2*m+1)/2 = m := by omega
    have h3 : 2*m+1 - m = m+1 := by omega
    rw [h1, h2, h3]
    set X := ((2*m+1 : ℕ):ℝ) * ((s:ℝ)+1) with hX
    set t := (s:ℝ) - 1 with ht
    have hU : 2 * (((2*m+1 : ℕ):ℝ) + ((m+1 : ℕ):ℝ) * t) = X + t := by
      rw [hX, ht]; push_cast; ring
    have hV : 2 * (((2*m+1 : ℕ):ℝ) + ((m : ℕ):ℝ) * t) = X - t := by
      rw [hX, ht]; push_cast; ring
    have : 2 * 2^(2*m+1) * ((((2*m+1 : ℕ):ℝ) + ((m+1 : ℕ):ℝ) * t)^m *
        (((2*m+1 : ℕ):ℝ) + ((m : ℕ):ℝ) * t)^(m+1)) =
        2 * ((X+t)^m * (X-t)^(m+1)) := by
      rw [← hU, ← hV, mul_pow, mul_pow]; ring
    rw [this]
    have hXl : ((s:ℝ)+1)^(2*m+1) * ((2*m+1 : ℕ):ℝ)^(2*m+1) = X^(2*m+1) := by
      rw [hX, mul_pow]; ring
    rw [hXl]
    apply key_odd m hm X t (by rw [hX]; positivity) (by rw [ht]; linarith)
    rw [hX, ht]; push_cast; nlinarith

lemma lower_exists (n s : ℕ) (hn : 2 ≤ n) (hs : 1 ≤ s) :
    ∃ P : Finset (Fin n × Fin n), 2 * P.card ≤ n^2 ∧
      n.factorial * (s+1)^n ≤ 2 * 2^n * ∑ σ : Equiv.Perm (Fin n), ∏ i, bw P s i (σ i) := by
  haveI : NeZero n := ⟨by omega⟩
  let Pc : (Fin n → Fin n) → Finset (Fin n × Fin n) := fun c =>
    univ.filter (fun ij => ((ij.2 + c ij.1 : Fin n) : ℕ) < arow n ij.1)
  let g : Fin n → Fin n → ℕ := fun i j => if (j:ℕ) < arow n i then s else 1
  have hbw : ∀ c i j, bw (Pc c) s i j = g i (j + c i) := by
    intro c i j; simp [bw, Pc, g]
  have hle : ∀ i, arow n i ≤ n := by intro i; unfold arow; split_ifs <;> omega
  have hsumg : ∀ i, ∑ j, g i j = n + arow n i * (s - 1) := by
    intro i
    calc ∑ j, g i j = ∑ j : Fin n, (1 + if (j:ℕ) < arow n i then s - 1 else 0) := by
          refine sum_congr rfl fun j _ => ?_; simp only [g]; split_ifs <;> omega
      _ = n + arow n i * (s-1) := by
          rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, Fin.card_filter_val_lt]
          simp [Nat.min_eq_right (hle i)]
  set Q := ∏ i, (n + arow n i * (s - 1)) with hQ
  have hsumc : ∑ c : Fin n → Fin n, ∑ σ : Equiv.Perm (Fin n), ∏ i, bw (Pc c) s i (σ i) =
      n.factorial * Q := by
    rw [sum_comm]
    have : ∀ σ : Equiv.Perm (Fin n), ∑ c : Fin n → Fin n, ∏ i, bw (Pc c) s i (σ i) = Q := by
      intro σ
      simp_rw [hbw]
      calc ∑ c : Fin n → Fin n, ∏ i, g i (σ i + c i) = ∏ i, ∑ j, g i (σ i + j) := by
            rw [prod_univ_sum, Fintype.piFinset_univ]
        _ = ∏ i, ∑ j, g i j :=
            prod_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft (σ i)) (g i)
        _ = Q := prod_congr rfl fun i _ => hsumg i
    rw [sum_congr rfl fun σ _ => this σ, sum_const, card_univ, Fintype.card_perm,
      Fintype.card_fin, smul_eq_mul]
  have hex : ∃ c, n.factorial * Q ≤ n^n * ∑ σ : Equiv.Perm (Fin n), ∏ i, bw (Pc c) s i (σ i) := by
    by_contra hcon
    push_neg at hcon
    have := sum_lt_sum_of_nonempty univ_nonempty (fun c (_ : c ∈ univ) => hcon c)
    rw [← mul_sum, hsumc, sum_const, card_univ] at this
    simp only [Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at this
    exact lt_irrefl _ (by linarith [this] : n ^ n * (n.factorial * Q) < n ^ n * (n.factorial * Q))
  obtain ⟨c, hc⟩ := hex
  refine ⟨Pc c, ?_, ?_⟩
  · have hcard : (Pc c).card = ∑ i : Fin n, arow n i := by
      simp only [Pc]
      rw [card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only
      have := Equiv.sum_comp (Equiv.addRight (c i))
        (fun j : Fin n => if (j : ℕ) < arow n i then 1 else 0)
      simp only [Equiv.coe_addRight] at this
      have h' : ∑ j : Fin n, (if (j:ℕ) < arow n i then 1 else 0) = arow n i := by
        rw [← card_filter, Fin.card_filter_val_lt, Nat.min_eq_right (hle i)]
      calc _ = ∑ j : Fin n, (if (j:ℕ) < arow n i then 1 else 0) := by
            convert this using 3 <;> first | rfl | simp [Fin.val_add]
        _ = arow n i := h'
    rw [hcard, sum_arow]
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have h1 : (2*m+1)/2 = m := by omega
      have h2 : (2*m)/2 = m := by omega
      have h3 : 2*m - m = m := by omega
      rw [h1, h2, h3]; ring_nf; omega
    · have h1 : (2*m+1+1)/2 = m+1 := by omega
      have h2 : (2*m+1)/2 = m := by omega
      have h3 : 2*m+1 - m = m+1 := by omega
      rw [h1, h2, h3]; ring_nf; omega
  · have hnum := lower_num n s hn hs
    have hQr : (Q : ℝ) = ∏ i : Fin n, ((n:ℝ) + (arow n i : ℝ) * ((s:ℝ) - 1)) := by
      rw [hQ]; push_cast [Nat.cast_sub hs]; rfl
    rw [← hQr] at hnum
    have hcr : (n.factorial : ℝ) * Q ≤ (n:ℝ)^n *
        ((∑ σ : Equiv.Perm (Fin n), ∏ i, bw (Pc c) s i (σ i) : ℕ) : ℝ) := by
      exact_mod_cast hc
    have hnpos : (0:ℝ) < (n:ℝ)^n := by
      have : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    have hf0 : (0:ℝ) ≤ n.factorial := Nat.cast_nonneg _
    have key : ((n.factorial * (s+1)^n : ℕ) : ℝ) * (n:ℝ)^n ≤
        ((2 * 2^n * ∑ σ : Equiv.Perm (Fin n), ∏ i, bw (Pc c) s i (σ i) : ℕ) : ℝ) * (n:ℝ)^n := by
      push_cast at hcr ⊢
      have := mul_le_mul_of_nonneg_left hnum hf0
      have h5 := mul_le_mul_of_nonneg_left hcr (by positivity : (0:ℝ) ≤ 2 * 2^n)
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right key hnpos

end PEqualNP.Outside.L_pcx_483_aux

open PEqualNP.Outside.L_pcx_483_aux

theorem PEqualNP.Outside.L_pcx_483 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n s : Nat, 2 ≤ n → 1 ≤ s →
  let V := Fin n
  let hits := fun (P : Finset (V × V)) (σ : Equiv.Perm V) =>
    (Finset.univ.filter (fun i : V => (i, σ i) ∈ P)).card
  let Z := fun (P : Finset (V × V)) =>
    (Finset.univ : Finset (Equiv.Perm V)).sum (fun σ => s ^ hits P σ)
  (∀ P, 2 * P.card ≤ n ^ 2 →
    2 ^ n * Z P ≤ (n + 1) ^ 8 * n.factorial * (s + 1) ^ n) ∧
  (∃ P, 2 * P.card ≤ n ^ 2 ∧
    n.factorial * (s + 1) ^ n ≤ 2 * 2 ^ n * Z P)) := by
  intro n s hn hs V hits Z
  have hZ : ∀ P, Z P = ∑ σ : Equiv.Perm (Fin n), ∏ i, bw P s i (σ i) := by
    intro P
    have e1 : Z P = ∑ σ : Equiv.Perm (Fin n), s ^ hits P σ := by
      simp only [Z]
      congr 1
      ext σ; simp
    rw [e1]
    exact Finset.sum_congr rfl fun σ _ =>
      @pow_hits n P s σ (fun _ => Classical.propDecidable _)
  refine ⟨fun P hP => ?_, ?_⟩
  · rw [hZ]; exact upper_nat n s hn hs P hP
  · obtain ⟨P, hP, h⟩ := lower_exists n s hn hs
    exact ⟨P, hP, by rw [hZ]; exact h⟩
