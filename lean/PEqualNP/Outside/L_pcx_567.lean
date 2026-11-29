import Mathlib

namespace PEqualNP.Outside.L_pcx_567

open Finset

/-! Bregman bound -/

lemma sum_mul_log_div_le {α : Type*} (T : Finset α) (f : α → ℝ)
    (hT : T.Nonempty) (hf : ∀ x ∈ T, 0 < f x) :
    ∑ x ∈ T, f x * Real.log ((∑ y ∈ T, f y) / f x) ≤
      (∑ y ∈ T, f y) * Real.log (T.card : ℝ) := by
  set A := ∑ y ∈ T, f y with hAdef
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
      have := hfx.ne'
      have := hTpos.ne'
      field_simp
    linarith
  have hsum := sum_le_sum hpt
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← hAdef] at hsum
  have hcancel : (T.card : ℝ) * (A / (T.card : ℝ)) = A := mul_div_cancel₀ A hTpos.ne'
  rw [hcancel, sub_self] at hsum
  linarith

lemma sum_log_rank_eq_log_factorial {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (U : Finset α) (g : α → ℕ),
      U.card = k → Set.InjOn g (U : Set α) →
      ∑ v ∈ U, Real.log ((U.filter (fun u => g v ≤ g u)).card : ℝ) = Real.log (k.factorial : ℝ)
  | 0, U, _, hcard, _ => by
    rw [card_eq_zero.1 hcard]
    simp
  | k + 1, U, g, hcard, hinj => by
    have hUne : U.Nonempty := card_pos.1 (by omega)
    obtain ⟨v0, hv0, hmin⟩ := Finset.exists_min_image U g hUne
    rw [← add_sum_erase U _ hv0]
    have hflt0 : U.filter (fun u => g v0 ≤ g u) = U := by
      ext u
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hu => hmin u hu
    rw [hflt0, hcard]
    have herase_card : (U.erase v0).card = k := by
      rw [card_erase_of_mem hv0, hcard]; simp
    have herase_inj : Set.InjOn g ((U.erase v0 : Finset α) : Set α) :=
      hinj.mono (by simp)
    have hcongr : ∑ v ∈ U.erase v0, Real.log ((U.filter (fun u => g v ≤ g u)).card : ℝ) =
        ∑ v ∈ U.erase v0, Real.log (((U.erase v0).filter (fun u => g v ≤ g u)).card : ℝ) := by
      refine sum_congr rfl fun v hv => ?_
      have hvU : v ∈ U := mem_of_mem_erase hv
      have hvne : v ≠ v0 := ne_of_mem_erase hv
      have hgne : g v ≠ g v0 := fun heq => hvne (hinj hvU hv0 heq)
      have hglt : g v0 < g v := lt_of_le_of_ne (hmin v hvU) (Ne.symm hgne)
      congr 3
      ext u
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨huU, hle⟩
        refine ⟨⟨fun hu0 => ?_, huU⟩, hle⟩
        subst hu0
        omega
      · rintro ⟨⟨_, huU⟩, hle⟩
        exact ⟨huU, hle⟩
    rw [hcongr, sum_log_rank_eq_log_factorial k (U.erase v0) g herase_card herase_inj]
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

def bregAvail {m : ℕ} (A : Fin m → Finset (Fin m))
    (τ σ : Equiv.Perm (Fin m)) (i : Fin m) : ℕ :=
  ((A i).filter (fun j => (τ.symm i).val ≤ (τ.symm (σ.symm j)).val)).card

set_option maxHeartbeats 2000000 in
lemma bregman_step_tau {m : ℕ} (A : Fin m → Finset (Fin m))
    (S : Finset (Equiv.Perm (Fin m)))
    (hS : ∀ σ ∈ S, ∀ i : Fin m, σ i ∈ A i)
    (τ : Equiv.Perm (Fin m)) :
    (S.card : ℝ) * Real.log (S.card : ℝ) ≤
      ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) := by
  classical
  let pref : ℕ → Equiv.Perm (Fin m) → Finset (Equiv.Perm (Fin m)) :=
    fun k σ => S.filter (fun σ' => ∀ l : Fin m, l.val < k → σ' (τ l) = σ (τ l))
  have htele : ∀ σ ∈ S,
      Real.log (S.card : ℝ) =
        ∑ k : Fin m, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) := by
    intro σ hσ
    have hpos_k : ∀ k : ℕ, (0 : ℝ) < ((pref k σ).card : ℝ) := fun k =>
      Nat.cast_pos.2 (card_pos.2 ⟨σ, mem_filter.2 ⟨hσ, fun _ _ => rfl⟩⟩)
    have hdiv : ∀ k : Fin m,
        Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) =
          Real.log ((pref k.val σ).card : ℝ) - Real.log ((pref (k.val + 1) σ).card : ℝ) :=
      fun k => Real.log_div (hpos_k k.val).ne' (hpos_k (k.val + 1)).ne'
    simp_rw [hdiv]
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.log ((pref k σ).card : ℝ) -
      Real.log ((pref (k + 1) σ).card : ℝ)) m]
    rw [Finset.sum_range_sub' (fun k => Real.log ((pref k σ).card : ℝ))]
    have h0 : pref 0 σ = S := by ext σ'; simp [pref]
    have hm : pref m σ = {σ} := by
      ext σ'
      simp only [pref, mem_filter, mem_singleton]
      constructor
      · rintro ⟨_, heq⟩
        apply Equiv.ext
        intro i
        have := heq (τ.symm i) (τ.symm i).isLt
        simpa using this
      · rintro rfl; exact ⟨hσ, fun _ _ => rfl⟩
    rw [h0, hm, card_singleton, Nat.cast_one, Real.log_one, sub_zero]
  have hlhs : (S.card : ℝ) * Real.log (S.card : ℝ) =
      ∑ k : Fin m, ∑ σ ∈ S,
        Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) := by
    rw [sum_comm]
    calc (S.card : ℝ) * Real.log (S.card : ℝ)
        = ∑ _σ ∈ S, Real.log (S.card : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ = _ := sum_congr rfl fun σ hσ => htele σ hσ
  have hrhs : ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) =
      ∑ k : Fin m, ∑ σ ∈ S, Real.log (bregAvail A τ σ (τ k) : ℝ) := by
    have h1 : ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ) =
        ∑ σ ∈ S, ∑ k : Fin m, Real.log (bregAvail A τ σ (τ k) : ℝ) :=
      sum_congr rfl fun σ _ => (Equiv.sum_comp τ (fun i => Real.log (bregAvail A τ σ i : ℝ))).symm
    rw [h1, sum_comm]
  rw [hlhs, hrhs]
  refine sum_le_sum fun k _ => ?_
  let key : Equiv.Perm (Fin m) → (Fin m → Option (Fin m)) :=
    fun σ l => if l.val < k.val then some (σ (τ l)) else none
  have hkey_eq : ∀ σ1 σ2, key σ1 = key σ2 ↔ ∀ l : Fin m, l.val < k.val → σ1 (τ l) = σ2 (τ l) := by
    intro σ1 σ2
    constructor
    · intro h l hl
      have := congrFun h l
      simp only [key, if_pos hl, Option.some.injEq] at this
      exact this
    · intro h
      funext l
      dsimp only [key]
      split_ifs with hl
      · exact congrArg some (h l hl)
      · rfl
  rw [← sum_fiberwise_of_maps_to (g := key) (t := S.image key) (fun σ hσ => mem_image_of_mem key hσ),
    ← sum_fiberwise_of_maps_to (g := key) (t := S.image key) (fun σ hσ => mem_image_of_mem key hσ)]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨σ0, hσ0S, rfl⟩ := mem_image.1 hc
  obtain ⟨E, hEdef⟩ : ∃ E, E = S.filter (fun σ => key σ = key σ0) := ⟨_, rfl⟩
  rw [← hEdef]
  have memE : ∀ σ, σ ∈ E ↔ σ ∈ S ∧ key σ = key σ0 := by
    intro σ; rw [hEdef]; exact mem_filter
  have mem_pref : ∀ (j : ℕ) (σ σ' : Equiv.Perm (Fin m)),
      σ' ∈ pref j σ ↔ σ' ∈ S ∧ ∀ l : Fin m, l.val < j → σ' (τ l) = σ (τ l) := by
    intro j σ σ'; exact mem_filter
  have hE_eq : ∀ σ ∈ E, pref k.val σ = E := by
    intro σ hσ
    have hσkey : key σ = key σ0 := ((memE σ).1 hσ).2
    ext σ'
    rw [mem_pref, memE]
    constructor
    · rintro ⟨hσ'S, h⟩
      exact ⟨hσ'S, ((hkey_eq σ' σ).2 h).trans hσkey⟩
    · rintro ⟨hσ'S, h⟩
      exact ⟨hσ'S, (hkey_eq σ' σ).1 (h.trans hσkey.symm)⟩
  have havail_const : ∀ σ ∈ E, bregAvail A τ σ (τ k) = bregAvail A τ σ0 (τ k) := by
    intro σ hσ
    have hσkey : ∀ l : Fin m, l.val < k.val → σ (τ l) = σ0 (τ l) :=
      (hkey_eq σ σ0).1 ((memE σ).1 hσ).2
    unfold bregAvail
    congr 1
    apply filter_congr
    intro j _
    simp only [Equiv.symm_apply_apply]
    have hiff : ∀ (π : Equiv.Perm (Fin m)),
        k.val ≤ (τ.symm (π.symm j)).val ↔ ∀ l : Fin m, l.val < k.val → π (τ l) ≠ j := by
      intro π
      constructor
      · intro hle l hl heq
        have : π.symm j = τ l := by rw [← heq, Equiv.symm_apply_apply]
        rw [this, Equiv.symm_apply_apply] at hle
        omega
      · intro h
        by_contra hlt
        exact h (τ.symm (π.symm j)) (not_le.mp hlt) (by simp)
    rw [hiff σ, hiff σ0]
    refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
    · rw [← hσkey l hl]; exact h l hl
    · rw [hσkey l hl]; exact h l hl
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = E.image (fun σ => σ (τ k)) := ⟨_, rfl⟩
  have hY_sub : Y ⊆ (A (τ k)).filter (fun j =>
      (τ.symm (τ k)).val ≤ (τ.symm (σ0.symm j)).val) := by
    intro j hj
    rw [hYdef] at hj
    obtain ⟨σ, hσE, rfl⟩ := mem_image.1 hj
    have hσS : σ ∈ S := ((memE σ).1 hσE).1
    have hσkey : ∀ l : Fin m, l.val < k.val → σ (τ l) = σ0 (τ l) :=
      (hkey_eq σ σ0).1 ((memE σ).1 hσE).2
    refine mem_filter.2 ⟨hS σ hσS (τ k), ?_⟩
    rw [Equiv.symm_apply_apply]
    by_contra hlt
    have hlt := not_le.mp hlt
    obtain ⟨l, hldef⟩ : ∃ l, l = τ.symm (σ0.symm (σ (τ k))) := ⟨_, rfl⟩
    rw [← hldef] at hlt
    have hl_eq : σ0 (τ l) = σ (τ k) := by simp [hldef]
    have hkl : σ (τ l) = σ (τ k) := (hσkey l hlt).trans hl_eq
    have hlt_eq : l = k := τ.injective (σ.injective hkl)
    rw [hlt_eq] at hlt
    exact lt_irrefl _ hlt
  have hY_le : Y.card ≤ bregAvail A τ σ0 (τ k) := by
    unfold bregAvail; exact card_le_card hY_sub
  have hσ0E : σ0 ∈ E := (memE σ0).2 ⟨hσ0S, rfl⟩
  have hmY : ∀ σ ∈ E, σ (τ k) ∈ Y := by
    intro σ hσ
    rw [hYdef]; exact mem_image_of_mem (fun σ => σ (τ k)) hσ
  have hY_ne : Y.Nonempty := ⟨_, hmY σ0 hσ0E⟩
  have hpart : ∑ σ ∈ E, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ)) =
      ∑ y ∈ Y, ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) *
        Real.log ((E.card : ℝ) / ((E.filter (fun σ => σ (τ k) = y)).card : ℝ)) := by
    rw [← sum_fiberwise_of_maps_to (g := fun σ => σ (τ k)) (t := Y) hmY]
    refine sum_congr rfl fun y hy => ?_
    have hinner : ∀ σ ∈ E.filter (fun σ => σ (τ k) = y),
        pref (k.val + 1) σ = E.filter (fun σ' => σ' (τ k) = y) := by
      intro σ hσ
      have ⟨hσE, hσy⟩ := mem_filter.1 hσ
      ext σ'
      rw [mem_pref, mem_filter, memE]
      constructor
      · rintro ⟨hσ'S, hall⟩
        have hk_lt : k.val < k.val + 1 := Nat.lt_succ_self _
        have h1 : key σ' = key σ0 :=
          ((hkey_eq σ' σ).2 fun l hl => hall l (by omega)).trans ((memE σ).1 hσE).2
        exact ⟨⟨hσ'S, h1⟩, (hall k hk_lt).trans hσy⟩
      · rintro ⟨⟨hσ'S, h1⟩, h2⟩
        refine ⟨hσ'S, fun l hl => ?_⟩
        by_cases hlk : l.val < k.val
        · exact (hkey_eq σ' σ).1 (h1.trans ((memE σ).1 hσE).2.symm) l hlk
        · have hle : l = k := Fin.ext (by omega)
          subst hle
          exact h2.trans hσy.symm
    calc ∑ σ ∈ E.filter (fun σ => σ (τ k) = y),
          Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ))
        = ∑ _σ ∈ E.filter (fun σ => σ (τ k) = y),
            Real.log ((E.card : ℝ) / ((E.filter (fun σ' => σ' (τ k) = y)).card : ℝ)) :=
          sum_congr rfl fun σ hσ => by rw [hE_eq σ (mem_filter.1 hσ).1, hinner σ hσ]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsum_E : ∑ y ∈ Y, ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) = (E.card : ℝ) := by
    have hnat : E.card = ∑ y ∈ Y, (E.filter (fun σ => σ (τ k) = y)).card :=
      card_eq_sum_card_fiberwise hmY
    exact_mod_cast hnat.symm
  have hf_pos : ∀ y ∈ Y, (0 : ℝ) < ((E.filter (fun σ => σ (τ k) = y)).card : ℝ) := by
    intro y hy
    rw [hYdef] at hy
    obtain ⟨σ, hσE, rfl⟩ := mem_image.1 hy
    exact Nat.cast_pos.2 (card_pos.2 ⟨σ, mem_filter.2 ⟨hσE, rfl⟩⟩)
  have jen : ∀ f : Fin m → ℝ, (∀ y ∈ Y, 0 < f y) → ∑ y ∈ Y, f y = (E.card : ℝ) →
      ∑ y ∈ Y, f y * Real.log ((E.card : ℝ) / f y) ≤ (E.card : ℝ) * Real.log (Y.card : ℝ) := by
    intro f hf hs
    have h := sum_mul_log_div_le Y f hY_ne hf
    rwa [hs] at h
  have hjensen := jen _ hf_pos hsum_E
  have hlog_le : Real.log (Y.card : ℝ) ≤ Real.log (bregAvail A τ σ0 (τ k) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.2 hY_ne.card_pos) (Nat.cast_le.2 hY_le)
  calc ∑ σ ∈ E, Real.log (((pref k.val σ).card : ℝ) / ((pref (k.val + 1) σ).card : ℝ))
      ≤ (E.card : ℝ) * Real.log (Y.card : ℝ) := by rw [hpart]; exact hjensen
    _ ≤ (E.card : ℝ) * Real.log (bregAvail A τ σ0 (τ k) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
    _ = ∑ _σ ∈ E, Real.log (bregAvail A τ σ0 (τ k) : ℝ) := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ σ ∈ E, Real.log (bregAvail A τ σ (τ k) : ℝ) :=
        sum_congr rfl fun σ hσ => by rw [havail_const σ hσ]

lemma bregman_avg_tau {m : ℕ} (A : Fin m → Finset (Fin m))
    (σ : Equiv.Perm (Fin m)) (i : Fin m) (hAi : σ i ∈ A i) :
    ((A i).card : ℝ) * ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ) =
      (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Real.log ((A i).card.factorial : ℝ) := by
  classical
  let U : Finset (Fin m) := (A i).map σ.symm.toEmbedding
  have hU_mem : ∀ u, u ∈ U ↔ σ u ∈ A i := by
    intro u
    simp only [U, mem_map_equiv, Equiv.symm_symm]
  have hU_card : U.card = (A i).card := card_map _
  have hiU : i ∈ U := (hU_mem i).2 hAi
  let rnk : Equiv.Perm (Fin m) → Fin m → ℕ :=
    fun τ v => (U.filter (fun u => (τ.symm v).val ≤ (τ.symm u).val)).card
  have havail_eq : ∀ τ : Equiv.Perm (Fin m), bregAvail A τ σ i = rnk τ i := by
    intro τ
    unfold bregAvail
    refine card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
    · intro j hj
      have ⟨hA, hle⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨(hU_mem _).2 (by simpa using hA), hle⟩
    · intro j1 _ j2 _ h; exact σ.symm.injective h
    · intro u hu
      have ⟨huU, hle⟩ := mem_filter.1 hu
      refine ⟨σ u, mem_filter.2 ⟨(hU_mem u).1 huU, ?_⟩, Equiv.symm_apply_apply σ u⟩
      simpa using hle
  have hswap_rnk : ∀ (v : Fin m) (hv : v ∈ U) (τ : Equiv.Perm (Fin m)),
      rnk (Equiv.swap i v * τ) i = rnk τ v := by
    intro v hv τ
    have hsymm_mul : ∀ x : Fin m, (Equiv.swap i v * τ).symm x = τ.symm (Equiv.swap i v x) := fun x => by
      apply (Equiv.swap i v * τ).injective
      simp [Equiv.Perm.mul_apply]
    have hmem : ∀ u ∈ U, Equiv.swap i v u ∈ U := by
      intro u huU
      by_cases hui : u = i
      · subst hui; simpa using hv
      · by_cases huv : u = v
        · subst huv; simpa using hiU
        · rw [Equiv.swap_apply_of_ne_of_ne hui huv]; exact huU
    refine card_bij (fun u _ => Equiv.swap i v u) ?_ ?_ ?_
    · intro u hu
      have ⟨huU, hle⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨hmem u huU, ?_⟩
      rwa [hsymm_mul i, hsymm_mul u, Equiv.swap_apply_left] at hle
    · intro u1 _ u2 _ h; exact (Equiv.swap i v).injective h
    · intro w hw
      have ⟨hwU, hle⟩ := mem_filter.1 hw
      refine ⟨Equiv.swap i v w, mem_filter.2 ⟨hmem w hwU, ?_⟩, Equiv.swap_apply_self i v w⟩
      rw [hsymm_mul i, hsymm_mul (Equiv.swap i v w), Equiv.swap_apply_left, Equiv.swap_apply_self]
      exact hle
  calc ((A i).card : ℝ) * ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ)
      = ∑ _v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk τ i : ℝ) := by
        rw [sum_const, nsmul_eq_mul, hU_card]
        congr 1
        exact sum_congr rfl fun τ _ => by rw [havail_eq τ]
    _ = ∑ v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk (Equiv.swap i v * τ) i : ℝ) := by
        refine sum_congr rfl fun v _ => ?_
        exact (Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i v)) (fun τ => Real.log (rnk τ i : ℝ))).symm
    _ = ∑ v ∈ U, ∑ τ : Equiv.Perm (Fin m), Real.log (rnk τ v : ℝ) := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun τ _ => by rw [hswap_rnk v hv τ]
    _ = ∑ τ : Equiv.Perm (Fin m), ∑ v ∈ U, Real.log (rnk τ v : ℝ) := sum_comm
    _ = ∑ _τ : Equiv.Perm (Fin m), Real.log ((A i).card.factorial : ℝ) := by
        refine sum_congr rfl fun τ _ => ?_
        exact sum_log_rank_eq_log_factorial _ U (fun u => (τ.symm u).val) hU_card
          (fun u1 _ u2 _ h => τ.symm.injective (Fin.ext h))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

noncomputable def gfun (r : ℕ) : ℝ := Real.log (r.factorial : ℝ) / r

lemma bregman {m : ℕ} (A : Fin m → Finset (Fin m)) (S : Finset (Equiv.Perm (Fin m)))
    (hS : ∀ σ ∈ S, ∀ i : Fin m, σ i ∈ A i) (hne : S.Nonempty) :
    Real.log (S.card : ℝ) ≤ ∑ i, gfun (A i).card := by
  classical
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hne.card_pos
  set P : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ) with hP
  have hP0 : 0 < P := Nat.cast_pos.2 Fintype.card_pos
  have h1 := sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m)))) =>
    bregman_step_tau A S hS τ
  rw [sum_const, card_univ, nsmul_eq_mul, ← hP] at h1
  have h2 : ∑ τ : Equiv.Perm (Fin m), ∑ σ ∈ S, ∑ i : Fin m, Real.log (bregAvail A τ σ i : ℝ)
      = ∑ σ ∈ S, ∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun σ _ => sum_comm
  have h3 : ∀ σ ∈ S, ∀ i : Fin m, ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ)
      = P * gfun (A i).card := by
    intro σ hσ i
    have h := bregman_avg_tau A σ i (hS σ hσ i)
    have hc : (0:ℝ) < ((A i).card : ℝ) := by
      exact_mod_cast card_pos.2 ⟨σ i, hS σ hσ i⟩
    unfold gfun
    rw [← mul_div_assoc, eq_div_iff hc.ne', mul_comm]
    exact h
  have h4 : ∑ σ ∈ S, ∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ)
      = (S.card : ℝ) * (P * ∑ i, gfun (A i).card) := by
    have h5 : ∀ σ ∈ S, ∑ i : Fin m, ∑ τ : Equiv.Perm (Fin m), Real.log (bregAvail A τ σ i : ℝ)
        = P * ∑ i, gfun (A i).card := by
      intro σ hσ
      rw [mul_sum]
      exact sum_congr rfl fun i _ => h3 σ hσ i
    rw [sum_congr rfl h5, sum_const, nsmul_eq_mul]
  rw [h2, h4] at h1
  have h5 : ((S.card : ℝ) * P) * Real.log (S.card : ℝ)
      ≤ ((S.card : ℝ) * P) * ∑ i, gfun (A i).card := by linarith
  exact le_of_mul_le_mul_left h5 (mul_pos hSpos hP0)

/-! The rare set -/

lemma log_le_two_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith

lemma log_factorial_upper (r : ℕ) (hr : 1 ≤ r) :
    Real.log (r.factorial : ℝ) ≤ 1 + Real.log r / 2 + r * Real.log r - r := by
  have h1 : Stirling.stirlingSeq r ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hpos : 0 < Stirling.stirlingSeq r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos k
  have h2 := Real.log_le_log hpos h1
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at h2
  rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num), Real.log_mul (by norm_num) hr0.ne',
    Real.log_div hr0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h2
  linarith

lemma gfun_le_log (r : ℕ) (hr : 1 ≤ r) : gfun r ≤ Real.log r := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  unfold gfun
  rw [div_le_iff₀ hr0, mul_comm, ← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast r.factorial_pos)
  exact_mod_cast r.factorial_le_pow

lemma gfun_stirling (η : ℝ) (hη : 0 < η) (r : ℕ) (hr : 1 ≤ r) (hbig : 4 / η^2 ≤ r) :
    gfun r ≤ Real.log r - 1 + η := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h1 := log_factorial_upper r hr
  have h2 := log_le_two_sqrt r hr0
  have hs1 : 1 ≤ Real.sqrt r := by
    rw [Real.le_sqrt (by norm_num) hr0.le]; linarith
  have hs2 : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
  have h3 : 2 ≤ η * Real.sqrt r := by
    have h4 : 4 ≤ η^2 * r := by
      rw [div_le_iff₀ (by positivity)] at hbig; linarith
    have h5 : (2:ℝ)^2 ≤ (η * Real.sqrt r)^2 := by
      rw [mul_pow, Real.sq_sqrt hr0.le]; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h5
  have h6 : 1 + Real.log r / 2 ≤ η * r := by
    have := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg r)
    rw [mul_assoc, hs2] at this
    linarith
  unfold gfun
  rw [div_le_iff₀ hr0]
  nlinarith

lemma gfun_tangent (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → gfun n ≤ Real.log n - 1 + η ∧
      ∀ r : ℕ, gfun r ≤ Real.log ((n:ℝ)/2) + 2 * (r:ℝ)/n - 2 + η := by
  obtain ⟨R, hR⟩ := exists_nat_ge (4 / η^2)
  have hR1 : 1 ≤ R := by
    have : (0:ℝ) < 4 / η^2 := by positivity
    have : (0:ℝ) < R := lt_of_lt_of_le this hR
    exact_mod_cast this
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * Real.exp 2 * R)
  refine ⟨max (max N R) 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnR : R ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1
  refine ⟨gfun_stirling η hη n hn1 (hR.trans (by exact_mod_cast hnR)), fun r => ?_⟩
  have hbig : Real.exp 2 * R ≤ (n:ℝ)/2 := by
    have : (N:ℝ) ≤ n := by exact_mod_cast hnN
    linarith
  have hlogbig : 2 + Real.log R ≤ Real.log ((n:ℝ)/2) := by
    have hR0 : (0:ℝ) < R := by exact_mod_cast hR1
    have := Real.log_le_log (by positivity) hbig
    rwa [Real.log_mul (Real.exp_pos 2).ne' hR0.ne', Real.log_exp] at this
  have hq : 0 ≤ 2 * (r:ℝ)/n := by positivity
  by_cases hr : R ≤ r
  · have hr1 : 1 ≤ r := le_trans hR1 hr
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr1
    have h1 := gfun_stirling η hη r hr1 (hR.trans (by exact_mod_cast hr))
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ) < r / ((n:ℝ)/2) by positivity)
    rw [Real.log_div hr0.ne' (by positivity)] at h2
    have e : (r:ℝ) / ((n:ℝ)/2) = 2 * (r:ℝ)/n := by field_simp
    rw [e] at h2
    linarith
  · have h0 : gfun r ≤ Real.log R := by
      rcases Nat.eq_zero_or_pos r with h | h
      · subst h
        unfold gfun
        simp only [Nat.cast_zero, div_zero]
        exact Real.log_nonneg (by exact_mod_cast hR1)
      · refine (gfun_le_log r h).trans (Real.log_le_log (by exact_mod_cast h) ?_)
        exact_mod_cast (not_le.mp hr).le
    linarith

lemma card_small_sets (n k : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (((univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ k)).card : ℝ) * t^k ≤ (1+t)^n := by
  have h1 : (1+t)^n = ∑ T ∈ (univ : Finset (Fin n)).powerset, t^T.card := by
    have h := Finset.prod_one_add (s := (univ : Finset (Fin n))) (f := fun _ => t)
    simpa only [prod_const, card_univ, Fintype.card_fin] using h
  rw [h1, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (sum_le_sum (g := fun T : Finset (Fin n) => t^T.card) ?_)
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity))
  intro T hT
  exact pow_le_pow_of_le_one ht.le ht1 (mem_filter.1 hT).2

lemma rare_bound (η' : ℝ) (hη' : 0 < η') :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (Q : Fin n → Finset (Fin n)),
      2 * (∑ i, (Q i).card) ≤ n^2 → ∀ k : ℕ, (k:ℝ) ≤ 3 * δ₀ * n + 6 →
      ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
          n ≤ (univ.filter (fun i => σ i ∈ Q i)).card + k)).card : ℝ)
        ≤ (n.factorial : ℝ) * Real.exp (-(n:ℝ) * Real.log 2 + η' * n) := by
  classical
  set η := min (η'/4) 1 with hηdef
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hη4 : 4 * η ≤ η' := by
    have := min_le_left (η'/4) 1
    linarith
  set c := 2 - Real.log η with hc
  have hc2 : 2 ≤ c := by
    have := Real.log_nonpos hη.le hη1
    linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨n1, hn1⟩ := gfun_tangent η hη hη1
  obtain ⟨n2, hn2⟩ := exists_nat_ge (6 * c / η)
  refine ⟨η / (3 * c), by positivity, max (max n1 n2) 1, fun n hn Q hQ k hk => ?_⟩
  have hnn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1' : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn1'
  obtain ⟨hg1, hg2⟩ := hn1 n hnn1
  set Ts := (univ : Finset (Fin n)).powerset.filter (fun T => T.card ≤ k) with hTs
  set A : Finset (Fin n) → Fin n → Finset (Fin n) := fun T i => if i ∈ T then univ else Q i with hA
  set S : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun T => univ.filter (fun σ => ∀ i, σ i ∈ A T i) with hSd
  have hsub : univ.filter (fun σ : Equiv.Perm (Fin n) =>
      n ≤ (univ.filter (fun i => σ i ∈ Q i)).card + k) ⊆ Ts.biUnion S := by
    intro σ hσ
    rw [mem_filter] at hσ
    rw [mem_biUnion]
    refine ⟨univ.filter (fun i => ¬ σ i ∈ Q i), ?_, ?_⟩
    · rw [hTs, mem_filter, mem_powerset]
      refine ⟨subset_univ _, ?_⟩
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => σ i ∈ Q i)
      rw [card_univ, Fintype.card_fin] at h
      omega
    · rw [hSd, mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      simp only [hA, mem_filter, mem_univ, true_and]
      by_cases h : σ i ∈ Q i
      · rw [if_neg (not_not.mpr h)]; exact h
      · rw [if_pos h]; exact mem_univ _
  set B : ℝ := (n.factorial : ℝ) * Real.exp (-(n:ℝ) * Real.log 2 + η * n + 2 * k) with hB
  have hfac : (n:ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
    have h := Real.pow_div_factorial_le_exp (n:ℝ) hn0.le n
    have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hf] at h
    have := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hf.ne', Real.log_exp] at this
    linarith
  have heach : ∀ T ∈ Ts, ((S T).card : ℝ) ≤ B := by
    intro T hT
    rw [hTs, mem_filter] at hT
    rcases (S T).eq_empty_or_nonempty with h | h
    · rw [h, card_empty, Nat.cast_zero, hB]
      positivity
    have hbr := bregman (A T) (S T) (fun σ hσ i => (mem_filter.1 hσ).2 i) h
    have hterm : ∀ i, gfun (A T i).card ≤
        (Real.log ((n:ℝ)/2) - 2 + η) + 2 * ((Q i).card : ℝ)/n
          + (if i ∈ T then 2 else 0) := by
      intro i
      by_cases hi : i ∈ T
      · have e : (A T i).card = n := by
          simp only [hA, if_pos hi, card_univ, Fintype.card_fin]
        rw [e, if_pos hi]
        have h2 : Real.log ((n:ℝ)/2) = Real.log n - Real.log 2 :=
          Real.log_div hn0.ne' (by norm_num)
        have h3 := Real.log_two_lt_d9
        have : 0 ≤ 2 * ((Q i).card : ℝ)/n := by positivity
        linarith
      · have e : A T i = Q i := by simp only [hA, if_neg hi]
        rw [e, if_neg hi]
        have := hg2 (Q i).card
        linarith
    have hsum := hbr.trans (sum_le_sum (fun i (_ : i ∈ univ) => hterm i))
    rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at hsum
    have h4 : ∑ i, 2 * ((Q i).card : ℝ)/n ≤ n := by
      rw [← sum_div, ← mul_sum, div_le_iff₀ hn0]
      have : ((2 * ∑ i, (Q i).card : ℕ) : ℝ) ≤ ((n^2 : ℕ) : ℝ) := by exact_mod_cast hQ
      push_cast at this
      linarith
    have h5 : (T.card : ℝ) ≤ k := by exact_mod_cast hT.2
    have h6 : Real.log ((n:ℝ)/2) = Real.log n - Real.log 2 := Real.log_div hn0.ne' (by norm_num)
    have h7 : Real.log ((S T).card : ℝ) ≤ Real.log B := by
      rw [hB, Real.log_mul (by exact_mod_cast n.factorial_ne_zero) (Real.exp_pos _).ne',
        Real.log_exp]
      rw [h6] at hsum
      linarith
    have hpos : (0:ℝ) < ((S T).card : ℝ) := by exact_mod_cast h.card_pos
    have hBpos : 0 < B := by
      rw [hB]
      have : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
      positivity
    exact (Real.log_le_log_iff hpos hBpos).mp h7
  have h1 : ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
      n ≤ (univ.filter (fun i => σ i ∈ Q i)).card + k)).card : ℝ) ≤ (Ts.card : ℝ) * B := by
    have h2 := (card_le_card hsub).trans card_biUnion_le
    have h3 : ((∑ T ∈ Ts, (S T).card : ℕ) : ℝ) ≤ (Ts.card : ℝ) * B := by
      push_cast
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum heach
    exact le_trans (by exact_mod_cast h2) h3
  have h8 : (Ts.card : ℝ) ≤ Real.exp (η * n + k * (-Real.log η)) := by
    have h := card_small_sets n k η hη hη1
    rw [← hTs] at h
    have h9 : (1+η)^n ≤ Real.exp (η * n) := by
      rw [mul_comm, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp η]) _
    have h10 : η^k = Real.exp (k * Real.log η) := by
      rw [Real.exp_nat_mul, Real.exp_log hη]
    have h11 := h.trans h9
    rw [h10] at h11
    rw [← le_div_iff₀ (Real.exp_pos _), ← Real.exp_sub] at h11
    refine h11.trans (le_of_eq ?_)
    congr 1
    ring
  refine h1.trans ((mul_le_mul_of_nonneg_right h8 (by rw [hB]; positivity)).trans ?_)
  rw [hB, mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hkc : (k:ℝ) * c ≤ 2 * (η * n) := by
    have h12 := mul_le_mul_of_nonneg_right hk hc0.le
    have e : (3 * (η / (3 * c)) * n + 6) * c = η * n + 6 * c := by
      field_simp
    rw [e] at h12
    have h13 : 6 * c ≤ η * n := by
      have : (n2:ℝ) ≤ n := by exact_mod_cast hnn2
      have := hn2.trans this
      rw [div_le_iff₀ hη] at this
      linarith
    linarith
  have h14 : 4 * (η * n) ≤ η' * n := by
    have := mul_le_mul_of_nonneg_right hη4 hn0.le
    linarith
  have e2 : (k:ℝ) * c = 2 * k + k * (-Real.log η) := by rw [hc]; ring
  linarith

/-! The fibres of an encoding -/

section Lattice

variable {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
  (p : Option (Fin n × Fin n) → Fin N) (D I O : Finset (Fin N))

def cov (C : Finset (Fin N)) : Prop := ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

def sel (C : Finset (Fin N)) : Prop :=
  cov G C ∧ (∀ B, cov G B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C

def rd (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)

def meet (S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun v => if v ∈ S then v ∈ C1 ∧ v ∈ C2 else v ∈ C1 ∨ v ∈ C2)

def join (S C1 C2 : Finset (Fin N)) : Finset (Fin N) :=
  univ.filter (fun v => if v ∈ S then v ∈ C1 ∨ v ∈ C2 else v ∈ C1 ∧ v ∈ C2)

variable (S : Finset (Fin N))

lemma mem_meet (C1 C2 : Finset (Fin N)) (v : Fin N) :
    v ∈ meet S C1 C2 ↔ if v ∈ S then v ∈ C1 ∧ v ∈ C2 else v ∈ C1 ∨ v ∈ C2 := by
  simp [meet]

lemma mem_join (C1 C2 : Finset (Fin N)) (v : Fin N) :
    v ∈ join S C1 C2 ↔ if v ∈ S then v ∈ C1 ∨ v ∈ C2 else v ∈ C1 ∧ v ∈ C2 := by
  simp [join]

lemma lattice_closed
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (C1 C2 : Finset (Fin N)) (h1 : sel G w I O C1) (h2 : sel G w I O C2)
    (hD : ∀ v ∈ D, v ∈ C1 ↔ v ∈ C2) :
    (sel G w I O (meet S C1 C2) ∧ ∀ v ∈ D, v ∈ meet S C1 C2 ↔ v ∈ C1) ∧
    (sel G w I O (join S C1 C2) ∧ ∀ v ∈ D, v ∈ join S C1 C2 ↔ v ∈ C1) := by
  have mD : ∀ v ∈ D, v ∈ meet S C1 C2 ↔ v ∈ C1 := by
    intro v hv
    rw [mem_meet, ← hD v hv]
    simp
  have jD : ∀ v ∈ D, v ∈ join S C1 C2 ↔ v ∈ C1 := by
    intro v hv
    rw [mem_join, ← hD v hv]
    simp
  have key : ∀ X : Finset (Fin N), (X = meet S C1 C2 ∨ X = join S C1 C2) → cov G X := by
    intro X hX e he
    have a := h1.1 e he
    have b := h2.1 e he
    have XD : ∀ v ∈ D, v ∈ X ↔ v ∈ C1 := by
      rcases hX with rfl | rfl
      · exact mD
      · exact jD
    have both : ∀ v, v ∈ C1 → v ∈ C2 → v ∈ X := by
      intro v x y
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
    by_cases d1 : e.1 ∈ D
    · by_cases m : e.1 ∈ C1
      · exact Or.inl ((XD _ d1).2 m)
      · have m2 : e.1 ∉ C2 := fun h => m ((hD _ d1).2 h)
        exact Or.inr (both _ (a.resolve_left m) (b.resolve_left m2))
    by_cases d2 : e.2 ∈ D
    · by_cases m : e.2 ∈ C1
      · exact Or.inr ((XD _ d2).2 m)
      · have m2 : e.2 ∉ C2 := fun h => m ((hD _ d2).2 h)
        exact Or.inl (both _ (a.resolve_right m) (b.resolve_right m2))
    have hb := hbip e he d1 d2
    by_cases s1 : e.1 ∈ S
    · have s2 : e.2 ∉ S := hb.1 s1
      rcases hX with rfl | rfl
      · simp only [mem_meet, if_pos s1, if_neg s2]; tauto
      · simp only [mem_join, if_pos s1, if_neg s2]; tauto
    · have s2 : e.2 ∈ S := by
        by_contra h; exact s1 (hb.2 h)
      rcases hX with rfl | rfl
      · simp only [mem_meet, if_neg s1, if_pos s2]; tauto
      · simp only [mem_join, if_neg s1, if_pos s2]; tauto
  have cm := key _ (Or.inl rfl)
  have cj := key _ (Or.inr rfl)
  have hsum : (meet S C1 C2).sum w + (join S C1 C2).sum w = C1.sum w + C2.sum w := by
    have hrew : ∀ X : Finset (Fin N), X.sum w = ∑ v : Fin N, if v ∈ X then w v else 0 := by
      intro X; rw [sum_ite_mem, univ_inter]
    rw [hrew (meet S C1 C2), hrew (join S C1 C2), hrew C1, hrew C2, ← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [mem_meet, mem_join]
    by_cases s : v ∈ S <;> by_cases x : v ∈ C1 <;> by_cases y : v ∈ C2 <;> simp [s, x, y]
  have e12 : C1.sum w = C2.sum w := le_antisymm (h1.2.1 C2 h2.1) (h2.2.1 C1 h1.1)
  have l1 := h1.2.1 _ cm
  have l2 := h1.2.1 _ cj
  have lm : (meet S C1 C2).sum w ≤ C1.sum w := by omega
  have lj : (join S C1 C2).sum w ≤ C1.sum w := by omega
  have io : ∀ X : Finset (Fin N), (X = meet S C1 C2 ∨ X = join S C1 C2) →
      I ⊆ X ∧ Disjoint O X := by
    intro X hX
    constructor
    · intro v hv
      have x := h1.2.2.1 hv
      have y := h2.2.2.1 hv
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
    · rw [disjoint_left]
      intro v hv
      have x := disjoint_left.1 h1.2.2.2 hv
      have y := disjoint_left.1 h2.2.2.2 hv
      rcases hX with rfl | rfl
      · rw [mem_meet]; split <;> simp [x, y]
      · rw [mem_join]; split <;> simp [x, y]
  exact ⟨⟨⟨cm, fun B hB => lm.trans (h1.2.1 B hB), io _ (Or.inl rfl)⟩, mD⟩,
    ⟨⟨cj, fun B hB => lj.trans (h1.2.1 B hB), io _ (Or.inr rfl)⟩, jD⟩⟩

def fib (Z : Finset (Fin N)) [DecidablePred (fun σ : Equiv.Perm (Fin n) =>
    ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)] : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (fun σ => ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)

lemma same_D {C1 C2 Z : Finset (Fin N)} (h1 : C1 ∩ D = Z) (h2 : C2 ∩ D = Z) :
    ∀ v ∈ D, v ∈ C1 ↔ v ∈ C2 := by
  intro v hv
  have a : v ∈ C1 ∩ D ↔ v ∈ C2 ∩ D := by rw [h1, h2]
  simpa [hv] using a

lemma trace_eq {C1 X Z : Finset (Fin N)} (h1 : C1 ∩ D = Z) (h : ∀ v ∈ D, v ∈ X ↔ v ∈ C1) :
    X ∩ D = Z := by
  rw [← h1]
  ext v
  simp only [mem_inter]
  exact and_congr_left (h v)

lemma exists_bottom
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (Z : Finset (Fin N)) (F : Finset (Finset (Fin N))) (hne : F.Nonempty)
    (hF : ∀ C ∈ F, sel G w I O C ∧ C ∩ D = Z) :
    ∃ B, sel G w I O B ∧ B ∩ D = Z ∧ ∀ C ∈ F, ∀ v,
      (v ∈ S → v ∈ B → v ∈ C) ∧ (v ∉ S → v ∈ C → v ∈ B) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton C =>
    obtain ⟨a, b⟩ := hF C (mem_singleton_self _)
    refine ⟨C, a, b, fun C' hC' v => ?_⟩
    rw [mem_singleton.1 hC']
    exact ⟨fun _ h => h, fun _ h => h⟩
  | cons C F' hC hne ih =>
    obtain ⟨B, hB, hBD, hdom⟩ := ih (fun X hX => hF X (mem_cons_of_mem hX))
    obtain ⟨a, b⟩ := hF C (mem_cons_self _ _)
    have L := (lattice_closed G w D I O S hbip C B a hB (same_D D b hBD)).1
    refine ⟨meet S C B, L.1, trace_eq D b L.2, fun X hX v => ?_⟩
    rcases mem_cons.1 hX with rfl | hX
    · constructor
      · intro s h
        rw [mem_meet, if_pos s] at h
        exact h.1
      · intro s h
        rw [mem_meet, if_neg s]
        exact Or.inl h
    · constructor
      · intro s h
        rw [mem_meet, if_pos s] at h
        exact (hdom X hX v).1 s h.2
      · intro s h
        rw [mem_meet, if_neg s]
        exact Or.inr ((hdom X hX v).2 s h)

end Lattice

/-! Lattices of sets with a sign -/

lemma chain_bound {α : Type*} [DecidableEq α] (Y : Finset (Finset α))
    (hcl : ∀ a ∈ Y, ∀ b ∈ Y, a ∩ b ∈ Y ∧ a ∪ b ∈ Y) (h0 : ∅ ∈ Y)
    (s : Finset α → Prop)
    (hmono : (∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → s a → s b) ∨ (∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → s b → s a))
    (hstep : ∀ a ∈ Y, ∀ b ∈ Y, a ⊆ b → a ≠ b → 2 ≤ (b \ a).card ∧
      ((s a ↔ s b) → 3 ≤ (b \ a).card)) :
    ∀ U ∈ Y, ∃ m : ℕ, (Y.filter (fun a => a ⊆ U)).card ≤ 2^m ∧
      3*m ≤ U.card + 1 ∧ ((s ∅ ↔ s U) → 3*m ≤ U.card) := by
  intro U
  induction U using Finset.strongInduction with
  | _ U ih =>
    intro hU
    by_cases hUe : U = ∅
    · subst hUe
      refine ⟨0, ?_, by omega, fun _ => by omega⟩
      have : Y.filter (fun a => a ⊆ ∅) ⊆ {∅} := by
        intro a ha
        rw [mem_filter, subset_empty] at ha
        rw [mem_singleton]
        exact ha.2
      simpa using card_le_card this
    set P := Y.filter (fun a => a ⊆ U ∧ a ≠ U) with hP
    have hPne : P.Nonempty := ⟨∅, by
      rw [hP, mem_filter]; exact ⟨h0, empty_subset _, Ne.symm hUe⟩⟩
    obtain ⟨V, hV, hmax⟩ := exists_max_image P card hPne
    rw [hP, mem_filter] at hV
    obtain ⟨hVY, hVU, hVne⟩ := hV
    have hVs : V ⊂ U := lt_of_le_of_ne hVU hVne
    obtain ⟨m, hm1, hm2, hm3⟩ := ih V hVs hVY
    have hsub : Y.filter (fun a => a ⊆ U) ⊆
        Y.filter (fun a => a ⊆ V) ∪ (Y.filter (fun a => a ⊆ V)).image (fun a => a ∪ (U \ V)) := by
      intro a ha
      rw [mem_filter] at ha
      obtain ⟨haY, haU⟩ := ha
      rw [mem_union]
      by_cases hc : V ∪ a = U
      · right
        rw [mem_image]
        refine ⟨a ∩ V, ?_, ?_⟩
        · rw [mem_filter]
          exact ⟨(hcl a haY V hVY).1, inter_subset_right⟩
        · ext x
          have h1 : x ∈ V ∨ x ∈ a ↔ x ∈ U := by rw [← mem_union, hc]
          have h2 : x ∈ V → x ∈ U := fun h => hVU h
          simp only [mem_union, mem_inter, mem_sdiff]
          tauto
      · left
        rw [mem_filter]
        refine ⟨haY, ?_⟩
        have hin : V ∪ a ∈ P := by
          rw [hP, mem_filter]
          exact ⟨(hcl V hVY a haY).2, union_subset hVU haU, hc⟩
        have heq : V = V ∪ a := eq_of_subset_of_card_le subset_union_left (hmax _ hin)
        rw [heq]
        exact subset_union_right
    have hcount : (Y.filter (fun a => a ⊆ U)).card ≤ 2^(m+1) := by
      refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
      have := card_image_le (s := Y.filter (fun a => a ⊆ V)) (f := fun a => a ∪ (U \ V))
      rw [pow_succ]
      omega
    have hcard : (U \ V).card + V.card = U.card := card_sdiff_add_card_eq_card hVU
    obtain ⟨hd2, hd3⟩ := hstep V hVY U hU hVU hVne
    refine ⟨m+1, hcount, ?_⟩
    by_cases hs : (s V ↔ s U)
    · have := hd3 hs
      refine ⟨by omega, fun h => ?_⟩
      have := hm3 (h.trans hs.symm)
      omega
    · have h0V : (s ∅ ↔ s V) := by
        rcases hmono with h | h
        · have a := h ∅ h0 V hVY (empty_subset _)
          have b := h V hVY U hU hVU
          by_cases x : s V
          · exact absurd ⟨fun _ => b x, fun _ => x⟩ hs
          · exact ⟨fun y => a y, fun y => absurd y x⟩
        · have a := h ∅ h0 V hVY (empty_subset _)
          have b := h V hVY U hU hVU
          by_cases x : s V
          · exact ⟨fun _ => x, fun _ => a x⟩
          · exact absurd ⟨fun y => absurd y x, fun y => b y⟩ hs
      have := hm3 h0V
      refine ⟨by omega, fun h => ?_⟩
      exact absurd (h0V.symm.trans h) hs

lemma perm_diff {n : ℕ} (f g : Equiv.Perm (Fin n)) (B : Finset (Fin n))
    (hB : ∀ i, i ∈ B ↔ f i ≠ g i) (hne : B.Nonempty) :
    2 ≤ B.card ∧ (Equiv.Perm.sign f = Equiv.Perm.sign g → 3 ≤ B.card) := by
  have himg : ∀ i ∈ B, f.symm (g i) ∈ B ∧ f.symm (g i) ≠ i := by
    intro i hi
    have hi' := (hB i).1 hi
    have h1 : f.symm (g i) ≠ i := by
      intro h
      apply hi'
      conv_lhs => rw [← h]
      simp
    refine ⟨?_, h1⟩
    rw [hB, Equiv.apply_symm_apply]
    intro h
    exact h1 (g.injective h.symm)
  obtain ⟨i, hi⟩ := hne
  have h2 : 2 ≤ B.card := by
    have := one_lt_card.2 ⟨_, (himg i hi).1, i, hi, (himg i hi).2⟩
    omega
  refine ⟨h2, fun hs => ?_⟩
  by_contra h3
  have hc : B.card = 2 := by omega
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
  have hg : g = f * Equiv.swap a b := by
    apply Equiv.ext
    intro x
    rw [Equiv.Perm.mul_apply]
    have key : ∀ x y : Fin n, x ≠ y → ({a, b} : Finset (Fin n)) = {x, y} → g x = f y := by
      intro x y _ he
      have hx : x ∈ ({a, b} : Finset (Fin n)) := by rw [he]; simp
      obtain ⟨m1, m2⟩ := himg x hx
      rw [he, mem_insert, mem_singleton] at m1
      have := m1.resolve_left m2
      rw [← this, Equiv.apply_symm_apply]
    by_cases xa : x = a
    · subst xa
      rw [Equiv.swap_apply_left]
      exact key x b hab rfl
    by_cases xb : x = b
    · subst xb
      rw [Equiv.swap_apply_right]
      exact key x a (Ne.symm hab) (pair_comm _ _)
    rw [Equiv.swap_apply_of_ne_of_ne xa xb]
    by_contra h
    have : x ∈ ({a, b} : Finset (Fin n)) := (hB x).2 (Ne.symm h)
    simp [xa, xb] at this
  rw [hg, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab, mul_neg, mul_one] at hs
  rcases Int.units_eq_one_or (Equiv.Perm.sign f) with x | x <;> rw [x] at hs <;>
    exact absurd hs (by decide)

lemma fib_structure {n N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Option (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread : ∀ C, sel G w I O C → ∃ σ, rd p C σ)
    (Z : Finset (Fin N)) (F : Finset (Equiv.Perm (Fin n)))
    (hF : ∀ σ, σ ∈ F ↔ ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)
    (hne : F.Nonempty) :
    ∃ (m : ℕ) (σ0 σ1 : Equiv.Perm (Fin n)) (Δ : Finset (Fin n)),
      σ0 ∈ F ∧ σ1 ∈ F ∧ F.card ≤ 2^m ∧ 3*m ≤ Δ.card + 1 ∧
      ∀ i ∈ Δ, p (some (i, σ0 i)) ∉ S ∧ p (some (i, σ1 i)) ∈ S := by
  classical
  have hch : ∀ σ : F, ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ.1 := fun σ => (hF σ.1).1 σ.2
  choose C hCsel hCD hCrd using hch
  set Fam := (univ : Finset F).image C with hFam
  have hFamne : Fam.Nonempty := by
    obtain ⟨σ, hσ⟩ := hne
    exact ⟨C ⟨σ, hσ⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hFamok : ∀ X ∈ Fam, sel G w I O X ∧ X ∩ D = Z := by
    intro X hX
    obtain ⟨σ, _, rfl⟩ := mem_image.1 hX
    exact ⟨hCsel σ, hCD σ⟩
  obtain ⟨B0, hB0, hB0D, hdom0⟩ := exists_bottom G w D I O S hbip Z Fam hFamne hFamok
  have hbipc : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ Sᶜ ↔ e.2 ∉ Sᶜ) := by
    intro e he h1 h2
    have := hbip e he h1 h2
    simp only [mem_compl]
    tauto
  obtain ⟨B1, hB1, hB1D, hdom1⟩ := exists_bottom G w D I O Sᶜ hbipc Z Fam hFamne hFamok
  obtain ⟨σ0, h0⟩ := hread B0 hB0
  obtain ⟨σ1, h1⟩ := hread B1 hB1
  have m0 : σ0 ∈ F := (hF _).2 ⟨B0, hB0, hB0D, h0⟩
  have m1 : σ1 ∈ F := (hF _).2 ⟨B1, hB1, hB1D, h1⟩
  have mem_row : ∀ (X : Finset (Fin N)) (σ : Equiv.Perm (Fin n)), rd p X σ → ∀ i,
      p (some (i, σ i)) ∈ X := fun X σ h i => (h.1 i (σ i)).2 rfl
  have two : ∀ σ ∈ F, ∀ i, σ i = σ0 i ∨ σ i = σ1 i := by
    intro σ hσ i
    set s : F := ⟨σ, hσ⟩ with hs
    have hX : C s ∈ Fam := mem_image_of_mem _ (mem_univ _)
    have hm : p (some (i, σ i)) ∈ C s := mem_row _ _ (hCrd s) i
    by_cases hd : p (some (i, σ i)) ∈ D
    · left
      have : p (some (i, σ i)) ∈ B0 := (same_D D (hCD s) hB0D _ hd).1 hm
      exact ((h0.1 i (σ i)).1 this).symm
    by_cases hS : p (some (i, σ i)) ∈ S
    · right
      have : p (some (i, σ i)) ∈ B1 := (hdom1 _ hX _).2 (by simpa using hS) hm
      exact ((h1.1 i (σ i)).1 this).symm
    · left
      have : p (some (i, σ i)) ∈ B0 := (hdom0 _ hX _).2 hS hm
      exact ((h0.1 i (σ i)).1 this).symm
  set Δ := univ.filter (fun i => σ0 i ≠ σ1 i) with hΔ
  have hΔm : ∀ i, i ∈ Δ ↔ σ0 i ≠ σ1 i := by
    intro i; simp [hΔ]
  have col : ∀ i ∈ Δ, (p (some (i, σ0 i)) ∉ D ∧ p (some (i, σ0 i)) ∉ S) ∧
      (p (some (i, σ1 i)) ∉ D ∧ p (some (i, σ1 i)) ∈ S) := by
    intro i hi
    rw [hΔm] at hi
    have a0 : p (some (i, σ0 i)) ∈ B0 := mem_row _ _ h0 i
    have a1 : p (some (i, σ1 i)) ∈ B1 := mem_row _ _ h1 i
    have b0 : p (some (i, σ0 i)) ∉ B1 := fun h => hi ((h1.1 _ _).1 h).symm
    have b1 : p (some (i, σ1 i)) ∉ B0 := fun h => hi ((h0.1 _ _).1 h)
    have d0 : p (some (i, σ0 i)) ∉ D := fun h => b0 ((same_D D hB0D hB1D _ h).1 a0)
    have d1 : p (some (i, σ1 i)) ∉ D := fun h => b1 ((same_D D hB0D hB1D _ h).2 a1)
    obtain ⟨σ', hσ'⟩ := hFamne
    refine ⟨⟨d0, fun hS => ?_⟩, ⟨d1, ?_⟩⟩
    · have x := (hdom0 σ' hσ' _).1 hS a0
      exact b0 ((hdom1 σ' hσ' _).2 (by simpa using hS) x)
    · by_contra hS
      have x := (hdom1 σ' hσ' _).1 (by simpa using hS) a1
      exact b1 ((hdom0 σ' hσ' _).2 hS x)
  set Y : Equiv.Perm (Fin n) → Finset (Fin n) := fun σ => univ.filter (fun i => σ i ≠ σ0 i) with hY
  have hYm : ∀ σ i, i ∈ Y σ ↔ σ i ≠ σ0 i := by
    intro σ i; simp [hY]
  have Yport : ∀ (X : Finset (Fin N)) σ, σ ∈ F → rd p X σ → ∀ i ∈ Δ,
      (i ∈ Y σ ↔ p (some (i, σ1 i)) ∈ X) := by
    intro X σ hσ hX i hi
    rw [hYm, hX.1]
    rw [hΔm] at hi
    rcases two σ hσ i with h | h
    · rw [h]
      exact ⟨fun x => absurd rfl x, fun x => absurd x hi⟩
    · rw [h]
      exact ⟨fun _ => rfl, fun _ => Ne.symm hi⟩
  have Ysub : ∀ σ ∈ F, Y σ ⊆ Δ := by
    intro σ hσ i hi
    rw [hYm] at hi
    rw [hΔm]
    intro h
    rcases two σ hσ i with x | x
    · exact hi x
    · exact hi (x.trans h.symm)
  have Yinj : Set.InjOn Y F := by
    intro a ha b hb h
    apply Equiv.ext
    intro i
    have : i ∈ Y a ↔ i ∈ Y b := by rw [h]
    rw [hYm, hYm] at this
    rcases two a ha i with x | x <;> rcases two b hb i with y | y
    · rw [x, y]
    · by_contra hne'
      have : b i ≠ σ0 i := fun e => hne' (x.trans e.symm)
      tauto
    · by_contra hne'
      have : a i ≠ σ0 i := fun e => hne' (e.trans y.symm)
      tauto
    · rw [x, y]
  have lat : ∀ a ∈ F, ∀ b ∈ F, ∀ Xa Xb, sel G w I O Xa → Xa ∩ D = Z → rd p Xa a →
      sel G w I O Xb → Xb ∩ D = Z → rd p Xb b →
      ∀ X, (X = meet S Xa Xb ∨ X = join S Xa Xb) →
        ∃ c ∈ F, rd p X c ∧
          Y c = (if X = meet S Xa Xb then Y a ∩ Y b else Y a ∪ Y b) := by
    intro a ha b hb Xa Xb sa da ra sb db rb X hX
    have L := lattice_closed G w D I O S hbip Xa Xb sa sb (same_D D da db)
    have hXs : sel G w I O X ∧ X ∩ D = Z := by
      rcases hX with rfl | rfl
      · exact ⟨L.1.1, trace_eq D da L.1.2⟩
      · exact ⟨L.2.1, trace_eq D da L.2.2⟩
    obtain ⟨c, hc⟩ := hread X hXs.1
    have mc : c ∈ F := (hF _).2 ⟨X, hXs.1, hXs.2, hc⟩
    refine ⟨c, mc, hc, ?_⟩
    ext i
    by_cases hi : i ∈ Δ
    · have hS := (col i hi).2.2
      rw [Yport X c mc hc i hi]
      split
      · rename_i h
        rw [h, mem_meet, if_pos hS, mem_inter, Yport Xa a ha ra i hi, Yport Xb b hb rb i hi]
      · rename_i h
        have h' := hX.resolve_left h
        rw [h', mem_join, if_pos hS, mem_union, Yport Xa a ha ra i hi, Yport Xb b hb rb i hi]
    · have e1 : i ∉ Y c := fun h => hi (Ysub c mc h)
      have e2 : i ∉ Y a := fun h => hi (Ysub a ha h)
      have e3 : i ∉ Y b := fun h => hi (Ysub b hb h)
      split <;> simp [e1, e2, e3]
  have lat2 : ∀ a ∈ F, ∀ b ∈ F, (∃ c ∈ F, Y c = Y a ∩ Y b) ∧ (∃ c ∈ F, Y c = Y a ∪ Y b) := by
    intro a ha b hb
    obtain ⟨Xa, sa, da, ra⟩ := (hF a).1 ha
    obtain ⟨Xb, sb, db, rb⟩ := (hF b).1 hb
    constructor
    · obtain ⟨c, mc, _, e⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inl rfl)
      rw [if_pos rfl] at e
      exact ⟨c, mc, e⟩
    · obtain ⟨c, mc, _, e⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inr rfl)
      by_cases h : join S Xa Xb = meet S Xa Xb
      · obtain ⟨c', mc', _, e'⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inr rfl)
        have hsame : Xa = Xb := by
          ext v
          have : v ∈ join S Xa Xb ↔ v ∈ meet S Xa Xb := by rw [h]
          rw [mem_join, mem_meet] at this
          split at this <;> tauto
        have hab : a = b := by
          apply Equiv.ext
          intro i
          have : p (some (i, a i)) ∈ Xb := hsame ▸ (ra.1 i (a i)).2 rfl
          exact ((rb.1 _ _).1 this).symm
        exact ⟨a, ha, by rw [← hab, union_self]⟩
      · rw [if_neg h] at e
        exact ⟨c, mc, e⟩
  set Ys := F.image Y with hYs
  set s : Finset (Fin n) → Prop := fun U => ∃ σ ∈ F, Y σ = U ∧ Equiv.Perm.sign σ = -1 with hsd
  have sval : ∀ σ ∈ F, (s (Y σ) ↔ Equiv.Perm.sign σ = -1) := by
    intro σ hσ
    constructor
    · rintro ⟨σ', hσ', e, h⟩
      rwa [Yinj hσ' hσ e] at h
    · intro h
      exact ⟨σ, hσ, rfl, h⟩
  have hcl : ∀ a ∈ Ys, ∀ b ∈ Ys, a ∩ b ∈ Ys ∧ a ∪ b ∈ Ys := by
    intro a ha b hb
    obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
    obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
    obtain ⟨⟨c, mc, ec⟩, ⟨d, md, ed⟩⟩ := lat2 σa hσa σb hσb
    exact ⟨mem_image.2 ⟨c, mc, ec⟩, mem_image.2 ⟨d, md, ed⟩⟩
  have Y0 : Y σ0 = ∅ := by
    ext i; simp [hYm]
  have Y1 : Y σ1 = Δ := by
    ext i; rw [hYm, hΔm]; exact ne_comm
  have hmono : (∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → s a → s b) ∨
      (∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → s b → s a) := by
    have key : ∀ a ∈ F, ∀ b ∈ F, Y a ⊆ Y b →
        (p none ∈ S → Equiv.Perm.sign a = -1 → Equiv.Perm.sign b = -1) ∧
        (p none ∉ S → Equiv.Perm.sign b = -1 → Equiv.Perm.sign a = -1) := by
      intro a ha b hb hab
      obtain ⟨Xa, sa, da, ra⟩ := (hF a).1 ha
      obtain ⟨Xb, sb, db, rb⟩ := (hF b).1 hb
      constructor
      · intro hS h
        obtain ⟨c, mc, rc, ec⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inr rfl)
        have ecb : c = b := by
          apply Yinj mc hb
          by_cases hj : join S Xa Xb = meet S Xa Xb
          · rw [if_pos hj] at ec
            have hsame : Xa = Xb := by
              ext v
              have : v ∈ join S Xa Xb ↔ v ∈ meet S Xa Xb := by rw [hj]
              rw [mem_join, mem_meet] at this
              split at this <;> tauto
            have hab' : a = b := by
              apply Equiv.ext
              intro i
              have : p (some (i, a i)) ∈ Xb := hsame ▸ (ra.1 i (a i)).2 rfl
              exact ((rb.1 _ _).1 this).symm
            rw [ec, hab', inter_self]
          · rw [if_neg hj] at ec
            rw [ec, union_eq_right.2 hab]
        have : p none ∈ join S Xa Xb := by
          rw [mem_join, if_pos hS]
          exact Or.inl (ra.2.2 h)
        rw [← ecb]
        exact rc.2.1 this
      · intro hS h
        obtain ⟨c, mc, rc, ec⟩ := lat a ha b hb Xa Xb sa da ra sb db rb _ (Or.inl rfl)
        rw [if_pos rfl, inter_eq_left.2 hab] at ec
        have eca : c = a := Yinj mc ha ec
        have : p none ∈ meet S Xa Xb := by
          rw [mem_meet, if_neg hS]
          exact Or.inr (rb.2.2 h)
        rw [← eca]
        exact rc.2.1 this
    by_cases hS : p none ∈ S
    · left
      intro a ha b hb hab h
      obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
      obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
      rw [sval _ hσa] at h
      rw [sval _ hσb]
      exact (key σa hσa σb hσb hab).1 hS h
    · right
      intro a ha b hb hab h
      obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
      obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
      rw [sval _ hσb] at h
      rw [sval _ hσa]
      exact (key σa hσa σb hσb hab).2 hS h
  have hstep : ∀ a ∈ Ys, ∀ b ∈ Ys, a ⊆ b → a ≠ b → 2 ≤ (b \ a).card ∧
      ((s a ↔ s b) → 3 ≤ (b \ a).card) := by
    intro a ha b hb hab hne'
    obtain ⟨σa, hσa, rfl⟩ := mem_image.1 ha
    obtain ⟨σb, hσb, rfl⟩ := mem_image.1 hb
    have hB : ∀ i, i ∈ Y σb \ Y σa ↔ σa i ≠ σb i := by
      intro i
      rw [mem_sdiff]
      constructor
      · rintro ⟨x, y⟩ e
        rw [hYm] at x y
        exact x (e.symm.trans (not_not.mp y))
      · intro h
        by_cases x : i ∈ Y σa
        · have y := hab x
          have hi := Ysub σa hσa x
          rw [hYm] at x y
          rw [hΔm] at hi
          exfalso
          apply h
          rcases two σa hσa i with u | u
          · exact absurd u x
          rcases two σb hσb i with v | v
          · exact absurd v y
          rw [u, v]
        · refine ⟨?_, x⟩
          rw [hYm] at x ⊢
          intro e
          exact h ((not_not.mp x).trans e.symm)
    have hBne : (Y σb \ Y σa).Nonempty := by
      rw [sdiff_nonempty]
      intro h
      exact hne' (Subset.antisymm hab h)
    have P := perm_diff σa σb _ hB hBne
    refine ⟨P.1, fun h => P.2 ?_⟩
    rw [sval _ hσa, sval _ hσb] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign σa) with x | x <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σb) with y | y
    · rw [x, y]
    · rw [x, y] at h
      exact absurd (h.2 rfl) (by decide)
    · rw [x, y] at h
      exact absurd (h.1 rfl) (by decide)
    · rw [x, y]
  have h0Y : ∅ ∈ Ys := mem_image.2 ⟨σ0, m0, Y0⟩
  have h1Y : Δ ∈ Ys := mem_image.2 ⟨σ1, m1, Y1⟩
  obtain ⟨m, c1, c2, _⟩ := chain_bound Ys hcl h0Y s hmono hstep Δ h1Y
  have hall : Ys.filter (fun a => a ⊆ Δ) = Ys := by
    apply filter_true_of_mem
    intro a ha
    obtain ⟨σ, hσ, rfl⟩ := mem_image.1 ha
    exact Ysub σ hσ
  rw [hall, hYs, card_image_of_injOn Yinj] at c1
  exact ⟨m, σ0, σ1, Δ, m0, m1, c1, c2, fun i hi => ⟨(col i hi).1.2, (col i hi).2.2⟩⟩

/-! Independent blocks and tails -/

lemma prod_blocks {X I B : Type*} [Fintype X] [Fintype I] [Fintype B] [DecidableEq X]
    [DecidableEq I] [DecidableEq B] (g : I × B → X) (hg : Function.Injective g)
    (F : (B → Bool) → ℝ) :
    (∑ Q : X → Bool, ∏ h : I, F (fun b => Q (g (h, b)))) * 2^(Fintype.card I * Fintype.card B)
      = 2^(Fintype.card X) * (∑ c, F c)^(Fintype.card I) := by
  classical
  let Y := {x : X // x ∉ Set.range g}
  let e : (I × B) ⊕ Y ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective g hg) (Equiv.refl _)).trans
      (Equiv.sumCompl (fun x => x ∈ Set.range g))
  have he : ∀ z, e (Sum.inl z) = g z := fun z => rfl
  let E : (X → Bool) ≃ (I → B → Bool) × (Y → Bool) :=
    (Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _)))
  have hE : ∀ (Q : X → Bool) (h : I) (b : B), (E Q).1 h b = Q (g (h, b)) := by
    intro Q h b
    rw [← he]
    rfl
  have hsum : ∑ Q : X → Bool, ∏ h : I, F (fun b => Q (g (h, b)))
      = ∑ p : (I → B → Bool) × (Y → Bool), ∏ h, F (p.1 h) := by
    rw [← E.sum_comp (fun p => ∏ h, F (p.1 h))]
    refine sum_congr rfl (fun Q _ => prod_congr rfl (fun h _ => ?_))
    congr 1
  have hprod : ∑ f : I → B → Bool, ∏ h, F (f h) = (∑ c, F c)^(Fintype.card I) := by
    rw [← Fintype.prod_sum (fun _ : I => F), prod_const, card_univ]
  have hcard : Fintype.card X = Fintype.card I * Fintype.card B + Fintype.card Y := by
    rw [← Fintype.card_prod, ← Fintype.card_sum]
    exact (Fintype.card_congr e).symm
  rw [hsum, Fintype.sum_prod_type]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum, hprod, Fintype.card_fun, Fintype.card_bool, hcard, pow_add]
  push_cast
  ring

lemma exp_quad (l : ℝ) (hl : |l| ≤ 1) : Real.exp l ≤ 1 + l + l^2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hl
  have := (abs_le.mp h).2
  linarith

lemma tail {X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    (g : I × Fin 3 → X) (hg : Function.Injective g) (v : Bool) (l Δ : ℝ) (hl : |l| ≤ 1) :
    (((univ.filter (fun Q : X → Bool => |l| * Δ ≤
        l * (((univ.filter (fun w => ∀ u, Q (g (w, u)) = v)).card : ℝ)
          - (Fintype.card I : ℝ)/8))).card : ℕ) : ℝ)
      ≤ 2^(Fintype.card X) * Real.exp ((Fintype.card I : ℝ) * l^2/8 - |l| * Δ) := by
  classical
  set M := Fintype.card I with hM
  let Y : (X → Bool) → ℕ := fun Q => (univ.filter (fun w => ∀ u, Q (g (w, u)) = v)).card
  let F : (Fin 3 → Bool) → ℝ := fun c => if ∀ u, c u = v then Real.exp l else 1
  have hF : ∑ c, F c = 7 + Real.exp l := by
    have h1 : (univ.filter (fun c : Fin 3 → Bool => ∀ u, c u = v)).card = 1 := by
      cases v <;> decide
    have h2 : (univ.filter (fun c : Fin 3 → Bool => ¬ ∀ u, c u = v)).card = 7 := by
      cases v <;> decide
    simp only [F]
    rw [sum_ite, sum_const, sum_const, h1, h2]
    simp
    ring
  have hY : ∀ Q : X → Bool, ∏ w, F (fun u => Q (g (w, u))) = Real.exp (l * (Y Q : ℝ)) := by
    intro Q
    simp only [F]
    rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.exp_nat_mul, mul_comm]
  have hmain := prod_blocks g hg F
  rw [hF] at hmain
  simp only [hY, Fintype.card_fin] at hmain
  rw [← hM] at hmain
  have hsum : ∑ Q : X → Bool, Real.exp (l * (Y Q : ℝ))
      = 2^(Fintype.card X) * ((7 + Real.exp l)/8)^M := by
    have e8 : (2:ℝ)^(M*3) = 8^M := by
      rw [mul_comm, pow_mul]
      norm_num
    rw [e8] at hmain
    rw [div_pow, ← mul_div_assoc, eq_div_iff (by positivity)]
    exact hmain
  have hbase : (7 + Real.exp l)/8 ≤ Real.exp (l/8 + l^2/8) := by
    have h1 := exp_quad l hl
    have h2 := Real.add_one_le_exp (l/8 + l^2/8)
    linarith
  have hpow : ((7 + Real.exp l)/8)^M ≤ Real.exp ((M:ℝ) * (l/8 + l^2/8)) := by
    rw [Real.exp_nat_mul]
    have : 0 ≤ (7 + Real.exp l)/8 := by positivity
    exact pow_le_pow_left₀ this hbase M
  set Bad := univ.filter (fun Q : X → Bool => |l| * Δ ≤ l * ((Y Q : ℝ) - (M:ℝ)/8)) with hBad
  change (Bad.card : ℝ) ≤ _
  have hmark : (Bad.card : ℝ) * Real.exp (l * ((M:ℝ)/8) + |l| * Δ)
      ≤ ∑ Q : X → Bool, Real.exp (l * (Y Q : ℝ)) := by
    have h1 : ∑ _Q ∈ Bad, Real.exp (l * ((M:ℝ)/8) + |l| * Δ)
        ≤ ∑ Q ∈ Bad, Real.exp (l * (Y Q : ℝ)) := by
      apply sum_le_sum
      intro Q hQ
      rw [hBad, mem_filter] at hQ
      apply Real.exp_le_exp.mpr
      have := hQ.2
      linarith
    rw [sum_const, nsmul_eq_mul] at h1
    exact h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (Real.exp_pos _).le))
  have h3 : (Bad.card : ℝ) * Real.exp (l * ((M:ℝ)/8) + |l| * Δ)
      ≤ 2^(Fintype.card X) * Real.exp ((M:ℝ) * (l/8 + l^2/8)) := by
    rw [hsum] at hmark
    exact hmark.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have h4 : 2^(Fintype.card X) * Real.exp ((M:ℝ) * (l/8 + l^2/8))
      = (2^(Fintype.card X) * Real.exp ((M : ℝ) * l^2/8 - |l| * Δ))
        * Real.exp (l * ((M:ℝ)/8) + |l| * Δ) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [h4] at h3
  exact le_of_mul_le_mul_right h3 (Real.exp_pos _)

/-! Triples split into classes of disjoint arcs -/

def reps (s : ℕ) (m : Fin s) : Finset (Fin 3 → Fin s) :=
  univ.filter (fun w => w 0 < w 1 ∧ w 0 < w 2 ∧ w 1 ≠ w 2 ∧
    (((w 0).val + (w 1).val + (w 2).val) % s = m.val))

lemma sum_third (s : ℕ) (a b c d : Fin s) (h : a = b)
    (hh : (a.val + c.val) % s = (b.val + d.val) % s) : c = d := by
  subst h
  have : c.val % s = d.val % s := Nat.ModEq.add_left_cancel' a.val hh
  rw [Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt d.isLt] at this
  exact Fin.ext this

lemma arc_inj {n s : ℕ} (m : Fin s) (e f : Fin s ↪ Fin n) :
    Function.Injective (fun z : reps s m × Fin 3 => (e (z.1.1 z.2), f (z.1.1 (z.2+1)))) := by
  rintro ⟨⟨w, hw⟩, u⟩ ⟨⟨w', hw'⟩, u'⟩ H
  simp only [Prod.mk.injEq] at H
  have h1 := e.injective H.1
  have h2 := f.injective H.2
  simp only [reps, mem_filter, mem_univ, true_and] at hw hw'
  obtain ⟨a1, a2, a3, a4⟩ := hw
  obtain ⟨b1, b2, b3, b4⟩ := hw'
  have hsum : ∀ (w : Fin 3 → Fin s) (u : Fin 3),
      (w u).val + (w (u+1)).val + (w (u+2)).val = (w 0).val + (w 1).val + (w 2).val := by
    intro w u
    have c : u = 0 ∨ u = 1 ∨ u = 2 := by revert u; decide
    rcases c with rfl | rfl | rfl
    · rfl
    · show (w 1).val + (w 2).val + (w 0).val = _
      omega
    · show (w 2).val + (w 0).val + (w 1).val = _
      omega
  have h3 : w (u+2) = w' (u'+2) := by
    apply sum_third s ⟨((w u).val + (w (u+1)).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
      ⟨((w' u').val + (w' (u'+1)).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
    · apply Fin.ext
      simp only [h1, h2]
    · simp only [Nat.mod_add_mod]
      rw [hsum, hsum, a4, b4]
  have all : ∀ k : Fin 3, w (u + k) = w' (u' + k) := by
    intro k
    have c : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
    rcases c with rfl | rfl | rfl
    · simpa using h1
    · exact h2
    · exact h3
  have shiftw : ∀ x : Fin 3, w x = w' (u' - u + x) := by
    intro x
    have := all (x - u)
    have e1 : u + (x - u) = x := by abel
    have e2 : u' + (x - u) = u' - u + x := by abel
    rwa [e1, e2] at this
  have d0 : u' - u = 0 := by
    have c : u' - u = 0 ∨ u' - u = 1 ∨ u' - u = 2 := by
      generalize u' - u = k
      revert k
      decide
    rcases c with c | c | c
    · exact c
    · have x0 := shiftw 0
      have x2 := shiftw 2
      rw [c] at x0 x2
      have y0 : w 0 = w' 1 := x0
      have y2 : w 2 = w' 0 := x2
      rw [y0, y2] at a2
      exact absurd (a2.trans b1) (lt_irrefl _)
    · have x0 := shiftw 0
      have x1 := shiftw 1
      rw [c] at x0 x1
      have y0 : w 0 = w' 2 := x0
      have y1 : w 1 = w' 0 := x1
      rw [y0, y1] at a1
      exact absurd (a1.trans b2) (lt_irrefl _)
  have uu : u = u' := (sub_eq_zero.mp d0).symm
  have ww : w = w' := by
    funext x
    rw [shiftw x, d0, zero_add]
  subst uu ww
  rfl

lemma reps_card_le (s : ℕ) (m : Fin s) : (reps s m).card ≤ s^2 := by
  have : (reps s m).card ≤ (univ : Finset (Fin s × Fin s)).card := by
    apply card_le_card_of_injOn (fun w => (w 0, w 1)) (fun _ _ => mem_univ _)
    intro w hw w' hw' H
    simp only [reps, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hw hw'
    simp only [Prod.mk.injEq] at H
    have h2 : w 2 = w' 2 := by
      apply sum_third s ⟨((w 0).val + (w 1).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
        ⟨((w' 0).val + (w' 1).val) % s, Nat.mod_lt _ (by have := m.isLt; omega)⟩
      · apply Fin.ext
        simp only [H.1, H.2]
      · simp only [Nat.mod_add_mod]
        rw [hw.2.2.2, hw'.2.2.2]
    funext x
    have c : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide
    rcases c with rfl | rfl | rfl
    · exact H.1
    · exact H.2
    · exact h2
  simpa [sq] using this

def rot3 (s : ℕ) (p : Fin 3 × (Σ m : Fin s, reps s m)) : Fin 3 → Fin s :=
  fun u => p.2.2.1 (u + p.1)

lemma reps_inj {s : ℕ} (m : Fin s) (w : reps s m) : Function.Injective w.1 := by
  have h := w.2
  simp only [reps, mem_filter, mem_univ, true_and] at h
  obtain ⟨h1, h2, h3, _⟩ := h
  intro a b hab
  have key : ∀ a b : Fin 3, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
      (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  by_contra hne
  rcases key a b hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1.ne hab
  · exact h1.ne hab.symm
  · exact h2.ne hab
  · exact h2.ne hab.symm
  · exact h3 hab
  · exact h3 hab.symm

lemma rot3_injective (s : ℕ) : Function.Injective (rot3 s) := by
  rintro ⟨k, m, w⟩ ⟨k', m', w'⟩ H
  have H' : ∀ x : Fin 3, w.1 (x + k) = w'.1 (x + k') := fun x => congrFun H x
  have hw := w.2
  have hw' := w'.2
  simp only [reps, mem_filter, mem_univ, true_and] at hw hw'
  obtain ⟨a1, a2, _, a4⟩ := hw
  obtain ⟨b1, b2, _, b4⟩ := hw'
  have shiftw : ∀ x : Fin 3, w.1 x = w'.1 (k' - k + x) := by
    intro x
    have := H' (x - k)
    have e1 : x - k + k = x := by abel
    have e2 : x - k + k' = k' - k + x := by abel
    rwa [e1, e2] at this
  have d0 : k' - k = 0 := by
    have cs : k' - k = 0 ∨ k' - k = 1 ∨ k' - k = 2 := by
      generalize k' - k = j
      revert j
      decide
    rcases cs with cs | cs | cs
    · exact cs
    · have x0 := shiftw 0
      have x2 := shiftw 2
      rw [cs] at x0 x2
      have y0 : w.1 0 = w'.1 1 := x0
      have y2 : w.1 2 = w'.1 0 := x2
      rw [y0, y2] at a2
      exact absurd (a2.trans b1) (lt_irrefl _)
    · have x0 := shiftw 0
      have x1 := shiftw 1
      rw [cs] at x0 x1
      have y0 : w.1 0 = w'.1 2 := x0
      have y1 : w.1 1 = w'.1 0 := x1
      rw [y0, y1] at a1
      exact absurd (a1.trans b2) (lt_irrefl _)
  have kk : k = k' := (sub_eq_zero.mp d0).symm
  have ww : w.1 = w'.1 := by
    funext x
    rw [shiftw x, d0, zero_add]
  have mm : m = m' := by
    apply Fin.ext
    rw [← a4, ← b4, ww]
  subst kk mm
  have : w = w' := Subtype.ext ww
  rw [this]

lemma rot3_surj (s : ℕ) (w : Fin 3 → Fin s) (inj : Function.Injective w) :
    ∃ p, rot3 s p = w := by
  obtain ⟨k, _, hk⟩ := exists_min_image (univ : Finset (Fin 3)) w univ_nonempty
  have lt : ∀ j : Fin 3, j ≠ 0 → w k < w (k + j) := by
    intro j hj
    refine lt_of_le_of_ne (hk _ (mem_univ _)) (fun h => hj ?_)
    have := inj h
    simpa using this.symm
  have hs : 0 < s := by
    have := (w 0).isLt
    omega
  set v : Fin 3 → Fin s := fun u => w (u + k) with hv
  set m : Fin s := ⟨((v 0).val + (v 1).val + (v 2).val) % s, Nat.mod_lt _ hs⟩ with hm
  have mem : v ∈ reps s m := by
    simp only [reps, mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_, ?_, rfl⟩
    · simp only [hv, zero_add]
      rw [add_comm (1 : Fin 3)]
      exact lt 1 (by decide)
    · simp only [hv, zero_add]
      rw [add_comm (2 : Fin 3)]
      exact lt 2 (by decide)
    · intro h
      have := add_right_cancel (inj h)
      exact absurd this (by decide)
  refine ⟨(-k, ⟨m, ⟨v, mem⟩⟩), ?_⟩
  funext u
  simp only [rot3, hv]
  congr 1
  abel

lemma rot3_count (s : ℕ) (P : (Fin 3 → Fin s) → Prop) [DecidablePred P]
    (hP : ∀ (w : Fin 3 → Fin s) (k : Fin 3), P (fun u => w (u + k)) ↔ P w) :
    (univ.filter (fun w : Fin 3 → Fin s => Function.Injective w ∧ P w)).card
      = 3 * ∑ m, (univ.filter (fun w : reps s m => P w.1)).card := by
  classical
  have h : univ.filter (fun w : Fin 3 → Fin s => Function.Injective w ∧ P w)
      = ((univ : Finset (Fin 3)) ×ˢ (univ.sigma (fun m => univ.filter (fun w : reps s m =>
          P w.1)))).image (rot3 s) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨inj, hw⟩
      obtain ⟨⟨k, m, v⟩, hp⟩ := rot3_surj s w inj
      refine ⟨(k, ⟨m, v⟩), ?_, hp⟩
      rw [mem_product, mem_sigma, mem_filter]
      refine ⟨mem_univ _, mem_univ _, mem_univ _, ?_⟩
      rw [← hP v.1 k]
      change P (rot3 s (k, ⟨m, v⟩))
      rw [hp]
      exact hw
    · rintro ⟨⟨k, m, v⟩, hv, rfl⟩
      rw [mem_product, mem_sigma, mem_filter] at hv
      refine ⟨?_, (hP v.1 k).2 hv.2.2.2⟩
      intro a b hab
      exact add_right_cancel (reps_inj m v hab)
  rw [h, card_image_of_injective _ (rot3_injective s), card_product, card_sigma, card_univ,
    Fintype.card_fin]

lemma card3 (s : ℕ) :
    (univ.filter (fun w : Fin 3 → Fin s => Function.Injective w)).card = s.descFactorial 3 := by
  have h1 := Fintype.card_embedding_eq (α := Fin 3) (β := Fin s)
  simp only [Fintype.card_fin] at h1
  rw [← h1, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)

lemma reps_total (s : ℕ) : 3 * ∑ m, (reps s m).card = s.descFactorial 3 := by
  have h := rot3_count s (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [and_true, filter_true, card_univ, Fintype.card_coe] at h
  rw [card3] at h
  exact h.symm

/-! The random mask -/

def dlt (c : Bool) : Fin 3 := if c then 1 else 2

variable {n t : ℕ}

def tri (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (c : Bool)
    (S : Finset (Fin n)) : Finset (Fin 3 → Fin n) :=
  univ.filter (fun v => (∀ u, v u ∈ S) ∧ Function.Injective v ∧
    ∀ u, Q (v u, π (v (u + dlt c))) = !c)

def good3 (Q : Fin n × Fin n → Bool) {s : ℕ} (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s) :
    Finset (reps s m) :=
  univ.filter (fun w => ∀ u : Fin 3, Q (e (w.1 u), f (w.1 (u+1))) = v)

lemma tri_count (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (c : Bool)
    (S : Finset (Fin n)) (s : ℕ) (hs : S.card = s) (e : Fin s ↪ Fin n)
    (he : univ.map e = S) :
    (tri Q π c S).card = 3 * ∑ m, (good3 Q e (e.trans π.toEmbedding) (!c) m).card := by
  classical
  let P : (Fin 3 → Fin s) → Prop := fun w => ∀ u, Q (e (w u), π (e (w (u+1)))) = !c
  have hP : ∀ (w : Fin 3 → Fin s) (k : Fin 3), P (fun u => w (u + k)) ↔ P w := by
    intro w k
    constructor
    · intro h u
      have := h (u - k)
      dsimp only at this
      have e1 : u - k + k = u := by abel
      have e2 : u - k + 1 + k = u + 1 := by abel
      rwa [e1, e2] at this
    · intro h u
      have e2 : u + 1 + k = u + k + 1 := by abel
      simp only [e2]
      exact h (u + k)
  have h := rot3_count s P hP
  change _ = 3 * ∑ m, (univ.filter (fun w : reps s m => P w.1)).card
  rw [← h]
  let σ : Fin 3 → Fin 3 := fun u => if c then u else -u
  have σσ : ∀ u, σ (σ u) = u := by
    intro u
    simp only [σ]
    cases c <;> simp
  have σinj : Function.Injective σ := Function.LeftInverse.injective σσ
  have key : ∀ u, σ (u + dlt c) = σ u + 1 := by
    intro u
    simp only [σ, dlt]
    cases c
    · simp only [Bool.false_eq_true, if_false]
      revert u
      decide
    · simp
  have hmem : ∀ x, x ∈ S ↔ ∃ i, e i = x := by
    intro x
    rw [← he]
    simp
  symm
  refine card_bij (fun w _ => fun u => e (w (σ u))) ?_ ?_ ?_
  · intro w hw
    rw [mem_filter] at hw
    obtain ⟨_, inj, hw⟩ := hw
    unfold tri
    rw [mem_filter]
    refine ⟨mem_univ _, fun u => (hmem _).2 ⟨_, rfl⟩, ?_, fun u => ?_⟩
    · intro a b hab
      exact σinj (inj (e.injective hab))
    · simp only [key]
      exact hw (σ u)
  · intro a _ b _ hab
    funext x
    have := e.injective (congrFun hab (σ x))
    rwa [σσ] at this
  · intro v hv
    unfold tri at hv
    rw [mem_filter] at hv
    obtain ⟨_, hS, inj, hc⟩ := hv
    have : ∀ u, ∃ i, e i = v u := fun u => (hmem _).1 (hS u)
    choose z hz using this
    refine ⟨fun x => z (σ x), ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · intro a b hab
        apply σinj
        apply inj
        rw [← hz, ← hz]
        exact congrArg e hab
      · intro u
        have h1 := hc (σ u)
        have h2 : σ u + dlt c = σ (u + 1) := by
          apply σinj
          rw [key, σσ, σσ]
        rw [h2] at h1
        simp only [hz]
        exact h1
    · funext u
      simp only [σσ, hz]

def Unif (Q : Fin n × Fin n → Bool) (κ : ℝ) (s0 : ℕ) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (c : Bool) (S : Finset (Fin n)), s0 ≤ S.card →
    (1 - κ) * (S.card.descFactorial 3 : ℝ) / 8 ≤ ((tri Q π c S).card : ℝ) ∧
    ((tri Q π c S).card : ℝ) ≤ (1 + κ) * (S.card.descFactorial 3 : ℝ) / 8

def BadAt (Q : Fin n × Fin n → Bool) (k : ℝ) {s : ℕ} (e f : Fin s ↪ Fin n) (v : Bool)
    (m : Fin s) : Prop :=
  k * (s:ℝ)^2 ≤ |((good3 Q e f v m).card : ℝ) - ((reps s m).card : ℝ)/8|

lemma bad_count (k : ℝ) (hk : 0 ≤ k) (hk1 : k ≤ 1/4) (s : ℕ) (e f : Fin s ↪ Fin n) (v : Bool)
    (m : Fin s) [DecidablePred (fun Q : Fin n × Fin n → Bool => BadAt Q k e f v m)] :
    (((univ.filter (fun Q : Fin n × Fin n → Bool => BadAt Q k e f v m)).card : ℕ) : ℝ)
      ≤ 2 * (2^(Fintype.card (Fin n × Fin n)) * Real.exp (-(2 * k^2 * (s:ℝ)^2))) := by
  set Δ := k * (s:ℝ)^2 with hΔ
  have hl : |4 * k| = 4 * k := abs_of_nonneg (by linarith)
  have hl' : |-(4 * k)| = 4 * k := by rw [abs_neg, hl]
  have hbound : ((reps s m).card : ℝ) * (4*k)^2/8 - 4*k * Δ ≤ -(2 * k^2 * (s:ℝ)^2) := by
    have hM : ((reps s m).card : ℝ) ≤ (s:ℝ)^2 := by exact_mod_cast reps_card_le s m
    have := mul_le_mul_of_nonneg_right hM (show 0 ≤ 2 * k^2 by positivity)
    rw [hΔ]
    nlinarith
  have side : ∀ l : ℝ, |l| = 4 * k → l^2 = (4*k)^2 →
      (((univ.filter (fun Q : Fin n × Fin n → Bool => |l| * Δ ≤
        l * (((good3 Q e f v m).card : ℝ) - ((reps s m).card : ℝ)/8))).card : ℕ) : ℝ)
      ≤ 2^(Fintype.card (Fin n × Fin n)) * Real.exp (-(2 * k^2 * (s:ℝ)^2)) := by
    intro l h1 h2
    have T := tail (fun z : reps s m × Fin 3 => (e (z.1.1 z.2), f (z.1.1 (z.2+1))))
      (arc_inj m e f) v l Δ (by rw [h1]; linarith)
    rw [Fintype.card_coe] at T
    rw [h1, h2] at T
    rw [h1]
    refine le_trans (le_of_eq ?_) (T.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hbound) (by positivity)))
    unfold good3
    congr
  have a := side (4*k) hl rfl
  have b := side (-(4*k)) hl' (neg_sq _)
  have sub : univ.filter (fun Q : Fin n × Fin n → Bool => BadAt Q k e f v m) ⊆
      univ.filter (fun Q => |4*k| * Δ ≤
        (4*k) * (((good3 Q e f v m).card : ℝ) - ((reps s m).card : ℝ)/8)) ∪
      univ.filter (fun Q => |-(4*k)| * Δ ≤
        (-(4*k)) * (((good3 Q e f v m).card : ℝ) - ((reps s m).card : ℝ)/8)) := by
    intro Q hQ
    rw [mem_filter] at hQ
    have h := hQ.2
    unfold BadAt at h
    rw [← hΔ] at h
    rw [mem_union, mem_filter, mem_filter, hl, hl']
    rcases le_abs.1 h with h | h
    · exact Or.inl ⟨mem_univ _, mul_le_mul_of_nonneg_left h (by linarith)⟩
    · refine Or.inr ⟨mem_univ _, ?_⟩
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*k by linarith)
      linarith
  have h := (card_le_card sub).trans (card_union_le _ _)
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_add] at h'
  linarith

noncomputable def badSet (n : ℕ) (k : ℝ) (s0 : ℕ) : Finset (Fin n × Fin n → Bool) :=
  (Set.toFinite {Q : Fin n × Fin n → Bool | ∃ s ∈ range (n+1), s0 ≤ s ∧
    ∃ (e f : Fin s ↪ Fin n) (v : Bool) (m : Fin s), BadAt Q k e f v m}).toFinset

lemma unif_of_not_bad (κ : ℝ) (hκ : 0 ≤ κ) (s0 : ℕ) (hs0 : 8 ≤ s0)
    (Q : Fin n × Fin n → Bool) (hQ : Q ∉ badSet n (κ/50) s0) : Unif Q κ s0 := by
  classical
  intro π c S hS
  set s := S.card with hs
  have hsn : s ≤ n := by
    rw [hs]
    exact (card_le_univ S).trans (by simp)
  have hs8 : 8 ≤ s := by omega
  let e : Fin s ↪ Fin n := (S.orderEmbOfFin hs.symm).toEmbedding
  have he : univ.map e = S := S.map_orderEmbOfFin_univ hs.symm
  have h1 := tri_count Q π c S s hs.symm e he
  set f := e.trans π.toEmbedding with hf
  have nb : ∀ m : Fin s,
      |((good3 Q e f (!c) m).card : ℝ) - ((reps s m).card : ℝ)/8| ≤ κ/50 * (s:ℝ)^2 := by
    intro m
    by_contra hc
    apply hQ
    unfold badSet
    rw [Set.Finite.mem_toFinset]
    refine ⟨s, mem_range.mpr (by omega), hS, e, f, !c, m, ?_⟩
    unfold BadAt
    exact (not_le.mp hc).le
  have h2 : |(∑ m, ((good3 Q e f (!c) m).card : ℝ)) - (∑ m, ((reps s m).card : ℝ))/8|
      ≤ s * (κ/50 * (s:ℝ)^2) := by
    rw [sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have := sum_le_sum (s := (univ : Finset (Fin s))) (fun m _ => nb m)
    rwa [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have h3 : (3:ℝ) * ∑ m, ((reps s m).card : ℝ) = (s.descFactorial 3 : ℝ) := by
    exact_mod_cast reps_total s
  have h4 : ((tri Q π c S).card : ℝ) = 3 * ∑ m, ((good3 Q e f (!c) m).card : ℝ) := by
    exact_mod_cast h1
  have h5 : (s:ℝ)^3/2 ≤ (s.descFactorial 3 : ℝ) := by
    have e1 : s.descFactorial 3 = (s-2) * ((s-1) * s) := by
      simp [Nat.descFactorial_succ]
    have hsr : (8:ℝ) ≤ s := by exact_mod_cast hs8
    rw [e1]
    push_cast [Nat.cast_sub (show 2 ≤ s by omega), Nat.cast_sub (show 1 ≤ s by omega)]
    have a : (s:ℝ)^2/2 ≤ ((s:ℝ)-2) * ((s:ℝ)-1) := by nlinarith
    have := mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ s by positivity)
    linarith
  have h6 : 3 * (s * (κ/50 * (s:ℝ)^2)) ≤ κ * (s.descFactorial 3 : ℝ) / 8 := by
    have := mul_le_mul_of_nonneg_left h5 hκ
    have : 0 ≤ κ * (s:ℝ)^3 := by positivity
    linarith
  obtain ⟨a, b⟩ := abs_le.1 h2
  rw [h4]
  constructor <;> linarith

lemma badSet_small (n L : ℕ) (k : ℝ) (hk : 0 < k) (hk1 : k ≤ 1/4) (s0 : ℕ) (hs0 : 8 ≤ s0)
    (hs1 : 4 * (L:ℝ) ≤ k^2 * s0) (hL : 1 ≤ L) (hn : n + 2 ≤ 2^L) :
    ((badSet n k s0).card : ℝ) * 4 < 2^(Fintype.card (Fin n × Fin n)) := by
  classical
  set W : ℝ := 2^(Fintype.card (Fin n × Fin n)) with hW
  have hW0 : 0 < W := by positivity
  set J := (range (n+1)).filter (fun s => s0 ≤ s) with hJ
  let B : (s : ℕ) → Finset (Fin n × Fin n → Bool) := fun s =>
    (univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s)).biUnion
      (fun p => univ.filter (fun Q => BadAt Q k p.1 p.2.1 p.2.2.1 p.2.2.2))
  have sub : badSet n k s0 ⊆ J.biUnion B := by
    intro Q hQ
    unfold badSet at hQ
    rw [Set.Finite.mem_toFinset] at hQ
    obtain ⟨s, hs, hs2, e, f, v, m, h⟩ := hQ
    rw [mem_biUnion]
    refine ⟨s, by rw [hJ, mem_filter]; exact ⟨hs, hs2⟩, ?_⟩
    simp only [B, mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨(e, f, v, m), h⟩
  have hexp : ∀ j : ℕ, ((2:ℝ)^L)^j ≤ Real.exp (L * j) := by
    intro j
    rw [← pow_mul, show ((L:ℝ) * (j:ℝ)) = ((L*j : ℕ) : ℝ) * 1 by push_cast; ring,
      Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.add_one_le_exp 1
    linarith
  have each : ∀ s ∈ J, ((B s).card : ℝ) * ((n:ℝ)+2) ≤ W * (2 * Real.exp (-(5 * L * (8:ℕ)))) := by
    intro s hs
    rw [hJ, mem_filter, mem_range] at hs
    have hs8 : 8 ≤ s := by omega
    have h8s : 8 * (L:ℝ) * s ≤ 2 * k^2 * (s:ℝ)^2 := by
      have a : (s0:ℝ) ≤ s := by exact_mod_cast hs.2
      have b := hs1.trans (mul_le_mul_of_nonneg_left a (sq_nonneg k))
      have := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ s by positivity)
      linarith
    have h1 : ((B s).card : ℝ) ≤
        (Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ)
          * (2 * (W * Real.exp (-(8 * L * s)))) := by
      have h2 : (B s).card ≤ ∑ p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s,
          (univ.filter (fun Q => BadAt Q k p.1 p.2.1 p.2.2.1 p.2.2.2)).card := card_biUnion_le
      have h3 : ((B s).card : ℝ) ≤ ∑ p : (Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s,
          ((univ.filter (fun Q => BadAt Q k p.1 p.2.1 p.2.2.1 p.2.2.2)).card : ℝ) := by
        exact_mod_cast h2
      refine h3.trans ?_
      have h4 := sum_le_card_nsmul
        (univ : Finset ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s))
        (fun p => ((univ.filter (fun Q => BadAt Q k p.1 p.2.1 p.2.2.1 p.2.2.2)).card : ℝ))
        (2 * (W * Real.exp (-(8 * L * s))))
        (fun p _ => (bad_count k hk.le hk1 s p.1 p.2.1 p.2.2.1 p.2.2.2).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (neg_le_neg h8s)) hW0.le) (by norm_num)))
      rwa [nsmul_eq_mul, card_univ] at h4
    have hc : Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) * (n+2)
        ≤ (2^L)^(3*s) := by
      have hemb : Fintype.card (Fin s ↪ Fin n) ≤ (n+2)^s := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
      have hss : s ≤ n+2 := by omega
      calc Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) * (n+2)
          = Fintype.card (Fin s ↪ Fin n) * (Fintype.card (Fin s ↪ Fin n) * (2 * s)) * (n+2) := by
            simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        _ ≤ (n+2)^s * ((n+2)^s * ((n+2) * (n+2))) * (n+2) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul hemb
            apply Nat.mul_le_mul hemb
            exact Nat.mul_le_mul (by omega) hss
        _ = (n+2)^(2*s+3) := by ring
        _ ≤ (n+2)^(3*s) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ (2^L)^(3*s) := Nat.pow_le_pow_left hn _
    have hc' : (Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ) * ((n:ℝ)+2)
        ≤ Real.exp (L * (3*s : ℕ)) := by
      refine le_trans ?_ (hexp (3*s))
      exact_mod_cast hc
    calc ((B s).card : ℝ) * ((n:ℝ)+2)
        ≤ ((Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ)
          * (2 * (W * Real.exp (-(8 * L * s))))) * ((n:ℝ)+2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((Fintype.card ((Fin s ↪ Fin n) × (Fin s ↪ Fin n) × Bool × Fin s) : ℝ) * ((n:ℝ)+2))
          * (2 * (W * Real.exp (-(8 * L * s)))) := by ring
      _ ≤ Real.exp (L * (3*s : ℕ)) * (2 * (W * Real.exp (-(8 * L * s)))) :=
          mul_le_mul_of_nonneg_right hc' (by positivity)
      _ = W * (2 * Real.exp (L * (3*s : ℕ) + -(8 * L * s))) := by rw [Real.exp_add]; ring
      _ ≤ W * (2 * Real.exp (-(5 * L * (8:ℕ)))) := by
          apply mul_le_mul_of_nonneg_left _ hW0.le
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.exp_le_exp.mpr
          have h1 : (8:ℝ) ≤ s := by exact_mod_cast hs8
          have h2 : (0:ℝ) ≤ L := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_left h1 h2
          push_cast
          linarith
  have total : ((badSet n k s0).card : ℝ) * ((n:ℝ)+2)
      ≤ ((n:ℝ)+1) * (W * (2 * Real.exp (-(5 * L * (8:ℕ))))) := by
    have h1 : (badSet n k s0).card ≤ ∑ s ∈ J, (B s).card := (card_le_card sub).trans card_biUnion_le
    have h2 : ((badSet n k s0).card : ℝ) ≤ ∑ s ∈ J, ((B s).card : ℝ) := by exact_mod_cast h1
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (n:ℝ)+2 by positivity)
    rw [sum_mul] at h3
    have h4 := sum_le_card_nsmul J (fun s => ((B s).card : ℝ) * ((n:ℝ)+2)) _ each
    rw [nsmul_eq_mul] at h4
    have h5 : (J.card : ℝ) ≤ (n:ℝ)+1 := by
      have : J.card ≤ n+1 := (card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    exact h3.trans (h4.trans (mul_le_mul_of_nonneg_right h5 (by positivity)))
  have hsmall : Real.exp (-(5 * L * (8:ℕ))) < 1/8 := by
    have h1 : Real.exp (-(5 * L * (8:ℕ))) ≤ Real.exp (-8) := by
      apply Real.exp_le_exp.mpr
      have : (1:ℝ) ≤ L := by exact_mod_cast hL
      push_cast
      linarith
    have h2 : Real.exp (-8) < 1/8 := by
      have h3 := Real.add_one_le_exp 8
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith
    exact lt_of_le_of_lt h1 h2
  have h6 : ((badSet n k s0).card : ℝ) * ((n:ℝ)+2) < ((n:ℝ)+2) * (W/4) := by
    refine total.trans_lt ?_
    have h7 : W * (2 * Real.exp (-(5 * L * (8:ℕ)))) < W/4 := by
      have := mul_lt_mul_of_pos_left hsmall hW0
      linarith
    have h8 : (0:ℝ) ≤ W * (2 * Real.exp (-(5 * L * (8:ℕ)))) := by positivity
    have h9 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
    nlinarith [mul_lt_mul_of_pos_left h7 (show (0:ℝ) < (n:ℝ)+2 by positivity)]
  rw [mul_comm ((n:ℝ)+2)] at h6
  have := lt_of_mul_lt_mul_right h6 (by positivity)
  linarith

/-! Layers -/

def kk (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) : ℕ :=
  (univ.filter (fun i => Q (i, π i) = true)).card

def layer (Q : Fin n × Fin n → Bool) (p : ℕ) : ℕ :=
  (univ.filter (fun π : Equiv.Perm (Fin n) => kk Q π = p)).card

lemma sum_pow_kk (π : Equiv.Perm (Fin n)) :
    ∑ Q : Fin n × Fin n → Bool, (Polynomial.X : Polynomial ℕ)^(kk Q π)
      = (1 + Polynomial.X)^n * Polynomial.C (2^(Fintype.card (Fin n × Fin n) - n)) := by
  classical
  set Γ : Finset (Fin n × Fin n) := univ.image (fun i => (i, π i)) with hΓ
  have ginj : Function.Injective (fun i : Fin n => (i, π i)) := fun a b h => congrArg Prod.fst h
  have hΓc : Γ.card = n := by
    rw [hΓ, card_image_of_injective _ ginj, card_univ, Fintype.card_fin]
  let F : Fin n × Fin n → Bool → Polynomial ℕ :=
    fun z b => if z ∈ Γ ∧ b = true then Polynomial.X else 1
  have h1 : ∀ Q : Fin n × Fin n → Bool,
      (Polynomial.X : Polynomial ℕ)^(kk Q π) = ∏ z, F z (Q z) := by
    intro Q
    simp only [F]
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    congr 1
    have : univ.filter (fun z => z ∈ Γ ∧ Q z = true)
        = (univ.filter (fun i => Q (i, π i) = true)).image (fun i => (i, π i)) := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_image, hΓ]
      constructor
      · rintro ⟨⟨i, rfl⟩, h⟩
        exact ⟨i, h, rfl⟩
      · rintro ⟨i, h, rfl⟩
        exact ⟨⟨i, rfl⟩, h⟩
    rw [this, card_image_of_injective _ ginj]
    rfl
  rw [sum_congr rfl (fun Q _ => h1 Q), ← Fintype.prod_sum F]
  have h2 : ∀ z, ∑ b, F z b = if z ∈ Γ then 1 + Polynomial.X else 2 := by
    intro z
    rw [Fintype.sum_bool]
    simp only [F]
    by_cases hz : z ∈ Γ
    · simp [hz, add_comm]
    · simp [hz, one_add_one_eq_two]
  rw [prod_congr rfl (fun z _ => h2 z), prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    univ_inter, hΓc, filter_not, filter_mem_eq_inter, univ_inter,
    card_sdiff_of_subset (subset_univ _), hΓc, card_univ, map_pow]
  rfl

lemma layer_total (p : ℕ) :
    ∑ Q : Fin n × Fin n → Bool, layer Q p
      = n.factorial * (n.choose p * 2^(Fintype.card (Fin n × Fin n) - n)) := by
  classical
  have h1 : ∀ π : Equiv.Perm (Fin n),
      (univ.filter (fun Q : Fin n × Fin n → Bool => kk Q π = p)).card
        = n.choose p * 2^(Fintype.card (Fin n × Fin n) - n) := by
    intro π
    have h := congrArg (fun P : Polynomial ℕ => P.coeff p) (sum_pow_kk π)
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_mul_C,
      Polynomial.coeff_one_add_X_pow, Nat.cast_id] at h
    rw [← h, card_filter]
    exact sum_congr rfl (fun Q _ => if_congr eq_comm rfl rfl)
  unfold layer
  simp only [card_filter]
  rw [sum_comm]
  simp only [← card_filter, h1]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul]

lemma exists_mask (L : ℕ) (hL : 1 ≤ L) (hn : n + 2 ≤ 2^L) (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (s0 : ℕ) (hs0 : 8 ≤ s0) (hs1 : 4 * (L:ℝ) ≤ (κ/50)^2 * s0) :
    ∃ Q : Fin n × Fin n → Bool, Unif Q κ s0 ∧
      ∀ p ≤ n, layer Q p * 2^n ≤ 4 * (n+1) * (n.factorial * n.choose p) := by
  classical
  set W := Fintype.card (Fin n × Fin n → Bool) with hW
  have hW2 : W = 2^(Fintype.card (Fin n × Fin n)) := by
    rw [hW, Fintype.card_fun, Fintype.card_bool]
  have hW0 : 0 < W := by rw [hW2]; positivity
  have hbad : (badSet n (κ/50) s0).card * 4 < W := by
    have h := badSet_small n L (κ/50) (by positivity) (by linarith) s0 hs0 hs1 hL hn
    rw [hW2]
    exact_mod_cast h
  set M : ℕ → Finset (Fin n × Fin n → Bool) := fun p =>
    univ.filter (fun Q => 4 * (n+1) * (n.factorial * n.choose p) < layer Q p * 2^n) with hM
  have hMc : ∀ p ∈ range (n+1), (M p).card * (4 * (n+1)) ≤ W := by
    intro p hp
    rw [mem_range] at hp
    have hc : 0 < n.factorial * n.choose p :=
      Nat.mul_pos n.factorial_pos (Nat.choose_pos (by omega))
    have h1 : (M p).card * (4 * (n+1) * (n.factorial * n.choose p))
        ≤ ∑ Q : Fin n × Fin n → Bool, layer Q p * 2^n := by
      have a : ∑ _Q ∈ M p, 4 * (n+1) * (n.factorial * n.choose p)
          ≤ ∑ Q ∈ M p, layer Q p * 2^n := by
        apply sum_le_sum
        intro Q hQ
        simp only [hM, mem_filter] at hQ
        exact hQ.2.le
      rw [sum_const, smul_eq_mul] at a
      exact a.trans (sum_le_sum_of_subset (subset_univ _))
    have hnN : n ≤ Fintype.card (Fin n × Fin n) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact Nat.le_mul_self n
    have h2 : ∑ Q : Fin n × Fin n → Bool, layer Q p * 2^n
        = W * (n.factorial * n.choose p) := by
      rw [← sum_mul, layer_total, hW2]
      conv_rhs => rw [← Nat.sub_add_cancel hnN, pow_add]
      ring
    rw [h2, ← mul_assoc] at h1
    exact Nat.le_of_mul_le_mul_right h1 hc
  have hMall : ((range (n+1)).biUnion M).card * 4 ≤ W := by
    have h1 : ((range (n+1)).biUnion M).card * (4 * (n+1)) ≤ (n+1) * W := by
      have a := Nat.mul_le_mul_right (4 * (n+1)) (card_biUnion_le (s := range (n+1)) (t := M))
      rw [sum_mul] at a
      have b := sum_le_card_nsmul (range (n+1)) _ W hMc
      rw [card_range, smul_eq_mul] at b
      exact a.trans b
    have h2 : (((range (n+1)).biUnion M).card * 4) * (n+1) ≤ W * (n+1) := by
      calc _ = ((range (n+1)).biUnion M).card * (4 * (n+1)) := by ring
        _ ≤ (n+1) * W := h1
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  have : ∃ Q, Q ∉ badSet n (κ/50) s0 ∪ (range (n+1)).biUnion M := by
    by_contra h
    have hall : (univ : Finset (Fin n × Fin n → Bool))
        ⊆ badSet n (κ/50) s0 ∪ (range (n+1)).biUnion M := by
      intro Q _
      by_contra hq
      exact h ⟨Q, hq⟩
    have := (card_le_card hall).trans (card_union_le _ _)
    rw [card_univ, ← hW] at this
    omega
  obtain ⟨Q, hQ⟩ := this
  rw [mem_union, not_or] at hQ
  refine ⟨Q, unif_of_not_bad κ hκ.le s0 hs0 Q hQ.1, fun p hp => ?_⟩
  by_contra h
  apply hQ.2
  rw [mem_biUnion]
  refine ⟨p, mem_range.mpr (by omega), ?_⟩
  simp only [hM, mem_filter, mem_univ, true_and]
  omega

/-! Counting good embeddings -/

def Good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n)
    (col : Fin t → Bool) : Prop :=
  ∀ h u, Q (a (h, u), π (a (h, u))) = col h ∧
    Q (a (h, u), π (a (h, u + dlt (col h)))) = !col h

def seq (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ)
    (col : Fin t → Bool) (R : Bool → Finset (Fin n)) : Finset (Fin t → Fin 3 → Fin n) :=
  univ.filter (fun g => (∀ h u, g h u ∈ R (col h)) ∧
    Function.Injective (fun z : Fin t × Fin 3 => g z.1 z.2) ∧
    ∀ h u, Q (g h u, π (g h (u + dlt (col h)))) = !col h)

def cnt (c : Bool) (col : Fin t → Bool) : ℕ := (univ.filter (fun h => col h = c)).card

lemma cnt_cons (c d : Bool) (col : Fin t → Bool) :
    cnt c (Fin.cons d col : Fin (t+1) → Bool) = (if d = c then 1 else 0) + cnt c col := by
  unfold cnt
  rw [card_filter, card_filter, Fin.sum_univ_succ]
  simp

lemma cnt_add (col : Fin t → Bool) : cnt true col + cnt false col = t := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin t)))
    (fun h => col h = true)
  simpa [cnt] using h

lemma seq_succ (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ) (c : Bool)
    (col : Fin t → Bool) (R : Bool → Finset (Fin n)) (hdisj : Disjoint (R true) (R false)) :
    (seq Q π (t+1) (Fin.cons c col) R).card
      = ∑ v ∈ tri Q π c (R c), (seq Q π t col (fun d => R d \ univ.image v)).card := by
  classical
  rw [← card_sigma]
  have key : ∀ (v : Fin 3 → Fin n) (g : Fin t → Fin 3 → Fin n),
      (Fin.cons v g : Fin (t+1) → Fin 3 → Fin n) ∈ seq Q π (t+1) (Fin.cons c col) R ↔
      v ∈ tri Q π c (R c) ∧ g ∈ seq Q π t col (fun d => R d \ univ.image v) := by
    intro v g
    simp only [seq, tri, mem_filter, mem_univ, true_and, mem_sdiff, mem_image]
    rw [Fin.forall_fin_succ (n := t) (P := fun h => ∀ u : Fin 3,
        (Fin.cons v g : Fin (t+1) → Fin 3 → Fin n) h u ∈ R ((Fin.cons c col : Fin (t+1) → Bool) h)),
      Fin.forall_fin_succ (n := t) (P := fun h => ∀ u : Fin 3,
        Q ((Fin.cons v g : Fin (t+1) → Fin 3 → Fin n) h u,
          π ((Fin.cons v g : Fin (t+1) → Fin 3 → Fin n) h
            (u + dlt ((Fin.cons c col : Fin (t+1) → Bool) h))))
          = !(Fin.cons c col : Fin (t+1) → Bool) h)]
    simp only [Fin.cons_zero, Fin.cons_succ]
    constructor
    · rintro ⟨⟨m0, ms⟩, inj, ⟨c0, cs⟩⟩
      have vinj : Function.Injective v := by
        intro a b hab
        have := @inj (0, a) (0, b) (by simpa using hab)
        exact (Prod.mk.inj this).2
      have ginj : Function.Injective (fun z : Fin t × Fin 3 => g z.1 z.2) := by
        rintro ⟨h, u⟩ ⟨h', u'⟩ hh
        have := @inj (h.succ, u) (h'.succ, u') (by simpa using hh)
        simp only [Prod.mk.injEq, Fin.succ_inj] at this
        rw [this.1, this.2]
      refine ⟨⟨m0, vinj, c0⟩, fun h u => ⟨ms h u, ?_⟩, ginj, cs⟩
      rintro ⟨w, hw⟩
      have := @inj (0, w) (h.succ, u) (by simpa using hw)
      exact (Fin.succ_ne_zero h) (Prod.mk.inj this).1.symm
    · rintro ⟨⟨m0, vinj, c0⟩, ms, ginj, cs⟩
      refine ⟨⟨m0, fun h u => (ms h u).1⟩, ?_, c0, cs⟩
      rintro ⟨h, u⟩ ⟨h', u'⟩ hh
      dsimp only at hh
      induction h using Fin.cases with
      | zero =>
        induction h' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero] at hh
          rw [vinj hh]
        | succ h' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hh
          exact absurd ⟨u, hh⟩ (ms h' u').2
      | succ h =>
        induction h' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hh
          exact absurd ⟨u', hh.symm⟩ (ms h u).2
        | succ h' =>
          simp only [Fin.cons_succ] at hh
          have := @ginj (h, u) (h', u') hh
          simp only [Prod.mk.injEq] at this
          rw [this.1, this.2]
  symm
  refine card_bij (fun p _ => (Fin.cons p.1 p.2 : Fin (t+1) → Fin 3 → Fin n)) ?_ ?_ ?_
  · intro p hp
    rw [mem_sigma] at hp
    exact (key _ _).2 hp
  · rintro ⟨v, g⟩ _ ⟨v', g'⟩ _ h
    obtain ⟨a, b⟩ := Fin.cons_inj.1 h
    subst a b
    rfl
  · intro f hf
    have e : (Fin.cons (f 0) (Fin.tail f) : Fin (t+1) → Fin 3 → Fin n) = f := Fin.cons_self_tail f
    rw [← e, key] at hf
    exact ⟨⟨f 0, Fin.tail f⟩, mem_sigma.2 hf, e⟩

lemma desc_split (p k : ℕ) :
    p.descFactorial (3*(k+1)) = p.descFactorial 3 * (p-3).descFactorial (3*k) := by
  have h := Nat.descFactorial_mul_descFactorial (n := p) (k := 3) (m := 3*(k+1)) (by omega)
  have e : 3*(k+1) - 3 = 3*k := by omega
  rw [e] at h
  rw [← h, mul_comm]

lemma remaining (c : Bool) (R : Bool → Finset (Fin n)) (hdisj : Disjoint (R true) (R false))
    (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (v : Fin 3 → Fin n)
    (hv : v ∈ tri Q π c (R c)) :
    (R c \ univ.image v).card = (R c).card - 3 ∧ R (!c) \ univ.image v = R (!c) ∧
    Disjoint (R true \ univ.image v) (R false \ univ.image v) := by
  unfold tri at hv
  rw [mem_filter] at hv
  obtain ⟨_, hS, inj, _⟩ := hv
  have sub : univ.image v ⊆ R c := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := mem_image.1 hx
    exact hS u
  refine ⟨?_, ?_, hdisj.mono sdiff_subset sdiff_subset⟩
  · rw [card_sdiff_of_subset sub, card_image_of_injective _ inj, card_univ, Fintype.card_fin]
  · rw [Finset.sdiff_eq_self_iff_disjoint]
    apply Disjoint.mono_right sub
    cases c
    · exact hdisj
    · exact hdisj.symm

lemma seq_lower (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (κ : ℝ) (hκ1 : κ ≤ 1)
    (s0 : ℕ) (U : Unif Q κ s0) :
    ∀ (t : ℕ) (col : Fin t → Bool) (R : Bool → Finset (Fin n)),
      Disjoint (R true) (R false) → (∀ c, cnt c col = 0 ∨ s0 + 3 * cnt c col ≤ (R c).card + 3) →
      ((1-κ)/8)^t * (((R true).card.descFactorial (3 * cnt true col) : ℝ)
        * ((R false).card.descFactorial (3 * cnt false col) : ℝ))
        ≤ ((seq Q π t col R).card : ℝ) := by
  intro t
  induction t with
  | zero =>
    intro col R _ _
    have : (seq Q π 0 col R).card = 1 := by
      have : seq Q π 0 col R = univ := by
        apply filter_true_of_mem
        intro g _
        exact ⟨fun h => h.elim0, fun a => a.1.elim0, fun h => h.elim0⟩
      rw [this, card_univ]
      simp
    simp [this, cnt]
  | succ t ih =>
    intro col R hdisj hcond
    obtain ⟨c, col', rfl⟩ : ∃ c col', col = Fin.cons c col' :=
      ⟨col 0, Fin.tail col, (Fin.cons_self_tail col).symm⟩
    have hc : s0 ≤ (R c).card := by
      have := hcond c
      rw [cnt_cons, if_pos rfl] at this
      omega
    have hU := (U π c (R c) hc).1
    have h0 : 0 ≤ (1-κ)/8 := by
      have : 0 ≤ 1 - κ := by linarith
      positivity
    set k := cnt c col' with hk
    set k' := cnt (!c) col' with hk'
    set B : ℝ := ((1-κ)/8)^t * ((((R c).card - 3).descFactorial (3*k) : ℝ)
        * ((R (!c)).card.descFactorial (3*k') : ℝ)) with hB
    have hB0 : 0 ≤ B := by positivity
    have step : ∀ v ∈ tri Q π c (R c),
        B ≤ ((seq Q π t col' (fun d => R d \ univ.image v)).card : ℝ) := by
      intro v hv
      obtain ⟨r1, r2, r3⟩ := remaining c R hdisj Q π v hv
      have hcond' : ∀ d, cnt d col' = 0 ∨ s0 + 3 * cnt d col' ≤ (R d \ univ.image v).card + 3 := by
        intro d
        by_cases hd : d = c
        · subst hd
          have := hcond d
          rw [cnt_cons, if_pos rfl] at this
          rw [r1, ← hk]
          omega
        · have hd' : d = !c := by
            cases c <;> cases d <;> simp_all
          have := hcond d
          rw [cnt_cons, if_neg (Ne.symm hd), zero_add] at this
          rw [hd'] at this ⊢
          rw [r2]
          exact this
      have := ih col' (fun d => R d \ univ.image v) r3 hcond'
      refine le_trans (le_of_eq ?_) this
      rw [hB]
      congr 1
      cases c
      · simp only [Bool.not_false] at r2 hk'
        rw [r1, r2, ← hk, hk', mul_comm]
        rfl
      · simp only [Bool.not_true] at r2 hk'
        rw [r1, r2, ← hk, hk']
        rfl
    have hsum := sum_le_sum step
    rw [sum_const, nsmul_eq_mul] at hsum
    rw [seq_succ Q π t c col' R hdisj, Nat.cast_sum]
    refine le_trans ?_ hsum
    have e : ((1-κ)/8)^(t+1) * (((R true).card.descFactorial (3 * cnt true (Fin.cons c col' :
          Fin (t+1) → Bool)) : ℝ)
        * ((R false).card.descFactorial (3 * cnt false (Fin.cons c col' : Fin (t+1) → Bool)) : ℝ))
        = ((1-κ) * ((R c).card.descFactorial 3 : ℝ) / 8) * B := by
      have hc1 : cnt c (Fin.cons c col' : Fin (t+1) → Bool) = k+1 := by
        rw [cnt_cons, if_pos rfl, hk, add_comm]
      have hc2 : cnt (!c) (Fin.cons c col' : Fin (t+1) → Bool) = k' := by
        rw [cnt_cons, if_neg (by cases c <;> decide), hk', zero_add]
      rw [hB]
      cases c
      · simp only [Bool.not_false] at hc2 ⊢
        rw [hc1, hc2, desc_split]
        push_cast
        ring
      · simp only [Bool.not_true] at hc2 ⊢
        rw [hc1, hc2, desc_split]
        push_cast
        ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hU hB0

lemma seq_upper (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (κ : ℝ) (hκ : 0 ≤ κ)
    (s0 : ℕ) (U : Unif Q κ s0) :
    ∀ (t : ℕ) (col : Fin t → Bool) (R : Bool → Finset (Fin n)),
      Disjoint (R true) (R false) →
      ((seq Q π t col R).card : ℝ) ≤ ((1+κ)/8)^t * 8^(min (R true).card s0 + min (R false).card s0)
        * (((R true).card.descFactorial (3 * cnt true col) : ℝ)
        * ((R false).card.descFactorial (3 * cnt false col) : ℝ)) := by
  intro t
  induction t with
  | zero =>
    intro col R _
    have : (seq Q π 0 col R).card ≤ 1 := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      simp
    have h8 : (1:ℝ) ≤ 8^(min (R true).card s0 + min (R false).card s0) :=
      one_le_pow₀ (by norm_num)
    have : ((seq Q π 0 col R).card : ℝ) ≤ 1 := by exact_mod_cast this
    simp only [cnt, univ_eq_empty, filter_empty, card_empty, mul_zero, Nat.descFactorial_zero,
      Nat.cast_one, mul_one, pow_zero, one_mul]
    exact this.trans h8
  | succ t ih =>
    intro col R hdisj
    obtain ⟨c, col', rfl⟩ : ∃ c col', col = Fin.cons c col' :=
      ⟨col 0, Fin.tail col, (Fin.cons_self_tail col).symm⟩
    set k := cnt c col' with hk
    set k' := cnt (!c) col' with hk'
    set p := (R c).card with hp
    set q := (R (!c)).card with hq
    set D : ℝ := (((p - 3).descFactorial (3*k) : ℝ) * (q.descFactorial (3*k') : ℝ)) with hD
    set B : ℝ := ((1+κ)/8)^t * 8^(min (p-3) s0 + min q s0) * D with hB
    have hB0 : 0 ≤ B := by positivity
    have step : ∀ v ∈ tri Q π c (R c),
        ((seq Q π t col' (fun d => R d \ univ.image v)).card : ℝ) ≤ B := by
      intro v hv
      obtain ⟨r1, r2, r3⟩ := remaining c R hdisj Q π v hv
      have := ih col' (fun d => R d \ univ.image v) r3
      refine this.trans (le_of_eq ?_)
      rw [hB, hD]
      cases c
      · simp only [Bool.not_false] at r2 hk' hq
        rw [r1, r2, ← hk, ← hk', ← hp, ← hq, add_comm (min q s0), mul_comm (q.descFactorial _ : ℝ)]
      · simp only [Bool.not_true] at r2 hk' hq
        rw [r1, r2, ← hk, ← hk', ← hp, ← hq]
    have hsum := sum_le_sum step
    rw [sum_const, nsmul_eq_mul] at hsum
    rw [seq_succ Q π t c col' R hdisj, Nat.cast_sum]
    refine le_trans hsum ?_
    have e : ((1+κ)/8)^(t+1) * 8^(min (R true).card s0 + min (R false).card s0)
        * (((R true).card.descFactorial (3 * cnt true (Fin.cons c col' : Fin (t+1) → Bool)) : ℝ)
        * ((R false).card.descFactorial (3 * cnt false (Fin.cons c col' : Fin (t+1) → Bool)) : ℝ))
        = ((1+κ)/8)^(t+1) * 8^(min p s0 + min q s0) * ((p.descFactorial 3 : ℝ) * D) := by
      have hc1 : cnt c (Fin.cons c col' : Fin (t+1) → Bool) = k+1 := by
        rw [cnt_cons, if_pos rfl, hk, add_comm]
      have hc2 : cnt (!c) (Fin.cons c col' : Fin (t+1) → Bool) = k' := by
        rw [cnt_cons, if_neg (by cases c <;> decide), hk', zero_add]
      rw [hD, hp, hq]
      cases c
      · simp only [Bool.not_false] at hc2 ⊢
        rw [hc1, hc2, desc_split, add_comm (min (R false).card s0)]
        push_cast
        ring
      · simp only [Bool.not_true] at hc2 ⊢
        rw [hc1, hc2, desc_split]
        push_cast
        ring
    rw [e]
    have htri : ((tri Q π c (R c)).card : ℝ) * 8^(min (p-3) s0)
        ≤ (1+κ)/8 * 8^(min p s0) * (p.descFactorial 3 : ℝ) := by
      by_cases hs : s0 ≤ p
      · have hU := (U π c (R c) hs).2
        rw [← hp] at hU
        have a : (8:ℝ)^(min (p-3) s0) ≤ 8^(min p s0) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        refine (mul_le_mul hU a (by positivity) (by positivity)).trans (le_of_eq ?_)
        ring
      · by_cases h3 : 3 ≤ p
        · have h1 : (tri Q π c (R c)).card ≤ p.descFactorial 3 := by
            have sub : tri Q π c (R c) ⊆ (univ : Finset (Fin 3 ↪ R c)).image
                (fun f u => (f u).1) := by
              intro v hv
              unfold tri at hv
              rw [mem_filter] at hv
              obtain ⟨_, hS, inj, _⟩ := hv
              rw [mem_image]
              exact ⟨⟨fun u => ⟨v u, hS u⟩, fun a b h => inj (congrArg Subtype.val h)⟩,
                mem_univ _, rfl⟩
            refine (card_le_card sub).trans (card_image_le.trans (le_of_eq ?_))
            rw [card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
          have a : (8:ℝ) * 8^(min (p-3) s0) ≤ 8^(min p s0) := by
            rw [← pow_succ']
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have b : ((tri Q π c (R c)).card : ℝ) ≤ (p.descFactorial 3 : ℝ) := by exact_mod_cast h1
          have c1 := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 8^(min (p-3) s0) by positivity)
          have c2 := mul_le_mul_of_nonneg_left a
            (show (0:ℝ) ≤ (p.descFactorial 3 : ℝ) / 8 by positivity)
          have c3 : 0 ≤ κ/8 * 8^(min p s0) * (p.descFactorial 3 : ℝ) := by positivity
          linarith
        · have : tri Q π c (R c) = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro v hv
            unfold tri at hv
            rw [mem_filter] at hv
            obtain ⟨_, hS, inj, _⟩ := hv
            have := card_le_card_of_injOn (s := (univ : Finset (Fin 3))) (t := R c) v
              (fun u _ => hS u) inj.injOn
            rw [card_univ, Fintype.card_fin, ← hp] at this
            omega
          rw [this, card_empty, Nat.cast_zero, zero_mul]
          positivity
    have := mul_le_mul_of_nonneg_right htri
      (show 0 ≤ ((1+κ)/8)^t * 8^(min q s0) * D by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rw [hB, pow_add]
      ring
    · rw [pow_add 8 (min p s0), pow_succ]
      ring

noncomputable def gs (Q : Fin n × Fin n → Bool) (t : ℕ) (π : Equiv.Perm (Fin n)) :
    Finset ((Fin t × Fin 3) ↪ Fin n) := by
  classical
  exact univ.filter (fun a => ∃ col, Good Q π a col)

def Rs (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (c : Bool) : Finset (Fin n) :=
  univ.filter (fun i => Q (i, π i) = c)

lemma gs_card (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (t : ℕ) :
    (gs Q t π).card = ∑ col : Fin t → Bool, (seq Q π t col (Rs Q π)).card := by
  classical
  rw [← card_sigma]
  have colu : ∀ (a : (Fin t × Fin 3) ↪ Fin n) col col', Good Q π a col → Good Q π a col' →
      col = col' := by
    intro a col col' h h'
    funext i
    rw [← (h i 0).1, (h' i 0).1]
  have conv : ∀ (col : Fin t → Bool) (g : Fin t → Fin 3 → Fin n),
      g ∈ seq Q π t col (Rs Q π) ↔
      ∃ a : (Fin t × Fin 3) ↪ Fin n, (∀ h u, a (h, u) = g h u) ∧ Good Q π a col := by
    intro col g
    unfold seq Rs Good
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨_, h2⟩, fun _ _ => rfl, fun h u => ⟨h1 h u, h3 h u⟩⟩
    · rintro ⟨a, ha, hG⟩
      refine ⟨fun h u => ?_, ?_, fun h u => ?_⟩
      · rw [← ha]; exact (hG h u).1
      · intro x y hxy
        apply a.injective
        rw [ha x.1 x.2, ha y.1 y.2]
        exact hxy
      · rw [← ha, ← ha]; exact (hG h u).2
  symm
  have hch : ∀ p ∈ (univ : Finset (Fin t → Bool)).sigma (fun col => seq Q π t col (Rs Q π)),
      ∃ a : (Fin t × Fin 3) ↪ Fin n, (∀ h u, a (h, u) = p.2 h u) ∧ Good Q π a p.1 := by
    intro p hp
    exact (conv _ _).1 (mem_sigma.1 hp).2
  choose f hf1 hf2 using hch
  refine card_bij f ?_ ?_ ?_
  · intro p hp
    unfold gs
    rw [mem_filter]
    exact ⟨mem_univ _, _, hf2 p hp⟩
  · intro p hp q hq h
    obtain ⟨c1, g1⟩ := p
    obtain ⟨c2, g2⟩ := q
    have hc : c1 = c2 := colu _ _ _ (hf2 _ hp) (h ▸ hf2 _ hq)
    have hg : g1 = g2 := by
      funext i u
      have a1 := hf1 _ hp i u
      have a2 := hf1 _ hq i u
      rw [h] at a1
      exact a1.symm.trans a2
    subst hc hg
    rfl
  · intro a ha
    unfold gs at ha
    rw [mem_filter] at ha
    obtain ⟨_, col, hG⟩ := ha
    have mem : (⟨col, fun h u => a (h, u)⟩ : Σ _ : Fin t → Bool, Fin t → Fin 3 → Fin n)
        ∈ (univ : Finset (Fin t → Bool)).sigma (fun col => seq Q π t col (Rs Q π)) :=
      mem_sigma.2 ⟨mem_univ _, (conv _ _).2 ⟨a, fun _ _ => rfl, hG⟩⟩
    refine ⟨_, mem, ?_⟩
    apply DFunLike.ext
    rintro ⟨i, u⟩
    exact hf1 _ mem i u

/-! Binomial estimates -/

lemma choose_mul_le (a b i j : ℕ) : a.choose i * b.choose j ≤ (a+b).choose (i+j) := by
  rw [Nat.add_choose_eq]
  exact single_le_sum (f := fun ij => a.choose ij.1 * b.choose ij.2) (fun _ _ => Nat.zero_le _)
    (show (i, j) ∈ antidiagonal (i+j) from mem_antidiagonal.2 rfl)

lemma max_term (A B k : ℕ) :
    (A+B).choose k * A^k * B^(A+B-k) ≤ (A+B).choose A * A^A * B^B := by
  set T : ℕ → ℕ := fun k => (A+B).choose k * A^k * B^(A+B-k) with hT
  have ratio : ∀ j, j < A+B → T (j+1) * ((j+1) * B) = T j * ((A+B-j) * A) := by
    intro j hj
    have h := Nat.choose_succ_right_eq (A+B) j
    have e : A+B-j = (A+B-(j+1)) + 1 := by omega
    simp only [hT]
    calc (A+B).choose (j+1) * A^(j+1) * B^(A+B-(j+1)) * ((j+1) * B)
        = ((A+B).choose (j+1) * (j+1)) * (A^j * A) * (B^(A+B-(j+1)) * B) := by
          rw [pow_succ]; ring
      _ = ((A+B).choose j * (A+B-j)) * (A^j * A) * B^(A+B-j) := by
          have e' : B^(A+B-(j+1)) * B = B^(A+B-j) := by rw [← pow_succ, ← e]
          rw [h, e']
      _ = (A+B).choose j * A^j * B^(A+B-j) * ((A+B-j) * A) := by ring
  have up : ∀ j, j < A → T j ≤ T (j+1) := by
    intro j hj
    have h := ratio j (by omega)
    have hle : (j+1) * B ≤ (A+B-j) * A := by
      have a : (j+1) * B ≤ A * B := Nat.mul_le_mul_right _ (by omega)
      have b : B * A ≤ (A+B-j) * A := Nat.mul_le_mul_right _ (by omega)
      rw [mul_comm A B] at a
      exact a.trans b
    rcases Nat.eq_zero_or_pos B with hB | hB
    · subst hB
      have : T j = 0 := by
        simp only [hT, add_zero]
        rw [zero_pow (by omega), mul_zero]
      omega
    have h1 : T j * ((j+1) * B) ≤ T (j+1) * ((j+1) * B) := by
      rw [h]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (by omega) hB)
  have down : ∀ j, A ≤ j → j < A+B → T (j+1) ≤ T j := by
    intro j hj hj'
    have h := ratio j hj'
    have hle : (A+B-j) * A ≤ (j+1) * B := by
      have a : (A+B-j) * A ≤ B * A := Nat.mul_le_mul_right _ (by omega)
      have b : A * B ≤ (j+1) * B := Nat.mul_le_mul_right _ (by omega)
      rw [mul_comm B A] at a
      exact a.trans b
    have h1 : T (j+1) * ((j+1) * B) ≤ T j * ((j+1) * B) := by
      rw [h]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h1 (Nat.mul_pos (by omega) (by omega))
  have goal : T k ≤ T A := by
    rcases le_or_gt k A with hk | hk
    · exact Nat.decreasingInduction (motive := fun j _ => T j ≤ T A)
        (fun j hj ih => (up j hj).trans ih) le_rfl hk
    · rcases le_or_gt k (A+B) with hk2 | hk2
      · have : ∀ j, A ≤ j → j ≤ A+B → T j ≤ T A := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => intro _; exact le_rfl
          | succ j hj ih =>
            intro h
            exact (down j hj (by omega)).trans (ih (by omega))
        exact this k hk.le hk2
      · simp only [hT]
        rw [Nat.choose_eq_zero_of_lt hk2]
        simp
  have e : A + B - A = B := by omega
  simpa only [hT, e] using goal

lemma pow_le_max (A B : ℕ) :
    (A+B)^(A+B) ≤ (A+B+1) * ((A+B).choose A * A^A * B^B) := by
  conv_lhs => rw [add_pow]
  have h : ∀ k ∈ range (A+B+1), A^k * B^(A+B-k) * ((A+B).choose k : ℕ)
      ≤ (A+B).choose A * A^A * B^B := by
    intro k _
    refine le_trans (le_of_eq ?_) (max_term A B k)
    change A^k * B^(A+B-k) * (A+B).choose k = (A+B).choose k * A^k * B^(A+B-k)
    ring
  have := sum_le_card_nsmul _ _ _ h
  rwa [card_range, smul_eq_mul] at this

lemma choose_triple (A B : ℕ) :
    (3*(A+B)).choose (3*A) ≤ ((A+B+1) * (A+B).choose A)^3 := by
  have h1 : (3*A)^(3*A) * (3*B)^(3*B) * (3*(A+B)).choose (3*A) ≤ (3*(A+B))^(3*(A+B)) := by
    have e : 3*(A+B) = 3*A + 3*B := by ring
    rw [e]
    conv_rhs => rw [add_pow]
    have e2 : 3*A+3*B - 3*A = 3*B := by omega
    refine le_trans (le_of_eq ?_) (single_le_sum
      (f := fun k => (3*A)^k * (3*B)^(3*A+3*B-k) * ((3*A+3*B).choose k : ℕ))
      (fun _ _ => Nat.zero_le _) (show 3*A ∈ range (3*A+3*B+1) from mem_range.2 (by omega)))
    simp only [e2, Nat.cast_id]
  have h2 : (3*(A+B))^(3*(A+B)) = ((A+B)^(A+B))^3 * 3^(3*(A+B)) := by
    rw [mul_pow, ← pow_mul (A+B), mul_comm (A+B) 3, mul_comm]
  have h3 : (3*A)^(3*A) * (3*B)^(3*B) = (A^A * B^B)^3 * 3^(3*(A+B)) := by
    have a : ∀ x : ℕ, (3*x)^(3*x) = (x^x)^3 * 3^(3*x) := by
      intro x
      rw [mul_pow, ← pow_mul x, mul_comm x 3, mul_comm]
    rw [a, a, mul_pow, mul_add 3 A B, pow_add 3 (3*A)]
    ring
  rw [h2, h3] at h1
  have h4 : (A^A * B^B)^3 * (3*(A+B)).choose (3*A) ≤ ((A+B)^(A+B))^3 := by
    apply Nat.le_of_mul_le_mul_right (c := 3^(3*(A+B))) _ (by positivity)
    refine le_trans (le_of_eq ?_) h1
    ring
  have h5 : ((A+B)^(A+B))^3 ≤ (A^A * B^B)^3 * ((A+B+1) * (A+B).choose A)^3 := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    refine (pow_le_max A B).trans (le_of_eq ?_)
    ring
  have pos : ∀ x : ℕ, 0 < x^x := by
    intro x
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp
    · exact pow_pos h _
  exact Nat.le_of_mul_le_mul_left (h4.trans h5) (pow_pos (Nat.mul_pos (pos A) (pos B)) 3)

lemma choose_shift (m k i j : ℕ) (hk : k ≤ m) :
    (m+i+j).choose (k+i) ≤ (m+i+j)^(i+j) * m.choose k := by
  have up : ∀ i, (m+i).choose (k+i) ≤ (m+i)^i * m.choose k := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Nat.add_one_mul_choose_eq (m+i) (k+i)
      have h1 : (m+(i+1)).choose (k+(i+1)) ≤ (m+(i+1)) * (m+i).choose (k+i) := by
        have e1 : m+(i+1) = m+i+1 := by omega
        have e2 : k+(i+1) = k+i+1 := by omega
        rw [e1, e2, h]
        exact Nat.le_mul_of_pos_right _ (by omega)
      refine h1.trans ?_
      rw [pow_succ', mul_assoc]
      apply Nat.mul_le_mul_left
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  have side : ∀ j, (m+i+j).choose (k+i) ≤ (m+i+j)^j * (m+i).choose (k+i) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Nat.choose_mul_succ_eq (m+i+j) (k+i)
      have h1 : (m+i+(j+1)).choose (k+i) ≤ (m+i+(j+1)) * (m+i+j).choose (k+i) := by
        have e1 : m+i+(j+1) = m+i+j+1 := by omega
        rw [e1, mul_comm (m+i+j+1), h]
        exact Nat.le_mul_of_pos_right _ (by omega)
      refine h1.trans ?_
      rw [pow_succ', mul_assoc]
      apply Nat.mul_le_mul_left
      exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
  refine (side j).trans ?_
  rw [pow_add, mul_comm ((m+i+j)^i), mul_assoc]
  apply Nat.mul_le_mul_left
  exact (up i).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

lemma desc_pair (n t p k k' : ℕ) (hn : 3*t ≤ n) (hk : k + k' = t) (h1 : 3*k ≤ p)
    (h2 : 3*k' ≤ n - p) (hp : p ≤ n) :
    p.descFactorial (3*k) * (n-p).descFactorial (3*k') * n.choose p
      = n.descFactorial (3*t) * (n-3*t).choose (p-3*k) := by
  set r := n - 3*t with hr
  set p' := p - 3*k with hp'
  set q' := n - p - 3*k' with hq'
  have hpq : p' + q' = r := by omega
  have e1 : r.factorial * n.descFactorial (3*t) = n.factorial := Nat.factorial_mul_descFactorial hn
  have e2 : p'.factorial * p.descFactorial (3*k) = p.factorial := Nat.factorial_mul_descFactorial h1
  have e3 : q'.factorial * (n-p).descFactorial (3*k') = (n-p).factorial :=
    Nat.factorial_mul_descFactorial h2
  have e4 : n.choose p * p.factorial * (n-p).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hp
  have e5 : r.choose p' * p'.factorial * q'.factorial = r.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show p' ≤ r by omega)
    have : r - p' = q' := by omega
    rwa [this] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos p'.factorial_pos q'.factorial_pos)
  calc p'.factorial * q'.factorial *
        (p.descFactorial (3*k) * (n-p).descFactorial (3*k') * n.choose p)
      = n.choose p * (p'.factorial * p.descFactorial (3*k))
          * (q'.factorial * (n-p).descFactorial (3*k')) := by ring
    _ = n.factorial := by rw [e2, e3, e4]
    _ = (r.choose p' * p'.factorial * q'.factorial) * n.descFactorial (3*t) := by rw [e5, e1]
    _ = _ := by ring

noncomputable def Gf (n p : ℕ) : ℝ := ((2:ℝ)^n / (n.choose p : ℝ))^((2:ℝ)/3)

lemma term_upper (n t p k : ℕ) (hn : 3*t ≤ n) (hk : k ≤ t) (hp : p ≤ n) :
    (t.choose k : ℝ) * ((p.descFactorial (3*k) : ℝ) * ((n-p).descFactorial (3*(t-k)) : ℝ))
      ≤ 2^(n-3*t) * (n.descFactorial (3*t) : ℝ) * Gf n p / 4^t := by
  have hG : 0 ≤ Gf n p := by unfold Gf; positivity
  have hR : 0 ≤ 2^(n-3*t) * (n.descFactorial (3*t) : ℝ) * Gf n p / 4^t := by positivity
  by_cases h1 : 3*k ≤ p
  swap
  · rw [Nat.descFactorial_of_lt (by omega : p < 3*k)]
    simpa using hR
  by_cases h2 : 3*(t-k) ≤ n - p
  swap
  · rw [Nat.descFactorial_of_lt (by omega : n - p < 3*(t-k))]
    simpa using hR
  have hC0 : (0:ℝ) < (n.choose p : ℝ) := by exact_mod_cast Nat.choose_pos hp
  have e := desc_pair n t p k (t-k) hn (by omega) h1 h2 hp
  set C : ℝ := (n.choose p : ℝ) with hC
  set r := n - 3*t with hr
  set c : ℝ := C^((1:ℝ)/3) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hC0 _
  have hc3 : c^3 = C := by
    rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
    norm_num
  have htk : (t.choose k : ℝ) ≤ c := by
    have a : (t.choose k)^3 ≤ n.choose p := by
      have h3 : (t.choose k)^3 ≤ (3*t).choose (3*k) := by
        have x := choose_mul_le t t k k
        have y := Nat.mul_le_mul_right (t.choose k) x
        have z := y.trans (choose_mul_le (t+t) t (k+k) k)
        have e1 : t+t+t = 3*t := by omega
        have e2 : k+k+k = 3*k := by omega
        rw [e1, e2] at z
        refine le_trans (le_of_eq ?_) z
        ring
      have h4 : (3*t).choose (3*k) ≤ n.choose p := by
        have x := choose_mul_le (3*t) r (3*k) (p - 3*k)
        have e1 : 3*t + r = n := by omega
        have e2 : 3*k + (p - 3*k) = p := by omega
        rw [e1, e2] at x
        exact le_trans (Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))) x
      exact h3.trans h4
    have b : (t.choose k : ℝ)^3 ≤ c^3 := by
      rw [hc3, hC]
      exact_mod_cast a
    exact (pow_le_pow_iff_left₀ (by positivity) hc0.le (by norm_num)).1 b
  have eR : (p.descFactorial (3*k) : ℝ) * ((n-p).descFactorial (3*(t-k)) : ℝ) * C
      = (n.descFactorial (3*t) : ℝ) * (r.choose (p-3*k) : ℝ) := by
    rw [hC]
    exact_mod_cast e
  have hr2 : (r.choose (p-3*k) : ℝ) ≤ 2^r := by exact_mod_cast Nat.choose_le_two_pow _ _
  have hG2 : (4:ℝ)^t * c / C ≤ Gf n p := by
    have h4 : Gf n p = (2^n : ℝ)^((2:ℝ)/3) / c^2 := by
      unfold Gf
      rw [← hC, Real.div_rpow (by positivity) hC0.le]
      congr 1
      rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hC0.le]
      norm_num
    have h5 : (4:ℝ)^t ≤ (2^n : ℝ)^((2:ℝ)/3) := by
      have a : (4:ℝ)^t = (2:ℝ)^((2*t : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, pow_mul]
        norm_num
      have b : (2^n : ℝ)^((2:ℝ)/3) = (2:ℝ)^((n:ℝ) * (2/3)) := by
        rw [← Real.rpow_natCast 2 n, ← Real.rpow_mul (by norm_num)]
      rw [a, b]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have : ((3*t : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at this ⊢
      linarith
    rw [h4, ← hc3]
    have e1 : (4:ℝ)^t * c / c^3 = 4^t / c^2 := by
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_right h5 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have main : (t.choose k : ℝ) * ((p.descFactorial (3*k) : ℝ) * ((n-p).descFactorial (3*(t-k)) : ℝ))
      ≤ (n.descFactorial (3*t) : ℝ) * 2^r * (c / C) := by
    have x : (p.descFactorial (3*k) : ℝ) * ((n-p).descFactorial (3*(t-k)) : ℝ)
        ≤ (n.descFactorial (3*t) : ℝ) * 2^r / C := by
      rw [le_div_iff₀ hC0, eR]
      exact mul_le_mul_of_nonneg_left hr2 (by positivity)
    refine (mul_le_mul htk x (by positivity) hc0.le).trans (le_of_eq ?_)
    ring
  refine (mul_le_mul_of_nonneg_right main (by positivity)).trans ?_
  have := mul_le_mul_of_nonneg_left hG2 (show 0 ≤ (n.descFactorial (3*t) : ℝ) * 2^r by positivity)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> ring

lemma term_lower (n t p A : ℕ) (hn : 3*t ≤ n) (hA : A ≤ t) (h1 : 3*A ≤ p)
    (h2 : 3*(t-A) ≤ n - p) (hp : p ≤ n) :
    (n.descFactorial (3*t) : ℝ)
      ≤ (t.choose A : ℝ) * ((p.descFactorial (3*A) : ℝ) * ((n-p).descFactorial (3*(t-A)) : ℝ))
        * (((n:ℝ))^(n-3*t) * (t+1)^3 * 4^t) := by
  set r := n - 3*t with hr
  have e := desc_pair n t p A (t-A) hn (by omega) h1 h2 hp
  have hC : n.choose p ≤ n^r * ((t+1)^3 * 4^t * t.choose A) := by
    have x := choose_shift (3*t) (3*A) (p - 3*A) (r - (p - 3*A)) (by omega)
    have e1 : 3*t + (p - 3*A) + (r - (p - 3*A)) = n := by omega
    have e2 : 3*A + (p - 3*A) = p := by omega
    have e3 : p - 3*A + (r - (p - 3*A)) = r := by omega
    rw [e1, e2, e3] at x
    refine x.trans (Nat.mul_le_mul_left _ ?_)
    have y := choose_triple A (t-A)
    have e4 : A + (t-A) = t := by omega
    rw [e4] at y
    refine y.trans ?_
    rw [mul_pow, mul_assoc]
    apply Nat.mul_le_mul_left
    have z : t.choose A ≤ 2^t := Nat.choose_le_two_pow _ _
    have w : (t.choose A)^2 ≤ 4^t := by
      have := Nat.pow_le_pow_left z 2
      rwa [← pow_mul, mul_comm, pow_mul] at this
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ w
  have hD : n.descFactorial (3*t) * n.choose p
      ≤ p.descFactorial (3*A) * (n-p).descFactorial (3*(t-A)) * n.choose p * n.choose p := by
    apply Nat.mul_le_mul_right
    rw [e]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (by omega))
  have hD' : n.descFactorial (3*t)
      ≤ p.descFactorial (3*A) * (n-p).descFactorial (3*(t-A)) * n.choose p :=
    Nat.le_of_mul_le_mul_right hD (Nat.choose_pos hp)
  have fin : n.descFactorial (3*t)
      ≤ t.choose A * (p.descFactorial (3*A) * (n-p).descFactorial (3*(t-A)))
        * (n^r * (t+1)^3 * 4^t) := by
    refine hD'.trans ((Nat.mul_le_mul_left _ hC).trans (le_of_eq ?_))
    ring
  exact_mod_cast fin

lemma card_cols (t A : ℕ) :
    (univ.filter (fun col : Fin t → Bool => cnt true col = A)).card = t.choose A := by
  have h : (univ.filter (fun col : Fin t → Bool => cnt true col = A)).card
      = ((univ : Finset (Fin t)).powersetCard A).card := by
    refine card_bij (fun col _ => univ.filter (fun h => col h = true)) ?_ ?_ ?_
    · intro col hc
      rw [mem_filter] at hc
      rw [mem_powersetCard]
      exact ⟨subset_univ _, hc.2⟩
    · intro a _ b _ h
      funext i
      have : i ∈ univ.filter (fun h => a h = true) ↔ i ∈ univ.filter (fun h => b h = true) := by
        rw [h]
      simp only [mem_filter, mem_univ, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · intro S hS
      rw [mem_powersetCard] at hS
      have e : univ.filter (fun h => decide (h ∈ S) = true) = S := by
        ext i
        simp
      refine ⟨fun i => decide (i ∈ S), ?_, e⟩
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      unfold cnt
      rw [e]
      exact hS.2
  rw [h, card_powersetCard, card_univ, Fintype.card_fin]

lemma sum_cols (t : ℕ) (f : ℕ → ℝ) :
    ∑ col : Fin t → Bool, f (cnt true col) = ∑ k ∈ range (t+1), (t.choose k : ℝ) * f k := by
  rw [← sum_fiberwise_of_maps_to (g := fun col : Fin t → Bool => cnt true col) (t := range (t+1))]
  · refine sum_congr rfl (fun k _ => ?_)
    rw [sum_congr rfl (g := fun _ => f k) (fun col hc => by rw [(mem_filter.1 hc).2]), sum_const,
      nsmul_eq_mul, card_cols]
  · intro col _
    rw [mem_range]
    have := cnt_add col
    omega

lemma ratio_bound (Q : Fin n × Fin n → Bool) (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1/2)
    (s0 : ℕ) (U : Unif Q κ s0) (t : ℕ) (h3t : 3*t ≤ n) (hr : 2*s0+6 ≤ n - 3*t) :
    ∃ b : ℕ, 0 < b ∧ (∀ π, b ≤ (gs Q t π).card) ∧
      ∀ π, ((gs Q t π).card : ℝ) ≤ (b:ℝ) *
        (Real.exp (4*κ*t) * 8^(2*s0) * ((t:ℝ)+1)^4 * (n:ℝ)^(n-3*t) * 2^(n-3*t))
        * Gf n (kk Q π) := by
  classical
  obtain ⟨π0, _, hmin⟩ := exists_min_image (univ : Finset (Equiv.Perm (Fin n)))
    (fun π => (gs Q t π).card) univ_nonempty
  have Rdisj : ∀ π : Equiv.Perm (Fin n), Disjoint (Rs Q π true) (Rs Q π false) := by
    intro π
    rw [disjoint_left]
    intro i h1 h2
    simp only [Rs, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact Bool.noConfusion h2
  have Rt : ∀ π : Equiv.Perm (Fin n), (Rs Q π true).card = kk Q π := fun π => rfl
  have Rf : ∀ π : Equiv.Perm (Fin n), (Rs Q π false).card = n - kk Q π := by
    intro π
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i => Q (i, π i) = true)
    simp only [card_univ, Fintype.card_fin, Bool.not_eq_true] at h
    unfold Rs kk
    omega
  have kn : ∀ π : Equiv.Perm (Fin n), kk Q π ≤ n := by
    intro π
    exact (card_filter_le _ _).trans (by simp)
  set p := kk Q π0 with hp
  set A := min t ((p - s0)/3) with hAdef
  have hAt : A ≤ t := min_le_left _ _
  have hpn : p ≤ n := kn π0
  have hA1 : A = 0 ∨ s0 + 3*A ≤ p + 3 := by omega
  have hA2 : t - A = 0 ∨ s0 + 3*(t-A) ≤ (n - p) + 3 := by omega
  have hA3 : 3*A ≤ p := by omega
  have hA4 : 3*(t-A) ≤ n - p := by omega
  have h0 : (0:ℝ) ≤ (1-κ)/8 := by
    have : 0 ≤ 1 - κ := by linarith
    positivity
  have low : (t.choose A : ℝ) * (((1-κ)/8)^t * ((p.descFactorial (3*A) : ℝ)
      * ((n-p).descFactorial (3*(t-A)) : ℝ))) ≤ ((gs Q t π0).card : ℝ) := by
    rw [gs_card, Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun col : Fin t → Bool => cnt true col = A) univ)
      (fun _ _ _ => Nat.cast_nonneg _))
    rw [← card_cols, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun col hc => ?_)
    rw [mem_filter] at hc
    have hcf : cnt false col = t - A := by
      have := cnt_add col
      omega
    have h := seq_lower Q π0 κ (by linarith) s0 U t col (Rs Q π0) (Rdisj π0) (by
      intro c
      cases c
      · rw [hcf, Rf]; exact hA2
      · rw [hc.2, Rt]; exact hA1)
    rwa [hc.2, hcf, Rt, Rf] at h
  set N : ℝ := (n.descFactorial (3*t) : ℝ) with hN
  have hN0 : 0 < N := by
    rw [hN]
    have : 0 < n.descFactorial (3*t) := by
      rw [Nat.pos_iff_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    exact_mod_cast this
  have hn0 : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  set Y : ℝ := ((n:ℝ))^(n-3*t) * ((t:ℝ)+1)^3 * 4^t with hY
  have hY0 : 0 < Y := by positivity
  have low2 : ((1-κ)/8)^t * N ≤ ((gs Q t π0).card : ℝ) * Y := by
    have h := term_lower n t p A h3t hAt hA3 hA4 hpn
    rw [← hN, ← hY] at h
    have a := mul_le_mul_of_nonneg_left h (pow_nonneg h0 t)
    refine a.trans ?_
    have b := mul_le_mul_of_nonneg_right low hY0.le
    refine le_trans (le_of_eq ?_) b
    ring
  have h1κ : 0 < (1-κ)/8 := by
    have : 0 < 1 - κ := by linarith
    positivity
  have hbpos : 0 < (gs Q t π0).card := by
    rw [Nat.pos_iff_ne_zero]
    intro h
    rw [h, Nat.cast_zero, zero_mul] at low2
    have := mul_pos (pow_pos h1κ t) hN0
    linarith
  refine ⟨(gs Q t π0).card, hbpos, fun π => hmin π (mem_univ _), fun π => ?_⟩
  set b : ℝ := ((gs Q t π0).card : ℝ) with hb
  have hG0 : 0 ≤ Gf n (kk Q π) := by unfold Gf; positivity
  set G := Gf n (kk Q π) with hG
  have up : ((gs Q t π).card : ℝ) ≤ ((1+κ)/8)^t * 8^(2*s0)
      * (((t:ℝ)+1) * (2^(n-3*t) * N * G / 4^t)) := by
    rw [gs_card, Nat.cast_sum]
    have each : ∀ col : Fin t → Bool, ((seq Q π t col (Rs Q π)).card : ℝ)
        ≤ (((1+κ)/8)^t * 8^(2*s0)) * (fun k => ((kk Q π).descFactorial (3*k) : ℝ)
            * ((n - kk Q π).descFactorial (3*(t-k)) : ℝ)) (cnt true col) := by
      intro col
      have h := seq_upper Q π κ hκ s0 U t col (Rs Q π) (Rdisj π)
      have hcf : cnt false col = t - cnt true col := by
        have := cnt_add col
        omega
      rw [hcf, Rt, Rf] at h
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    refine (sum_le_sum (fun col _ => each col)).trans ?_
    rw [← mul_sum, sum_cols t (fun k => ((kk Q π).descFactorial (3*k) : ℝ)
      * ((n - kk Q π).descFactorial (3*(t-k)) : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := sum_le_card_nsmul (range (t+1)) _ (2^(n-3*t) * N * G / 4^t)
      (fun k hk => term_upper n t (kk Q π) k h3t (by rw [mem_range] at hk; omega) (kn π))
    rw [card_range, nsmul_eq_mul] at h
    push_cast at h
    exact h
  have hexp : (1+κ)^t ≤ Real.exp (4*κ*t) * (1-κ)^t := by
    have a : 1+κ ≤ Real.exp (4*κ) * (1-κ) := by
      have x := Real.add_one_le_exp (4*κ)
      have y := mul_le_mul_of_nonneg_right x (show 0 ≤ 1-κ by linarith)
      nlinarith
    have b := pow_le_pow_left₀ (by linarith) a t
    rw [mul_pow, ← Real.exp_nat_mul] at b
    rwa [mul_comm (4*κ)]
  have low3 : (1-κ)^t * N / (8^t * 4^t) ≤ b * ((n:ℝ)^(n-3*t) * ((t:ℝ)+1)^3) := by
    rw [div_le_iff₀ (by positivity)]
    have e : ((1-κ)/8)^t * N * 8^t = (1-κ)^t * N := by
      rw [div_pow]
      field_simp
    have := mul_le_mul_of_nonneg_right low2 (show (0:ℝ) ≤ 8^t by positivity)
    rw [e, hY] at this
    refine this.trans (le_of_eq ?_)
    ring
  refine up.trans ?_
  have step1 : ((1+κ)/8)^t * 8^(2*s0) * (((t:ℝ)+1) * (2^(n-3*t) * N * G / 4^t))
      ≤ (Real.exp (4*κ*t) * 8^(2*s0) * ((t:ℝ)+1) * 2^(n-3*t) * G)
          * ((1-κ)^t * N / (8^t * 4^t)) := by
    have := mul_le_mul_of_nonneg_right hexp
      (show 0 ≤ 8^(2*s0) * ((t:ℝ)+1) * 2^(n-3*t) * N * G / (8^t * 4^t) by positivity)
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rw [div_pow]
      ring
    · ring
  refine step1.trans ((mul_le_mul_of_nonneg_left low3 (by positivity)).trans (le_of_eq ?_))
  ring

/-! Random sampling -/

lemma sample {Ω I Pm : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype I] [DecidableEq I] [Fintype Pm]
    [Nonempty Ω] (H : Pm → Finset Ω) (n : ℕ) (hn : 2 ≤ n) (hPm : Fintype.card Pm ≤ 2^(n^2))
    (hM : ∀ π, Fintype.card Ω * n^3 ≤ Fintype.card I * (H π).card) :
    ∃ f : I → Ω, ∀ π, (∃ i, f i ∈ H π) ∧
      ((univ.filter (fun i => f i ∈ H π)).card : ℝ)
        ≤ 6 * (Fintype.card I : ℝ) * ((H π).card : ℝ) / (Fintype.card Ω : ℝ) + 1 + (n:ℝ)^3 := by
  classical
  set c := Fintype.card Ω with hc
  set M := Fintype.card I with hMd
  have hc0 : (0:ℝ) < c := by
    rw [hc]
    exact_mod_cast Fintype.card_pos
  set x : Pm → ℝ := fun π => (M:ℝ) * ((H π).card : ℝ) / c with hx
  set K : Pm → ℕ := fun π => ⌈6 * x π⌉₊ + n^3 with hK
  set Bad0 : Pm → Finset (I → Ω) := fun π => univ.filter (fun f => ∀ i, f i ∉ H π) with hB0
  set Bad1 : Pm → Finset (I → Ω) := fun π =>
    univ.filter (fun f => K π ≤ (univ.filter (fun i => f i ∈ H π)).card) with hB1
  set T : ℝ := (c:ℝ)^M with hT
  have hT0 : 0 < T := pow_pos hc0 _
  have h0 : ∀ π, ((Bad0 π).card : ℝ) ≤ T * (1/2)^(n^3) := by
    intro π
    have hh : (H π).card ≤ c := card_le_univ _
    have e : Bad0 π = Fintype.piFinset (fun _ : I => (H π)ᶜ) := by
      ext f
      simp only [hB0, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    rw [e, Fintype.card_piFinset, prod_const, card_univ, ← hMd, card_compl, ← hc,
      Nat.cast_pow, Nat.cast_sub hh]
    have hxn : (n:ℝ)^3 ≤ x π := by
      rw [hx]
      simp only
      rw [le_div_iff₀ hc0]
      have := hM π
      have : ((c * n^3 : ℕ) : ℝ) ≤ ((M * (H π).card : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have a : (c:ℝ) - ((H π).card : ℝ) ≤ c * Real.exp (-(((H π).card : ℝ)/c)) := by
      have := Real.add_one_le_exp (-(((H π).card : ℝ)/c))
      have := mul_le_mul_of_nonneg_left this hc0.le
      have e : (c:ℝ) * (-(((H π).card : ℝ)/c) + 1) = c - (H π).card := by
        field_simp
        ring
      linarith
    have a0 : (0:ℝ) ≤ (c:ℝ) - ((H π).card : ℝ) := by
      have : ((H π).card : ℝ) ≤ c := by exact_mod_cast hh
      linarith
    refine (pow_le_pow_left₀ a0 a M).trans ?_
    rw [mul_pow, ← hT, ← Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ hT0.le
    have e1 : (M:ℝ) * -(((H π).card : ℝ)/c) = -x π := by
      rw [hx]
      ring
    rw [e1]
    have e2 : Real.exp (-x π) ≤ Real.exp (-1)^(n^3) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith
    refine e2.trans (pow_le_pow_left₀ (Real.exp_pos _).le ?_ _)
    have := Real.exp_neg_one_lt_d9
    linarith
  have h1 : ∀ π, ((Bad1 π).card : ℝ) ≤ T * (1/2)^(n^3) := by
    intro π
    set h := (H π).card with hh
    have hhc : h ≤ c := card_le_univ _
    set k := K π with hk
    by_cases hkM : M < k
    · have : Bad1 π = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro f hf
        simp only [hB1, mem_filter, mem_univ, true_and] at hf
        have : (univ.filter (fun i => f i ∈ H π)).card ≤ M := card_le_univ _
        omega
      rw [this, card_empty, Nat.cast_zero]
      positivity
    have hkM : k ≤ M := not_lt.mp hkM
    have sub : Bad1 π ⊆ (univ.powersetCard k).biUnion (fun S : Finset I =>
        Fintype.piFinset (fun i => if i ∈ S then H π else univ)) := by
      intro f hf
      simp only [hB1, mem_filter, mem_univ, true_and] at hf
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hf
      rw [mem_biUnion]
      refine ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      split
      · rename_i hi
        exact (mem_filter.1 (hS hi)).2
      · exact mem_univ _
    have each : ∀ S ∈ (univ : Finset I).powersetCard k,
        (Fintype.piFinset (fun i => if i ∈ S then H π else univ)).card = h^k * c^(M-k) := by
      intro S hS
      rw [mem_powersetCard] at hS
      rw [Fintype.card_piFinset]
      have : ∀ i, (if i ∈ S then H π else univ).card = if i ∈ S then h else c := by
        intro i
        split
        · rfl
        · exact card_univ
      rw [prod_congr rfl (fun i _ => this i), prod_ite, prod_const, prod_const,
        filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
        card_sdiff_of_subset (subset_univ _), card_univ, hS.2, ← hMd]
    have cnt : (Bad1 π).card ≤ M.choose k * (h^k * c^(M-k)) := by
      refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
      rw [sum_congr rfl each, sum_const, card_powersetCard, card_univ, ← hMd, smul_eq_mul]
    have cntR : ((Bad1 π).card : ℝ) ≤ (M.choose k : ℝ) * ((h:ℝ)^k * (c:ℝ)^(M-k)) := by
      exact_mod_cast cnt
    refine cntR.trans ?_
    have hk0 : n^3 ≤ k := by
      rw [hk, hK]
      exact Nat.le_add_left _ _
    have hkpos : (0:ℝ) < k := by
      have : 0 < n^3 := pow_pos (by omega) _
      exact_mod_cast lt_of_lt_of_le this hk0
    have h6 : 6 * x π ≤ k := by
      rw [hk, hK]
      push_cast
      have := Nat.le_ceil (6 * x π)
      have : (0:ℝ) ≤ (n:ℝ)^3 := by positivity
      linarith
    have a : (M.choose k : ℝ) ≤ (M:ℝ)^k / k.factorial := Nat.choose_le_pow_div k M
    have b : (k:ℝ)^k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k:ℝ) hkpos.le k
    have hf : (0:ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
    have e3 : (M.choose k : ℝ) * ((h:ℝ)^k * (c:ℝ)^(M-k))
        ≤ T * ((x π)^k / k.factorial) := by
      refine (mul_le_mul_of_nonneg_right a (by positivity)).trans (le_of_eq ?_)
      have e4 : T = (c:ℝ)^(M-k) * (c:ℝ)^k := by
        rw [hT, ← pow_add, Nat.sub_add_cancel hkM]
      rw [e4, hx]
      simp only
      rw [div_pow, mul_pow]
      have : (c:ℝ)^k ≠ 0 := (pow_pos hc0 _).ne'
      field_simp
      rfl
    refine e3.trans (mul_le_mul_of_nonneg_left ?_ hT0.le)
    have e5 : (x π)^k / k.factorial ≤ (1/2)^k := by
      have x0 : 0 ≤ x π := by
        rw [hx]
        positivity
      have e6 : x π ≤ k/6 := by linarith
      have e7 : (x π)^k ≤ ((k:ℝ)/6)^k := pow_le_pow_left₀ x0 e6 _
      refine (div_le_div_of_nonneg_right e7 hf.le).trans ?_
      have e8 : ((k:ℝ)/6)^k / k.factorial = ((k:ℝ)^k / k.factorial) * (1/6)^k := by
        rw [div_pow, div_pow, one_pow]
        field_simp
      rw [e8]
      refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
      have e9 : Real.exp k = (Real.exp 1)^k := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [e9, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      have := Real.exp_one_lt_d9
      linarith
    exact e5.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk0)
  have : ∃ f : I → Ω, ∀ π, f ∉ Bad0 π ∧ f ∉ Bad1 π := by
    by_contra hcon
    have hall : (univ : Finset (I → Ω)) ⊆ univ.biUnion (fun π => Bad0 π ∪ Bad1 π) := by
      intro f _
      rw [mem_biUnion]
      by_contra h
      apply hcon
      refine ⟨f, fun π => ?_⟩
      have : f ∉ Bad0 π ∪ Bad1 π := fun m => h ⟨π, mem_univ _, m⟩
      rwa [mem_union, not_or] at this
    have h2 := (card_le_card hall).trans card_biUnion_le
    have h3 : T ≤ ∑ π, (((Bad0 π ∪ Bad1 π).card : ℕ) : ℝ) := by
      rw [card_univ, Fintype.card_fun, ← hc, ← hMd] at h2
      rw [hT]
      exact_mod_cast h2
    have h4 : ∀ π ∈ (univ : Finset Pm), (((Bad0 π ∪ Bad1 π).card : ℕ) : ℝ)
        ≤ T * (2 * (1/2)^(n^3)) := by
      intro π _
      have := card_union_le (Bad0 π) (Bad1 π)
      have : (((Bad0 π ∪ Bad1 π).card : ℕ) : ℝ) ≤ (Bad0 π).card + (Bad1 π).card := by
        exact_mod_cast this
      linarith [h0 π, h1 π]
    have h5 := h3.trans (sum_le_card_nsmul _ _ _ h4)
    rw [card_univ, nsmul_eq_mul] at h5
    have h6 : (Fintype.card Pm : ℝ) * (2 * (1/2)^(n^3)) < 1 := by
      have a : (Fintype.card Pm : ℝ) ≤ 2^(n^2) := by exact_mod_cast hPm
      have b : n^2 + 1 < n^3 := by
        have : n^2 * 2 ≤ n^2 * n := Nat.mul_le_mul_left _ hn
        have : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
        rw [pow_succ n 2]
        omega
      have d : (2:ℝ)^(n^2+1) < 2^(n^3) := pow_lt_pow_right₀ (by norm_num) b
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right a (by positivity)) ?_
      rw [one_div, inv_pow, ← mul_assoc, ← pow_succ, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact d
    have h7 := mul_lt_mul_of_pos_left h6 hT0
    have e : (Fintype.card Pm : ℝ) * (T * (2 * (1/2)^(n^3)))
        = T * ((Fintype.card Pm : ℝ) * (2 * (1/2)^(n^3))) := by ring
    rw [e] at h5
    linarith
  obtain ⟨f, hf⟩ := this
  refine ⟨f, fun π => ⟨?_, ?_⟩⟩
  · have := (hf π).1
    simp only [hB0, mem_filter, mem_univ, true_and, not_forall, not_not] at this
    exact this
  · have := (hf π).2
    simp only [hB1, mem_filter, mem_univ, true_and, not_le] at this
    have a : (((univ.filter (fun i => f i ∈ H π)).card : ℕ) : ℝ) ≤ (K π : ℝ) := by
      exact_mod_cast this.le
    refine a.trans ?_
    rw [hK]
    push_cast
    have x0 : 0 ≤ 6 * x π := by
      rw [hx]
      positivity
    have := (Nat.ceil_lt_add_one x0).le
    have e : 6 * x π = 6 * (M:ℝ) * ((H π).card : ℝ) / c := by
      rw [hx]
      ring
    linarith

/-! Rotations -/

def shift (e : Fin t → Fin 3) : Equiv.Perm (Fin t × Fin 3) where
  toFun p := (p.1, p.2 + e p.1)
  invFun p := (p.1, p.2 - e p.1)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def rot (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) : Equiv.Perm (Fin n) :=
  Equiv.Perm.viaEmbedding (shift e) a

lemma rot_on (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) (h u) :
    rot a e (a (h, u)) = a (h, u + e h) := by
  unfold rot
  rw [Equiv.Perm.viaEmbedding_apply]
  rfl

lemma rot_off (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) (i) (hi : ∀ z, a z ≠ i) :
    rot a e i = i := by
  unfold rot
  rw [Equiv.Perm.viaEmbedding_apply_of_notMem]
  rintro ⟨z, hz⟩
  exact hi z hz

lemma perm_ext (a : (Fin t × Fin 3) ↪ Fin n) (f g : Equiv.Perm (Fin n))
    (h1 : ∀ h u, f (a (h, u)) = g (a (h, u))) (h2 : ∀ i, (∀ z, a z ≠ i) → f i = g i) : f = g := by
  apply Equiv.ext
  intro i
  by_cases hi : ∃ z, a z = i
  · obtain ⟨⟨h, u⟩, rfl⟩ := hi
    exact h1 h u
  · exact h2 i (fun z hz => hi ⟨z, hz⟩)

lemma rot_mul (a : (Fin t × Fin 3) ↪ Fin n) (e f : Fin t → Fin 3) :
    rot a e * rot a f = rot a (fun h => e h + f h) := by
  apply perm_ext a
  · intro h u
    rw [Equiv.Perm.mul_apply, rot_on, rot_on, rot_on, add_assoc, add_comm (f h)]
  · intro i hi
    rw [Equiv.Perm.mul_apply, rot_off a f i hi, rot_off a e i hi, rot_off a _ i hi]

lemma rot_zero (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) (he : ∀ h, e h = 0) :
    rot a e = 1 := by
  apply perm_ext a
  · intro h u
    rw [rot_on, he, add_zero, Equiv.Perm.one_apply]
  · intro i hi
    rw [rot_off a e i hi, Equiv.Perm.one_apply]

lemma rot_inj (a : (Fin t × Fin 3) ↪ Fin n) (e f : Fin t → Fin 3) (H : rot a e = rot a f) :
    e = f := by
  funext h
  have h1 : rot a e (a (h, 0)) = rot a f (a (h, 0)) := by rw [H]
  rw [rot_on, rot_on] at h1
  have := a.injective h1
  simpa using this

lemma rot_sign (a : (Fin t × Fin 3) ↪ Fin n) (e : Fin t → Fin 3) :
    Equiv.Perm.sign (rot a e) = 1 := by
  have h3 : rot a e * rot a e * rot a e = 1 := by
    rw [rot_mul, rot_mul]
    apply rot_zero
    intro h
    have : ∀ x : Fin 3, x + x + x = 0 := by decide
    exact this _
  have := congrArg Equiv.Perm.sign h3
  rw [map_mul, map_mul, map_one] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign (rot a e)) with x | x
  · exact x
  · rw [x] at this
    exact absurd this (by decide)

/-! The host graph -/

section Host

variable {d : ℕ}

abbrev Var (d n t : ℕ) := Fin d ⊕ (Fin n × Fin n) ⊕ Unit ⊕ Fin t ⊕ (Finset (Fin d) × Bool)
  ⊕ (Finset (Fin d) × Fin t × Bool)

abbrev Vt (d n t : ℕ) := (Var d n t × Bool) ⊕ Fin d

abbrev vA (k : Fin d) : Var d n t := Sum.inl k
abbrev vP (c : Fin n × Fin n) : Var d n t := Sum.inr (Sum.inl c)
abbrev vS : Var d n t := Sum.inr (Sum.inr (Sum.inl ()))
abbrev vX (h : Fin t) : Var d n t := Sum.inr (Sum.inr (Sum.inr (Sum.inl h)))
abbrev vG (A : Finset (Fin d)) (k : Bool) : Var d n t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A, k)))))
abbrev vR (A : Finset (Fin d)) (h : Fin t) (v : Bool) : Var d n t :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A, h, v)))))

def phi : Vt d n t → Var d n t × Bool
  | Sum.inl p => p
  | Sum.inr k => (vA k, false)

def colr (Q : Fin n × Fin n → Bool) : Vt d n t → Bool
  | Sum.inl (Sum.inl _, b) => b
  | Sum.inl (Sum.inr (Sum.inl c), b) => xor (Q c) b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl _)), b) => b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))), b) => b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, k))))), b) => xor k b
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _, v))))), b) => xor (!v) b
  | Sum.inr _ => true

def copy (k : Fin d) (c : Bool) : Vt d n t := if c then Sum.inr k else Sum.inl (vA k, false)

def addr (A : Finset (Fin d)) (k : Fin d) (c : Bool) : Vt d n t :=
  if k ∈ A then Sum.inl (vA k, true) else copy k c

def isD : Vt d n t → Bool
  | Sum.inl (Sum.inl _, b) => b
  | _ => false

variable (Q : Fin n × Fin n → Bool) (σ : Finset (Fin d) → Equiv.Perm (Fin n))
  (a : Finset (Fin d) → (Fin t × Fin 3) ↪ Fin n)

def busy (A : Finset (Fin d)) (c : Fin n × Fin n) : Prop :=
  ∃ h u, a A (h, u) = c.1 ∧ (c.2 = σ A (a A (h, u)) ∨ c.2 = σ A (a A (h, u+1)))

def Rel (x y : Vt d n t) : Prop :=
  (∃ u, phi x = (u, true) ∧ phi y = (u, false)) ∨
  (∃ A k k', x = Sum.inl (vG A k, false) ∧ y = addr A k' (!k)) ∨
  (∃ A h v k', x = Sum.inl (vR A h v, false) ∧ y = addr A k' v) ∨
  (∃ A h v, x = Sum.inl (vR A h v, false) ∧ y = Sum.inl (vX h, v)) ∨
  (∃ A h v u, x = Sum.inl (vR A h v, false) ∧
    y = Sum.inl (vP (a A (h, u), σ A (a A (h, u))), !v)) ∨
  (∃ A h v u, x = Sum.inl (vR A h v, false) ∧
    y = Sum.inl (vP (a A (h, u), σ A (a A (h, u+1))), v)) ∨
  (∃ A c, ¬ busy σ a A c ∧ x = Sum.inl (vG A (!(xor (Q c) (decide (σ A c.1 = c.2)))), false) ∧
    y = Sum.inl (vP c, decide (σ A c.1 = c.2))) ∨
  (∃ A, x = Sum.inl (vG A (!(decide (Equiv.Perm.sign (σ A) = -1))), false) ∧
    y = Sum.inl (vS, decide (Equiv.Perm.sign (σ A) = -1)))

noncomputable def piA (A : Finset (Fin d)) (x : Fin t → Bool) : Equiv.Perm (Fin n) :=
  σ A * rot (a A) (fun h => if x h then 1 else 0)

noncomputable def val (A : Finset (Fin d)) (x : Fin t → Bool) : Var d n t → Bool
  | Sum.inl k => decide (k ∈ A)
  | Sum.inr (Sum.inl c) => decide (piA σ a A x c.1 = c.2)
  | Sum.inr (Sum.inr (Sum.inl _)) => decide (Equiv.Perm.sign (σ A) = -1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl h))) => x h
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (A', _))))) => decide (A' = A)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (A', h, v))))) => decide (A' = A ∧ x h = v)

def Cm (f : Var d n t → Bool) : Finset (Vt d n t) :=
  univ.filter (fun z => f (phi z).1 = (phi z).2)

def isRw : Var d n t → Bool
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => true
  | _ => false

def Wb (d n t : ℕ) : ℕ := Fintype.card (Var d n t) + 1

def wt (z : Vt d n t) : ℕ :=
  (if isD z then 2 * Wb d n t else Wb d n t) +
    (if isRw (phi z).1 = true ∧ (phi z).2 = false then 1 else 0)

def Rc (d n t : ℕ) : ℕ := (univ.filter (fun u : Var d n t => isRw u = true)).card

def count (f : Var d n t → Bool) : ℕ :=
  (univ.filter (fun u : Var d n t => isRw u = true ∧ f u = true)).card

def Mb (d n t : ℕ) : ℕ := (Fintype.card (Var d n t) + d) * Wb d n t

def CovR (C : Finset (Vt d n t)) : Prop := ∀ x y, Rel Q σ a x y → x ∈ C ∨ y ∈ C

lemma mem_Cm (f : Var d n t → Bool) (z : Vt d n t) : z ∈ Cm f ↔ f (phi z).1 = (phi z).2 := by
  simp [Cm]

lemma sum_Cm (f : Var d n t → Bool) : (Cm f).sum wt + count f = Mb d n t + Rc d n t := by
  set W := Wb d n t with hW
  have e1 : (Cm f).sum wt = (∑ z ∈ Cm f, (if isD z then 2 * W else W))
      + ∑ z ∈ Cm f, (if isRw (phi z).1 = true ∧ (phi z).2 = false then 1 else 0) := by
    rw [← sum_add_distrib]
    rfl
  have e2 : (∑ z ∈ Cm f, (if isD z then 2 * W else W)) = Mb d n t := by
    have h : (∑ z ∈ Cm f, (if isD z then 2 * W else W))
        = ∑ z : Vt d n t, (if f (phi z).1 = (phi z).2 then (if isD z then 2 * W else W) else 0) := by
      unfold Cm
      rw [sum_filter]
    rw [h, Fintype.sum_sum_type, Fintype.sum_prod_type]
    have h1 : ∀ u : Var d n t, (∑ b : Bool, (if f (phi (Sum.inl (u, b) : Vt d n t)).1
          = (phi (Sum.inl (u, b) : Vt d n t)).2 then
          (if isD (Sum.inl (u, b) : Vt d n t) then 2 * W else W) else 0))
        = W + (if f u = true ∧ isD (Sum.inl (u, true) : Vt d n t) = true then W else 0) := by
      intro u
      have hf : isD (Sum.inl (u, false) : Vt d n t) = false := by
        rcases u with k | u <;> rfl
      rw [Fintype.sum_bool]
      simp only [phi, hf, Bool.false_eq_true, if_false]
      rcases Bool.eq_false_or_eq_true (f u) with hfu | hfu
      · simp only [hfu, if_true, true_and, Bool.true_eq_false, if_false, add_zero]
        split <;> omega
      · simp [hfu]
    rw [sum_congr rfl (fun u _ => h1 u), sum_add_distrib, sum_const, card_univ, smul_eq_mul]
    have h2 : (∑ u : Var d n t, (if f u = true ∧ isD (Sum.inl (u, true) : Vt d n t) = true
          then W else 0)) = ∑ k : Fin d, (if f (vA k) = true then W else 0) := by
      rw [Fintype.sum_sum_type]
      have z : (∑ u : (Fin n × Fin n) ⊕ Unit ⊕ Fin t ⊕ (Finset (Fin d) × Bool)
            ⊕ (Finset (Fin d) × Fin t × Bool),
          (if f (Sum.inr u) = true ∧ isD (Sum.inl ((Sum.inr u : Var d n t), true)) = true
            then W else 0)) = 0 := by
        apply sum_eq_zero
        intro u _
        rw [if_neg]
        rintro ⟨_, h⟩
        simp [isD] at h
      rw [z, add_zero]
      apply sum_congr rfl
      intro k _
      simp [isD]
    have h3 : (∑ k : Fin d, (if f (phi (Sum.inr k : Vt d n t)).1 = (phi (Sum.inr k : Vt d n t)).2
          then (if isD (Sum.inr k : Vt d n t) then 2 * W else W) else 0))
        = ∑ k : Fin d, (if f (vA k) = false then W else 0) := rfl
    rw [h2, h3, add_assoc, ← sum_add_distrib]
    have h4 : ∀ k : Fin d, (if f (vA k) = true then W else 0) + (if f (vA k) = false then W else 0)
        = W := by
      intro k
      cases f (vA k) <;> simp
    rw [sum_congr rfl (fun k _ => h4 k), sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    unfold Mb
    rw [← hW]
    ring
  have e3 : (∑ z ∈ Cm f, (if isRw (phi z).1 = true ∧ (phi z).2 = false then 1 else 0))
      = (univ.filter (fun u : Var d n t => isRw u = true ∧ f u = false)).card := by
    rw [← card_filter]
    symm
    refine card_bij (fun u _ => (Sum.inl (u, false) : Vt d n t)) ?_ ?_ ?_
    · intro u hu
      rw [mem_filter] at hu
      rw [mem_filter, mem_Cm]
      exact ⟨hu.2.2, hu.2.1, rfl⟩
    · intro x _ y _ h
      exact (Prod.mk.inj (Sum.inl.inj h)).1
    · intro z hz
      rw [mem_filter, mem_Cm] at hz
      obtain ⟨h1, h2, h3⟩ := hz
      rcases z with ⟨u, b⟩ | k
      · simp only [phi] at h1 h2 h3
        subst h3
        exact ⟨u, mem_filter.2 ⟨mem_univ _, h2, h1⟩, rfl⟩
      · simp [phi, isRw] at h2
  have e4 : (univ.filter (fun u : Var d n t => isRw u = true ∧ f u = false)).card + count f
      = Rc d n t := by
    unfold count Rc
    have h := card_filter_add_card_filter_not
      (s := univ.filter (fun u : Var d n t => isRw u = true)) (fun u => f u = false)
    rw [filter_filter, filter_filter] at h
    simp only [Bool.not_eq_false] at h
    exact h
  rw [e1, e2, e3, add_assoc, e4]

lemma addr_phi (A : Finset (Fin d)) (k : Fin d) (c : Bool) :
    phi (addr (n := n) (t := t) A k c) = (vA k, decide (k ∈ A)) := by
  unfold addr copy
  by_cases h : k ∈ A
  · simp [h, phi]
  · cases c <;> simp [h, phi]

lemma sat_of_cov (f : Var d n t → Bool) (h : CovR Q σ a (Cm f)) (x y : Vt d n t)
    (hxy : Rel Q σ a x y) (hx : f (phi x).1 ≠ (phi x).2) : f (phi y).1 = (phi y).2 := by
  rcases h x y hxy with h | h
  · exact absurd ((mem_Cm _ _).1 h) hx
  · exact (mem_Cm _ _).1 h

lemma count_analysis (f : Var d n t → Bool) (hf : CovR Q σ a (Cm f))
    (hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false) :
    count f ≤ t + 2 ∧ (count f = t + 2 → ∃ A x, f = val σ a A x) := by
  classical
  set As : Finset (Fin d) := univ.filter (fun k => f (vA k) = true) with hAs
  set xs : Fin t → Bool := fun h => f (vX h) with hxs
  have addrA : ∀ (A : Finset (Fin d)), (∀ k, f (vA k) = decide (k ∈ A)) → A = As := by
    intro A h
    ext k
    rw [hAs, mem_filter, h k]
    simp
  have gA : ∀ A k, f (vG A k) = true → A = As := by
    intro A k h
    apply addrA
    intro k'
    have r : Rel Q σ a (Sum.inl (vG A k, false)) (addr A k' (!k)) :=
      Or.inr (Or.inl ⟨A, k, k', rfl, rfl⟩)
    have := sat_of_cov Q σ a f hf _ _ r (by simp [phi, h])
    rwa [addr_phi] at this
  have rA : ∀ A h v, f (vR A h v) = true → A = As ∧ xs h = v := by
    intro A h v hr
    constructor
    · apply addrA
      intro k'
      have r : Rel Q σ a (Sum.inl (vR A h v, false)) (addr A k' v) :=
        Or.inr (Or.inr (Or.inl ⟨A, h, v, k', rfl, rfl⟩))
      have := sat_of_cov Q σ a f hf _ _ r (by simp [phi, hr])
      rwa [addr_phi] at this
    · have r : Rel Q σ a (Sum.inl (vR A h v, false)) (Sum.inl (vX h, v)) :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨A, h, v, rfl, rfl⟩)))
      exact sat_of_cov Q σ a f hf _ _ r (by simp [phi, hr])
  set T : Finset (Var d n t) := (univ : Finset Bool).image (fun k => vG As k)
    ∪ (univ : Finset (Fin t)).image (fun h => vR As h (xs h)) with hT
  have sub : univ.filter (fun u : Var d n t => isRw u = true ∧ f u = true) ⊆ T := by
    intro u hu
    rw [mem_filter] at hu
    obtain ⟨_, h1, h2⟩ := hu
    rw [hT, mem_union, mem_image, mem_image]
    rcases u with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
    · simp [isRw] at h1
    · simp [isRw] at h1
    · simp [isRw] at h1
    · simp [isRw] at h1
    · left
      have := gA A k h2
      exact ⟨k, mem_univ _, by rw [this]⟩
    · right
      obtain ⟨e1, e2⟩ := rA A h v h2
      exact ⟨h, mem_univ _, by rw [e1, e2]⟩
  have Tc : T.card ≤ t + 2 := by
    refine (card_union_le _ _).trans ?_
    have a1 := card_image_le (s := (univ : Finset Bool)) (f := fun k => (vG As k : Var d n t))
    have a2 := card_image_le (s := (univ : Finset (Fin t)))
      (f := fun h => (vR As h (xs h) : Var d n t))
    rw [card_univ, Fintype.card_bool] at a1
    rw [card_univ, Fintype.card_fin] at a2
    omega
  refine ⟨(card_le_card sub).trans Tc, fun hc => ?_⟩
  have eqT : univ.filter (fun u : Var d n t => isRw u = true ∧ f u = true) = T := by
    apply eq_of_subset_of_card_le sub
    unfold count at hc
    omega
  have inT : ∀ u ∈ T, f u = true := by
    intro u hu
    rw [← eqT, mem_filter] at hu
    exact hu.2.2
  have gT : ∀ k, f (vG As k) = true := fun k =>
    inT _ (mem_union_left _ (mem_image_of_mem (fun k => (vG As k : Var d n t)) (mem_univ k)))
  have rT : ∀ h, f (vR As h (xs h)) = true := fun h =>
    inT _ (mem_union_right _ (mem_image_of_mem (fun h => (vR As h (xs h) : Var d n t))
      (mem_univ h)))
  refine ⟨As, xs, ?_⟩
  funext u
  rcases u with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
  · change f (vA k) = decide (k ∈ As)
    rw [hAs]
    simp
  · change f (vP c) = decide (piA σ a As xs c.1 = c.2)
    by_cases hb : busy σ a As c
    · obtain ⟨h, u, h1, h2⟩ := hb
      have hpi : piA σ a As xs c.1 = σ As (a As (h, if xs h then u+1 else u)) := by
        rw [← h1]
        unfold piA
        rw [Equiv.Perm.mul_apply, rot_on]
        cases xs h <;> simp
      have hne : σ As (a As (h, u)) ≠ σ As (a As (h, u+1)) := by
        intro e
        have h5 := hQ As h u
        rw [← e] at h5
        rw [h5.1] at h5
        exact Bool.noConfusion h5.2
      rcases h2 with h2 | h2
      · have ec : c = (a As (h, u), σ As (a As (h, u))) := Prod.ext h1.symm h2
        have r : Rel Q σ a (Sum.inl (vR As h (xs h), false)) (Sum.inl (vP c, !(xs h))) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨As, h, xs h, u, rfl, by rw [ec]⟩))))
        have v := sat_of_cov Q σ a f hf _ _ r (by simp [phi, rT h])
        change f (vP c) = !(xs h) at v
        rw [v, hpi, h2]
        cases xs h
        · simp
        · simp [hne.symm]
      · have ec : c = (a As (h, u), σ As (a As (h, u+1))) := Prod.ext h1.symm h2
        have r : Rel Q σ a (Sum.inl (vR As h (xs h), false)) (Sum.inl (vP c, xs h)) :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨As, h, xs h, u, rfl, by rw [ec]⟩)))))
        have v := sat_of_cov Q σ a f hf _ _ r (by simp [phi, rT h])
        change f (vP c) = xs h at v
        rw [v, hpi, h2]
        cases xs h
        · simp [hne]
        · simp
    · have r : Rel Q σ a (Sum.inl (vG As (!(xor (Q c) (decide (σ As c.1 = c.2)))), false))
          (Sum.inl (vP c, decide (σ As c.1 = c.2))) :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨As, c, hb, rfl, rfl⟩))))))
      have v := sat_of_cov Q σ a f hf _ _ r (by simp [phi, gT])
      change f (vP c) = decide (σ As c.1 = c.2) at v
      rw [v]
      apply decide_eq_decide.2
      unfold piA
      rw [Equiv.Perm.mul_apply]
      by_cases hi : ∃ z, a As z = c.1
      · obtain ⟨⟨h, u⟩, hz⟩ := hi
        have n1 : σ As (a As (h, u)) ≠ c.2 := fun e => hb ⟨h, u, hz, Or.inl e.symm⟩
        have n2 : σ As (a As (h, u+1)) ≠ c.2 := fun e => hb ⟨h, u, hz, Or.inr e.symm⟩
        rw [← hz, rot_on]
        apply iff_of_false n1
        cases xs h
        · simpa using n1
        · simpa using n2
      · rw [rot_off _ _ _ (fun z hz => hi ⟨z, hz⟩)]
  · change f vS = decide (Equiv.Perm.sign (σ As) = -1)
    have r : Rel Q σ a (Sum.inl (vG As (!(decide (Equiv.Perm.sign (σ As) = -1))), false))
        (Sum.inl (vS, decide (Equiv.Perm.sign (σ As) = -1))) :=
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨As, rfl, rfl⟩))))))
    exact sat_of_cov Q σ a f hf _ _ r (by simp [phi, gT])
  · rfl
  · change f (vG A k) = decide (A = As)
    by_cases h : A = As
    · rw [h, gT]
      simp
    · rw [decide_eq_false h]
      exact Bool.eq_false_iff.2 (fun x => h (gA A k x))
  · change f (vR A h v) = decide (A = As ∧ xs h = v)
    by_cases hh : A = As ∧ xs h = v
    · rw [decide_eq_true hh, hh.1, ← hh.2]
      exact rT h
    · rw [decide_eq_false hh]
      exact Bool.eq_false_iff.2 (fun x => hh (rA A h v x))

lemma model (A : Finset (Fin d)) (x : Fin t → Bool)
    (hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false) :
    CovR Q σ a (Cm (val σ a A x)) ∧ count (val σ a A x) = t + 2 := by
  classical
  have hpi : ∀ h u, piA σ a A x (a A (h, u)) = σ A (a A (h, if x h then u+1 else u)) := by
    intro h u
    unfold piA
    rw [Equiv.Perm.mul_apply, rot_on]
    cases x h <;> simp
  have hne : ∀ h u, σ A (a A (h, u)) ≠ σ A (a A (h, u+1)) := by
    intro h u e
    have h5 := hQ A h u
    rw [← e] at h5
    rw [h5.1] at h5
    exact Bool.noConfusion h5.2
  have addr_sat : ∀ (k : Fin d) (c : Bool),
      val σ a A x (phi (addr A k c : Vt d n t)).1 = (phi (addr A k c : Vt d n t)).2 := by
    intro k c
    rw [addr_phi]
    rfl
  constructor
  · intro y z r
    rw [mem_Cm, mem_Cm]
    rcases r with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, rfl⟩ | ⟨A', h, v, k', rfl, rfl⟩ |
      ⟨A', h, v, rfl, rfl⟩ | ⟨A', h, v, u, rfl, rfl⟩ | ⟨A', h, v, u, rfl, rfl⟩ |
      ⟨A', c, hb, rfl, rfl⟩ | ⟨A', rfl, rfl⟩
    · rw [h1, h2]
      cases h : val σ a A x u
      · exact Or.inr rfl
      · exact Or.inl rfl
    · by_cases e : A' = A
      · subst e
        exact Or.inr (addr_sat _ _)
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · rw [e.1]
        exact Or.inr (addr_sat _ _)
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · exact Or.inr e.2
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · right
        obtain ⟨rfl, rfl⟩ := e
        change decide (piA σ a A' x (a A' (h, u)) = σ A' (a A' (h, u))) = !(x h)
        rw [hpi]
        cases x h
        · simp
        · simp [(hne h u).symm]
      · left
        exact decide_eq_false e
    · by_cases e : A' = A ∧ x h = v
      · right
        obtain ⟨rfl, rfl⟩ := e
        change decide (piA σ a A' x (a A' (h, u)) = σ A' (a A' (h, u+1))) = x h
        rw [hpi]
        cases x h
        · simp [hne h u]
        · simp
      · left
        exact decide_eq_false e
    · by_cases e : A' = A
      · subst e
        right
        change decide (piA σ a A' x c.1 = c.2) = decide (σ A' c.1 = c.2)
        apply decide_eq_decide.2
        unfold piA
        rw [Equiv.Perm.mul_apply]
        by_cases hi : ∃ z, a A' z = c.1
        · obtain ⟨⟨h, u⟩, hz⟩ := hi
          have n1 : σ A' (a A' (h, u)) ≠ c.2 := fun e => hb ⟨h, u, hz, Or.inl e.symm⟩
          have n2 : σ A' (a A' (h, u+1)) ≠ c.2 := fun e => hb ⟨h, u, hz, Or.inr e.symm⟩
          rw [← hz, rot_on]
          apply iff_of_false _ n1
          cases x h
          · simpa using n1
          · simpa using n2
        · rw [rot_off _ _ _ (fun z hz => hi ⟨z, hz⟩)]
      · left
        exact decide_eq_false e
    · by_cases e : A' = A
      · subst e
        exact Or.inr rfl
      · left
        exact decide_eq_false e
  · have : univ.filter (fun u : Var d n t => isRw u = true ∧ val σ a A x u = true)
        = (univ : Finset Bool).image (fun k => (vG A k : Var d n t))
          ∪ (univ : Finset (Fin t)).image (fun h => (vR A h (x h) : Var d n t)) := by
      ext u
      rw [mem_filter, mem_union, mem_image, mem_image]
      constructor
      · rintro ⟨_, h1, h2⟩
        rcases u with k | c | s | h | ⟨A', k⟩ | ⟨A', h, v⟩
        · simp [isRw] at h1
        · simp [isRw] at h1
        · simp [isRw] at h1
        · simp [isRw] at h1
        · left
          have : A' = A := of_decide_eq_true h2
          exact ⟨k, mem_univ _, by rw [this]⟩
        · right
          have : A' = A ∧ x h = v := of_decide_eq_true h2
          exact ⟨h, mem_univ _, by rw [this.1, this.2]⟩
      · rintro (⟨k, _, rfl⟩ | ⟨h, _, rfl⟩)
        · exact ⟨mem_univ _, rfl, decide_eq_true rfl⟩
        · exact ⟨mem_univ _, rfl, decide_eq_true ⟨rfl, rfl⟩⟩
    unfold count
    rw [this, card_union_of_disjoint, card_image_of_injective, card_image_of_injective,
      card_univ, card_univ, Fintype.card_bool, Fintype.card_fin, add_comm]
    · intro h h' e
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at e
      exact e.1
    · intro k k' e
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, true_and] at e
      exact e
    · rw [disjoint_left]
      intro u h1 h2
      obtain ⟨k, _, rfl⟩ := mem_image.1 h1
      obtain ⟨h, _, e⟩ := mem_image.1 h2
      simp at e

lemma min_cover
    (hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false) (C : Finset (Vt d n t)) :
    (CovR Q σ a C ∧ ∀ B, CovR Q σ a B → C.sum wt ≤ B.sum wt) ↔ ∃ A x, C = Cm (val σ a A x) := by
  classical
  have lower : ∀ B : Finset (Vt d n t), CovR Q σ a B →
      Mb d n t + Rc d n t ≤ B.sum wt + (t+2) ∧
      (B.sum wt + (t+2) = Mb d n t + Rc d n t → ∃ A x, B = Cm (val σ a A x)) := by
    intro B hB
    set f : Var d n t → Bool := fun u => decide (∀ z : Vt d n t, phi z = (u, true) → z ∈ B) with hf
    have sub : Cm f ⊆ B := by
      intro z hz
      rw [mem_Cm] at hz
      cases hb : (phi z).2
      · rw [hb] at hz
        have : ¬ ∀ y : Vt d n t, phi y = ((phi z).1, true) → y ∈ B := of_decide_eq_false hz
        rw [not_forall] at this
        obtain ⟨y, hy⟩ := this
        rw [Classical.not_imp] at hy
        have r : Rel Q σ a y z :=
          Or.inl ⟨(phi z).1, hy.1, Prod.ext rfl hb⟩
        exact (hB y z r).resolve_left hy.2
      · rw [hb] at hz
        have : ∀ y : Vt d n t, phi y = ((phi z).1, true) → y ∈ B := of_decide_eq_true hz
        exact this z (Prod.ext rfl hb)
    have hs := sum_Cm f
    have hRc : Rc d n t < Wb d n t := by
      unfold Rc Wb
      have := card_le_univ (univ.filter (fun u : Var d n t => isRw u = true))
      omega
    have hcR : count f ≤ Rc d n t := by
      unfold count Rc
      apply card_le_card
      intro u hu
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1⟩
    by_cases heq : B = Cm f
    · have hcov : CovR Q σ a (Cm f) := heq ▸ hB
      have ca := count_analysis Q σ a f hcov hQ
      rw [← heq] at hs
      refine ⟨by have := ca.1; omega, fun h => ?_⟩
      obtain ⟨A, x, e⟩ := ca.2 (by omega)
      exact ⟨A, x, by rw [← e]; exact heq⟩
    · have : ¬ B ⊆ Cm f := fun h => heq (Subset.antisymm h sub)
      obtain ⟨z, hzB, hz⟩ := not_subset.1 this
      have hz1 : Wb d n t ≤ wt z := by
        unfold wt
        split <;> omega
      have hz2 : wt z + (Cm f).sum wt ≤ B.sum wt := by
        rw [← sum_insert hz]
        exact sum_le_sum_of_subset (insert_subset hzB sub)
      constructor
      · omega
      · intro h
        omega
  have attain : ∀ A x, CovR Q σ a (Cm (val σ a A x)) ∧
      (Cm (val σ a A x)).sum wt + (t+2) = Mb d n t + Rc d n t := by
    intro A x
    have m := model Q σ a A x hQ
    refine ⟨m.1, ?_⟩
    rw [← m.2]
    exact sum_Cm _
  constructor
  · rintro ⟨hC, hmin⟩
    have a1 := attain ∅ (fun _ => false)
    have l := lower C hC
    have := hmin _ a1.1
    exact l.2 (by have := l.1; have := a1.2; omega)
  · rintro ⟨A, x, rfl⟩
    have a1 := attain A x
    refine ⟨a1.1, fun B hB => ?_⟩
    have := (lower B hB).1
    have := a1.2
    omega

lemma Rel_ne (x y : Vt d n t) (h : Rel Q σ a x y) : x ≠ y := by
  have key : (phi x).1 = (phi y).1 → (phi x).2 = (phi y).2 → (∀ u, phi x = (u, true) →
      phi y = (u, false) → False) := by
    intro _ h2 u hx hy
    rw [hx, hy] at h2
    exact Bool.noConfusion h2
  intro e
  subst e
  rcases h with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, e⟩ | ⟨A', h, v, k', rfl, e⟩ |
    ⟨A', h, v, rfl, e⟩ | ⟨A', h, v, u, rfl, e⟩ | ⟨A', h, v, u, rfl, e⟩ |
    ⟨A', c, hb, rfl, e⟩ | ⟨A', rfl, e⟩
  · exact key rfl rfl u h1 h2
  · have := congrArg (fun z => (phi z).1) e
    simp only [addr_phi] at this
    simp [phi] at this
  · have := congrArg (fun z => (phi z).1) e
    simp only [addr_phi] at this
    simp [phi] at this
  · simp at e
  · simp at e
  · simp at e
  · simp at e
  · simp at e

lemma Rel_bip (hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false)
    (x y : Vt d n t) (h : Rel Q σ a x y) (hx : isD x = false) (hy : isD y = false) :
    colr Q x ≠ colr Q y := by
  have addr_col : ∀ (A : Finset (Fin d)) (k : Fin d) (c : Bool),
      isD (addr A k c : Vt d n t) = false → colr Q (addr A k c : Vt d n t) = c := by
    intro A k c h
    unfold addr copy at h ⊢
    by_cases hk : k ∈ A
    · simp [hk, isD] at h
    · cases c <;> simp [hk, colr]
  rcases h with ⟨u, h1, h2⟩ | ⟨A', k, k', rfl, rfl⟩ | ⟨A', h, v, k', rfl, rfl⟩ |
    ⟨A', h, v, rfl, rfl⟩ | ⟨A', h, v, u, rfl, rfl⟩ | ⟨A', h, v, u, rfl, rfl⟩ |
    ⟨A', c, hb, rfl, rfl⟩ | ⟨A', rfl, rfl⟩
  · rcases x with ⟨u1, b1⟩ | k1
    swap
    · simp [phi] at h1
    simp only [phi, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rcases y with ⟨u2, b2⟩ | k2
    · simp only [phi, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases u2 with k | c | s | h | ⟨A, k⟩ | ⟨A, h, v⟩
      · simp [isD] at hx
      · simp [colr]
      · simp [colr]
      · simp [colr]
      · simp [colr]
      · simp [colr]
    · simp only [phi, Prod.mk.injEq] at h2
      rw [← h2.1] at hx
      simp [isD] at hx
  · rw [addr_col _ _ _ hy]
    simp [colr]
  · rw [addr_col _ _ _ hy]
    simp [colr]
  · simp [colr]
  · simp [colr, (hQ A' h u).1]
  · simp [colr, (hQ A' h u).2]
  · simp only [colr]
    cases Q c <;> cases decide (σ A' c.1 = c.2) <;> decide
  · simp only [colr]
    cases decide (Equiv.Perm.sign (σ A') = -1) <;> decide

end Host

lemma host (d n t : ℕ) (Q : Fin n × Fin n → Bool) (σ : Finset (Fin d) → Equiv.Perm (Fin n))
    (a : Finset (Fin d) → (Fin t × Fin 3) ↪ Fin n)
    (hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false) :
    ∃ (N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
      (p : Option (Fin n × Fin n) → Fin N) (D S : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      (∀ C, sel G w ∅ ∅ C → ∃ π, rd p C π) ∧
      Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
      (∀ π C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → rd p C π → rd p B π → C ∩ D = B ∩ D → C = B) ∧
      ∀ (π : Equiv.Perm (Fin n)) [DecidablePred (fun Z : Finset (Fin N) =>
          ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)]
        [DecidablePred (fun A : Finset (Fin d) => ∃ x, piA σ a A x = π)],
        (D.powerset.filter (fun Z => ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)).card
          = (univ.filter (fun A : Finset (Fin d) => ∃ x, piA σ a A x = π)).card := by
  classical
  set N := Fintype.card (Vt d n t) with hN
  set e : Vt d n t ≃ Fin N := Fintype.equivFin (Vt d n t) with he
  set G : Finset (Fin N × Fin N) := univ.filter (fun xy => xy.1 < xy.2 ∧
    (Rel Q σ a (e.symm xy.1) (e.symm xy.2) ∨ Rel Q σ a (e.symm xy.2) (e.symm xy.1))) with hG
  set w : Fin N → ℕ := fun v => wt (e.symm v) with hw
  set p : Option (Fin n × Fin n) → Fin N := fun z =>
    z.elim (e (Sum.inl (vS, true))) (fun c => e (Sum.inl (vP c, true))) with hp
  set D : Finset (Fin N) := univ.image (fun k : Fin d => e (Sum.inl (vA k, true))) with hD
  set S : Finset (Fin N) := univ.filter (fun v => colr Q (e.symm v) = true) with hS
  have memD : ∀ v, v ∈ D ↔ isD (e.symm v) = true := by
    intro v
    rw [hD, mem_image]
    constructor
    · rintro ⟨k, _, rfl⟩
      simp [isD]
    · intro h
      have : ∃ k : Fin d, e.symm v = Sum.inl (vA k, true) := by
        generalize e.symm v = z at h ⊢
        rcases z with ⟨u, b⟩ | k
        · rcases u with k | u
          · simp only [isD] at h
            exact ⟨k, by rw [h]⟩
          · simp [isD] at h
        · simp [isD] at h
      obtain ⟨k, hk⟩ := this
      exact ⟨k, mem_univ _, by rw [← hk, e.apply_symm_apply]⟩
  set up : Finset (Vt d n t) → Finset (Fin N) := fun C => C.map e.toEmbedding with hup
  have mem_up : ∀ C v, v ∈ up C ↔ e.symm v ∈ C := by
    intro C v
    rw [hup]
    exact mem_map_equiv
  have mem_up' : ∀ C z, e z ∈ up C ↔ z ∈ C := by
    intro C z
    rw [mem_up, e.symm_apply_apply]
  have up_down : ∀ C : Finset (Fin N), up (C.map e.symm.toEmbedding) = C := by
    intro C
    ext v
    rw [mem_up, mem_map_equiv, Equiv.symm_symm, e.apply_symm_apply]
  have sum_up : ∀ C, (up C).sum w = C.sum wt := by
    intro C
    rw [hup]
    simp only [sum_map, Equiv.toEmbedding_apply, hw, e.symm_apply_apply]
  have cov_up : ∀ C, cov G (up C) ↔ CovR Q σ a C := by
    intro C
    constructor
    · intro h x y r
      have hne : e x ≠ e y := fun h' => Rel_ne Q σ a x y r (e.injective h')
      rcases lt_or_gt_of_ne hne with lt | gt
      · have : (e x, e y) ∈ G := by
          rw [hG, mem_filter]
          exact ⟨mem_univ _, lt, Or.inl (by simpa using r)⟩
        have := h _ this
        simpa only [mem_up'] using this
      · have : (e y, e x) ∈ G := by
          rw [hG, mem_filter]
          exact ⟨mem_univ _, gt, Or.inr (by simpa using r)⟩
        have := h _ this
        simp only [mem_up'] at this
        exact this.symm
    · intro h ed hed
      rw [hG, mem_filter] at hed
      rw [mem_up, mem_up]
      rcases hed.2.2 with r | r
      · exact h _ _ r
      · exact (h _ _ r).symm
  have sel_iff : ∀ C : Finset (Fin N), sel G w ∅ ∅ C ↔ ∃ A x, C = up (Cm (val σ a A x)) := by
    intro C
    have key : sel G w ∅ ∅ C ↔ (CovR Q σ a (C.map e.symm.toEmbedding) ∧
        ∀ B, CovR Q σ a B → (C.map e.symm.toEmbedding).sum wt ≤ B.sum wt) := by
      have h1 : C.sum w = (C.map e.symm.toEmbedding).sum wt := by
        rw [← sum_up, up_down]
      have h2 : cov G C ↔ CovR Q σ a (C.map e.symm.toEmbedding) := by
        rw [← cov_up, up_down]
      unfold sel
      constructor
      · rintro ⟨c, m, _, _⟩
        refine ⟨h2.1 c, fun B hB => ?_⟩
        rw [← h1, ← sum_up B]
        exact m _ ((cov_up B).2 hB)
      · rintro ⟨c, m⟩
        refine ⟨h2.2 c, fun B hB => ?_, empty_subset _, disjoint_empty_left _⟩
        have hB' : cov G (up (B.map e.symm.toEmbedding)) := by rwa [up_down]
        have := m _ ((cov_up _).1 hB')
        rw [← h1, ← sum_up (B.map e.symm.toEmbedding), up_down] at this
        exact this
    rw [key, min_cover Q σ a hQ]
    constructor
    · rintro ⟨A, x, h⟩
      exact ⟨A, x, by rw [← h, up_down]⟩
    · rintro ⟨A, x, h⟩
      refine ⟨A, x, ?_⟩
      ext z
      rw [mem_map_equiv, Equiv.symm_symm, h, mem_up']
  have port : ∀ A x c, p (some c) ∈ up (Cm (val σ a A x)) ↔ piA σ a A x c.1 = c.2 := by
    intro A x c
    change e (Sum.inl (vP c, true)) ∈ up _ ↔ _
    rw [mem_up', mem_Cm]
    change decide (piA σ a A x c.1 = c.2) = true ↔ _
    exact decide_eq_true_iff
  have sgn : ∀ A x, Equiv.Perm.sign (piA σ a A x) = Equiv.Perm.sign (σ A) := by
    intro A x
    unfold piA
    rw [map_mul, rot_sign, mul_one]
  have sport : ∀ A x, p none ∈ up (Cm (val σ a A x)) ↔ Equiv.Perm.sign (piA σ a A x) = -1 := by
    intro A x
    change e (Sum.inl (vS, true)) ∈ up _ ↔ _
    rw [mem_up', mem_Cm, sgn]
    change decide (Equiv.Perm.sign (σ A) = -1) = true ↔ _
    exact decide_eq_true_iff
  have reads : ∀ A x π, rd p (up (Cm (val σ a A x))) π ↔ piA σ a A x = π := by
    intro A x π
    constructor
    · intro h
      apply Equiv.ext
      intro i
      exact (port A x (i, π i)).1 ((h.1 i (π i)).2 rfl)
    · rintro rfl
      exact ⟨fun i j => port A x (i, j), sport A x⟩
  set tr : Finset (Fin d) → Finset (Fin N) :=
    fun A => A.image (fun k => e (Sum.inl (vA k, true))) with htr
  have trace : ∀ A x, up (Cm (val σ a A x)) ∩ D = tr A := by
    intro A x
    have m : ∀ k, e (Sum.inl (vA k, true)) ∈ up (Cm (val σ a A x)) ↔ k ∈ A := by
      intro k
      rw [mem_up', mem_Cm]
      change decide (k ∈ A) = true ↔ _
      exact decide_eq_true_iff
    ext v
    simp only [mem_inter, htr, hD, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨h, k, rfl⟩
      exact ⟨k, (m k).1 h, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(m k).2 hk, k, rfl⟩
  have vinj : Function.Injective (fun k : Fin d => e (Sum.inl (vA k, true))) := by
    intro k k' h
    have := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at this
    exact this
  have trinj : Function.Injective tr := image_injective vinj
  refine ⟨N, G, w, p, D, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact card_image_le.trans (by simp)
  · intro ed hed h1 h2
    rw [memD, Bool.not_eq_true] at h1 h2
    rw [hG, mem_filter] at hed
    have : colr Q (e.symm ed.1) ≠ colr Q (e.symm ed.2) := by
      rcases hed.2.2 with r | r
      · exact Rel_bip Q σ a hQ _ _ r h1 h2
      · exact (Rel_bip Q σ a hQ _ _ r h2 h1).symm
    simp only [hS, mem_filter, mem_univ, true_and]
    revert this
    cases colr Q (e.symm ed.1) <;> cases colr Q (e.symm ed.2) <;> simp
  · intro C hC
    obtain ⟨A, x, rfl⟩ := (sel_iff C).1 hC
    exact ⟨_, (reads A x _).2 rfl⟩
  · intro y z h
    cases y with
    | none =>
      cases z with
      | none => rfl
      | some c =>
        have := e.injective h
        simp at this
    | some c =>
      cases z with
      | none =>
        have := e.injective h
        simp at this
      | some c' =>
        have := e.injective h
        simp only [Sum.inl.injEq, Prod.mk.injEq, Sum.inr.injEq, and_true] at this
        rw [this]
  · intro z
    rw [memD]
    cases z with
    | none =>
      change ¬ isD (e.symm (e (Sum.inl (vS, true)))) = true
      simp [isD]
    | some c =>
      change ¬ isD (e.symm (e (Sum.inl (vP c, true)))) = true
      simp [isD]
  · intro v
    have : 0 < Wb d n t := by unfold Wb; omega
    simp only [hw, wt]
    split <;> omega
  · intro ed hed
    rw [hG, mem_filter] at hed
    exact hed.2.1
  · intro π C B hC hB rC rB htrace
    obtain ⟨A, x, rfl⟩ := (sel_iff C).1 hC
    obtain ⟨A', x', rfl⟩ := (sel_iff B).1 hB
    rw [trace, trace] at htrace
    have hA := trinj htrace
    subst hA
    rw [reads] at rC rB
    have h := rC.trans rB.symm
    unfold piA at h
    have h' := rot_inj _ _ _ (mul_left_cancel h)
    have : x = x' := by
      funext i
      have := congrFun h' i
      revert this
      cases x i <;> cases x' i <;> simp
    rw [this]
  · intro π _ _
    have : D.powerset.filter (fun Z => ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)
        = (univ.filter (fun A : Finset (Fin d) => ∃ x, piA σ a A x = π)).image tr := by
      ext Z
      rw [mem_filter, mem_image, mem_powerset]
      constructor
      · rintro ⟨_, C, hC, hZ, hr⟩
        obtain ⟨A, x, rfl⟩ := (sel_iff C).1 hC
        refine ⟨A, mem_filter.2 ⟨mem_univ _, x, (reads A x π).1 hr⟩, ?_⟩
        rw [← hZ, trace]
      · rintro ⟨A, hA, rfl⟩
        obtain ⟨_, x, hx⟩ := mem_filter.1 hA
        refine ⟨?_, _, (sel_iff _).2 ⟨A, x, rfl⟩, trace A x, (reads A x π).2 hx⟩
        rw [← trace A x]
        exact inter_subset_right
    rw [this, card_image_of_injective _ trinj]

/-! The lower rate -/

lemma lower_main (ε δ δ0 s : ℝ) (hε : 0 < ε) (hs : 1 ≤ s) (hδ0 : δ ≤ δ0) (hδ : 0 < δ)
    (n d : ℕ) (hn : 4 ≤ ε * n)
    (hrare : ∀ (Q : Fin n → Finset (Fin n)), 2 * (∑ i, (Q i).card) ≤ n^2 →
      ∀ k : ℕ, (k:ℝ) ≤ 3 * δ0 * n + 6 →
      ((univ.filter (fun σ : Equiv.Perm (Fin n) =>
          n ≤ (univ.filter (fun i => σ i ∈ Q i)).card + k)).card : ℝ)
        ≤ (n.factorial : ℝ) * Real.exp (-(n:ℝ) * Real.log 2 + ε/2 * Real.log 2 * n))
    {N : ℕ} (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Option (Fin n × Fin n) → Fin N) (D S I O : Finset (Fin N)) (hD : D.card ≤ d)
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread : ∀ C, sel G w I O C → ∃ σ, rd p C σ)
    (μ : Equiv.Perm (Fin n) → ℕ) (F : Finset (Fin N) → Finset (Equiv.Perm (Fin n)))
    (hF : ∀ Z σ, σ ∈ F Z ↔ ∃ C, sel G w I O C ∧ C ∩ D = Z ∧ rd p C σ)
    (hμ : ∀ σ, 0 < μ σ ∧ μ σ = (D.powerset.filter (fun Z => σ ∈ F Z)).card)
    (hcheap : (2:ℝ)^((d:ℝ) + (1/3 - δ) * n) ≤ (n.factorial : ℝ)) :
    (2:ℝ)^((max 0 (2*s/3-1) - ε*s)*(n:ℝ))
      ≤ (univ.sum (fun σ => (μ σ : ℝ)^s)) / (n.factorial : ℝ) := by
  classical
  have hf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hs0 : (0:ℝ) ≤ s := by linarith
  have hμ1 : ∀ σ, (1:ℝ) ≤ (μ σ : ℝ)^s := by
    intro σ
    exact Real.one_le_rpow (by exact_mod_cast (hμ σ).1) hs0
  rcases le_or_gt (2*s/3-1) 0 with hsm | hsm
  · rw [max_eq_left hsm, le_div_iff₀ hf]
    have a : (2:ℝ)^((0 - ε*s)*(n:ℝ)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have : 0 ≤ ε * s * n := by positivity
      nlinarith
    have b : (n.factorial : ℝ) ≤ univ.sum (fun σ => (μ σ : ℝ)^s) := by
      have := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (fun σ _ => hμ1 σ)
      rwa [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
        at this
    exact (mul_le_mul_of_nonneg_right a hf.le).trans (by rwa [one_mul])
  rw [max_eq_right hsm.le]
  set P : Finset (Fin n × Fin n) := univ.filter (fun c => p (some c) ∈ S) with hP
  set b : Bool := decide (2 * P.card ≤ n^2) with hb
  set Q : Fin n → Finset (Fin n) := fun i => univ.filter (fun j => decide ((i, j) ∈ P) = b) with hQ
  have hQc : 2 * (∑ i, (Q i).card) ≤ n^2 := by
    have e : ∑ i, (Q i).card
        = (univ.filter (fun c : Fin n × Fin n => decide (c ∈ P) = b)).card := by
      simp only [hQ, card_filter]
      rw [Fintype.sum_prod_type]
    rw [e]
    by_cases h : 2 * P.card ≤ n^2
    · have : univ.filter (fun c : Fin n × Fin n => decide (c ∈ P) = b) = P := by
        ext c
        rw [mem_filter, hb, decide_eq_true h]
        simp
      rw [this]
      exact h
    · have : univ.filter (fun c : Fin n × Fin n => decide (c ∈ P) = b) = Pᶜ := by
        ext c
        rw [mem_filter, hb, decide_eq_false h]
        simp
      rw [this, card_compl, Fintype.card_prod, Fintype.card_fin, ← sq]
      omega
  set k : ℕ := ⌊3 * δ * n + 6⌋₊ with hk
  have hk1 : (k:ℝ) ≤ 3 * δ0 * n + 6 := by
    have : (k:ℝ) ≤ 3 * δ * n + 6 := Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_right hδ0 hn0
    linarith
  have hk2 : 3 * δ * n + 5 < k := by
    have := Nat.lt_floor_add_one (3 * δ * n + 6)
    rw [← hk] at this
    linarith
  set R := univ.filter (fun σ : Equiv.Perm (Fin n) =>
    n ≤ (univ.filter (fun i => σ i ∈ Q i)).card + k) with hR
  have hRc := hrare Q hQc k hk1
  rw [← hR] at hRc
  set B : ℝ := (2:ℝ)^((n:ℝ)/3 + 2) with hB
  have hB0 : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  set Large := D.powerset.filter (fun Z => n.factorial ≤ (F Z).card * 2^(d+1)) with hL
  have total : n.factorial ≤ ∑ Z ∈ D.powerset, (F Z).card := by
    have h1 : ∑ σ : Equiv.Perm (Fin n), μ σ = ∑ Z ∈ D.powerset, (F Z).card := by
      have : ∀ σ, μ σ = ∑ Z ∈ D.powerset, if σ ∈ F Z then 1 else 0 := by
        intro σ
        rw [(hμ σ).2, card_filter]
      rw [sum_congr rfl (fun σ _ => this σ), sum_comm]
      refine sum_congr rfl (fun Z _ => ?_)
      rw [← card_filter, filter_univ_mem]
    rw [← h1]
    have := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) (f := fun _ => 1) (g := μ)
      (fun σ _ => (hμ σ).1)
    rwa [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_one] at this
  have hsmall : 2 * ∑ Z ∈ D.powerset.filter (fun Z => ¬ n.factorial ≤ (F Z).card * 2^(d+1)),
      (F Z).card ≤ n.factorial := by
    set Sm := D.powerset.filter (fun Z => ¬ n.factorial ≤ (F Z).card * 2^(d+1)) with hSm
    have h1 : (∑ Z ∈ Sm, (F Z).card) * 2^(d+1) ≤ Sm.card * n.factorial := by
      rw [sum_mul]
      have := sum_le_card_nsmul Sm (fun Z => (F Z).card * 2^(d+1)) n.factorial (by
        intro Z hZ
        rw [hSm, mem_filter] at hZ
        omega)
      rwa [smul_eq_mul] at this
    have h2 : Sm.card ≤ 2^d := by
      refine (card_filter_le _ _).trans ?_
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) hD
    have h3 := h1.trans (Nat.mul_le_mul_right _ h2)
    have h4 : (2 * ∑ Z ∈ Sm, (F Z).card) * 2^d ≤ n.factorial * 2^d := by
      calc (2 * ∑ Z ∈ Sm, (F Z).card) * 2^d = (∑ Z ∈ Sm, (F Z).card) * 2^(d+1) := by
            rw [pow_succ]; ring
        _ ≤ 2^d * n.factorial := h3
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h4 (pow_pos (by norm_num) _)
  have hlarge : n.factorial ≤ 2 * ∑ Z ∈ Large, (F Z).card := by
    have h := sum_filter_add_sum_filter_not D.powerset
      (fun Z => n.factorial ≤ (F Z).card * 2^(d+1)) (fun Z => (F Z).card)
    rw [← hL] at h
    omega
  have big : ∀ Z ∈ Large, ((F Z).card : ℝ) ≤ B/2 ∧ (R ∩ F Z).Nonempty := by
    intro Z hZ
    rw [hL, mem_filter] at hZ
    obtain ⟨_, hZ⟩ := hZ
    have hne : (F Z).Nonempty := by
      rw [← card_pos]
      by_contra h
      have h0 : (F Z).card = 0 := by omega
      rw [h0, zero_mul] at hZ
      have := n.factorial_pos
      omega
    obtain ⟨m, σ0, σ1, Δ, m0, m1, c1, c2, col⟩ :=
      fib_structure G w p D S I O hbip hread Z (F Z) (hF Z) hne
    have hΔn : Δ.card ≤ n := (card_le_univ Δ).trans (by simp)
    have c1R : ((F Z).card : ℝ) ≤ (2:ℝ)^(m:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast c1
    have hm : (m:ℝ) ≤ (n:ℝ)/3 + 1 := by
      have : 3*m ≤ n+1 := by omega
      have : ((3*m : ℕ) : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    constructor
    · refine c1R.trans ?_
      have e : B/2 = (2:ℝ)^((n:ℝ)/3 + 1) := by
        rw [hB, show (n:ℝ)/3 + 2 = ((n:ℝ)/3 + 1) + 1 by ring,
          Real.rpow_add (by norm_num) ((n:ℝ)/3 + 1) 1, Real.rpow_one]
        ring
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    · have h1 : (2:ℝ)^((1/3 - δ) * n - 1) ≤ (F Z).card := by
        have a : (n.factorial : ℝ) ≤ (F Z).card * 2^(d+1) := by exact_mod_cast hZ
        have a' := hcheap.trans a
        have e : (2:ℝ)^((d:ℝ) + (1/3 - δ) * n)
            = (2:ℝ)^((1/3 - δ) * n - 1) * 2^(d+1) := by
          rw [← Real.rpow_natCast 2 (d+1), ← Real.rpow_add (by norm_num)]
          congr 1
          push_cast
          ring
        rw [e] at a'
        exact le_of_mul_le_mul_right a' (by positivity)
      have h2 : (1/3 - δ) * n - 1 ≤ m :=
        (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2)).1 (h1.trans c1R)
      have h3 : n ≤ Δ.card + k := by
        have a : ((3*m : ℕ) : ℝ) ≤ ((Δ.card+1 : ℕ) : ℝ) := by exact_mod_cast c2
        push_cast at a
        have : (n:ℝ) ≤ (Δ.card:ℝ) + k := by linarith
        exact_mod_cast this
      have inR : ∀ σ : Equiv.Perm (Fin n), (∀ i ∈ Δ, σ i ∈ Q i) → σ ∈ R := by
        intro σ h
        rw [hR, mem_filter]
        refine ⟨mem_univ _, h3.trans (Nat.add_le_add_right (card_le_card ?_) _)⟩
        intro i hi
        exact mem_filter.2 ⟨mem_univ _, h i hi⟩
      have hQm : ∀ i j, j ∈ Q i ↔ decide (p (some (i, j)) ∈ S) = b := by
        intro i j
        have : ((i, j) ∈ P) = (p (some (i, j)) ∈ S) := by
          rw [hP, mem_filter]
          simp
        simp only [hQ, mem_filter, mem_univ, true_and, this]
      rcases Bool.eq_false_or_eq_true b with hbt | hbf
      · refine ⟨σ1, mem_inter.2 ⟨inR σ1 (fun i hi => ?_), m1⟩⟩
        rw [hQm, hbt]
        exact decide_eq_true (col i hi).2
      · refine ⟨σ0, mem_inter.2 ⟨inR σ0 (fun i hi => ?_), m0⟩⟩
        rw [hQm, hbf]
        exact decide_eq_false (col i hi).1
  set Is : ℝ := ∑ σ ∈ R, (μ σ : ℝ) with hIs
  have hIlow : (n.factorial : ℝ) / B ≤ Is := by
    have h1 : (Large.card : ℝ) ≤ Is := by
      have a : ∑ σ ∈ R, μ σ = ∑ Z ∈ D.powerset, (R ∩ F Z).card := by
        have : ∀ σ, μ σ = ∑ Z ∈ D.powerset, if σ ∈ F Z then 1 else 0 := by
          intro σ
          rw [(hμ σ).2, card_filter]
        rw [sum_congr rfl (fun σ _ => this σ), sum_comm]
        refine sum_congr rfl (fun Z _ => ?_)
        rw [← card_filter, filter_mem_eq_inter]
      have b' : Large.card ≤ ∑ σ ∈ R, μ σ := by
        rw [a]
        have c : ∑ _Z ∈ Large, 1 ≤ ∑ Z ∈ Large, (R ∩ F Z).card :=
          sum_le_sum (fun Z hZ => card_pos.2 (big Z hZ).2)
        rw [sum_const, smul_eq_mul, mul_one] at c
        exact c.trans (sum_le_sum_of_subset (filter_subset _ _))
      rw [hIs]
      exact_mod_cast b'
    have h2 : (n.factorial : ℝ) ≤ Large.card * B := by
      have a : (n.factorial : ℝ) ≤ 2 * ∑ Z ∈ Large, ((F Z).card : ℝ) := by
        exact_mod_cast hlarge
      have c := sum_le_card_nsmul Large (fun Z => ((F Z).card : ℝ)) (B/2) (fun Z hZ => (big Z hZ).1)
      rw [nsmul_eq_mul] at c
      linarith
    rw [div_le_iff₀ hB0]
    exact h2.trans (mul_le_mul_of_nonneg_right h1 hB0.le)
  set E : ℝ := (2:ℝ)^((1 - ε/2) * n) with hE
  have hE0 : 0 < E := Real.rpow_pos_of_pos (by norm_num) _
  have hRle : (R.card : ℝ) ≤ (n.factorial : ℝ) / E := by
    refine hRc.trans (le_of_eq ?_)
    rw [hE, Real.rpow_def_of_pos (by norm_num), eq_div_iff (Real.exp_pos _).ne', mul_assoc,
      ← Real.exp_add]
    have z : -(n:ℝ) * Real.log 2 + ε/2 * Real.log 2 * n + Real.log 2 * ((1 - ε/2) * n) = 0 := by
      ring
    rw [z, Real.exp_zero, mul_one]
  have hIpos : 0 < Is := lt_of_lt_of_le (div_pos hf hB0) hIlow
  have hRpos : (0:ℝ) < R.card := by
    have : R.Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      rw [hIs, h, sum_empty] at hIpos
      exact lt_irrefl _ hIpos
    exact_mod_cast this.card_pos
  have holder := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg R (f := fun σ => (μ σ : ℝ)) hs
    (fun _ _ => Nat.cast_nonneg _)
  rw [← hIs] at holder
  have hsum : ∑ σ ∈ R, (μ σ : ℝ)^s ≤ univ.sum (fun σ => (μ σ : ℝ)^s) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 : ((n.factorial : ℝ) / B)^s
      ≤ ((n.factorial : ℝ) / E)^(s-1) * univ.sum (fun σ => (μ σ : ℝ)^s) := by
    refine (Real.rpow_le_rpow (div_pos hf hB0).le hIlow hs0).trans (holder.trans ?_)
    refine mul_le_mul (Real.rpow_le_rpow hRpos.le hRle (by linarith)) hsum ?_ ?_
    · exact sum_nonneg (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact Real.rpow_nonneg (div_pos hf hE0).le _
  rw [le_div_iff₀ hf]
  have key : (2:ℝ)^((2*s/3-1 - ε*s) * n) * (n.factorial : ℝ) * ((n.factorial : ℝ) / E)^(s-1)
      ≤ ((n.factorial : ℝ) / B)^s := by
    have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set l := Real.log (n.factorial : ℝ) with hl
    have ef : (n.factorial : ℝ) = Real.exp l := (Real.exp_log hf).symm
    have eE : E = Real.exp (Real.log 2 * ((1 - ε/2) * n)) := by
      rw [hE, Real.rpow_def_of_pos (by norm_num)]
    have eB : B = Real.exp (Real.log 2 * ((n:ℝ)/3 + 2)) := by
      rw [hB, Real.rpow_def_of_pos (by norm_num)]
    rw [ef, eE, eB, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_sub,
      ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have x : 2 * s ≤ ε * n * s / 2 := by
      have := mul_le_mul_of_nonneg_right hn hs0
      linarith
    have y : 0 ≤ ε * n / 2 := by positivity
    have z : 0 ≤ Real.log 2 * (ε * n * s / 2 - 2*s + ε * n / 2) :=
      mul_nonneg l2.le (by linarith)
    linear_combination z
  have hpos : 0 < ((n.factorial : ℝ) / E)^(s-1) := Real.rpow_pos_of_pos (div_pos hf hE0) _
  have := key.trans h1
  rw [mul_comm (((n.factorial : ℝ) / E)^(s-1))] at this
  exact le_of_mul_le_mul_right this hpos

/-! The upper rate -/

lemma ev (A c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → A * ((1 + Nat.log 2 (n+2) : ℕ) : ℝ)^2 ≤ c * n := by
  set c' := c / (27 * (|A| + 1)) with hc'
  have hA1 : 0 < |A| + 1 := by positivity
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hc'0
  have h2 : Filter.Tendsto (fun n : ℕ => (n:ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (h2.eventually h)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have h3 := hn₀ n (le_trans (le_max_left _ _) hn)
  rw [Real.norm_of_nonneg (sq_nonneg _), id_eq, Real.norm_of_nonneg (by positivity)] at h3
  set x := Real.log ((n:ℝ)+2) with hx
  have l2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hx1 : 1 ≤ x := by
    rw [hx, Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hL : ((1 + Nat.log 2 (n+2) : ℕ) : ℝ) ≤ 3 * x := by
    have a : (2:ℝ)^(Nat.log 2 (n+2)) ≤ (n:ℝ)+2 := by
      exact_mod_cast Nat.pow_log_le_self 2 (show n+2 ≠ 0 by omega)
    have b := Real.log_le_log (by positivity) a
    rw [Real.log_pow, ← hx] at b
    have c1 := mul_le_mul_of_nonneg_left l2
      (show (0:ℝ) ≤ (Nat.log 2 (n+2) : ℝ) by positivity)
    push_cast
    linarith
  have hL2 : ((1 + Nat.log 2 (n+2) : ℕ) : ℝ)^2 ≤ 9 * x^2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hL 2
    nlinarith
  have h4 : ((1 + Nat.log 2 (n+2) : ℕ) : ℝ)^2 ≤ 27 * c' * n := by
    have : c' * ((n:ℝ)+2) ≤ c' * (3 * n) := mul_le_mul_of_nonneg_left (by linarith) hc'0.le
    linarith
  have h5 : (|A| + 1) * (27 * c' * n) = c * n := by
    rw [hc']
    field_simp
  rw [← h5]
  exact mul_le_mul (le_trans (le_abs_self A) (by linarith)) h4 (sq_nonneg _) hA1.le

lemma moment_G (Q : Fin n × Fin n → Bool)
    (hlay : ∀ p ≤ n, layer Q p * 2^n ≤ 4 * (n+1) * (n.factorial * n.choose p))
    (s : ℝ) (hs : 0 ≤ s) :
    ∑ π : Equiv.Perm (Fin n), (Gf n (kk Q π))^s
      ≤ 4 * ((n:ℝ)+1)^2 * (n.factorial : ℝ) * (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1)) := by
  have kn : ∀ π : Equiv.Perm (Fin n), kk Q π ∈ range (n+1) := by
    intro π
    rw [mem_range]
    have : kk Q π ≤ n := (card_filter_le _ _).trans (by simp)
    omega
  rw [← sum_fiberwise_of_maps_to (g := fun π => kk Q π) (t := range (n+1))
    (fun π _ => kn π)]
  set T : ℝ := 4 * ((n:ℝ)+1) * (n.factorial : ℝ) * (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1)) with hT
  have each : ∀ p ∈ range (n+1),
      ∑ π ∈ univ.filter (fun π : Equiv.Perm (Fin n) => kk Q π = p), (Gf n (kk Q π))^s ≤ T := by
    intro p hp
    rw [mem_range] at hp
    have hpn : p ≤ n := by omega
    rw [sum_congr rfl (g := fun _ => (Gf n p)^s)
      (fun π h => by rw [(mem_filter.1 h).2]), sum_const, nsmul_eq_mul]
    change (layer Q p : ℝ) * _ ≤ T
    have hC : (0:ℝ) < (n.choose p : ℝ) := by exact_mod_cast Nat.choose_pos hpn
    set u : ℝ := (2:ℝ)^n / (n.choose p : ℝ) with hu
    have hu1 : 1 ≤ u := by
      rw [hu, le_div_iff₀ hC, one_mul]
      exact_mod_cast Nat.choose_le_two_pow n p
    have hu2 : u ≤ (2:ℝ)^n := by
      rw [hu]
      apply div_le_self (by positivity)
      exact_mod_cast Nat.choose_pos hpn
    have hu0 : 0 < u := lt_of_lt_of_le one_pos hu1
    have hl : (layer Q p : ℝ) ≤ 4 * ((n:ℝ)+1) * (n.factorial : ℝ) / u := by
      have a : (layer Q p : ℝ) * 2^n
          ≤ 4 * ((n:ℝ)+1) * ((n.factorial : ℝ) * (n.choose p : ℝ)) := by
        exact_mod_cast hlay p hpn
      rw [le_div_iff₀ hu0, hu, ← mul_div_assoc, div_le_iff₀ hC]
      linarith
    have hG : (Gf n p)^s = u^((2:ℝ)/3 * s) := by
      unfold Gf
      rw [← hu, ← Real.rpow_mul hu0.le]
    have h1 : u^((2:ℝ)/3 * s) / u ≤ (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1)) := by
      have e : u^((2:ℝ)/3 * s) / u = u^(2*s/3-1) := by
        rw [Real.rpow_sub hu0, Real.rpow_one]
        congr 2
        ring
      rw [e, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le hu1 (le_max_right _ _)).trans
        (Real.rpow_le_rpow hu0.le hu2 (le_max_left _ _))
    rw [hG]
    refine (mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hu0.le _)).trans ?_
    rw [hT]
    have := mul_le_mul_of_nonneg_left h1
      (show 0 ≤ 4 * ((n:ℝ)+1) * (n.factorial : ℝ) by positivity)
    refine le_trans (le_of_eq ?_) this
    ring
  refine (sum_le_card_nsmul _ _ _ each).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul, hT]
  push_cast
  ring

def colOf (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n)) (a : (Fin t × Fin 3) ↪ Fin n)
    (h : Fin t) : Bool :=
  Q (a (h, 0), π (a (h, 0)))

noncomputable def mv (a : (Fin t × Fin 3) ↪ Fin n) (col y : Fin t → Bool) : Equiv.Perm (Fin n) :=
  rot a (fun h => if y h then dlt (col h) else 0)

lemma good_colOf (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (h : a ∈ gs Q t π) : Good Q π a (colOf Q π a) := by
  classical
  unfold gs at h
  rw [Finset.mem_filter] at h
  obtain ⟨_, col, hG⟩ := h
  have : colOf Q π a = col := funext (fun i => (hG i 0).1)
  rwa [this]

lemma flip_good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (col y : Fin t → Bool) (G : Good Q π a col) :
    Good Q (π * mv a col y) a (fun h => xor (col h) (y h)) := by
  intro h u
  unfold mv
  simp only [Equiv.Perm.mul_apply, rot_on]
  cases hy : y h
  · simp only [Bool.false_eq_true, if_false, add_zero, Bool.xor_false]
    exact G h u
  · simp only [if_true, Bool.xor_true, Bool.not_not]
    have e : ∀ c : Bool, dlt (!c) + dlt c = 0 := by decide
    constructor
    · exact (G h u).2
    · rw [add_assoc, e, add_zero]
      exact (G h u).1

lemma flip_back (a : (Fin t × Fin 3) ↪ Fin n) (col y : Fin t → Bool) :
    mv a col y * mv a (fun h => xor (col h) (y h)) y = 1 := by
  unfold mv
  rw [rot_mul]
  apply rot_zero
  intro h
  cases hy : y h
  · simp
  · have e : ∀ c : Bool, dlt c + dlt (!c) = 0 := by decide
    have x : xor (col h) (y h) = !(col h) := by rw [hy, Bool.xor_true]
    simp only [if_true]
    rw [x]
    exact e _

lemma mem_gs (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (col : Fin t → Bool) (G : Good Q π a col) : a ∈ gs Q t π := by
  classical
  unfold gs
  rw [Finset.mem_filter]
  exact ⟨mem_univ _, col, G⟩

noncomputable def base (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) : Equiv.Perm (Fin n) :=
  π * rot a (fun h => if colOf Q π a h then 0 else 2)

lemma base_good (Q : Fin n × Fin n → Bool) (π : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) (h : a ∈ gs Q t π) (i : Fin t) (u : Fin 3) :
    Q (a (i, u), base Q π a (a (i, u))) = true ∧
      Q (a (i, u), base Q π a (a (i, u+1))) = false := by
  have G := good_colOf Q π a h
  unfold base
  simp only [Equiv.Perm.mul_apply, rot_on]
  cases hc : colOf Q π a i
  · simp only [Bool.false_eq_true, if_false]
    have e2 : ∀ v : Fin 3, v + 1 + 2 = v := by decide
    have g0 := G i u
    rw [hc] at g0
    refine ⟨?_, ?_⟩
    · have x := g0.2
      simpa [dlt] using x
    · rw [e2]
      exact g0.1
  · simp only [if_true, add_zero]
    have g := G i u
    rw [hc] at g
    exact ⟨g.1, by simpa [dlt] using g.2⟩

lemma cube_iff (Q : Fin n × Fin n → Bool) (π π' : Equiv.Perm (Fin n))
    (a : (Fin t × Fin 3) ↪ Fin n) :
    (∃ x : Fin t → Bool, base Q π a * rot a (fun h => if x h then 1 else 0) = π') ↔
    ∃ y : Fin t → Bool, π * mv a (colOf Q π a) y = π' := by
  set col := colOf Q π a with hcol
  have key : ∀ x : Fin t → Bool, base Q π a * rot a (fun h => if x h then 1 else 0)
      = π * mv a col (fun h => if col h then x h else !x h) := by
    intro x
    unfold base mv
    rw [mul_assoc, rot_mul, ← hcol]
    congr 2
    funext h
    rcases Bool.eq_false_or_eq_true (col h) with c1 | c1 <;>
      rcases Bool.eq_false_or_eq_true (x h) with c2 | c2 <;>
      simp [c1, c2, dlt] <;> decide
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, (key x).symm.trans hx⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun h => if col h then y h else !y h, ?_⟩
    rw [key]
    have : (fun h => if col h = true then (if col h = true then y h else !y h)
        else !(if col h = true then y h else !y h)) = y := by
      funext h
      cases col h <;> simp
    rw [this]
    exact hy

lemma hits (Q : Fin n × Fin n → Bool) (π' : Equiv.Perm (Fin n))
    (Om : Finset (Equiv.Perm (Fin n) × ((Fin t × Fin 3) ↪ Fin n)))
    (hOm : ∀ ω, ω ∈ Om ↔ ω.2 ∈ gs Q t ω.1)
    [DecidablePred (fun ω : Om =>
      ∃ x : Fin t → Bool, base Q ω.1.1 ω.1.2 * rot ω.1.2 (fun h => if x h then 1 else 0) = π')] :
    (univ.filter (fun ω : Om =>
      ∃ x : Fin t → Bool, base Q ω.1.1 ω.1.2 * rot ω.1.2 (fun h => if x h then 1 else 0) = π')).card
      = (gs Q t π').card * 2^t := by
  classical
  have e : ((gs Q t π') ×ˢ (univ : Finset (Fin t → Bool))).card = (gs Q t π').card * 2^t := by
    rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← e]
  symm
  have hmem : ∀ q ∈ (gs Q t π') ×ˢ (univ : Finset (Fin t → Bool)),
      (π' * mv q.1 (colOf Q π' q.1) q.2, q.1) ∈ Om := by
    intro q hq
    rw [mem_product] at hq
    exact (hOm (π' * mv q.1 (colOf Q π' q.1) q.2, q.1)).2
      (mem_gs _ _ _ _ (flip_good Q π' q.1 _ q.2 (good_colOf Q π' q.1 hq.1)))
  have hcol : ∀ q ∈ (gs Q t π') ×ˢ (univ : Finset (Fin t → Bool)),
      colOf Q (π' * mv q.1 (colOf Q π' q.1) q.2) q.1
        = fun h => xor (colOf Q π' q.1 h) (q.2 h) := by
    intro q hq
    rw [mem_product] at hq
    have G := flip_good Q π' q.1 _ q.2 (good_colOf Q π' q.1 hq.1)
    funext h
    exact (G h 0).1
  refine card_bij (fun q hq => (⟨_, hmem q hq⟩ : Om)) ?_ ?_ ?_
  · intro q hq
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [cube_iff]
    refine ⟨q.2, ?_⟩
    change π' * mv q.1 (colOf Q π' q.1) q.2
      * mv q.1 (colOf Q (π' * mv q.1 (colOf Q π' q.1) q.2) q.1) q.2 = π'
    rw [hcol q hq, mul_assoc, flip_back, mul_one]
  · intro q hq r hr h
    have h' := Subtype.ext_iff.1 h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    obtain ⟨a1, y1⟩ := q
    obtain ⟨a2, y2⟩ := r
    dsimp only at h1 h2
    subst h2
    have h3 := rot_inj _ _ _ (mul_left_cancel h1)
    have : y1 = y2 := by
      funext i
      have := congrFun h3 i
      have nz : ∀ c : Bool, dlt c ≠ 0 := by decide
      revert this
      cases y1 i <;> cases y2 i <;> simp [nz, (nz _).symm]
    rw [this]
  · intro ω hω
    rw [mem_filter, cube_iff] at hω
    obtain ⟨_, y, hy⟩ := hω
    obtain ⟨⟨π, a⟩, hm⟩ := ω
    dsimp only at hy
    have ha : a ∈ gs Q t π := (hOm (π, a)).1 hm
    have G := good_colOf Q π a ha
    have G' := flip_good Q π a _ y G
    rw [hy] at G'
    have hc : colOf Q π' a = fun h => xor (colOf Q π a h) (y h) := funext (fun h => (G' h 0).1)
    have back : π' * mv a (colOf Q π' a) y = π := by
      rw [hc, ← hy, mul_assoc, flip_back, mul_one]
    refine ⟨(a, y), mem_product.2 ⟨mem_gs _ _ _ _ G', mem_univ _⟩, ?_⟩
    apply Subtype.ext
    change (π' * mv a (colOf Q π' a) y, a) = (π, a)
    rw [back]

set_option maxHeartbeats 2000000 in
lemma upper_main (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ (d N : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
        (p : Option (Fin n × Fin n) → Fin N) (D S : Finset (Fin N))
        (μ : Equiv.Perm (Fin n) → ℕ),
        D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
        (∀ C, sel G w ∅ ∅ C → ∃ π, rd p C π) ∧
        Function.Injective p ∧ (∀ z, p z ∉ D) ∧ (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧
        (∀ π C B, sel G w ∅ ∅ C → sel G w ∅ ∅ B → rd p C π → rd p B π → C ∩ D = B ∩ D → C = B) ∧
        (∀ (π : Equiv.Perm (Fin n)) [DecidablePred (fun Z : Finset (Fin N) =>
            ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)],
          0 < μ π ∧ μ π = (D.powerset.filter (fun Z =>
            ∃ C, sel G w ∅ ∅ C ∧ C ∩ D = Z ∧ rd p C π)).card) ∧
        (2:ℝ)^((d:ℝ) + (1/3 - δ) * n) ≤ (n.factorial : ℝ) ∧
        ∀ s : ℝ, 1 ≤ s → (univ.sum (fun σ => (μ σ : ℝ)^s)) / (n.factorial : ℝ)
          ≤ (2:ℝ)^((max 0 (2*s/3-1) + ε*s)*(n:ℝ)) := by
  classical
  set κ : ℝ := min (min ε δ) 1 / 32 with hκ
  have hκ0 : 0 < κ := by
    have : 0 < min (min ε δ) 1 := lt_min (lt_min hε hδ) one_pos
    rw [hκ]
    positivity
  have hκε : κ ≤ ε/32 := by
    have := (min_le_left (min ε δ) 1).trans (min_le_left ε δ)
    rw [hκ]
    linarith
  have hκδ : κ ≤ δ/32 := by
    have := (min_le_left (min ε δ) 1).trans (min_le_right ε δ)
    rw [hκ]
    linarith
  have hκ1 : κ ≤ 1/2 := by
    have := min_le_right (min ε δ) 1
    rw [hκ]
    linarith
  set K : ℕ := ⌈4/(κ/50)^2⌉₊ + 9 with hK
  set E0 : ℕ := 20*K + 60 with hE0
  obtain ⟨n₀, hn₀⟩ := ev (E0:ℝ) κ hκ0
  refine ⟨max n₀ 4, fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hev := hn₀ n (le_trans (le_max_left _ _) hn)
  set L : ℕ := 1 + Nat.log 2 (n+2) with hLd
  have hL1 : 1 ≤ L := by omega
  have hL1r : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have hn2 : n + 2 ≤ 2^L := by
    rw [hLd, add_comm 1]
    exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hnr : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hκn : κ * n ≤ n := by
    have := mul_le_mul_of_nonneg_right (show κ ≤ 1 by linarith) hnr
    linarith
  have hE0L : E0 * L^2 ≤ n := by
    have : ((E0 * L^2 : ℕ) : ℝ) ≤ (n:ℝ) := by
      push_cast
      exact hev.trans hκn
    exact_mod_cast this
  have hLL : L ≤ L^2 := Nat.le_self_pow (by norm_num) L
  set s0 : ℕ := ⌈4 * (L:ℝ) / (κ/50)^2⌉₊ + 8 with hs0
  have hs08 : 8 ≤ s0 := by omega
  have hk2 : 0 < (κ/50)^2 := by positivity
  have hs1 : 4 * (L:ℝ) ≤ (κ/50)^2 * s0 := by
    have a : 4 * (L:ℝ) / (κ/50)^2 ≤ s0 := by
      refine (Nat.le_ceil _).trans ?_
      rw [hs0]
      push_cast
      linarith
    rw [div_le_iff₀ hk2] at a
    linarith
  have hs0K : s0 ≤ K * L := by
    have a : ⌈4 * (L:ℝ) / (κ/50)^2⌉₊ ≤ ⌈4/(κ/50)^2⌉₊ * L := by
      rw [Nat.ceil_le]
      push_cast
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4/(κ/50)^2))
        (show (0:ℝ) ≤ L by positivity)
      refine le_trans (le_of_eq ?_) this
      ring
    rw [hs0, hK, add_mul]
    omega
  have hrn : 2*s0 + 6 ≤ n := by
    have a : (20*K+60) * L ≤ E0 * L^2 := by
      rw [hE0]
      exact Nat.mul_le_mul_left _ hLL
    have b : (20*K+60) * L = 20 * (K*L) + 60 * L := by ring
    omega
  set t : ℕ := (n - 2*s0 - 6)/3 with ht
  have h3t : 3*t ≤ n := by omega
  have hr1 : 2*s0+6 ≤ n - 3*t := by omega
  have hr2 : n - 3*t ≤ 2*s0+8 := by omega
  set r : ℕ := n - 3*t with hr
  have hrK : r ≤ (2*K+8) * L := by
    have : (2*K+8) * L = 2 * (K*L) + 8 * L := by ring
    omega
  obtain ⟨Q, U, hlay⟩ := exists_mask (n := n) L hL1 hn2 κ hκ0 (by linarith) s0 hs08 hs1
  obtain ⟨b, hb0, hbmin, hup⟩ := ratio_bound Q κ hκ0.le hκ1 s0 U t h3t (by rw [← hr]; exact hr1)
  rw [← hr] at hup
  have l2a : (0.69:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have l2b : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have two_exp : ∀ m : ℕ, (2:ℝ)^m ≤ Real.exp m := by
    intro m
    have e : Real.exp m = (Real.exp 1)^m := by rw [← Real.exp_nat_mul, mul_one]
    rw [e]
    apply pow_le_pow_left₀ (by norm_num)
    have := Real.add_one_le_exp 1
    linarith
  set Ov : ℝ := Real.exp (4*κ*t) * 8^(2*s0) * ((t:ℝ)+1)^4 * (n:ℝ)^r * 2^r with hOv
  set P0 : ℕ := 6*s0 + 4*L + L*r + r with hP0
  have hOv1 : Ov ≤ Real.exp (4*κ*n + P0) := by
    have a : (8:ℝ)^(2*s0) = 2^(6*s0) := by
      rw [show (8:ℝ) = 2^3 by norm_num, ← pow_mul]
      congr 1
      ring
    have b1 : ((t:ℝ)+1)^4 ≤ 2^(4*L) := by
      have : (t+1)^4 ≤ 2^(4*L) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (by omega) _
      exact_mod_cast this
    have c1 : (n:ℝ)^r ≤ 2^(L*r) := by
      have : n^r ≤ 2^(L*r) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (by omega) _
      exact_mod_cast this
    have d1 : (8:ℝ)^(2*s0) * ((t:ℝ)+1)^4 * (n:ℝ)^r * 2^r ≤ 2^P0 := by
      rw [a, hP0, pow_add, pow_add, pow_add]
      gcongr
    have e1 : Real.exp (4*κ*t) ≤ Real.exp (4*κ*n) := by
      apply Real.exp_le_exp.mpr
      have : (t:ℝ) ≤ n := by exact_mod_cast (show t ≤ n by omega)
      exact mul_le_mul_of_nonneg_left this (by linarith)
    rw [Real.exp_add, hOv]
    have := mul_le_mul e1 (d1.trans (two_exp P0)) (by positivity) (Real.exp_pos _).le
    refine le_trans (le_of_eq ?_) this
    ring
  have hOv0 : 1 ≤ Ov := by
    have a : (1:ℝ) ≤ Real.exp (4*κ*t) := Real.one_le_exp (by positivity)
    have b1 : (1:ℝ) ≤ 8^(2*s0) := one_le_pow₀ (by norm_num)
    have c1 : (1:ℝ) ≤ ((t:ℝ)+1)^4 := one_le_pow₀ (by
      have : (0:ℝ) ≤ t := Nat.cast_nonneg _
      linarith)
    have d1 : (1:ℝ) ≤ (n:ℝ)^r := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have e1 : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
    rw [hOv]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a b1) c1) d1) e1
  -- all lower order terms
  have hlow : P0 + (2*K+8)*L + 5*L + 4 ≤ E0 * L^2 := by
    have a : L * r ≤ (2*K+8) * L^2 := by
      have := Nat.mul_le_mul_left L hrK
      refine this.trans (le_of_eq ?_)
      ring
    have b1 : s0 ≤ K * L^2 := hs0K.trans (Nat.mul_le_mul_left _ hLL)
    have c1 : r ≤ (2*K+8) * L^2 := hrK.trans (Nat.mul_le_mul_left _ hLL)
    have d1 : (2*K+8)*L ≤ (2*K+8) * L^2 := Nat.mul_le_mul_left _ hLL
    have e1 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL1
    have f : E0 * L^2 = 20 * (K * L^2) + 60 * L^2 := by
      rw [hE0]
      ring
    have g : (2*K+8) * L^2 = 2 * (K * L^2) + 8 * L^2 := by ring
    have g' : (2*K+8) * L = 2 * (K * L) + 8 * L := by ring
    have b2 : K * L ≤ K * L^2 := Nat.mul_le_mul_left _ hLL
    omega
  have hlowr : (P0:ℝ) + ((2*K+8)*L : ℕ) + 5*L + 4 ≤ κ * n := by
    have : ((P0 + (2*K+8)*L + 5*L + 4 : ℕ) : ℝ) ≤ ((E0 * L^2 : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at this hev ⊢
    linarith
  set Om : Finset (Equiv.Perm (Fin n) × ((Fin t × Fin 3) ↪ Fin n)) :=
    univ.filter (fun ω => ω.2 ∈ gs Q t ω.1) with hOm
  have memOm : ∀ ω, ω ∈ Om ↔ ω.2 ∈ gs Q t ω.1 := by
    intro ω
    rw [hOm, mem_filter]
    simp
  set c : ℕ := ∑ π : Equiv.Perm (Fin n), (gs Q t π).card with hc
  have hOmc : Om.card = c := by
    have : Om = ((univ : Finset (Equiv.Perm (Fin n))).sigma (fun π => gs Q t π)).image
        (fun q => (q.1, q.2)) := by
      ext ω
      rw [memOm, mem_image]
      constructor
      · intro h
        exact ⟨⟨ω.1, ω.2⟩, mem_sigma.2 ⟨mem_univ _, h⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact (mem_sigma.1 hq).2
    rw [this, card_image_of_injective, card_sigma]
    rintro ⟨x, y⟩ ⟨x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  have hcb : b ≤ c := by
    rw [hc]
    exact (hbmin 1).trans (single_le_sum (f := fun π => (gs Q t π).card)
      (fun _ _ => Nat.zero_le _) (mem_univ (1 : Equiv.Perm (Fin n))))
  have hc0 : 0 < c := lt_of_lt_of_le hb0 hcb
  set q : ℕ := c * n^3 / (b * 2^t) + 1 with hq
  set d : ℕ := Nat.clog 2 q with hd
  have hdq : q ≤ 2^d := Nat.le_pow_clog (by norm_num) q
  have hdq2 : 2^d ≤ 2 * q := by
    by_cases h : q ≤ 1
    · have : d = 0 := by
        rw [hd]
        exact Nat.clog_of_right_le_one h 2
      have h1q : 1 ≤ q := by
        rw [hq]
        exact Nat.le_add_left 1 _
      rw [this, pow_zero]
      omega
    · have h1 := Nat.pow_pred_clog_lt_self 2 (show 1 < q by omega)
      rw [← hd] at h1
      have h2 : 0 < d := by
        rw [hd]
        exact Nat.clog_pos (by norm_num) (by omega)
      have e : 2^d = 2 * 2^(d.pred) := by
        rw [← pow_succ', Nat.pred_eq_sub_one]
        congr 1
        omega
      omega
  have hbt : 0 < b * 2^t := Nat.mul_pos hb0 (pow_pos (by norm_num) _)
  have hM1 : c * n^3 ≤ 2^d * (b * 2^t) := by
    have a : c * n^3 < q * (b * 2^t) := by
      rw [hq, add_mul, one_mul]
      exact Nat.lt_div_mul_add hbt
    exact a.le.trans (Nat.mul_le_mul_right _ hdq)
  have hM2 : 2^d * (b * 2^t) ≤ 2 * (c * n^3) + 2 * (b * 2^t) := by
    have a := Nat.mul_le_mul_right (b * 2^t) hdq2
    have e : 2 * q * (b * 2^t)
        = 2 * ((c * n^3 / (b * 2^t)) * (b * 2^t)) + 2 * (b * 2^t) := by
      rw [hq]
      ring
    have f := Nat.div_mul_le_self (c * n^3) (b * 2^t)
    omega
  have Ome : Om.Nonempty := by
    rw [← card_pos, hOmc]
    exact hc0
  have : Nonempty Om := Ome.to_subtype
  set H : Equiv.Perm (Fin n) → Finset Om := fun π => univ.filter (fun ω : Om =>
    ∃ x : Fin t → Bool, base Q ω.1.1 ω.1.2 * rot ω.1.2 (fun h => if x h then 1 else 0) = π) with hH
  have Hc : ∀ π, (H π).card = (gs Q t π).card * 2^t := fun π => hits Q π Om memOm
  have OmF : Fintype.card Om = c := by rw [Fintype.card_coe, hOmc]
  have IF : Fintype.card (Finset (Fin d)) = 2^d := by rw [Fintype.card_finset, Fintype.card_fin]
  have hPm : Fintype.card (Equiv.Perm (Fin n)) ≤ 2^(n^2) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    refine n.factorial_le_pow.trans ?_
    have : n ≤ 2^n := (Nat.lt_two_pow_self).le
    refine (Nat.pow_le_pow_left this n).trans (le_of_eq ?_)
    rw [← pow_mul, sq]
  have hMs : ∀ π, Fintype.card Om * n^3 ≤ Fintype.card (Finset (Fin d)) * (H π).card := by
    intro π
    rw [OmF, IF, Hc]
    exact hM1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hbmin π)))
  obtain ⟨f, hf⟩ := sample H n (by omega) hPm hMs
  set σ : Finset (Fin d) → Equiv.Perm (Fin n) := fun A => base Q (f A).1.1 (f A).1.2 with hσ
  set a : Finset (Fin d) → (Fin t × Fin 3) ↪ Fin n := fun A => (f A).1.2 with ha
  have hQ : ∀ A h u, Q (a A (h, u), σ A (a A (h, u))) = true ∧
      Q (a A (h, u), σ A (a A (h, u+1))) = false :=
    fun A h u => base_good Q (f A).1.1 (f A).1.2 ((memOm (f A).1).1 (f A).2) h u
  obtain ⟨N, G, w, p, D, S, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := host d n t Q σ a hQ
  set μ : Equiv.Perm (Fin n) → ℕ := fun π =>
    (univ.filter (fun A : Finset (Fin d) => ∃ x, piA σ a A x = π)).card with hμ
  have μH : ∀ π, μ π = (univ.filter (fun A => f A ∈ H π)).card := by
    intro π
    change (univ.filter (fun A : Finset (Fin d) => ∃ x, piA σ a A x = π)).card = _
    apply congrArg Finset.card
    ext A
    simp only [mem_filter, mem_univ, true_and, hH]
    rfl
  have μpos : ∀ π, 0 < μ π := by
    intro π
    rw [μH, card_pos]
    obtain ⟨A, hA⟩ := (hf π).1
    exact ⟨A, mem_filter.2 ⟨mem_univ _, hA⟩⟩
  have hnf : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  have hbr : (0:ℝ) < b := by exact_mod_cast hb0
  have hcr : (0:ℝ) < c := by exact_mod_cast hc0
  have h2t : (0:ℝ) < 2^t := pow_pos (by norm_num) _
  have hGf1 : ∀ π : Equiv.Perm (Fin n), 1 ≤ Gf n (kk Q π) := by
    intro π
    have hk : kk Q π ≤ n := (card_filter_le _ _).trans (by simp)
    unfold Gf
    apply Real.one_le_rpow _ (by norm_num)
    rw [le_div_iff₀ (by exact_mod_cast Nat.choose_pos hk), one_mul]
    exact_mod_cast Nat.choose_le_two_pow n (kk Q π)
  have hgb : ∀ π, ((gs Q t π).card : ℝ) / b ≤ Ov * Gf n (kk Q π) := by
    intro π
    rw [div_le_iff₀ hbr]
    refine (hup π).trans (le_of_eq ?_)
    ring
  have hnL : (n:ℝ)+1 ≤ 2^L := by exact_mod_cast (show n+1 ≤ 2^L by omega)
  have hcup : (c:ℝ) ≤ b * Ov * (4 * ((n:ℝ)+1)^2 * (n.factorial : ℝ)) := by
    have a1 : (c:ℝ) ≤ ∑ π : Equiv.Perm (Fin n), (b:ℝ) * Ov * (Gf n (kk Q π))^(1:ℝ) := by
      rw [hc, Nat.cast_sum]
      refine sum_le_sum (fun π _ => ?_)
      rw [Real.rpow_one]
      exact hup π
    rw [← mul_sum] at a1
    have a2 := moment_G Q hlay 1 (by norm_num)
    have e : max (0:ℝ) (2*1/3-1) = 0 := max_eq_left (by norm_num)
    rw [e, mul_zero, Real.rpow_zero, mul_one] at a2
    have : (0:ℝ) ≤ b * Ov := mul_nonneg hbr.le (le_trans zero_le_one hOv0)
    exact a1.trans (mul_le_mul_of_nonneg_left a2 this)
  have hcheap : (2:ℝ)^((d:ℝ) + (1/3 - δ) * n) ≤ (n.factorial : ℝ) := by
    have h2tf : 2^t ≤ n.factorial := by
      have x := Nat.factorial_mul_pow_le_factorial (m := 1) (n := n-1)
      have e : 1 + (n-1) = n := by omega
      rw [e] at x
      simp only [Nat.factorial_one, one_mul, Nat.reduceAdd] at x
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans x
    have y1 : (2:ℝ)^d * 2^t ≤ 2 * (c * (n:ℝ)^3 / b) + 2 * 2^t := by
      have x : (2:ℝ)^d * ((b:ℝ) * 2^t) ≤ 2 * ((c:ℝ) * (n:ℝ)^3) + 2 * ((b:ℝ) * 2^t) := by
        exact_mod_cast hM2
      have e : 2 * ((c:ℝ) * (n:ℝ)^3 / b) + 2 * 2^t
          = (2 * ((c:ℝ) * (n:ℝ)^3) + 2 * ((b:ℝ) * 2^t)) / b := by
        field_simp
      rw [e, le_div_iff₀ hbr]
      refine le_trans (le_of_eq ?_) x
      ring
    have y2 : (c:ℝ) * (n:ℝ)^3 / b ≤ 4 * Ov * (n.factorial : ℝ) * ((n:ℝ)+1)^5 := by
      rw [div_le_iff₀ hbr]
      have x : (n:ℝ)^3 ≤ ((n:ℝ)+1)^3 := pow_le_pow_left₀ hnr (by linarith) 3
      have := mul_le_mul hcup x (by positivity)
        (mul_nonneg (mul_nonneg hbr.le (le_trans zero_le_one hOv0)) (by positivity))
      refine this.trans (le_of_eq ?_)
      ring
    have y3 : (2:ℝ)^d * 2^t ≤ 10 * Ov * (n.factorial : ℝ) * ((n:ℝ)+1)^5 := by
      have x : (2:ℝ)^t ≤ Ov * (n.factorial : ℝ) * ((n:ℝ)+1)^5 := by
        have x1 : (2:ℝ)^t ≤ (n.factorial : ℝ) := by exact_mod_cast h2tf
        have x2 : (1:ℝ) ≤ ((n:ℝ)+1)^5 := one_le_pow₀ (by linarith)
        have x3 := mul_le_mul_of_nonneg_right hOv0 hnf.le
        rw [one_mul] at x3
        have x4 := mul_le_mul x3 x2 zero_le_one
          (mul_nonneg (le_trans zero_le_one hOv0) hnf.le)
        rw [mul_one] at x4
        exact x1.trans x4
      linarith
    have y4 : (10:ℝ) * ((n:ℝ)+1)^5 ≤ Real.exp (4 + 5*L) := by
      have x1 : ((n:ℝ)+1)^5 ≤ 2^(5*L) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hnL 5
      have x2 : (10:ℝ) ≤ Real.exp 4 := by
        have e : Real.exp 4 = (Real.exp 1)^4 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have g := Real.exp_one_gt_d9
        have : (2:ℝ)^4 ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        rw [e]
        linarith
      have x3 := x1.trans (two_exp (5*L))
      push_cast at x3
      rw [Real.exp_add]
      exact mul_le_mul x2 x3 (by positivity) (Real.exp_pos _).le
    have y5 : (2:ℝ)^d * 2^t ≤ Real.exp ((4*κ*n + P0) + (4 + 5*L)) * (n.factorial : ℝ) := by
      refine y3.trans ?_
      have x := mul_le_mul hOv1 y4 (by positivity) (Real.exp_pos _).le
      rw [← Real.exp_add] at x
      have := mul_le_mul_of_nonneg_right x hnf.le
      refine le_trans (le_of_eq ?_) this
      ring
    have y6 : (2:ℝ)^((d:ℝ) + (1/3 - δ) * n)
        = ((2:ℝ)^d * 2^t) * Real.exp (Real.log 2 * ((r:ℝ)/3 - δ * n)) := by
      rw [← Real.rpow_def_of_pos (by norm_num), ← Real.rpow_natCast 2 d,
        ← Real.rpow_natCast 2 t, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      have : ((r + 3*t : ℕ) : ℝ) = (n:ℝ) := by
        exact_mod_cast (show r + 3*t = n by omega)
      push_cast at this
      rw [← this]
      ring
    rw [y6]
    refine (mul_le_mul_of_nonneg_right y5 (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm, ← Real.exp_add]
    refine mul_le_of_le_one_left hnf.le (Real.exp_le_one_iff.mpr ?_)
    have z1 : Real.log 2 * ((r:ℝ)/3) ≤ (((2*K+8)*L : ℕ) : ℝ) := by
      have x : (r:ℝ) ≤ (((2*K+8)*L : ℕ) : ℝ) := by exact_mod_cast hrK
      have x2 := mul_le_mul_of_nonneg_right (show Real.log 2 ≤ 1 by linarith)
        (show (0:ℝ) ≤ (r:ℝ)/3 by positivity)
      have : (0:ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    have z2 : 0.69 * (δ * n) ≤ Real.log 2 * (δ * n) :=
      mul_le_mul_of_nonneg_right l2a.le (mul_nonneg hδ.le hnr)
    have z3 : κ * n ≤ δ/32 * n := mul_le_mul_of_nonneg_right hκδ hnr
    have z4 : 0 ≤ δ * n := mul_nonneg hδ.le hnr
    rw [mul_sub]
    linarith
  have hμup : ∀ π, (μ π : ℝ) ≤ Real.exp (5*κ*n) * Gf n (kk Q π) := by
    intro π
    have h10 := (hf π).2
    rw [← μH, OmF, IF, Hc] at h10
    push_cast at h10
    set g : ℝ := ((gs Q t π).card : ℝ) with hg
    have hg0 : 0 ≤ g := Nat.cast_nonneg _
    have x : (2:ℝ)^d * ((b:ℝ) * 2^t) ≤ 2 * ((c:ℝ) * (n:ℝ)^3) + 2 * ((b:ℝ) * 2^t) := by
      exact_mod_cast hM2
    have hgc : g * 2^t ≤ c := by
      have : (H π).card ≤ c := by
        rw [← OmF]
        exact card_le_univ _
      rw [Hc] at this
      rw [hg]
      exact_mod_cast this
    have y : (2:ℝ)^d * (g * 2^t) / c ≤ 2 * (n:ℝ)^3 * (g/b) + 2 := by
      rw [div_le_iff₀ hcr]
      have a1 := mul_le_mul_of_nonneg_right x (show 0 ≤ g / b from div_nonneg hg0 hbr.le)
      have e1 : (2:ℝ)^d * ((b:ℝ) * 2^t) * (g/b) = 2^d * (g * 2^t) := by
        field_simp
      have e2 : (2 * ((c:ℝ) * (n:ℝ)^3) + 2 * ((b:ℝ) * 2^t)) * (g/b)
          = 2 * (n:ℝ)^3 * (g/b) * c + 2 * (g * 2^t) := by
        field_simp
      rw [e1, e2] at a1
      linarith
    have y2 : (μ π : ℝ) ≤ 12 * (n:ℝ)^3 * (g/b) + 13 + (n:ℝ)^3 := by
      have e : 6 * (2:ℝ)^d * (g * 2^t) / c = 6 * ((2:ℝ)^d * (g * 2^t) / c) := by ring
      rw [e] at h10
      linarith
    have hn3 : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    have hOG : 1 ≤ Ov * Gf n (kk Q π) := one_le_mul_of_one_le_of_one_le hOv0 (hGf1 π)
    have y3 : (μ π : ℝ) ≤ 26 * (n:ℝ)^3 * Ov * Gf n (kk Q π) := by
      have a1 := mul_le_mul_of_nonneg_left (hgb π) (show 0 ≤ 12 * (n:ℝ)^3 by positivity)
      rw [← hg] at a1
      have a2 := mul_le_mul_of_nonneg_left hOG (show 0 ≤ (n:ℝ)^3 by positivity)
      have a3 := one_le_mul_of_one_le_of_one_le hn3 hOG
      linarith
    have y4 : 26 * (n:ℝ)^3 ≤ Real.exp (4 + 3*L) := by
      have x1 : (n:ℝ)^3 ≤ 2^(3*L) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ hnr (by linarith) 3
      have x2 : (26:ℝ) ≤ Real.exp 4 := by
        have e : Real.exp 4 = (Real.exp 1)^4 := by
          rw [← Real.exp_nat_mul]
          norm_num
        have g' := Real.exp_one_gt_d9
        have : (2.7:ℝ)^4 ≤ (Real.exp 1)^4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
        rw [e]
        refine le_trans ?_ this
        norm_num
      have x3 := x1.trans (two_exp (3*L))
      push_cast at x3
      rw [Real.exp_add]
      exact mul_le_mul x2 x3 (by positivity) (Real.exp_pos _).le
    have y5 : 26 * (n:ℝ)^3 * Ov ≤ Real.exp (5*κ*n) := by
      have a1 := mul_le_mul y4 hOv1 (le_trans zero_le_one hOv0) (Real.exp_pos _).le
      rw [← Real.exp_add] at a1
      refine a1.trans (Real.exp_le_exp.mpr ?_)
      have : (0:ℝ) ≤ (((2*K+8)*L : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0:ℝ) ≤ L := Nat.cast_nonneg _
      linarith
    exact y3.trans (mul_le_mul_of_nonneg_right y5 (le_trans zero_le_one (hGf1 π)))
  refine ⟨d, N, G, w, p, D, S, μ, h1, h2, h3, h4, h5, h6, h7, h8, ?_, hcheap, ?_⟩
  · intro π _
    refine ⟨μpos π, ?_⟩
    exact (h9 π).symm
  · intro s hs
    have hs00 : 0 ≤ s := by linarith
    rw [div_le_iff₀ hnf]
    have a1 : ∀ π, (μ π : ℝ)^s ≤ Real.exp (5*κ*n*s) * (Gf n (kk Q π))^s := by
      intro π
      have hG0 : 0 ≤ Gf n (kk Q π) := le_trans zero_le_one (hGf1 π)
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hμup π) hs00).trans (le_of_eq ?_)
      rw [Real.mul_rpow (Real.exp_pos _).le hG0, ← Real.exp_mul]
    have a2 : univ.sum (fun π => (μ π : ℝ)^s)
        ≤ Real.exp (5*κ*n*s) * (4 * ((n:ℝ)+1)^2 * (n.factorial : ℝ)
          * (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1))) := by
      refine (sum_le_sum (fun π _ => a1 π)).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (moment_G Q hlay s hs00) (Real.exp_pos _).le
    refine a2.trans ?_
    have a3 : 4 * ((n:ℝ)+1)^2 ≤ Real.exp (κ * n * s) := by
      have x1 : ((n:ℝ)+1)^2 ≤ 2^(2*L) := by
        rw [mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hnL 2
      have x2 : 4 * ((n:ℝ)+1)^2 ≤ 2^(2 + 2*L) := by
        rw [pow_add]
        exact mul_le_mul (by norm_num) x1 (by positivity) (by positivity)
      refine (x2.trans (two_exp _)).trans (Real.exp_le_exp.mpr ?_)
      have x3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hκ0.le hnr)
      have : (0:ℝ) ≤ (((2*K+8)*L : ℕ) : ℝ) := Nat.cast_nonneg _
      have : (0:ℝ) ≤ P0 := Nat.cast_nonneg _
      have : (0:ℝ) ≤ L := Nat.cast_nonneg _
      push_cast at *
      linarith
    have a4 : Real.exp (5*κ*n*s) * Real.exp (κ * n * s) ≤ (2:ℝ)^(ε*s*n) := by
      rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
      apply Real.exp_le_exp.mpr
      have x0 : 0 ≤ (n:ℝ) * s := mul_nonneg hnr hs00
      have x1 := mul_le_mul_of_nonneg_right hκε x0
      have x2 := mul_le_mul_of_nonneg_right l2a.le (mul_nonneg hε.le x0)
      have x3 : 0 ≤ ε * (n * s) := mul_nonneg hε.le x0
      linarith
    have e : (2:ℝ)^((max 0 (2*s/3-1) + ε*s)*(n:ℝ))
        = (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1)) * (2:ℝ)^(ε*s*n) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    rw [e]
    have a5 := (mul_le_mul_of_nonneg_left a3 (Real.exp_pos (5*κ*n*s)).le).trans a4
    have a6 := mul_le_mul_of_nonneg_right a5
      (show 0 ≤ (n.factorial : ℝ) * (2:ℝ)^((n:ℝ) * max 0 (2*s/3-1)) from
        mul_nonneg hnf.le (Real.rpow_nonneg (by norm_num) _))
    refine le_trans (le_of_eq ?_) (a6.trans (le_of_eq ?_)) <;> ring

end PEqualNP.Outside.L_pcx_567

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_pcx_567 :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
  let V := Fin n
  let Port := Option (V × V)
  let fits := fun (strict : Bool) (d : Nat) (μ : Equiv.Perm V → Nat) =>
    ∃ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
      (p : Port → Fin N) (D S I O : Finset (Fin N)),
      D.card ≤ d ∧ (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) ∧
      let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
      let sel := fun (C : Finset (Fin N)) =>
        cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
      let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
        (∀ i j, p (some (i,j)) ∈ C ↔ σ i = j) ∧ (p none ∈ C ↔ Equiv.Perm.sign σ = -1)
      (∀ C, sel C → ∃ σ, reads C σ) ∧
      (∀ σ, 0 < μ σ ∧ μ σ = (D.powerset.filter (fun Z =>
        ∃ C, sel C ∧ C ∩ D = Z ∧ reads C σ)).card) ∧
      (strict = true → I = ∅ ∧ O = ∅ ∧ Function.Injective p ∧ (∀ z, p z ∉ D) ∧
        (∀ v, 0 < w v) ∧ (∀ e ∈ G, e.1 < e.2) ∧ ∀ σ C B,
          sel C → sel B → reads C σ → reads B σ → C ∩ D = B ∩ D → C = B)
  let cheap := fun (d : Nat) =>
    (2 : ℝ)^((d : ℝ) + (1/3 - δ)*(n : ℝ)) ≤ (n.factorial : ℝ)
  let moment := fun (μ : Equiv.Perm V → Nat) (s : ℝ) =>
    (Finset.univ.sum (fun σ => (μ σ : ℝ)^s)) / (n.factorial : ℝ)
  (∀ d μ, fits false d μ → cheap d → ∀ s : ℝ, 1 ≤ s →
    (2 : ℝ)^((max 0 (2*s/3-1) - ε*s)*(n : ℝ)) ≤ moment μ s) ∧
    ∃ d μ, fits true d μ ∧ cheap d ∧ ∀ s : ℝ, 1 ≤ s →
      moment μ s ≤ (2 : ℝ)^((max 0 (2*s/3-1) + ε*s)*(n : ℝ)) := by
  intro ε hε
  have hη : 0 < ε/2 * Real.log 2 := mul_pos (by linarith) (Real.log_pos (by norm_num))
  obtain ⟨δ0, hδ0, n1, hrare⟩ := PEqualNP.Outside.L_pcx_567.rare_bound _ hη
  have hδ : 0 < min δ0 ε := lt_min hδ0 hε
  obtain ⟨n2, hupper⟩ := PEqualNP.Outside.L_pcx_567.upper_main ε (min δ0 ε) hε hδ
  obtain ⟨n3, hn3⟩ := exists_nat_ge (4/ε)
  refine ⟨min δ0 ε, hδ, min_le_right _ _, max n1 (max n2 n3), fun n hn => ?_⟩
  have h1 : n1 ≤ n := le_trans (le_max_left _ _) hn
  have h2 : n2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h3 : n3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have h4 : 4 ≤ ε * n := by
    have : (n3:ℝ) ≤ n := by exact_mod_cast h3
    have := hn3.trans this
    rw [div_le_iff₀ hε] at this
    linarith
  intro V Port fits cheap moment
  refine ⟨?_, ?_⟩
  · intro d μ hfits hcheap s hs
    obtain ⟨N, G, w, p, D, S, I, O, hD, hbip, hread, hμ, _⟩ := hfits
    classical
    have key := PEqualNP.Outside.L_pcx_567.lower_main ε (min δ0 ε) δ0 s hε hs (min_le_left _ _) hδ
      n d h4 (hrare n h1) G w p D S I O hD
      (by
        intro e he x y
        exact hbip e he x y)
      (by
        intro C hC
        have hC' : PEqualNP.Outside.L_pcx_567.sel G w I O C := hC
        obtain ⟨σ, hσ⟩ := hread C (by
          unfold PEqualNP.Outside.L_pcx_567.sel PEqualNP.Outside.L_pcx_567.cov at hC'
          convert hC')
        refine ⟨σ, ?_⟩
        unfold PEqualNP.Outside.L_pcx_567.rd
        convert hσ)
      μ
      (fun Z => Finset.univ.filter (fun σ => ∃ C, PEqualNP.Outside.L_pcx_567.sel G w I O C ∧
        C ∩ D = Z ∧ PEqualNP.Outside.L_pcx_567.rd p C σ))
      (fun Z σ => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])
      (by
        intro σ
        refine ⟨(hμ σ).1, (hμ σ).2.trans ?_⟩
        unfold PEqualNP.Outside.L_pcx_567.sel PEqualNP.Outside.L_pcx_567.cov
          PEqualNP.Outside.L_pcx_567.rd
        apply congrArg Finset.card
        ext Z
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
        refine and_congr Iff.rfl (exists_congr fun C => ?_)
        constructor
        · intro h
          convert h
        · intro h
          convert h)
      hcheap
    convert key
  · obtain ⟨d, N, G, w, p, D, S, μ, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hupper n h2
    classical
    refine ⟨d, μ, ?_, a10, ?_⟩
    swap
    · intro s hs
      have := a11 s hs
      convert this
    refine ⟨N, G, w, p, D, S, ∅, ∅, a1, ?_, ?_⟩
    · intro e he x y
      exact a2 e he x y
    intro cov sel reads
    have selv : ∀ C, sel C → PEqualNP.Outside.L_pcx_567.sel G w ∅ ∅ C := by
      intro C hC
      unfold PEqualNP.Outside.L_pcx_567.sel PEqualNP.Outside.L_pcx_567.cov
      convert hC
    have rdv : ∀ C σ, reads C σ ↔ PEqualNP.Outside.L_pcx_567.rd p C σ := by
      intro C σ
      unfold PEqualNP.Outside.L_pcx_567.rd
      constructor
      · intro h
        convert h
      · intro h
        convert h
    refine ⟨fun C hC => ?_, fun σ => ?_, fun _ => ⟨rfl, rfl, a4, ?_, a6, a7, ?_⟩⟩
    · obtain ⟨σ, hσ⟩ := a3 C (selv C hC)
      exact ⟨σ, (rdv C σ).2 hσ⟩
    · have := a9 σ
      refine ⟨this.1, this.2.trans ?_⟩
      apply congrArg Finset.card
      ext Z
      simp only [Finset.mem_filter, Finset.mem_powerset]
      refine and_congr Iff.rfl (exists_congr fun C => ?_)
      unfold sel reads cov PEqualNP.Outside.L_pcx_567.sel PEqualNP.Outside.L_pcx_567.cov
        PEqualNP.Outside.L_pcx_567.rd
      constructor
      · intro h
        convert h
      · intro h
        convert h
    · intro z
      exact a5 z
    · intro σ C B hC hB rC rB h
      refine a8 σ C B (selv C hC) (selv B hB) ((rdv C σ).1 rC) ((rdv B σ).1 rB) ?_
      convert h
