import Mathlib

namespace PEqualNP.Outside.L_lib_2047

open Nat

noncomputable def mass (k r : ℕ) : ℝ :=
  ((k-r).factorial : ℝ) * (Nat.stirlingSecond k (k-r) : ℝ) / k.factorial

noncomputable def baseline (k r : ℕ) : ℝ := ((k-1).choose r : ℝ) / 2^r

noncomputable def relative (k r : ℕ) : ℝ := if r < k then mass k r / baseline k r else 1

lemma baseline_pos {k r : ℕ} (h : r < k) : 0 < baseline k r := by
  unfold baseline
  exact div_pos (by exact_mod_cast Nat.choose_pos (show r ≤ k-1 by omega)) (by positivity)

lemma mass_factor {k r : ℕ} (hk : 0 < k) : mass k r = baseline k r * relative k r := by
  rw [relative]
  split_ifs with hr
  · field_simp [(baseline_pos hr).ne']
  · simp [mass, baseline, Nat.sub_eq_zero_of_le (show k ≤ r by omega),
      Nat.stirlingSecond_succ_zero, Nat.choose_eq_zero_of_lt (show k-1 < r by omega)]
    cases k <;> simp_all

lemma mass_next {m t : ℕ} (ht : t ≤ m) :
    mass (m+2) (t+1) = ((m+2 : ℝ)-(t+1))/(m+2) *
      (mass (m+1) (t+1) + mass (m+1) t) := by
  have hs : m+2-(t+1) = (m-t)+1 := by omega
  have hs' : m+1-(t+1) = m-t := by omega
  have hs'' : m+1-t = (m-t)+1 := by omega
  simp only [mass, hs, hs', hs'', Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul,
    Nat.cast_one]
  rw [Nat.factorial_succ (m+1), Nat.factorial_succ (m-t)]
  push_cast
  rw [Nat.cast_sub ht]
  have hm : (0 : ℝ) < (m+1).factorial := by positivity
  field_simp [hm.ne']
  ring

lemma baseline_next {m t : ℕ} (ht : t ≤ m) :
    baseline (m+1) (t+1) = ((m:ℝ)-t)/(m+1) * baseline (m+2) (t+1) ∧
    baseline (m+1) t = 2*(t+1)/(m+1) * baseline (m+2) (t+1) := by
  have h₁ := Nat.choose_mul_succ_eq m (t+1)
  have h₂ := Nat.add_one_mul_choose_eq m t
  have h₁' : (m.choose (t+1) : ℝ) * (m+1) = ((m+1).choose (t+1) : ℝ) * (m-t) := by
    exact_mod_cast (show m.choose (t+1) * (m+1) = (m+1).choose (t+1) * (m-t) by
      simpa only [Nat.add_sub_add_right] using h₁)
  have h₂' : (m.choose t : ℝ) * (m+1) = ((m+1).choose (t+1) : ℝ) * (t+1) := by
    exact_mod_cast (show m.choose t * (m+1) = (m+1).choose (t+1) * (t+1) by
      rw [Nat.mul_comm (m.choose t)]; exact h₂)
  simp only [baseline, show m+1-1=m by omega, show m+2-1=m+1 by omega, pow_succ]
  constructor <;> field_simp <;> linarith

noncomputable def deficit (k r : ℝ) : ℝ := r*(r-1)/(k-1)

lemma recurrence_bound (k r x y : ℝ) (hk : 2 < k) (hr : 1 ≤ r) (hr' : r ≤ k-1)
    (hn : 0 ≤ (r-1)*(r-2)) (hx : 0 ≤ 1-x) (hy : 0 ≤ 1-y)
    (hx' : 1-x ≤ deficit (k-1) r) (hy' : 1-y ≤ deficit (k-1) (r-1)) :
    let a := (k-r)*(k-1-r)/(k*(k-1))
    let b := 2*(k-r)*r/(k*(k-1))
    0 ≤ 1-(a*x+b*y) ∧ 1-(a*x+b*y) ≤ deficit k r := by
  dsimp
  let a := (k-r)*(k-1-r)/(k*(k-1))
  let b := 2*(k-r)*r/(k*(k-1))
  let d := r*(r-1)/(k*(k-1))
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hk2 : 0 < k-2 := by linarith
  have hkr : 0 ≤ k-r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hr1 : 0 ≤ r-1 := by linarith
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hkr (sub_nonneg.mpr hr')) (by positivity)
  have hb : 0 ≤ b := div_nonneg (by positivity) (by positivity)
  have hd : 0 ≤ d := div_nonneg (mul_nonneg hr0 hr1) (by positivity)
  change 0 ≤ 1-(a*x+b*y) ∧ 1-(a*x+b*y) ≤ deficit k r
  have he : 1-(a*x+b*y) = d+a*(1-x)+b*(1-y) := by
    dsimp [a,b,d]; field_simp; ring
  rw [he]
  refine ⟨by positivity, (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx' ha))
    (mul_le_mul_of_nonneg_left hy' hb)).trans ?_⟩
  have he' : deficit k r -(d+a*deficit (k-1) r+b*deficit (k-1) (r-1)) =
      r*(r-1)*(2*(k-r)+(r-1)*(r-2))/(k*(k-1)*(k-2)) := by
    dsimp [deficit,a,b,d]
    rw [show k-1-1=k-2 by ring]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [he']
  positivity

lemma relative_bound (m r : ℕ) :
    0 ≤ 1-relative (m+2) r ∧ 1-relative (m+2) r ≤ deficit (m+2) r := by
  induction m generalizing r with
  | zero =>
    by_cases h : r < 2
    · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
      · norm_num [relative, mass, baseline, deficit, Nat.stirlingSecond_self]
      · norm_num [relative, mass, baseline, deficit, Nat.stirlingSecond_one_right, Nat.factorial]
    · have hh : 2 ≤ r := by omega
      have hh' : (2 : ℝ) ≤ r := by exact_mod_cast hh
      simp only [Nat.zero_add, relative, if_neg h, sub_self, le_refl, true_and]
      unfold deficit
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  | succ m ih =>
    by_cases hr : r < m+3
    · cases r with
      | zero => simp [relative, mass, baseline, deficit, Nat.stirlingSecond_self, Nat.factorial_ne_zero]
      | succ t =>
        have ht : t ≤ m+1 := by omega
        let k : ℝ := m+3
        let r : ℝ := t+1
        have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
        have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
        have h₁ : 2 < k := by dsimp [k]; linarith
        have h₂ : 1 ≤ r := by dsimp [r]; linarith
        have h₃ : r ≤ k-1 := by
          have H : (t:ℝ) ≤ m+1 := by exact_mod_cast ht
          dsimp [r,k]; linarith
        have h₄ : 0 ≤ (r-1)*(r-2) := by
          cases t with
          | zero => norm_num [r]
          | succ t =>
            dsimp [r]; push_cast
            nlinarith [sq_nonneg (t:ℝ), (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
        have A := ih (t+1)
        have B := ih t
        have e₁ : (↑m+2 : ℝ)=k-1 := by dsimp [k]; ring
        have e₂ : (t:ℝ)=r-1 := by dsimp [r]; ring
        rw [e₁] at A B
        rw [e₂] at B
        rw [show (↑(t+1):ℝ) = r by simp [r]] at A
        have H := recurrence_bound k r _ _ h₁ h₂ h₃ h₄ A.1 B.1 A.2 B.2
        have E : relative (m+3) (t+1) =
            (k-r)*(k-1-r)/(k*(k-1))*relative (m+2) (t+1) +
            (2*(k-r)*r/(k*(k-1)))*relative (m+2) t := by
          have P := (baseline_pos hr).ne'
          have C := baseline_next (m := m+1) ht
          rw [relative, if_pos hr, mass_next (m := m+1) ht,
            mass_factor (k := m+2) (by omega) (r := t+1),
            mass_factor (k := m+2) (by omega) (r := t), C.1, C.2]
          change ((↑(m+1) + 2 : ℝ) - (↑t + 1)) / (↑(m+1)+2) * _ / _ = _
          push_cast
          dsimp [k,r]
          rw [show (↑m+3-1:ℝ)=↑m+2 by ring,
            show (↑m+1+1:ℝ)=↑m+2 by ring, show (↑m+1+2:ℝ)=↑m+3 by ring]
          field_simp [P, show (↑m+2:ℝ) ≠ 0 by positivity, show (↑m+3:ℝ) ≠ 0 by positivity]
          <;> ring
        simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_ofNat, E, show (↑m+1+2:ℝ)=k by dsimp [k]; ring] using H
    · have hr' : m+3 ≤ r := by omega
      have H : (↑m+3:ℝ) ≤ r := by exact_mod_cast hr'
      rw [relative, if_neg hr, sub_self]
      refine ⟨le_rfl, ?_⟩
      unfold deficit
      push_cast
      have Hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have Hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      exact div_nonneg (mul_nonneg Hr (by linarith)) (by linarith)

open Finset

lemma filter_univ_congr {α : Type*} (p : α → Prop) (F G : Fintype α) (D E : DecidablePred p) :
    @Finset.filter α p D (@Finset.univ α F) = @Finset.filter α p E (@Finset.univ α G) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def words (n j : ℕ) : ℕ := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (univ.filter (fun s : Fin n → Fin (j+2) => ∀ h : Fin j, ∃ i, (s i).val = h.val)).card

noncomputable def hits {m n : ℕ} (w : Fin n → Fin m ⊕ Fin 2) : Finset (Fin m) := by
  classical
  exact univ.filter (fun a => ∃ i, w i = Sum.inl a)

lemma mem_hits {m n : ℕ} (w : Fin n → Fin m ⊕ Fin 2) (a : Fin m) :
    a ∈ hits w ↔ ∃ i, w i = Sum.inl a := by classical simp [hits]

noncomputable def restricted {m : ℕ} (s : Finset (Fin m)) : (s ⊕ Fin 2) ↪ (Fin m ⊕ Fin 2) where
  toFun := Sum.map Subtype.val id
  inj' := Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩

noncomputable def restrictedEquiv {m : ℕ} (s : Finset (Fin m)) :
    (s ⊕ Fin 2) ≃ {a : Fin m ⊕ Fin 2 // ∀ b, a = Sum.inl b → b ∈ s} where
  toFun a := ⟨restricted s a, by cases a <;> simp [restricted]⟩
  invFun a := match h : a.val with
    | Sum.inl b => Sum.inl ⟨b, a.property b h⟩
    | Sum.inr b => Sum.inr b
  left_inv a := by cases a <;> rfl
  right_inv a := by
    rcases a with ⟨a, ha⟩
    cases a <;> rfl

noncomputable def restrictWords {m n : ℕ} (s : Finset (Fin m)) :
    (Fin n → s ⊕ Fin 2) ≃ {w : Fin n → Fin m ⊕ Fin 2 // hits w ⊆ s} where
  toFun w := ⟨fun i => restricted s (w i), by
    intro a ha
    obtain ⟨i, hi⟩ := (mem_hits _ _).mp ha
    exact (restrictedEquiv s (w i)).property a hi⟩
  invFun w i := (restrictedEquiv s).symm ⟨w.val i, fun a ha => w.property ((mem_hits _ _).mpr ⟨i, ha⟩)⟩
  left_inv w := by
    funext i
    exact (restrictedEquiv s).symm_apply_apply (w i)
  right_inv w := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((restrictedEquiv s).apply_symm_apply
      ⟨w.val i, fun a ha => w.property ((mem_hits _ _).mpr ⟨i, ha⟩)⟩)

lemma card_avoiding {m n : ℕ} (s : Finset (Fin m)) :
    (univ.filter (fun w : Fin n → Fin m ⊕ Fin 2 => hits w ⊆ s)).card = (s.card+2)^n := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_congr (restrictWords s)]
  simp [Fintype.card_fun]

lemma card_exact_hits {m n : ℕ} (s : Finset (Fin m)) :
    (univ.filter (fun w : Fin n → Fin m ⊕ Fin 2 => hits w = s)).card = words n s.card := by
  classical
  let e : (s ⊕ Fin 2) ≃ Fin (s.card+2) := (Equiv.sumCongr s.equivFin (Equiv.refl _)).trans finSumFinEquiv
  have he (a : s) : (e (Sum.inl a)).val = (s.equivFin a).val := by simp [e]
  let E := Equiv.arrowCongr (Equiv.refl (Fin n)) e
  let F := restrictWords (n := n) s
  have hF (w : Fin n → s ⊕ Fin 2) : hits (F w).val = s ↔ ∀ a : s, ∃ i, w i = Sum.inl a := by
    constructor
    · intro h a
      obtain ⟨i, hi⟩ := (mem_hits _ _).mp (show a.val ∈ hits (F w).val by rw [h]; exact a.property)
      exact ⟨i, (restricted s).injective hi⟩
    · intro h
      apply Subset.antisymm (F w).property
      intro a ha
      obtain ⟨i, hi⟩ := h ⟨a, ha⟩
      exact (mem_hits _ _).mpr ⟨i, congrArg (restricted s) hi⟩
  have hE (w : Fin n → s ⊕ Fin 2) :
      (∀ a : s, ∃ i, w i = Sum.inl a) ↔ ∀ h : Fin s.card, ∃ i, ((E w) i).val = h.val := by
    constructor
    · intro h a
      let x := s.equivFin.symm a
      obtain ⟨i, hi⟩ := h x
      refine ⟨i, ?_⟩
      change (e (w i)).val = a.val
      rw [hi, he, s.equivFin.apply_symm_apply]
    · intro h a
      obtain ⟨i, hi⟩ := h (s.equivFin a)
      apply Exists.intro i
      apply e.injective
      apply Fin.ext
      exact hi.trans (he a).symm
  unfold words
  rw [filter_univ_congr _ _ (inferInstance : Fintype (Fin n → Fin (s.card+2))) _
    (inferInstance : DecidablePred (fun w : Fin n → Fin (s.card+2) =>
      ∀ h : Fin s.card, ∃ i, (w i).val = h.val))]
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  calc
    _ = Fintype.card {w : {w : Fin n → Fin m ⊕ Fin 2 // hits w ⊆ s} // hits w.val = s} := by
      exact Fintype.card_congr {
        toFun := fun w => ⟨⟨w.val, w.property.le⟩, w.property⟩
        invFun := fun w => ⟨w.val.val, w.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    _ = Fintype.card {w : Fin n → s ⊕ Fin 2 // ∀ a : s, ∃ i, w i = Sum.inl a} := by
      exact Fintype.card_congr ((F.subtypeEquiv fun w => (hF w).symm).symm)
    _ = _ := Fintype.card_congr (E.subtypeEquiv hE)

lemma weighted_hits (m n : ℕ) (f : ℕ → ℝ) :
    (∑ w : Fin n → Fin m ⊕ Fin 2, f (hits w).card) =
      ∑ j ∈ range (m+1), (m.choose j : ℝ) * words n j * f j := by
  classical
  have hMaps : ∀ w : Fin n → Fin m ⊕ Fin 2, w ∈ univ →
      hits w ∈ (univ : Finset (Fin m)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [← sum_fiberwise_of_maps_to' hMaps (fun s => f s.card)]
  simp only [sum_const, nsmul_eq_mul, card_exact_hits]
  rw [sum_powerset]
  simp only [Finset.card_univ, Fintype.card_fin]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (fun s hs => by rw [(mem_powersetCard.mp hs).2]), sum_const,
    nsmul_eq_mul, card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

lemma avoid_moment (m n q : ℕ) :
    (∑ w : Fin n → Fin m ⊕ Fin 2, ((m-(hits w).card).choose q : ℝ)) =
      (m.choose q : ℝ) * ((m-q : ℕ) + 2 : ℕ)^n := by
  classical
  let Q := powersetCard q (univ : Finset (Fin m))
  have E (w : Fin n → Fin m ⊕ Fin 2) :
      Q.filter (fun t => hits w ⊆ (univ \ t)) = powersetCard q (univ \ hits w) := by
    ext t
    simp only [Q, mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨hc, hd⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hx' => (mem_sdiff.mp (hd hx')).2 hx⟩, hc⟩
    · rintro ⟨hd, hc⟩
      exact ⟨hc, fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hx' => (mem_sdiff.mp (hd hx')).2 hx⟩⟩
  calc
    _ = ∑ w : Fin n → Fin m ⊕ Fin 2, ∑ t ∈ Q, if hits w ⊆ univ \ t then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro w _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, E, card_powersetCard,
        card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin]
    _ = ∑ t ∈ Q, ∑ w : Fin n → Fin m ⊕ Fin 2, if hits w ⊆ univ \ t then (1 : ℝ) else 0 := sum_comm
    _ = _ := by
      rw [sum_congr rfl (g := fun _ => (((m-q+2)^n : ℕ) : ℝ)) (fun t ht => by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, card_avoiding,
          card_sdiff_of_subset (subset_univ _), Finset.card_univ, Fintype.card_fin, (mem_powersetCard.mp ht).2])]
      simp [Q, nsmul_eq_mul, card_powersetCard]

lemma moment_identity (m n : ℕ) :
    (∑ w : Fin n → Fin m ⊕ Fin 2, (1/2 : ℝ)^(m-(hits w).card)) =
      ∑ j ∈ range (m+1), (m.choose j : ℝ)*(-(1/2:ℝ))^j*((m-j : ℕ)+2 : ℕ)^n := by
  classical
  have bin (r : ℕ) (hr : r ≤ m) :
      (1/2 : ℝ)^r = ∑ j ∈ range (m+1), (-(1/2 : ℝ))^j * (r.choose j : ℝ) := by
    rw [← sum_subset (s₁ := range (r+1)) (range_mono (by omega)) (fun j _ hj => by
      have h : r < j := by simpa [mem_range, not_lt] using hj
      simp [Nat.choose_eq_zero_of_lt h])]
    simpa only [show -(1/2 : ℝ)+1=1/2 by norm_num, one_pow, mul_one] using
      (add_pow (-(1/2 : ℝ)) 1 r)
  simp_rw [bin _ (Nat.sub_le ..)]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum, avoid_moment]
  ring

-- Surjection count adapted from lean/PEqualNP/Outside/L_lib_872.lean at e5690ed9d2dfdf31192e38311b339badc8ff9d0c.
def s_e1 (n : ℕ) (β : Type) :
    {f : Fin (n+1) → β // Function.Surjective f} ≃
      {x : β × (Fin n → β) // ∀ b, b ≠ x.1 → ∃ i, x.2 i = b} where
  toFun f := ⟨(f.1 0, Fin.tail f.1), fun b hb => by
    obtain ⟨j, hj⟩ := f.2 b
    induction j using Fin.cases with
    | zero => exact absurd hj.symm hb
    | succ i => exact ⟨i, hj⟩⟩
  invFun x := ⟨Fin.cons x.1.1 x.1.2, fun b => by
    by_cases hb : b = x.1.1
    · exact ⟨0, by rw [Fin.cons_zero]; exact hb.symm⟩
    · obtain ⟨i, hi⟩ := x.2 b hb
      exact ⟨i.succ, by rw [Fin.cons_succ]; exact hi⟩⟩
  left_inv f := Subtype.ext (Fin.cons_self_tail f.1)
  right_inv x := by ext <;> simp
lemma s_step (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] :
    Fintype.card {f : Fin (n+1) → β // Function.Surjective f} =
      ∑ a : β, Fintype.card {g : Fin n → β // ∀ b, b ≠ a → ∃ i, g i = b} := by
  rw [Fintype.card_congr ((s_e1 n β).trans (Equiv.subtypeProdEquivSigmaSubtype
    (fun (a : β) (g : Fin n → β) => ∀ b, b ≠ a → ∃ i, g i = b)))]
  exact Fintype.card_sigma
lemma s_split (n : ℕ) (β : Type) [Fintype β] [DecidableEq β] (a : β) :
    Fintype.card {g : Fin n → β // ∀ b, b ≠ a → ∃ i, g i = b} =
      Fintype.card {g : Fin n → β // Function.Surjective g} +
      Fintype.card {g : Fin n → {b // b ≠ a} // Function.Surjective g} := by
  rw [← Fintype.card_congr (Equiv.sumCompl
    (fun g : {g : Fin n → β // ∀ b, b ≠ a → ∃ i, g i = b} => ∃ i, g.1 i = a)), Fintype.card_sum]
  congr 1
  · exact Fintype.card_congr
      { toFun := fun g => ⟨g.1.1, fun b => by
          by_cases hb : b = a
          · rw [hb]; exact g.2
          · exact g.1.2 b hb⟩
        invFun := fun g => ⟨⟨g.1, fun b _ => g.2 b⟩, g.2 a⟩
        left_inv := fun g => rfl
        right_inv := fun g => rfl }
  · exact Fintype.card_congr
      { toFun := fun g => ⟨fun i => ⟨g.1.1 i, fun h => g.2 ⟨i, h⟩⟩, fun b => by
          obtain ⟨i, hi⟩ := g.1.2 b.1 b.2
          exact ⟨i, Subtype.ext hi⟩⟩
        invFun := fun g => ⟨⟨fun i => (g.1 i).1, fun b hb => by
          obtain ⟨i, hi⟩ := g.2 ⟨b, hb⟩
          exact ⟨i, congrArg Subtype.val hi⟩⟩, fun h => by
          obtain ⟨i, hi⟩ := h
          exact (g.1 i).2 hi⟩
        left_inv := fun g => rfl
        right_inv := fun g => rfl }
lemma s_card_ne (β : Type) [Fintype β] [DecidableEq β] (a : β) :
    Fintype.card {b // b ≠ a} = Fintype.card β - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ]
lemma s_base (β : Type) [Fintype β] [DecidableEq β] :
    Fintype.card {f : Fin 0 → β // Function.Surjective f} =
      (Fintype.card β).factorial * Nat.stirlingSecond 0 (Fintype.card β) := by
  cases h : Fintype.card β with
  | zero =>
    simp only [Nat.stirlingSecond_zero, Nat.factorial_zero, mul_one]
    rw [Fintype.card_eq_one_iff]
    haveI : IsEmpty β := Fintype.card_eq_zero_iff.mp h
    exact ⟨⟨Fin.elim0, fun b => isEmptyElim b⟩, fun y => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  | succ k =>
    rw [Nat.stirlingSecond_zero_succ, mul_zero, Fintype.card_eq_zero_iff]
    obtain ⟨b⟩ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
    exact ⟨fun f => by
      obtain ⟨i, _⟩ := f.2 b
      exact Fin.elim0 i⟩
lemma s_gen (n : ℕ) : ∀ (β : Type) [Fintype β] [DecidableEq β],
    Fintype.card {f : Fin n → β // Function.Surjective f} =
      (Fintype.card β).factorial * Nat.stirlingSecond n (Fintype.card β) := by
  induction n with
  | zero => intro β _ _; exact s_base β
  | succ n ih =>
    intro β _ _
    have key : ∀ a : β, Fintype.card {g : Fin n → β // ∀ b, b ≠ a → ∃ i, g i = b} =
        (Fintype.card β).factorial * Nat.stirlingSecond n (Fintype.card β) +
        (Fintype.card β - 1).factorial * Nat.stirlingSecond n (Fintype.card β - 1) := by
      intro a
      rw [s_split n β a, ih β, ih {b // b ≠ a}, s_card_ne β a]
    rw [s_step n β]
    simp only [key, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    cases h : Fintype.card β with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ, Nat.factorial_succ]
      ring
lemma h_surj (n k : ℕ) :
    Fintype.card {f : Fin n → Fin k // Function.Surjective f} = k.factorial * Nat.stirlingSecond n k := by
  rw [s_gen n (Fin k), Fintype.card_fin]

open Filter
open scoped Topology

private noncomputable def momentSumAtom (k n j : ℕ) : ℝ :=
  (Nat.choose (k - 1) j : ℝ) * (1 - (j : ℝ) / ((k : ℝ) + 1)) ^ n

private noncomputable def momentSumHalfMoment (k n : ℕ) : ℝ :=
  (Finset.range k).sum fun j => (Nat.choose (k - 1) j : ℝ) * (-(1 / 2 : ℝ)) ^ j *
    (1 - (j : ℝ) / ((k : ℝ) + 1)) ^ n

private noncomputable def momentSumError (k n : ℕ) : ℝ :=
  ((k - 2 : ℕ) : ℝ) * (1 - 2 / ((k : ℝ) + 1)) ^ n

private lemma tendstoMomentSumHalfMoment (n : ℕ → ℕ) (c A : ℝ) (hA : 0 ≤ A)
    (hfixed : ∀ j : ℕ, Tendsto (fun k => momentSumAtom k (n k) j) atTop
      (𝓝 (Real.exp (-(j : ℝ) * c) / (j.factorial : ℝ))))
    (hbound : ∀ᶠ k in atTop, ∀ j < k, momentSumAtom k (n k) j ≤ A ^ j / (j.factorial : ℝ)) :
    Tendsto (fun k => momentSumHalfMoment k (n k)) atTop
      (𝓝 (Real.exp (-Real.exp (-c) / 2))) := by
  let f (k j : ℕ) := (-(1 / 2 : ℝ)) ^ j * momentSumAtom k (n k) j
  let x : ℝ := -Real.exp (-c) / 2
  have hzero (k j : ℕ) (hk : 1 ≤ k) (hj : ¬j < k) : momentSumAtom k (n k) j = 0 := by
    simp [momentSumAtom, Nat.choose_eq_zero_of_lt (show k - 1 < j by omega)]
  have hpoint (j : ℕ) : Tendsto (fun k => f k j) atTop (𝓝 (x ^ j / (j.factorial : ℝ))) := by
    have heq : (-(1 / 2 : ℝ)) ^ j * (Real.exp (-(j : ℝ) * c) / (j.factorial : ℝ)) =
        x ^ j / (j.factorial : ℝ) := by
      rw [show -(j : ℝ) * c = (j : ℝ) * (-c) by ring, Real.exp_nat_mul,
        ← mul_div_assoc, ← mul_pow]
      rw [show -(1 / 2 : ℝ) * Real.exp (-c) = x by dsimp [x]; ring]
    simpa only [f, heq] using (hfixed j).const_mul ((-(1 / 2 : ℝ)) ^ j)
  have hdom : ∀ᶠ k in atTop, ∀ j, ‖f k j‖ ≤ A ^ j / (j.factorial : ℝ) := by
    filter_upwards [hbound, eventually_ge_atTop (1 : ℕ)] with k hk hk₁
    intro j
    by_cases hj : j < k
    · have hjr : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj
      have hbase : 0 ≤ 1 - (j : ℝ) / ((k : ℝ) + 1) := by
        apply sub_nonneg.mpr
        apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
        linarith
      have hatom : 0 ≤ momentSumAtom k (n k) j := by
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _)
      have hpow : ‖(-(1 / 2 : ℝ)) ^ j‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_pow, show |(-(1 / 2 : ℝ))| = (1 / 2 : ℝ) by norm_num]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      change ‖(-(1 / 2 : ℝ)) ^ j * momentSumAtom k (n k) j‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg hatom]
      exact (mul_le_of_le_one_left hatom hpow).trans (hk j hj)
    · simp only [f, hzero k j hk₁ hj, mul_zero, norm_zero]
      exact div_nonneg (pow_nonneg hA _) (Nat.cast_nonneg _)
  have hs := tendsto_tsum_of_dominated_convergence (NormedSpace.expSeries_div_summable A) hpoint hdom
  have hx : (∑' j : ℕ, x ^ j / (j.factorial : ℝ)) = Real.exp x := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq
  rw [hx] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  change (∑' j : ℕ, f k j) = momentSumHalfMoment k (n k)
  rw [tsum_eq_sum (f := f k) (s := Finset.range k) (fun j hj => by
    simp only [f, hzero k j hk (fun h => hj (Finset.mem_range.mpr h)), mul_zero]),
    momentSumHalfMoment]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f, momentSumAtom]
  ring

private lemma tendstoMomentSumError (n : ℕ → ℕ) {L : ℝ}
    (hfixedTwo : Tendsto (fun k => momentSumAtom k (n k) 2) atTop (𝓝 L)) :
    Tendsto (fun k => momentSumError k (n k)) atTop (𝓝 0) := by
  have hshift : Tendsto (fun k : ℕ => k - 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => (eventually_ge_atTop (b + 1)).mono ?_
    intro k hk
    omega
  have hinv : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hshift
  -- The adjacent-pair bound is the second unsigned term times 2 / (k - 1).
  have hprod : Tendsto (fun k => (2 * ((k - 1 : ℕ) : ℝ)⁻¹) * momentSumAtom k (n k) 2)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hinv.const_mul (2 : ℝ)).mul hfixedTwo
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
  have hk' : 1 ≤ k - 1 := by omega
  have hnonzero : ((k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) - 1 = ((k - 2 : ℕ) : ℝ) := by
    calc
      ((k - 1 : ℕ) : ℝ) - 1 = ((k - 1 - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hk', Nat.cast_one]
      _ = ((k - 2 : ℕ) : ℝ) := by
        exact congrArg (fun m : ℕ => (m : ℝ)) (by omega : k - 1 - 1 = k - 2)
  have hratio : (2 * ((k - 1 : ℕ) : ℝ)⁻¹) * (Nat.choose (k - 1) 2 : ℝ) =
      ((k - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_choose_two, hcast]
    field_simp [hnonzero] <;> ring
  simpa only [momentSumAtom, momentSumError, Nat.cast_ofNat, ← mul_assoc] using
    congrArg (fun z : ℝ => z * (1 - 2 / ((k : ℝ) + 1)) ^ n k) hratio

private lemma tendstoMomentSumSuccess (success : ℕ → ℕ → ℝ) (n : ℕ → ℕ) (c A : ℝ)
    (hA : 0 ≤ A)
    (hfixed : ∀ j : ℕ, Tendsto (fun k => momentSumAtom k (n k) j) atTop
      (𝓝 (Real.exp (-(j : ℝ) * c) / (j.factorial : ℝ))))
    (hbound : ∀ᶠ k in atTop, ∀ j < k, momentSumAtom k (n k) j ≤ A ^ j / (j.factorial : ℝ))
    (hfinite : ∀ k m : ℕ, 2 ≤ k →
      0 ≤ momentSumHalfMoment k m - success k m ∧
        momentSumHalfMoment k m - success k m ≤ momentSumError k m) :
    Tendsto (fun k => success k (n k)) atTop (𝓝 (Real.exp (-Real.exp (-c) / 2))) := by
  have hm := tendstoMomentSumHalfMoment n c A hA hfixed hbound
  have he := tendstoMomentSumError n (hfixed 2)
  have hl : Tendsto (fun k => momentSumHalfMoment k (n k) - momentSumError k (n k)) atTop
      (𝓝 (Real.exp (-Real.exp (-c) / 2))) := by
    simpa only [sub_zero] using hm.sub he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hm ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact sub_le_comm.mp (hfinite k (n k) hk).2
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    exact sub_nonneg.mp (hfinite k (n k) hk).1

open Filter
open scoped Topology

private noncomputable def windowExponent (c : ℝ) (j k : ℕ) : ℝ :=
  (j : ℝ) * Real.log k +
    (⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊ : ℝ) *
      Real.log (1 - (j : ℝ) / ((k : ℝ) + 1))

private lemma windowExponent_upper (c : ℝ) {j k : ℕ} (hj : j < k) :
    windowExponent c j k ≤ -(j : ℝ) * c + (j : ℝ) / ((k : ℝ) + 1) := by
  let d : ℝ := (k : ℝ) + 1
  let t : ℝ := Real.log k + c
  let x : ℝ := (j : ℝ) / d
  let n : ℝ := (⌊d * t⌋₊ : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hd.le
  have hj' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj
  have hb : 0 < 1 - x := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ hd).mpr
    dsimp [d]
    linarith
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hfloor : d * t - 1 ≤ n := by
    have h := Nat.lt_floor_add_one (d * t)
    dsimp [n]
    linarith
  have hlog : Real.log (1 - x) ≤ -x := by
    linarith only [Real.log_le_sub_one_of_pos hb]
  have hdx : d * x = j := mul_div_cancel₀ _ hd.ne'
  change (j : ℝ) * Real.log k + n * Real.log (1 - x) ≤ -(j : ℝ) * c + x
  calc
    _ ≤ (j : ℝ) * Real.log k + n * (-x) :=
      (add_le_add_right (mul_le_mul_of_nonneg_left hlog hn) _)
    _ ≤ (j : ℝ) * Real.log k + (d * t - 1) * (-x) :=
      (add_le_add_right (mul_le_mul_of_nonpos_right hfloor (neg_nonpos.mpr hx)) _)
    _ = _ := by
      rw [show (d * t - 1) * (-x) = -(d * x) * t + x by ring, hdx]
      dsimp [t]
      ring

private lemma windowExponent_lower (c : ℝ) {j k : ℕ} (hj : 2 * j ≤ k)
    (ht : 0 ≤ Real.log (k : ℝ) + c) :
    -(j : ℝ) * c - (2 * (j : ℝ) * j) * ((Real.log k + c) / ((k : ℝ) + 1)) ≤
      windowExponent c j k := by
  let d : ℝ := (k : ℝ) + 1
  let t : ℝ := Real.log k + c
  let x : ℝ := (j : ℝ) / d
  let n : ℝ := (⌊d * t⌋₊ : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hd.le
  have hj' : 2 * (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  have hx' : x ≤ 1 / 2 := by
    apply (div_le_iff₀ hd).mpr
    dsimp [d]
    linarith
  have hb : 0 < 1 - x := by linarith
  have hdx : d * x = j := mul_div_cancel₀ _ hd.ne'
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hfloor : n ≤ d * t := Nat.floor_le (mul_nonneg hd.le ht)
  have hlog : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
    calc
      _ ≤ (-x) / (1 - x) := by
        apply (le_div_iff₀ hb).mpr
        nlinarith only [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
      _ = 1 - (1 - x)⁻¹ := by field_simp [hb.ne']; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos hb
  have hneg : -x - 2 * x ^ 2 ≤ 0 := by nlinarith [sq_nonneg x]
  change -(j : ℝ) * c - (2 * (j : ℝ) * j) * (t / d) ≤
    (j : ℝ) * Real.log k + n * Real.log (1 - x)
  calc
    _ = (j : ℝ) * Real.log k + (d * t) * (-x - 2 * x ^ 2) := by
      rw [show (d * t) * (-x - 2 * x ^ 2) = -(d * x) * t - 2 * (d * x) * t * x by ring,
        hdx]
      dsimp [x, t]
      ring
    _ ≤ (j : ℝ) * Real.log k + n * (-x - 2 * x ^ 2) :=
      (add_le_add_right (mul_le_mul_of_nonpos_right hfloor hneg) _)
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hlog hn) _

private lemma windowPower_eq_exp (c : ℝ) {j k : ℕ} (hj : j < k) :
    (k : ℝ)^j * (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊ =
      Real.exp (windowExponent c j k) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  have hj' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj
  have hb : 0 < 1 - (j : ℝ) / ((k : ℝ) + 1) := by
    apply sub_pos.mpr
    apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    linarith
  simp only [windowExponent, Real.exp_add, Real.exp_nat_mul, Real.exp_log hk, Real.exp_log hb]

lemma windowPower_tendsto (c : ℝ) (j : ℕ) :
    Tendsto (fun k : ℕ =>
      (k : ℝ)^j * (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊)
      atTop (𝓝 (Real.exp (-(j : ℝ) * c))) := by
  have hNat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hD : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [hNat.eventually_ge_atTop b] with k hk
    linarith
  have hInv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hD
  have hDiv (b : ℝ) : Tendsto (fun k : ℕ => b / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul b
  have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 1 1 one_ne_zero).comp hNat
  have hr : Tendsto (fun k : ℕ => (Real.log (k : ℝ) + c) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using hlog.add (hDiv c)
  have hu : Tendsto (fun k : ℕ => -(j : ℝ) * c + (j : ℝ) / ((k : ℝ) + 1))
      atTop (𝓝 (-(j : ℝ) * c)) := by
    simpa only [add_zero] using (hDiv j).const_add (-(j : ℝ) * c)
  have hl : Tendsto (fun k : ℕ =>
      -(j : ℝ) * c - (2 * (j : ℝ) * j) * ((Real.log k + c) / ((k : ℝ) + 1)))
      atTop (𝓝 (-(j : ℝ) * c)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hr.const_mul (2 * (j : ℝ) * j))
  have hlarge : ∀ᶠ k in atTop, j < k := (eventually_ge_atTop (j + 1)).mono fun _ h => h
  have ht : ∀ᶠ k : ℕ in atTop, -c ≤ Real.log (k : ℝ) :=
    (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop (-c)
  have he : Tendsto (windowExponent c j) atTop (𝓝 (-(j : ℝ) * c)) := by
    refine hl.squeeze' hu ?_ (hlarge.mono fun _ hk => windowExponent_upper c hk)
    filter_upwards [eventually_ge_atTop (2 * j), ht] with k hj hc
    exact windowExponent_lower c hj (by linarith)
  refine (Real.continuous_exp.continuousAt.tendsto.comp he).congr' ?_
  exact hlarge.mono fun _ hk => (windowPower_eq_exp c hk).symm

private lemma windowChoose_tendsto (j : ℕ) :
    Tendsto (fun k : ℕ => (Nat.choose (k - 1) j : ℝ) / (k : ℝ)^j)
      atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have hNat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hNat
  have hRatio : Tendsto (fun k : ℕ => 1 - (j : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    simpa only [div_eq_mul_inv, mul_zero, sub_zero] using tendsto_const_nhds.sub (hInv.const_mul (j : ℝ))
  have hl : Tendsto (fun k : ℕ => (1 - (j : ℝ) / (k : ℝ))^j / (j.factorial : ℝ))
      atTop (𝓝 (1 / (j.factorial : ℝ))) := by
    simpa only [one_pow] using (hRatio.pow j).div_const (j.factorial : ℝ)
  refine hl.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (j + 1)] with k hk
    have hj : j ≤ k := by omega
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have he : (1 - (j : ℝ) / (k : ℝ)) = (↑(k - j : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hj, sub_div, div_self hk₀.ne']
    have hp : (((k - j : ℕ) : ℝ)^j / (j.factorial : ℝ)) ≤ (Nat.choose (k - 1) j : ℝ) := by
      have hk' : k - 1 + 1 = k := by omega
      simpa only [hk'] using (Nat.pow_le_choose (α := ℝ) j (k - 1))
    rw [he, div_pow]
    calc
      _ = (((k - j : ℕ) : ℝ)^j / (j.factorial : ℝ)) / (k : ℝ)^j := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hp (by positivity)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
    have hpow : 0 < (k : ℝ)^j := pow_pos hk₀ _
    have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
    have hbase : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hp : (Nat.choose (k - 1) j : ℝ) ≤ (k : ℝ)^j / (j.factorial : ℝ) :=
      (Nat.choose_le_pow_div (α := ℝ) j (k - 1)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _) hfac.le)
    calc
      _ ≤ ((k : ℝ)^j / (j.factorial : ℝ)) / (k : ℝ)^j :=
        div_le_div_of_nonneg_right hp hpow.le
      _ = 1 / (j.factorial : ℝ) := by field_simp [hpow.ne', hfac.ne'] <;> ring

lemma windowAtom_tendsto (c : ℝ) (j : ℕ) :
    Tendsto (fun k : ℕ =>
      (Nat.choose (k - 1) j : ℝ) *
        (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊)
      atTop (𝓝 (Real.exp (-(j : ℝ) * c) / (j.factorial : ℝ))) := by
  have h : Tendsto (fun k : ℕ => ((Nat.choose (k - 1) j : ℝ) / (k : ℝ)^j) *
      ((k : ℝ)^j * (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊))
      atTop (𝓝 (Real.exp (-(j : ℝ) * c) / (j.factorial : ℝ))) := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm (j.factorial : ℝ)⁻¹] using
      (windowChoose_tendsto j).mul (windowPower_tendsto c j)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpow : (k : ℝ)^j ≠ 0 := pow_ne_zero _ hk₀.ne'
  rw [← mul_assoc, div_mul_cancel₀ _ hpow]

lemma windowAtom_le (c : ℝ) {j k : ℕ} (hj : j < k) :
    (Nat.choose (k - 1) j : ℝ) *
        (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊ ≤
      (Real.exp (1 - c))^j / (j.factorial : ℝ) := by
  let p : ℝ := (1 - (j : ℝ) / ((k : ℝ) + 1))^⌊((k : ℝ) + 1) * (Real.log k + c)⌋₊
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have hj' : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj
  have hx : (j : ℝ) / ((k : ℝ) + 1) ≤ j := by
    apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg (Nat.cast_nonneg j : 0 ≤ (j : ℝ)) (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]
  have hb : 0 ≤ 1 - (j : ℝ) / ((k : ℝ) + 1) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hd).mpr
    linarith
  have hp : 0 ≤ p := pow_nonneg hb _
  have hbase : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
  have hfac : 0 < (j.factorial : ℝ) := by exact_mod_cast j.factorial_pos
  have hc : (Nat.choose (k - 1) j : ℝ) ≤ (k : ℝ)^j / (j.factorial : ℝ) :=
    (Nat.choose_le_pow_div (α := ℝ) j (k - 1)).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase _) hfac.le)
  change (Nat.choose (k - 1) j : ℝ) * p ≤ _
  calc
    _ ≤ ((k : ℝ)^j / (j.factorial : ℝ)) * p := mul_le_mul_of_nonneg_right hc hp
    _ = ((k : ℝ)^j * p) / (j.factorial : ℝ) := by ring
    _ = Real.exp (windowExponent c j k) / (j.factorial : ℝ) := by
      exact congrArg (· / (j.factorial : ℝ)) (windowPower_eq_exp c hj)
    _ ≤ (Real.exp (1 - c))^j / (j.factorial : ℝ) := by
      apply div_le_div_of_nonneg_right _ hfac.le
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      nlinarith only [windowExponent_upper c hj, hx]

lemma windowAtom_summable_bound (c : ℝ) :
    Summable (fun j : ℕ => (Real.exp (1 - c))^j / (j.factorial : ℝ)) :=
  Real.summable_pow_div_factorial _

open Finset

noncomputable def onto (k j : ℕ) : ℕ := by
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  exact (univ.filter (fun s : Fin k → Fin (j+1) => Function.Surjective s)).card

noncomputable def success (k n : ℕ) : ℝ :=
  ((∑ j ∈ range k, words n j * onto k j : ℕ) : ℝ) /
    ((k.factorial : ℝ)*((k:ℝ)+1)^n)

lemma onto_eq (k j : ℕ) : onto k j = (j+1).factorial * Nat.stirlingSecond k (j+1) := by
  classical
  unfold onto
  rw [filter_univ_congr _ _ (inferInstance : Fintype (Fin k → Fin (j+1))) _
    (inferInstance : DecidablePred (fun f : Fin k → Fin (j+1) => Function.Surjective f)),
    ← Fintype.card_subtype]
  exact h_surj k (j+1)

lemma success_words (m n : ℕ) :
    success (m+1) n = (∑ w : Fin n → Fin m ⊕ Fin 2,
      (1/2 : ℝ)^(m-(hits w).card) * relative (m+1) (m-(hits w).card)) / ((m:ℝ)+2)^n := by
  classical
  rw [weighted_hits m n (fun j => (1/2 : ℝ)^(m-j) * relative (m+1) (m-j))]
  unfold success
  push_cast
  rw [show (↑m+1+1 : ℝ) = ↑m+2 by ring, ← div_div, Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by simpa using hj
  have H := mass_factor (k := m+1) (r := m-j) (by omega)
  have hc : m+1-(m-j) = j+1 := by omega
  have hs : m+1-1=m := by omega
  rw [onto_eq]
  unfold mass baseline at H
  rw [hc, hs, Nat.choose_symm hj'] at H
  rw [div_eq_mul_inv] at H ⊢
  push_cast
  rw [mul_assoc, H]
  rw [one_div, inv_pow, div_eq_mul_inv]
  ring

lemma half_words (m n : ℕ) :
    momentSumHalfMoment (m+1) n = (∑ w : Fin n → Fin m ⊕ Fin 2,
      (1/2 : ℝ)^(m-(hits w).card)) / ((m:ℝ)+2)^n := by
  classical
  rw [moment_identity, Finset.sum_div]
  unfold momentSumHalfMoment
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, show (↑m+1+1 : ℝ)=↑m+2 by ring]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ m := by simpa using hj
  push_cast
  rw [Nat.cast_sub hj', mul_div_assoc, ← div_pow]
  congr 2
  have hm : (↑m + 2 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma cast_choose_pair (r : ℕ) : (2:ℝ) * (r.choose 2 : ℝ) = (r:ℝ) * ((r:ℝ)-1) := by
  cases r with
  | zero => norm_num
  | succ r => rw [Nat.cast_choose_two]; ring

lemma finite_bound (k n : ℕ) (hk : 2 ≤ k) :
    0 ≤ momentSumHalfMoment k n - success k n ∧
      momentSumHalfMoment k n - success k n ≤ momentSumError k n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k=m+1 := ⟨k-1, by omega⟩
  have hm : 1 ≤ m := by omega
  let den : ℝ := ((m:ℝ)+2)^n
  have hden : 0 < den := by dsimp [den]; positivity
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  rw [half_words, success_words, ← sub_div, ← sum_sub_distrib]
  change 0 ≤ _ / den ∧ _ / den ≤ momentSumError (m+1) n
  have point (r : ℕ) : 0 ≤ (1/2 : ℝ)^r - (1/2 : ℝ)^r * relative (m+1) r ∧
      (1/2 : ℝ)^r - (1/2 : ℝ)^r * relative (m+1) r ≤ (2/(m:ℝ))*(r.choose 2 : ℝ) := by
    obtain ⟨p, hp⟩ : ∃ p : ℕ, m=p+1 := ⟨m-1, by omega⟩
    have h := relative_bound p r
    have e : (p+2 : ℕ)=m+1 := by omega
    have e' : (↑p+2-1:ℝ)=m := by rw [hp]; push_cast; ring
    rw [e, deficit, e'] at h
    have hh : (1/2 : ℝ)^r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [← mul_one_sub]
    refine ⟨mul_nonneg (by positivity) h.1, ?_⟩
    calc
      _ ≤ 1*(1-relative (m+1) r) := mul_le_mul_of_nonneg_right hh h.1
      _ ≤ _ := by
        rw [one_mul, ← mul_div_right_comm, cast_choose_pair]
        exact h.2
  constructor
  · exact div_nonneg (sum_nonneg fun w _ => (point (m-(hits w).card)).1) hden.le
  · refine (div_le_div_of_nonneg_right (sum_le_sum fun w _ => (point (m-(hits w).card)).2) hden.le).trans ?_
    rw [← mul_sum, avoid_moment]
    unfold momentSumError den
    cases m with
    | zero => omega
    | succ m =>
      have hcast : (↑(m+1):ℝ) = ↑m+1 := by push_cast; rfl
      have H : ((m+1).choose 2 : ℝ) = ((m:ℝ)+1)*m/2 := by rw [Nat.cast_choose_two]; push_cast; ring
      rw [H, hcast, show m+1+1-2=m by omega]
      by_cases hm0 : m = 0
      · subst m
        norm_num
      have E : m+1-2+2 = m+1 := by omega
      rw [E]
      push_cast
      rw [show 1-2/(↑m+1+1+1:ℝ) = (↑m+1)/(↑m+1+2) by field_simp <;> ring, div_pow]
      have D : (2/(↑m+1:ℝ))*((↑m+1)*↑m/2)=↑m := by field_simp <;> ring
      rw [← mul_assoc, D, mul_div_assoc]

end PEqualNP.Outside.L_lib_2047

open Filter PEqualNP.Outside.L_lib_2047
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_lib_2047 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  let success := fun (k n : Nat) =>
    let V := Fin k
    let words := fun j : Nat =>
      ((Finset.univ : Finset (Fin n → Fin (j+2))).filter
        (fun s => ∀ h : Fin j, ∃ i, (s i).val = h.val)).card
    let onto := fun j : Nat =>
      ((Finset.univ : Finset (V → Fin (j+1))).filter
        (fun s => Function.Surjective s)).card
    (((Finset.range k).sum (fun j => words j * onto j) : Nat) : ℝ) /
      ((Nat.factorial k : ℝ) * ((k : ℝ)+1)^n)
  let halfMoment := fun (k n : Nat) => (Finset.range k).sum (fun j =>
    (Nat.choose (k-1) j : ℝ) * (-(1/2 : ℝ))^j *
      (1-(j : ℝ)/((k : ℝ)+1))^n)
  (∀ k n : Nat, 2 ≤ k →
    0 ≤ halfMoment k n - success k n ∧
    halfMoment k n - success k n ≤
      (k-2 : Nat) * (1-2/((k : ℝ)+1))^n) ∧
  ∀ c : ℝ, Filter.Tendsto (fun k : Nat =>
      success k ⌊((k : ℝ)+1)*(Real.log (k : ℝ)+c)⌋₊)
    Filter.atTop (nhds (Real.exp (-(Real.exp (-c))/2))) := by
  change (∀ k n : ℕ, 2 ≤ k → 0 ≤ momentSumHalfMoment k n - success k n ∧
    momentSumHalfMoment k n - success k n ≤ momentSumError k n) ∧
    ∀ c : ℝ, Tendsto (fun k : ℕ => success k ⌊((k : ℝ)+1)*(Real.log (k : ℝ)+c)⌋₊)
      atTop (nhds (Real.exp (-(Real.exp (-c))/2)))
  refine ⟨finite_bound, ?_⟩
  intro c
  exact tendstoMomentSumSuccess success (fun k => ⌊((k : ℝ)+1)*(Real.log (k : ℝ)+c)⌋₊) c
    (Real.exp (1-c)) (Real.exp_pos _).le (windowAtom_tendsto c)
    (Filter.Eventually.of_forall fun k j hj => windowAtom_le c hj) finite_bound
