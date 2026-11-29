import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PEqualNP.Outside.L_pcx_484_aux

open scoped BigOperators

noncomputable def cfilter {α : Type*} (q : α → Prop) (s : Finset α) : Finset α :=
  @Finset.filter α q (fun x => Classical.propDecidable (q x)) s

lemma mem_cfilter {α : Type*} {q : α → Prop} {s : Finset α} {x : α} :
    x ∈ cfilter q s ↔ x ∈ s ∧ q x := by
  unfold cfilter
  exact @Finset.mem_filter α q (fun y => Classical.propDecidable (q y)) s x

lemma cfilter_subset {α : Type*} (q : α → Prop) (s : Finset α) :
    cfilter q s ⊆ s := by
  unfold cfilter
  exact @Finset.filter_subset α q (fun y => Classical.propDecidable (q y)) s

lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    s.sum f / c = s.sum (fun x => f x / c) := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

lemma jensen_log_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 < f x) :
    s.sum (fun x => Real.log (f x)) ≤
      (s.card : ℝ) * Real.log (s.sum f / (s.card : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hs
  have hsum_pos : 0 < s.sum f := Finset.sum_pos hf hs
  set avg : ℝ := s.sum f / (s.card : ℝ)
  have havg_pos : 0 < avg := div_pos hsum_pos hcard_pos
  have h1 : s.sum (fun x => Real.log (f x / avg)) ≤ s.sum (fun x => f x / avg - 1) := by
    apply Finset.sum_le_sum
    intro x hx
    exact Real.log_le_sub_one_of_pos (div_pos (hf x hx) havg_pos)
  have h2 : s.sum (fun x => Real.log (f x / avg)) =
      s.sum (fun x => Real.log (f x)) - (s.card : ℝ) * Real.log avg := by
    have heq : ∀ x ∈ s, Real.log (f x / avg) = Real.log (f x) - Real.log avg := by
      intro x hx
      exact Real.log_div (ne_of_gt (hf x hx)) (ne_of_gt havg_pos)
    rw [Finset.sum_congr rfl heq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have h3 : s.sum (fun x => f x / avg - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← sum_div_eq, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdiv : s.sum f / avg = (s.card : ℝ) := by
      simp only [avg]
      field_simp [ne_of_gt hcard_pos, ne_of_gt hsum_pos]
    linarith
  linarith

def availSet {n : Nat} (τ σ : Equiv.Perm (Fin n)) (k : Nat) : Finset (Fin n) :=
  Finset.univ \ (Finset.univ.filter (fun s : Fin n => s.val < k)).image (fun s => σ (τ s))

noncomputable def tailQ {n : Nat} (A : Fin n → Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (k : Nat) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : Fin n => k ≤ t.val),
    A (τ t) (σ (τ t)) / (availSet τ σ t.val).sum (fun j => A (τ t) j)

def agreeSet {n : Nat} (τ : Equiv.Perm (Fin n)) (k : Nat)
    (σ0 : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun σ => ∀ s : Fin n, s.val < k → σ (τ s) = σ0 (τ s))

lemma availSet_pos {n : Nat} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, 0 < A i j)
    (τ σ : Equiv.Perm (Fin n)) (t : Fin n) :
    0 < (availSet τ σ t.val).sum (fun j => A (τ t) j) := by
  apply Finset.sum_pos
  · intro j _
    exact hA (τ t) j
  · refine ⟨σ (τ t), ?_⟩
    simp only [availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_filter]
    rintro ⟨s, hlt, heq⟩
    have hs : s = t := τ.injective (σ.injective heq)
    subst hs
    exact lt_irrefl _ hlt

lemma sum_agree_tailQ {n : Nat} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, 0 < A i j)
    (τ : Equiv.Perm (Fin n)) :
    ∀ m : Nat, m ≤ n → ∀ σ0 : Equiv.Perm (Fin n),
      (agreeSet τ (n - m) σ0).sum (tailQ A τ (n - m)) = 1 := by
  intro m
  induction m with
  | zero =>
    intro _ σ0
    have hsing : agreeSet τ (n - 0) σ0 = {σ0} := by
      ext σ
      simp only [agreeSet, Nat.sub_zero, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · intro h
        apply Equiv.ext
        intro x
        have h1 := h (τ.symm x) (τ.symm x).isLt
        simpa using h1
      · rintro rfl s _
        rfl
    have htail : tailQ A τ (n - 0) σ0 = 1 := by
      unfold tailQ
      have hemp : Finset.univ.filter (fun t : Fin n => n - 0 ≤ t.val) = ∅ := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := t.isLt
        omega
      rw [hemp, Finset.prod_empty]
    rw [hsing, Finset.sum_singleton, htail]
  | succ m ih =>
    intro hm σ0
    set k := n - (m + 1)
    have hk_lt : k < n := by omega
    have hk1 : k + 1 = n - m := by omega
    set t0 : Fin n := ⟨k, hk_lt⟩
    set Av0 := availSet τ σ0 k
    have hAv0_pos : 0 < Av0.sum (fun j => A (τ t0) j) := availSet_pos A hA τ σ0 t0
    have hmaps : ∀ σ ∈ agreeSet τ k σ0, σ (τ t0) ∈ Av0 := by
      intro σ hσ
      simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [Av0, availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_filter]
      rintro ⟨s, hlt, heq⟩
      have heq' : σ (τ s) = σ (τ t0) := (hσ s hlt).trans heq
      have hs : s = t0 := τ.injective (σ.injective heq')
      subst hs
      exact lt_irrefl _ hlt
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ j ∈ Av0,
        ((agreeSet τ k σ0).filter (fun σ => σ (τ t0) = j)).sum (tailQ A τ k) =
          A (τ t0) j / Av0.sum (fun j' => A (τ t0) j') := by
      intro j hj
      set σj : Equiv.Perm (Fin n) := Equiv.swap j (σ0 (τ t0)) * σ0
      have hσj_mem : σj ∈ agreeSet τ k σ0 := by
        simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        intro s hlt
        simp only [σj, Equiv.Perm.mul_apply]
        have hne1 : σ0 (τ s) ≠ j := by
          intro heq
          simp only [Av0, availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter] at hj
          exact hj ⟨s, hlt, heq⟩
        have hne2 : σ0 (τ s) ≠ σ0 (τ t0) := by
          intro heq
          have hs : s = t0 := τ.injective (σ0.injective heq)
          subst hs
          exact lt_irrefl _ hlt
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hσj_t0 : σj (τ t0) = j := by
        simp [σj, Equiv.Perm.mul_apply]
      have ht0v : t0.val = k := rfl
      have hfib_eq : (agreeSet τ k σ0).filter (fun σ => σ (τ t0) = j) = agreeSet τ (n - m) σj := by
        ext σ
        simp only [agreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hag, ht0⟩ s hs
          by_cases hlt : s.val < k
          · have h1 := hag s hlt
            have h2 := (Finset.mem_filter.mp hσj_mem).2 s hlt
            exact h1.trans h2.symm
          · have hseq : s = t0 := Fin.ext (by omega)
            subst hseq
            exact ht0.trans hσj_t0.symm
        · intro hag
          constructor
          · intro s hlt
            have h1 := hag s (by omega)
            have h2 := (Finset.mem_filter.mp hσj_mem).2 s hlt
            exact h1.trans h2
          · have h1 := hag t0 (by omega)
            exact h1.trans hσj_t0
      rw [hfib_eq]
      have hfactor : ∀ σ ∈ agreeSet τ (n - m) σj,
          tailQ A τ k σ =
            (A (τ t0) j / Av0.sum (fun j' => A (τ t0) j')) * tailQ A τ (n - m) σ := by
        intro σ hσ
        have hσk : σ ∈ agreeSet τ k σ0 := by
          have hmem : σ ∈ (agreeSet τ k σ0).filter (fun σ => σ (τ t0) = j) := hfib_eq.symm ▸ hσ
          exact (Finset.mem_filter.mp hmem).1
        have hσt0 : σ (τ t0) = j := by
          have hmem : σ ∈ (agreeSet τ k σ0).filter (fun σ => σ (τ t0) = j) := hfib_eq.symm ▸ hσ
          exact (Finset.mem_filter.mp hmem).2
        have hAv_eq : availSet τ σ k = Av0 := by
          ext y
          simp only [Av0, availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter]
          have hag := (Finset.mem_filter.mp hσk).2
          constructor
          · intro h ⟨s, hlt, heq⟩
            exact h ⟨s, hlt, (hag s hlt).trans heq⟩
          · intro h ⟨s, hlt, heq⟩
            exact h ⟨s, hlt, (hag s hlt).symm.trans heq⟩
        have hset_eq : Finset.univ.filter (fun t : Fin n => k ≤ t.val) =
            insert t0 (Finset.univ.filter (fun t : Fin n => n - m ≤ t.val)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            by_cases heq : t.val = k
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr (by omega)
          · rintro (rfl | hle)
            · exact Nat.le_refl _
            · omega
        have hnt0 : t0 ∉ Finset.univ.filter (fun t : Fin n => n - m ≤ t.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          omega
        unfold tailQ
        rw [hset_eq, Finset.prod_insert hnt0, hσt0, hAv_eq]
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, ih (by omega) σj, mul_one]
    rw [Finset.sum_congr rfl hfib, ← sum_div_eq, div_self (ne_of_gt hAv0_pos)]

lemma prod_shift_16_le (n : Nat) :
    (∏ r ∈ Finset.range n, (r + 16)) ≤ n.factorial * (n + 15) ^ 15 := by
  have h1 : (15 : Nat).factorial * (∏ r ∈ Finset.range n, (r + 16)) = (n + 15).factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← Nat.mul_assoc, ih]
      have heq : n + 1 + 15 = (n + 15) + 1 := by omega
      conv_rhs => rw [heq, Nat.factorial_succ]
      ring
  have h2 : ∀ k : Nat, (n + k).factorial ≤ n.factorial * (n + k) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : n + (k + 1) = (n + k) + 1 := by omega
      rw [heq, Nat.factorial_succ]
      calc
        (n + k + 1) * (n + k).factorial
          ≤ (n + k + 1) * (n.factorial * (n + k) ^ k) := Nat.mul_le_mul_left _ ih
        _ ≤ (n + k + 1) * (n.factorial * (n + k + 1) ^ k) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
        _ = n.factorial * (n + k + 1) ^ (k + 1) := by rw [Nat.pow_succ]; ring
  have h3 : 1 ≤ (15 : Nat).factorial := Nat.factorial_pos 15
  calc
    ∏ r ∈ Finset.range n, (r + 16)
      ≤ (15 : Nat).factorial * ∏ r ∈ Finset.range n, (r + 16) := Nat.le_mul_of_pos_left _ h3
    _ = (n + 15).factorial := h1
    _ ≤ n.factorial * (n + 15) ^ 15 := h2 15

lemma card_perm_symm_eq {n : Nat} (i k : Fin n) :
    n * ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).card =
      n.factorial := by
  have heq : ∀ k' : Fin n,
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k')).card =
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).card := by
    intro k'
    apply Finset.card_bij (fun τ _ => τ * Equiv.swap k' k)
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
      simp only [Equiv.Perm.inv_def, hτ, Equiv.symm_swap, Equiv.swap_apply_left]
    · intro τ1 _ τ2 _ h
      exact mul_right_cancel h
    · intro τ hτ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * Equiv.swap k' k, ?_, by simp [mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
      simp only [Equiv.Perm.inv_def, hτ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hsum : (Finset.univ : Finset (Fin n)).sum
        (fun k' => ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k')).card) =
      n.factorial := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun τ : Equiv.Perm (Fin n) => τ.symm i)
      (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_congr rfl (fun k' _ => heq k'), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum
  exact hsum

lemma card_perm_symm_two {n : Nat} {i y k : Fin n} (hyi : y ≠ i) :
    (n - 1) * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).filter
      (fun τ => k.val ≤ (τ.symm y).val)).card =
      (n - 1 - k.val) *
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).card := by
  set Tk := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)
  set E := (Finset.univ : Finset (Fin n)).erase k
  have hmaps : ∀ τ ∈ Tk, τ.symm y ∈ E := by
    intro τ hτ
    simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    simp only [E, Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    exact hyi (τ.symm.injective (heq.trans hτ.symm))
  have hconst : ∀ t1 ∈ E, ∀ t2 ∈ E,
      (Tk.filter (fun τ => τ.symm y = t1)).card = (Tk.filter (fun τ => τ.symm y = t2)).card := by
    intro t1 ht1 t2 ht2
    have h1ne : k ≠ t1 := (Finset.mem_erase.mp ht1).1.symm
    have h2ne : k ≠ t2 := (Finset.mem_erase.mp ht2).1.symm
    apply Finset.card_bij (fun τ _ => τ * Equiv.swap t1 t2)
    · intro τ hτ
      simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      constructor
      · rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
        simp only [Equiv.Perm.inv_def, hτ.1, Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne h1ne h2ne
      · rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
        simp only [Equiv.Perm.inv_def, hτ.2, Equiv.symm_swap, Equiv.swap_apply_left]
    · intro τ1 _ τ2 _ h
      exact mul_right_cancel h
    · intro τ hτ
      simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨τ * Equiv.swap t1 t2, ?_, by simp [mul_assoc]⟩
      simp only [Tk, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
        simp only [Equiv.Perm.inv_def, hτ.1, Equiv.symm_swap]
        exact Equiv.swap_apply_of_ne_of_ne h1ne h2ne
      · rw [← Equiv.Perm.inv_def, mul_inv_rev, Equiv.Perm.mul_apply]
        simp only [Equiv.Perm.inv_def, hτ.2, Equiv.symm_swap, Equiv.swap_apply_right]
  have hEcard : E.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hEne : E.Nonempty := by
    by_cases hiy : i = k
    · subst hiy
      exact ⟨y, Finset.mem_erase.mpr ⟨hyi, Finset.mem_univ y⟩⟩
    · exact ⟨i, Finset.mem_erase.mpr ⟨hiy, Finset.mem_univ i⟩⟩
  rcases hEne with ⟨t0, ht0⟩
  set C := (Tk.filter (fun τ => τ.symm y = t0)).card
  have hTk_eq : Tk.card = (n - 1) * C := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps,
      Finset.sum_congr rfl (fun t ht => hconst t ht t0 ht0),
      Finset.sum_const, smul_eq_mul, hEcard]
  set Egt := E.filter (fun t : Fin n => k.val ≤ t.val)
  have hEgt_card : Egt.card = n - 1 - k.val := by
    have hbij : Egt.card = (Finset.univ : Finset (Fin (n - 1 - k.val))).card := by
      symm
      apply Finset.card_bij (fun x _ => (⟨k.val + 1 + x.val, by omega⟩ : Fin n))
      · intro x _
        simp only [Egt, E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega, by omega⟩
      · intro x1 _ x2 _ heq
        have hv := congrArg (Fin.val : Fin n → Nat) heq
        dsimp only at hv
        exact Fin.ext (by omega)
      · intro t ht
        simp only [Egt, E, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at ht
        have hne : t.val ≠ k.val := fun heq => ht.1 (Fin.ext heq)
        have htlt := t.isLt
        refine ⟨⟨t.val - k.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hmaps2 : ∀ τ ∈ Tk.filter (fun τ => k.val ≤ (τ.symm y).val), τ.symm y ∈ Egt := by
    intro τ hτ
    simp only [Finset.mem_filter] at hτ
    exact Finset.mem_filter.mpr ⟨hmaps τ hτ.1, hτ.2⟩
  have hsub_eq : (Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card = (n - 1 - k.val) * C := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    have hinner : ∀ t ∈ Egt,
        ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).filter (fun τ => τ.symm y = t)).card = C := by
      intro t ht
      have htE : t ∈ E := (Finset.mem_filter.mp ht).1
      have htk : k.val ≤ t.val := (Finset.mem_filter.mp ht).2
      have hfeq : (Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).filter (fun τ => τ.symm y = t) =
          Tk.filter (fun τ => τ.symm y = t) := by
        ext τ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.symm ▸ htk⟩, h2⟩
      rw [hfeq]
      exact hconst t htE t0 ht0
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hEgt_card]
  rw [hsub_eq, hTk_eq]
  ring

lemma permanent_bound {n : Nat} (hn : 2 ≤ n) (M : Finset (Fin n × Fin n))
    (hM : 2 * M.card ≤ n ^ 2) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1)) ≤
      (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n) := by
  let A : Fin n → Fin n → ℝ := fun i j => if (i, j) ∈ M then 16 else 1
  have hA_ge1 : ∀ i j, (1 : ℝ) ≤ A i j := by
    intro i j
    by_cases h : (i, j) ∈ M <;> simp [A, h]
  have hA_le16 : ∀ i j, A i j ≤ 16 := by
    intro i j
    by_cases h : (i, j) ∈ M <;> simp [A, h]
  have hA_pos : ∀ i j, (0 : ℝ) < A i j := fun i j => lt_of_lt_of_le (by norm_num) (hA_ge1 i j)
  let wt : Equiv.Perm (Fin n) → ℝ := fun σ => ∏ i : Fin n, A i (σ i)
  have hwt_pos : ∀ σ, 0 < wt σ := fun σ => Finset.prod_pos (fun i _ => hA_pos i (σ i))
  set perA : ℝ := ∑ σ : Equiv.Perm (Fin n), wt σ
  have hper_pos : 0 < perA :=
    Finset.sum_pos (fun σ _ => hwt_pos σ) ⟨1, Finset.mem_univ _⟩
  let R : Fin n → ℝ := fun i => ∑ j : Fin n, A i j
  let μ : Fin n → ℝ := fun i => R i / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hμ_ge1 : ∀ i, 1 ≤ μ i := by
    intro i
    have hR : (n : ℝ) ≤ R i := by
      calc
        (n : ℝ) = ∑ _j : Fin n, (1 : ℝ) := by simp
        _ ≤ ∑ j : Fin n, A i j := Finset.sum_le_sum (fun j _ => hA_ge1 i j)
    exact (one_le_div hn_pos).mpr hR
  have hμ_pos : ∀ i, 0 < μ i := fun i => lt_of_lt_of_le (by norm_num) (hμ_ge1 i)
  have hlog_per_le : ∀ τ : Equiv.Perm (Fin n),
      Real.log perA ≤
        ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) := by
    intro τ
    have hq_sum : ∑ σ : Equiv.Perm (Fin n), tailQ A τ 0 σ = 1 := by
      have h1 := sum_agree_tailQ A hA_pos τ n (Nat.le_refl n) 1
      have hsub : n - n = 0 := Nat.sub_self n
      rw [hsub] at h1
      have hag : agreeSet τ 0 1 = Finset.univ := by
        ext σ
        simp [agreeSet]
      rw [hag] at h1
      exact h1
    have hq_pos : ∀ σ, 0 < tailQ A τ 0 σ := by
      intro σ
      unfold tailQ
      apply Finset.prod_pos
      intro t _
      exact div_pos (hA_pos (τ t) (σ (τ t))) (availSet_pos A hA_pos τ σ t)
    have hgibbs : ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          Real.log (tailQ A τ 0 σ / (wt σ / perA)) ≤ 0 := by
      calc
        ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) * Real.log (tailQ A τ 0 σ / (wt σ / perA))
          ≤ ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) * (tailQ A τ 0 σ / (wt σ / perA) - 1) := by
            apply Finset.sum_le_sum
            intro σ _
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (hq_pos σ) (div_pos (hwt_pos σ) hper_pos)))
              (le_of_lt (div_pos (hwt_pos σ) hper_pos))
        _ = ∑ σ : Equiv.Perm (Fin n), (tailQ A τ 0 σ - wt σ / perA) := by
            apply Finset.sum_congr rfl
            intro σ _
            have hne : wt σ / perA ≠ 0 := ne_of_gt (div_pos (hwt_pos σ) hper_pos)
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hne]
        _ = (∑ σ : Equiv.Perm (Fin n), tailQ A τ 0 σ) -
              (∑ σ : Equiv.Perm (Fin n), wt σ / perA) := by rw [Finset.sum_sub_distrib]
        _ = 1 - 1 := by
            rw [hq_sum, ← sum_div_eq, div_self (ne_of_gt hper_pos)]
        _ = 0 := sub_self 1
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        Real.log (tailQ A τ 0 σ / (wt σ / perA)) =
          Real.log perA - ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) := by
      intro σ
      have hfilt : Finset.univ.filter (fun t : Fin n => 0 ≤ t.val) = Finset.univ := by
        ext t; simp
      have hq_eq : tailQ A τ 0 σ =
          wt σ / ∏ t : Fin n, (availSet τ σ t.val).sum (fun j => A (τ t) j) := by
        unfold tailQ
        rw [hfilt, Finset.prod_div_distrib]
        congr 1
        unfold wt
        exact Fintype.prod_equiv τ (fun t => A (τ t) (σ (τ t))) (fun i => A i (σ i)) (fun _ => rfl)
      have hprod_pos : 0 < ∏ t : Fin n, (availSet τ σ t.val).sum (fun j => A (τ t) j) :=
        Finset.prod_pos (fun t _ => availSet_pos A hA_pos τ σ t)
      have hratio : tailQ A τ 0 σ / (wt σ / perA) =
          perA / ∏ t : Fin n, (availSet τ σ t.val).sum (fun j => A (τ t) j) := by
        rw [hq_eq]
        have hwne : wt σ ≠ 0 := ne_of_gt (hwt_pos σ)
        have hpne : perA ≠ 0 := ne_of_gt hper_pos
        have hprne : (∏ t : Fin n, (availSet τ σ t.val).sum (fun j => A (τ t) j)) ≠ 0 :=
          ne_of_gt hprod_pos
        field_simp [hwne, hpne, hprne]
      rw [hratio, Real.log_div (ne_of_gt hper_pos) (ne_of_gt hprod_pos),
        Real.log_prod (fun t _ => ne_of_gt (availSet_pos A hA_pos τ σ t))]
    have hrew : ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          Real.log (tailQ A τ 0 σ / (wt σ / perA)) =
        Real.log perA - ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) := by
      have h1 : ∀ σ : Equiv.Perm (Fin n),
          (wt σ / perA) * Real.log (tailQ A τ 0 σ / (wt σ / perA)) =
            (wt σ / perA) * Real.log perA -
            (wt σ / perA) * ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) := by
        intro σ
        rw [hterm σ, mul_sub]
      rw [Finset.sum_congr rfl (fun σ _ => h1 σ), Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← sum_div_eq, div_self (ne_of_gt hper_pos), one_mul]
    linarith
  have hrow_avg : ∀ (σ : Equiv.Perm (Fin n)) (i : Fin n),
      ∑ τ : Equiv.Perm (Fin n), Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) ≤
        (n.factorial : ℝ) * (Real.log (μ i) +
          (1 / (n : ℝ)) * Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) := by
    intro σ i
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : Equiv.Perm (Fin n) => τ.symm i)
      (fun _ _ => Finset.mem_univ _)]
    have hk_bound : ∀ k : Fin n,
        ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).sum
          (fun τ => Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j))) ≤
        (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).card : ℝ) *
          Real.log (((n - k.val + 15 : Nat) : ℝ) * μ i) := by
      intro k
      set Tk := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)
      have hTk_card : (n : ℝ) * (Tk.card : ℝ) = (n.factorial : ℝ) := by
        exact_mod_cast card_perm_symm_eq i k
      have hTk_ne : Tk.Nonempty := by
        have hpos : 0 < Tk.card := by
          have := card_perm_symm_eq i k
          have hf := Nat.factorial_pos n
          by_contra h0
          have hz : Tk.card = 0 := by omega
          rw [hz, Nat.mul_zero] at this
          omega
        exact Finset.card_pos.mp hpos
      have hTk_pos : (0 : ℝ) < (Tk.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hTk_ne
      have hjens := jensen_log_sum Tk
        (fun τ => (availSet τ σ (τ.symm i).val).sum (fun j => A i j)) hTk_ne
        (fun τ _ => by
          have := availSet_pos A hA_pos τ σ (τ.symm i)
          simpa using this)
      have hL_rew : ∀ τ ∈ Tk,
          (availSet τ σ (τ.symm i).val).sum (fun j => A i j) =
            (Finset.univ.filter (fun y : Fin n => k.val ≤ (τ.symm y).val)).sum
              (fun y => A i (σ y)) := by
        intro τ hτ
        have hkτ : τ.symm i = k := (Finset.mem_filter.mp hτ).2
        rw [hkτ]
        have hAv_eq : availSet τ σ k.val =
            (Finset.univ.filter (fun y : Fin n => k.val ≤ (τ.symm y).val)).image σ := by
          ext j
          simp only [availSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_filter]
          constructor
          · intro hnot
            refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
            by_contra hlt
            push Not at hlt
            apply hnot
            refine ⟨τ.symm (σ.symm j), hlt, ?_⟩
            simp
          · rintro ⟨y, hge, rfl⟩ ⟨s, hlt, heq⟩
            have hs : s = τ.symm y := by
              have h1 := σ.injective heq
              rw [← h1]
              simp
            subst hs
            omega
        rw [hAv_eq, Finset.sum_image (fun x _ y _ h => σ.injective h)]
      have hsum_L : Tk.sum (fun τ => (availSet τ σ (τ.symm i).val).sum (fun j => A i j)) =
          (Tk.card : ℝ) * A i (σ i) +
            (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (Tk.card : ℝ) * (R i - A i (σ i)) := by
        rw [Finset.sum_congr rfl hL_rew]
        have hswap : Tk.sum (fun τ => (Finset.univ.filter (fun y : Fin n => k.val ≤ (τ.symm y).val)).sum
              (fun y => A i (σ y))) =
            (Finset.univ : Finset (Fin n)).sum (fun y =>
              ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card : ℝ) * A i (σ y)) := by
          have h1 : ∀ τ ∈ Tk,
              (Finset.univ.filter (fun y : Fin n => k.val ≤ (τ.symm y).val)).sum (fun y => A i (σ y)) =
                (Finset.univ : Finset (Fin n)).sum
                  (fun y => if k.val ≤ (τ.symm y).val then A i (σ y) else 0) :=
            fun _ _ => Finset.sum_filter _ _
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi_term : ((Tk.filter (fun τ => k.val ≤ (τ.symm i).val)).card : ℝ) * A i (σ i) =
            (Tk.card : ℝ) * A i (σ i) := by
          have hf : Tk.filter (fun τ => k.val ≤ (τ.symm i).val) = Tk := by
            ext τ
            simp only [Finset.mem_filter]
            constructor
            · exact fun h => h.1
            · intro h
              refine ⟨h, ?_⟩
              have hkτ : τ.symm i = k := (Finset.mem_filter.mp h).2
              rw [hkτ]
          rw [hf]
        have hother : ((Finset.univ : Finset (Fin n)).erase i).sum (fun y =>
              ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card : ℝ) * A i (σ y)) =
            (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (Tk.card : ℝ) *
              (R i - A i (σ i)) := by
          have heach : ∀ y ∈ (Finset.univ : Finset (Fin n)).erase i,
              ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card : ℝ) * A i (σ y) =
                ((((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (Tk.card : ℝ)) * A i (σ y) := by
            intro y hy
            have hyi : y ≠ i := (Finset.mem_erase.mp hy).1
            have hnat : (n - 1) * (Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card =
                (n - 1 - k.val) * Tk.card := card_perm_symm_two hyi
            have hreal : ((n - 1 : Nat) : ℝ) *
                ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card : ℝ) =
                ((n - 1 - k.val : Nat) : ℝ) * (Tk.card : ℝ) := by exact_mod_cast hnat
            have hdiv : ((Tk.filter (fun τ => k.val ≤ (τ.symm y).val)).card : ℝ) =
                (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (Tk.card : ℝ) := by
              rw [div_mul_eq_mul_div]
              exact eq_div_of_mul_eq (ne_of_gt hn1_pos) (by linarith)
            rw [hdiv]
          rw [Finset.sum_congr rfl heach, ← Finset.mul_sum]
          congr 1
          have hRσ : R i = (Finset.univ : Finset (Fin n)).sum (fun y => A i (σ y)) :=
            (Fintype.sum_equiv σ (fun y => A i (σ y)) (fun j => A i j) (fun _ => rfl)).symm
          rw [hRσ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        rw [hi_term, hother]
      have havg_le : Tk.sum (fun τ => (availSet τ σ (τ.symm i).val).sum (fun j => A i j)) /
            (Tk.card : ℝ) ≤ ((n - k.val + 15 : Nat) : ℝ) * μ i := by
        rw [hsum_L]
        have hsimp : ((Tk.card : ℝ) * A i (σ i) +
              (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (Tk.card : ℝ) *
                (R i - A i (σ i))) / (Tk.card : ℝ) =
            A i (σ i) + (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) * (R i - A i (σ i)) := by
          have hne : (Tk.card : ℝ) ≠ 0 := ne_of_gt hTk_pos
          field_simp [hne]
        rw [hsimp]
        have hRμ : R i = (n : ℝ) * μ i := by
          simp only [μ]
          field_simp [ne_of_gt hn_pos]
        have hklt := k.isLt
        have hcast1 : ((n - 1 : Nat) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        have hcast2 : ((n - 1 - k.val : Nat) : ℝ) = (n : ℝ) - 1 - (k.val : ℝ) := by
          rw [Nat.cast_sub (by omega : k.val ≤ n - 1), hcast1]
        have hcast3 : ((n - k.val + 15 : Nat) : ℝ) = (n : ℝ) - (k.val : ℝ) + 15 := by
          rw [Nat.cast_add, Nat.cast_sub (by omega : k.val ≤ n)]; norm_num
        have hident : A i (σ i) + (((n - 1 - k.val : Nat) : ℝ) / ((n - 1 : Nat) : ℝ)) *
              (R i - A i (σ i)) =
            ((n : ℝ) - (k.val : ℝ)) * μ i +
              ((k.val : ℝ) / ((n - 1 : Nat) : ℝ)) * (A i (σ i) - μ i) := by
          rw [hRμ, hcast2]
          have hne : ((n - 1 : Nat) : ℝ) ≠ 0 := ne_of_gt hn1_pos
          field_simp [hne]
          rw [hcast1]
          ring
        rw [hident, hcast3]
        have hk_le : (k.val : ℝ) / ((n - 1 : Nat) : ℝ) ≤ 1 := by
          rw [div_le_one hn1_pos]
          have : k.val ≤ n - 1 := by omega
          exact_mod_cast this
        have hk_nn : 0 ≤ (k.val : ℝ) / ((n - 1 : Nat) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (le_of_lt hn1_pos)
        have hdiff_le : A i (σ i) - μ i ≤ 15 * μ i := by
          have := hA_le16 i (σ i)
          have := hμ_ge1 i
          linarith
        have hbound : ((k.val : ℝ) / ((n - 1 : Nat) : ℝ)) * (A i (σ i) - μ i) ≤ 15 * μ i := by
          calc
            ((k.val : ℝ) / ((n - 1 : Nat) : ℝ)) * (A i (σ i) - μ i)
              ≤ ((k.val : ℝ) / ((n - 1 : Nat) : ℝ)) * (15 * μ i) :=
                mul_le_mul_of_nonneg_left hdiff_le hk_nn
            _ ≤ 1 * (15 * μ i) :=
                mul_le_mul_of_nonneg_right hk_le (by linarith [hμ_pos i])
            _ = 15 * μ i := one_mul _
        linarith
      have havg_pos : 0 < Tk.sum (fun τ => (availSet τ σ (τ.symm i).val).sum (fun j => A i j)) /
          (Tk.card : ℝ) := by
        apply div_pos _ hTk_pos
        exact Finset.sum_pos (fun τ _ => by simpa using availSet_pos A hA_pos τ σ (τ.symm i)) hTk_ne
      have hrhs_pos : 0 < ((n - k.val + 15 : Nat) : ℝ) * μ i :=
        mul_pos (by exact_mod_cast (by omega : 0 < n - k.val + 15)) (hμ_pos i)
      exact le_trans hjens (mul_le_mul_of_nonneg_left
        ((Real.log_le_log_iff havg_pos hrhs_pos).mpr havg_le) (le_of_lt hTk_pos))
    calc
      ∑ k : Fin n, ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun τ => τ.symm i = k)).sum
            (fun τ => Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)))
        ≤ ∑ k : Fin n, (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun τ => τ.symm i = k)).card : ℝ) * Real.log (((n - k.val + 15 : Nat) : ℝ) * μ i) :=
          Finset.sum_le_sum (fun k _ => hk_bound k)
      _ = ((n.factorial : ℝ) / (n : ℝ)) *
            ∑ k : Fin n, Real.log (((n - k.val + 15 : Nat) : ℝ) * μ i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          have hTk : (n : ℝ) * (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun τ => τ.symm i = k)).card : ℝ) = (n.factorial : ℝ) := by
            exact_mod_cast card_perm_symm_eq i k
          have hdiv : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
              (fun τ => τ.symm i = k)).card : ℝ) = (n.factorial : ℝ) / (n : ℝ) :=
            eq_div_of_mul_eq (ne_of_gt hn_pos) (by linarith)
          rw [hdiv]
      _ = (n.factorial : ℝ) * (Real.log (μ i) +
            (1 / (n : ℝ)) * Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) := by
          have hsplit : ∑ k : Fin n, Real.log (((n - k.val + 15 : Nat) : ℝ) * μ i) =
              (n : ℝ) * Real.log (μ i) +
                ∑ k : Fin n, Real.log ((n - k.val + 15 : Nat) : ℝ) := by
            have h1 : ∀ k : Fin n,
                Real.log (((n - k.val + 15 : Nat) : ℝ) * μ i) =
                  Real.log (μ i) + Real.log ((n - k.val + 15 : Nat) : ℝ) := by
              intro k
              rw [Real.log_mul (by exact_mod_cast (by omega : n - k.val + 15 ≠ 0))
                (ne_of_gt (hμ_pos i)), add_comm]
            rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hprod_eq : ∑ k : Fin n, Real.log ((n - k.val + 15 : Nat) : ℝ) =
              Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ) := by
            have hbij : ∑ k : Fin n, Real.log ((n - k.val + 15 : Nat) : ℝ) =
                (Finset.range n).sum (fun r => Real.log ((r + 16 : Nat) : ℝ)) := by
              apply Finset.sum_bij (fun k _ => n - 1 - k.val)
              · intro k _
                simp only [Finset.mem_range]
                omega
              · intro k1 _ k2 _ heq
                have := k1.isLt
                have := k2.isLt
                exact Fin.ext (by omega)
              · intro r hr
                simp only [Finset.mem_range] at hr
                refine ⟨⟨n - 1 - r, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
              · intro k _
                have := k.isLt
                congr 2
                omega
            rw [hbij, ← Real.log_prod (fun r _ => by exact_mod_cast (by omega : r + 16 ≠ 0))]
            congr 1
            push_cast
            rfl
          rw [hsplit, hprod_eq]
          field_simp [ne_of_gt hn_pos]
  have hsum_μ : (Finset.univ : Finset (Fin n)).sum (fun i => Real.log (μ i)) ≤
      (n : ℝ) * Real.log (17 / 2 : ℝ) := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hj := jensen_log_sum (Finset.univ : Finset (Fin n)) μ hne (fun i _ => hμ_pos i)
    rw [Finset.card_univ, Fintype.card_fin] at hj
    have havg_le : (Finset.univ : Finset (Fin n)).sum μ / (n : ℝ) ≤ 17 / 2 := by
      have htot : (Finset.univ : Finset (Fin n)).sum R =
          (n ^ 2 : ℝ) + 15 * (M.card : ℝ) := by
        have h1 : (Finset.univ : Finset (Fin n)).sum R =
            (Finset.univ : Finset (Fin n × Fin n)).sum (fun e => A e.1 e.2) := by
          unfold R
          rw [Fintype.sum_prod_type]
        rw [h1]
        have h2 : ∀ e : Fin n × Fin n, A e.1 e.2 = 1 + if e ∈ M then (15 : ℝ) else 0 := by
          intro e
          by_cases h : e ∈ M <;> simp [A, h] <;> norm_num
        rw [Finset.sum_congr rfl (fun e _ => h2 e), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          mul_one, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
      have hsumμ : (Finset.univ : Finset (Fin n)).sum μ =
          ((n ^ 2 : ℝ) + 15 * (M.card : ℝ)) / (n : ℝ) := by
        unfold μ
        rw [← sum_div_eq, htot]
      rw [hsumμ]
      have hMr : 2 * (M.card : ℝ) ≤ (n ^ 2 : ℝ) := by exact_mod_cast hM
      have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hn_pos 2
      rw [div_div, ← sq, div_le_iff₀ hnsq_pos]
      linarith
    have havg_pos : 0 < (Finset.univ : Finset (Fin n)).sum μ / (n : ℝ) :=
      div_pos (Finset.sum_pos (fun i _ => hμ_pos i) hne) hn_pos
    exact le_trans hj (mul_le_mul_of_nonneg_left
      ((Real.log_le_log_iff havg_pos (by norm_num)).mpr havg_le) (le_of_lt hn_pos))
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hlog_total : (n.factorial : ℝ) * Real.log perA ≤
      (n.factorial : ℝ) * Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) := by
    have hsum_τ : (n.factorial : ℝ) * Real.log perA ≤
        ∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) := by
      calc
        (n.factorial : ℝ) * Real.log perA
          = ∑ _τ : Equiv.Perm (Fin n), Real.log perA := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum (fun τ _ => hlog_per_le τ)
    have hswap_σ : (∑ τ : Equiv.Perm (Fin n), ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j))) =
        ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
          ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
            Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_sum]
      congr 1
      have hreidx : ∀ τ : Equiv.Perm (Fin n),
          ∑ t : Fin n, Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)) =
            ∑ i : Fin n, Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) := by
        intro τ
        exact Fintype.sum_equiv τ
          (fun t => Real.log ((availSet τ σ t.val).sum (fun j => A (τ t) j)))
          (fun i => Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)))
          (fun t => by simp)
      rw [Finset.sum_congr rfl (fun τ _ => hreidx τ), Finset.sum_comm]
    have hinner_le : ∀ σ : Equiv.Perm (Fin n),
        ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
            Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) ≤
          (n.factorial : ℝ) *
            Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) := by
      intro σ
      have h1 : ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
            Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) ≤
          (n.factorial : ℝ) * ((∑ i : Fin n, Real.log (μ i)) +
            Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) := by
        calc
          ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
              Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j))
            ≤ ∑ i : Fin n, (n.factorial : ℝ) * (Real.log (μ i) +
                (1 / (n : ℝ)) * Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) :=
              Finset.sum_le_sum (fun i _ => hrow_avg σ i)
          _ = (n.factorial : ℝ) * ∑ i : Fin n, (Real.log (μ i) +
                (1 / (n : ℝ)) * Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ = (n.factorial : ℝ) * ((∑ i : Fin n, Real.log (μ i)) +
                Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ)) := by
              congr 1
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
              field_simp [ne_of_gt hn_pos]
      have hprod_pos : (0 : ℝ) < ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ) := by
        exact_mod_cast Finset.prod_pos (fun r _ => by omega : ∀ r ∈ Finset.range n, 0 < r + 16)
      have hrhs_pos1 : (0 : ℝ) < (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) :=
        mul_pos hfac_pos (pow_pos (by linarith) 15)
      have hprod_le_r : ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ) ≤
          (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) := by
        have hnat := prod_shift_16_le n
        exact_mod_cast hnat
      have hlog_prod : Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ) ≤
          Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15)) :=
        (Real.log_le_log_iff hprod_pos hrhs_pos1).mpr hprod_le_r
      have hlog_comb : Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) =
          Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15)) + (n : ℝ) * Real.log (17 / 2 : ℝ) := by
        rw [Real.log_mul (ne_of_gt hrhs_pos1) (ne_of_gt (pow_pos (by norm_num) n)), Real.log_pow]
      have hstep : (∑ i : Fin n, Real.log (μ i)) +
            Real.log ((∏ r ∈ Finset.range n, (r + 16) : Nat) : ℝ) ≤
          Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) := by
        rw [hlog_comb]
        linarith
      exact le_trans h1 (mul_le_mul_of_nonneg_left hstep (le_of_lt hfac_pos))
    calc
      (n.factorial : ℝ) * Real.log perA
        ≤ ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
            ∑ i : Fin n, ∑ τ : Equiv.Perm (Fin n),
              Real.log ((availSet τ σ (τ.symm i).val).sum (fun j => A i j)) := by
          rw [← hswap_σ]; exact hsum_τ
      _ ≤ ∑ σ : Equiv.Perm (Fin n), (wt σ / perA) *
            ((n.factorial : ℝ) *
              Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n))) :=
          Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left (hinner_le σ)
            (le_of_lt (div_pos (hwt_pos σ) hper_pos)))
      _ = (n.factorial : ℝ) *
            Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) := by
          rw [← Finset.sum_mul, ← sum_div_eq, div_self (ne_of_gt hper_pos), one_mul]
  have hlog_le : Real.log perA ≤
      Real.log ((n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n)) :=
    le_of_mul_le_mul_left hlog_total hfac_pos
  have hrhs_pos : 0 < (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n) :=
    mul_pos (mul_pos hfac_pos (pow_pos (by linarith) 15)) (pow_pos (by norm_num) n)
  exact (Real.log_le_log_iff hper_pos hrhs_pos).mp hlog_le

lemma five_hundred_mul_le_two_pow : ∀ t : Nat, 20 ≤ t → 500 * (t + 1) ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.pow_succ]
    omega

lemma asymp_nat_bound (n : Nat) (hn : 10000 ≤ n) :
    (n + 15) ^ 15 * 17 ^ n * 2 ^ (n / 2 + n / 4 + 4 * (n / 32)) ≤ 32 ^ n := by
  suffices hpow : ((n + 15) ^ 15 * 17 ^ n * 2 ^ (n / 2 + n / 4 + 4 * (n / 32))) ^ 32 ≤
      (32 ^ n) ^ 32 by
    by_contra hlt
    push Not at hlt
    have hgt : (32 ^ n) ^ 32 <
        ((n + 15) ^ 15 * 17 ^ n * 2 ^ (n / 2 + n / 4 + 4 * (n / 32))) ^ 32 :=
      Nat.pow_lt_pow_left hlt (by decide)
    omega
  set t := (n + 15) / 500
  have ht20 : 20 ≤ t := by omega
  have hlin : n + 15 ≤ 2 ^ t := by
    have h1 : n + 15 ≤ 500 * (t + 1) := by omega
    exact Nat.le_trans h1 (five_hundred_mul_le_two_pow t ht20)
  have h480t : 480 * t ≤ n := by omega
  have hpoly : (n + 15) ^ 480 ≤ 2 ^ n := by
    calc
      (n + 15) ^ 480 ≤ (2 ^ t) ^ 480 := Nat.pow_le_pow_left hlin 480
      _ = 2 ^ (t * 480) := (Nat.pow_mul 2 t 480).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  have h17 : 2 * 17 ^ 32 ≤ 2 ^ 132 := by norm_num
  have hexp2 : 32 * (n / 2 + n / 4 + 4 * (n / 32)) ≤ 28 * n := by omega
  have hlhs : ((n + 15) ^ 15 * 17 ^ n * 2 ^ (n / 2 + n / 4 + 4 * (n / 32))) ^ 32 =
      (n + 15) ^ 480 * (17 ^ 32) ^ n * 2 ^ (32 * (n / 2 + n / 4 + 4 * (n / 32))) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    · congr 1
      rw [Nat.mul_comm n 32]
    · rw [Nat.mul_comm _ 32]
  have hrhs : (32 ^ n) ^ 32 = (2 ^ 132) ^ n * 2 ^ (28 * n) := by
    have h32 : (32 : Nat) = 2 ^ 5 := by norm_num
    rw [h32, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
    congr 1
    omega
  rw [hlhs, hrhs]
  calc
    (n + 15) ^ 480 * (17 ^ 32) ^ n * 2 ^ (32 * (n / 2 + n / 4 + 4 * (n / 32)))
      ≤ (2 ^ n * (17 ^ 32) ^ n) * 2 ^ (28 * n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hpoly) (Nat.pow_le_pow_right (by decide) hexp2)
    _ = (2 * 17 ^ 32) ^ n * 2 ^ (28 * n) := by rw [← Nat.mul_pow]
    _ ≤ (2 ^ 132) ^ n * 2 ^ (28 * n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h17 n)

lemma goodPerms_bound {n : Nat} (hn : 10000 ≤ n) (M : Finset (Fin n × Fin n))
    (hM : 2 * M.card ≤ n ^ 2) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∉ M)).card ≤ n / 32)).card *
      2 ^ (n / 2 + n / 4) ≤ n.factorial := by
  set Good := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∉ M)).card ≤ n / 32)
  have hper_lb : (Good.card : ℝ) * (16 : ℝ) ^ (n - n / 32) ≤
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1) := by
    have h1 : Good.sum (fun _ => (16 : ℝ) ^ (n - n / 32)) ≤
        Good.sum (fun σ => ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1)) := by
      apply Finset.sum_le_sum
      intro σ hσ
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      set Hit := (Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∈ M)
      set Miss := (Finset.univ : Finset (Fin n)).filter (fun i => (i, σ i) ∉ M)
      have hdisj : Disjoint Hit Miss := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_filter.mp hi2).2 (Finset.mem_filter.mp hi1).2
      have hun : Hit ∪ Miss = Finset.univ := by
        ext i
        simp only [Hit, Miss, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      have hcard_sum : Hit.card + Miss.card = n := by
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
      have hhit_ge : n - n / 32 ≤ Hit.card := by omega
      have hprod_eq : ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1) = (16 : ℝ) ^ Hit.card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => (i, σ i) ∈ M)]
        have hA : (Finset.univ.filter (fun i : Fin n => (i, σ i) ∈ M)).prod
            (fun i => if (i, σ i) ∈ M then (16 : ℝ) else 1) = (16 : ℝ) ^ Hit.card := by
          have hc : ∀ i ∈ Hit, (if (i, σ i) ∈ M then (16 : ℝ) else 1) = 16 := by
            intro i hi
            rw [if_pos (Finset.mem_filter.mp hi).2]
          change Hit.prod _ = _
          rw [Finset.prod_congr rfl hc, Finset.prod_const]
        have hB : (Finset.univ.filter (fun i : Fin n => (i, σ i) ∉ M)).prod
            (fun i => if (i, σ i) ∈ M then (16 : ℝ) else 1) = 1 := by
          apply Finset.prod_eq_one
          intro i hi
          rw [if_neg (Finset.mem_filter.mp hi).2]
        rw [hA, hB, mul_one]
      rw [hprod_eq]
      exact pow_le_pow_right₀ (by norm_num) hhit_ge
    have h2 : Good.sum (fun σ => ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1)) ≤
        ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, (if (i, σ i) ∈ M then (16 : ℝ) else 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
      intro σ _ _
      apply Finset.prod_nonneg
      intro i _
      by_cases h : (i, σ i) ∈ M <;> simp [h]
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact le_trans h1 h2
  have hper_ub := permanent_bound (by omega : 2 ≤ n) M hM
  have hcomb : (Good.card : ℝ) * (16 : ℝ) ^ (n - n / 32) ≤
      (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n) :=
    le_trans hper_lb hper_ub
  have hscale : (Good.card : ℝ) * ((2 : ℝ) ^ (n / 2 + n / 4)) * (32 : ℝ) ^ n ≤
      (n.factorial : ℝ) * (((n + 15 : ℝ) ^ 15) * (17 : ℝ) ^ n *
        (2 : ℝ) ^ (n / 2 + n / 4 + 4 * (n / 32))) := by
    have hmul := mul_le_mul_of_nonneg_right hcomb
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (n / 2 + n / 4) * (16 : ℝ) ^ (n / 32) * (2 : ℝ) ^ n)
    have hpow16 : (16 : ℝ) ^ (n - n / 32) * (16 : ℝ) ^ (n / 32) = (16 : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : n / 32 ≤ n)]
    have hpow32 : (16 : ℝ) ^ n * (2 : ℝ) ^ n = (32 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hpow2 : (16 : ℝ) ^ (n / 32) = (2 : ℝ) ^ (4 * (n / 32)) := by
      rw [pow_mul]; norm_num
    have hpow17 : (17 / 2 : ℝ) ^ n * (2 : ℝ) ^ n = (17 : ℝ) ^ n := by
      rw [← mul_pow]; norm_num
    have hl : (Good.card : ℝ) * (16 : ℝ) ^ (n - n / 32) *
        ((2 : ℝ) ^ (n / 2 + n / 4) * (16 : ℝ) ^ (n / 32) * (2 : ℝ) ^ n) =
        (Good.card : ℝ) * (2 : ℝ) ^ (n / 2 + n / 4) * (32 : ℝ) ^ n := by
      calc
        _ = (Good.card : ℝ) * (2 : ℝ) ^ (n / 2 + n / 4) *
              (((16 : ℝ) ^ (n - n / 32) * (16 : ℝ) ^ (n / 32)) * (2 : ℝ) ^ n) := by ring
        _ = (Good.card : ℝ) * (2 : ℝ) ^ (n / 2 + n / 4) * (32 : ℝ) ^ n := by
              rw [hpow16, hpow32]
    have hr : (n.factorial : ℝ) * ((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n) *
        ((2 : ℝ) ^ (n / 2 + n / 4) * (16 : ℝ) ^ (n / 32) * (2 : ℝ) ^ n) =
        (n.factorial : ℝ) * (((n + 15 : ℝ) ^ 15) * (17 : ℝ) ^ n *
          (2 : ℝ) ^ (n / 2 + n / 4 + 4 * (n / 32))) := by
      calc
        _ = (n.factorial : ℝ) * (((n + 15 : ℝ) ^ 15) * ((17 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) *
              ((2 : ℝ) ^ (n / 2 + n / 4) * (16 : ℝ) ^ (n / 32))) := by ring
        _ = _ := by rw [hpow17, hpow2, ← pow_add]
    rw [hl, hr] at hmul
    exact hmul
  have hasymp : (((n + 15 : ℝ) ^ 15) * (17 : ℝ) ^ n *
      (2 : ℝ) ^ (n / 2 + n / 4 + 4 * (n / 32))) ≤ (32 : ℝ) ^ n := by
    exact_mod_cast asymp_nat_bound n hn
  have hfinal : (Good.card : ℝ) * (2 : ℝ) ^ (n / 2 + n / 4) * (32 : ℝ) ^ n ≤
      (n.factorial : ℝ) * (32 : ℝ) ^ n :=
    le_trans hscale (mul_le_mul_of_nonneg_left hasymp (by positivity))
  have h32pos : (0 : ℝ) < (32 : ℝ) ^ n := by positivity
  have hreal : (Good.card : ℝ) * (2 : ℝ) ^ (n / 2 + n / 4) ≤ (n.factorial : ℝ) :=
    le_of_mul_le_mul_right hfinal h32pos
  exact_mod_cast hreal

def orbitOf {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  (Finset.range (n + 1)).image (fun k => (π ^ k) x)

lemma orbit_period {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    ∃ d : Nat, 0 < d ∧ d ≤ n ∧ (π ^ d) x = x := by
  have hnot_inj : ¬ Set.InjOn (fun k : Nat => (π ^ k) x) (Finset.range (n + 1) : Set Nat) := by
    intro hinj
    have hle := Finset.card_le_card_of_injOn (fun k => (π ^ k) x)
      (fun _ _ => Finset.mem_univ _) hinj
    rw [Finset.card_range, Finset.card_univ, Fintype.card_fin] at hle
    omega
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, not_forall] at hnot_inj
  rcases hnot_inj with ⟨a, ha, b, hb, heq, hne⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨b - a, by omega, by omega, ?_⟩
    have hpow : π ^ b = π ^ a * π ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    rw [hpow, Equiv.Perm.mul_apply] at heq
    exact (π ^ a).injective heq.symm
  · refine ⟨a - b, by omega, by omega, ?_⟩
    have hpow : π ^ a = π ^ b * π ^ (a - b) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
    rw [hpow, Equiv.Perm.mul_apply] at heq
    exact (π ^ b).injective heq

lemma pow_mem_orbit {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) (m : Nat) :
    (π ^ m) x ∈ orbitOf π x := by
  obtain ⟨d, hdpos, hdle, hper⟩ := orbit_period π x
  have hmul : ∀ q : Nat, (π ^ (d * q)) x = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hmod : (π ^ m) x = (π ^ (m % d)) x := by
    have hdiv : m = m % d + d * (m / d) := by
      have := Nat.div_add_mod m d
      omega
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, hmul]
  rw [hmod]
  exact Finset.mem_image.mpr ⟨m % d, Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt m hdpos)
    (by omega)), rfl⟩

lemma mem_orbit_self {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    x ∈ orbitOf π x := by
  simpa using pow_mem_orbit π x 0

lemma orbit_eq_of_mem {n : Nat} (π : Equiv.Perm (Fin n)) {x y : Fin n}
    (hy : y ∈ orbitOf π x) : orbitOf π y = orbitOf π x := by
  simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
  rcases hy with ⟨k, _, rfl⟩
  obtain ⟨d, hdpos, _, hper⟩ := orbit_period π x
  have hback : ∃ r : Nat, (π ^ r) ((π ^ k) x) = x := by
    have hmul : ∀ q : Nat, (π ^ (d * q)) x = x := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    refine ⟨d * (k + 1) - k, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    have hge : k ≤ d * (k + 1) := by
      calc
        k ≤ 1 * (k + 1) := by omega
        _ ≤ d * (k + 1) := Nat.mul_le_mul_right _ hdpos
    rw [Nat.sub_add_cancel hge]
    exact hmul (k + 1)
  rcases hback with ⟨r, hr⟩
  ext z
  constructor
  · intro hz
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨m, _, rfl⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact pow_mem_orbit π x (m + k)
  · intro hz
    simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hz
    rcases hz with ⟨m, _, rfl⟩
    have hz' : (π ^ m) x = (π ^ (m + r)) ((π ^ k) x) := by
      rw [pow_add, Equiv.Perm.mul_apply, hr]
    rw [hz']
    exact pow_mem_orbit π ((π ^ k) x) (m + r)

lemma orbit_disjoint_of_ne {n : Nat} (π : Equiv.Perm (Fin n)) {x y : Fin n}
    (hne : orbitOf π x ≠ orbitOf π y) : Disjoint (orbitOf π x) (orbitOf π y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact hne ((orbit_eq_of_mem π hzx).symm.trans (orbit_eq_of_mem π hzy))

lemma two_mul_orbits_le_move {n : Nat} (π : Equiv.Perm (Fin n)) :
    2 * ((Finset.univ.filter (fun x : Fin n => π x ≠ x)).image (orbitOf π)).card ≤
      (Finset.univ.filter (fun x : Fin n => π x ≠ x)).card := by
  set Move := (Finset.univ : Finset (Fin n)).filter (fun x => π x ≠ x)
  set Orbs := Move.image (orbitOf π)
  have hpart : Orbs.biUnion id = Move := by
    ext z
    simp only [Orbs, Move, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, id_eq]
    constructor
    · rintro ⟨O, ⟨x, hne, rfl⟩, hzO⟩
      simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hzO
      rcases hzO with ⟨k, _, rfl⟩
      intro heq
      apply hne
      have h1 : (π ^ k) (π x) = (π ^ k) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        exact heq
      exact (π ^ k).injective h1
    · intro hz
      exact ⟨orbitOf π z, ⟨z, hz, rfl⟩, mem_orbit_self π z⟩
  have hdisj : Set.PairwiseDisjoint (Orbs : Set (Finset (Fin n))) id := by
    intro O1 hO1 O2 hO2 hne
    simp only [Finset.mem_coe, Orbs, Finset.mem_image] at hO1 hO2
    rcases hO1 with ⟨x1, _, rfl⟩
    rcases hO2 with ⟨x2, _, rfl⟩
    exact orbit_disjoint_of_ne π hne
  have hsum : Move.card = Orbs.sum Finset.card := by
    rw [← hpart, Finset.card_biUnion hdisj]
    rfl
  rw [hsum]
  calc
    2 * Orbs.card = Orbs.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ Orbs.sum Finset.card := by
      apply Finset.sum_le_sum
      intro O hO
      simp only [Orbs, Move, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hO
      rcases hO with ⟨x, hne, rfl⟩
      have hsub : ({x, π x} : Finset (Fin n)) ⊆ orbitOf π x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_orbit_self π z
        · simpa using pow_mem_orbit π x 1
      have hpair : ({x, π x} : Finset (Fin n)).card = 2 :=
        Finset.card_pair (Ne.symm hne)
      rw [← hpair]
      exact Finset.card_le_card hsub

lemma pattern_structure {n N : Nat} (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N))
    (hBip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hSound : ∀ C : Finset (Fin N),
      ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C) →
      ∃ σ : Equiv.Perm (Fin n), ∀ i j, p i j ∈ C ↔ σ i = j)
    (Z : Finset (Fin N)) (hZD : Z ⊆ D) :
    let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => p e.1 e.2 ∈ S \ D)
    let PermZ := cfilter (fun σ : Equiv.Perm (Fin n) =>
      ∃ C : Finset (Fin N),
        ((∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
          (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C) ∧
        C ∩ D = Z ∧ (∀ i j, p i j ∈ C ↔ σ i = j)) Finset.univ
    PermZ = ∅ ∨
      ∃ (c : Nat) (σmin σmax : Equiv.Perm (Fin n)),
        σmin ∈ PermZ ∧ σmax ∈ PermZ ∧
        PermZ.card ≤ 2 ^ c ∧
        2 * c ≤ n ∧
        (Finset.univ.filter (fun i : Fin n => (i, σmax i) ∉ P)).card ≤ n - 2 * c ∧
        (Finset.univ.filter (fun i : Fin n => (i, σmin i) ∈ P)).card ≤ n - 2 * c := by
  intro P PermZ
  by_cases hemp : PermZ = ∅
  · exact Or.inl hemp
  · right
    set A := S \ D
    let sel : Finset (Fin N) → Prop := fun C =>
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
      I ⊆ C ∧ Disjoint O C
    let mix1 : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
      fun C1 C2 => ((C1 ∩ C2) ∩ A) ∪ ((C1 ∪ C2) \ A)
    let mix2 : Finset (Fin N) → Finset (Fin N) → Finset (Fin N) :=
      fun C1 C2 => ((C1 ∪ C2) ∩ A) ∪ ((C1 ∩ C2) \ A)
    have hmix_closed : ∀ C1 C2 : Finset (Fin N),
        sel C1 → C1 ∩ D = Z → sel C2 → C2 ∩ D = Z →
        (sel (mix1 C1 C2) ∧ mix1 C1 C2 ∩ D = Z) ∧ (sel (mix2 C1 C2) ∧ mix2 C1 C2 ∩ D = Z) := by
      intro C1 C2 hC1 hZ1 hC2 hZ2
      have hD_iff : ∀ u ∈ D, (u ∈ C1 ↔ u ∈ Z) ∧ (u ∈ C2 ↔ u ∈ Z) := by
        intro u hu
        constructor
        · rw [← hZ1]; simp [hu]
        · rw [← hZ2]; simp [hu]
      have hD_notA : ∀ u ∈ D, u ∉ A := by
        intro u hu huA
        exact (Finset.mem_sdiff.mp huA).2 hu
      have hcov1 : ∀ e ∈ G, e.1 ∈ mix1 C1 C2 ∨ e.2 ∈ mix1 C1 C2 := by
        intro e he
        by_cases h1D : e.1 ∈ D
        · by_cases h1Z : e.1 ∈ Z
          · left
            simp only [mix1, Finset.mem_union, Finset.mem_sdiff]
            exact Or.inr ⟨Or.inl ((hD_iff e.1 h1D).1.mpr h1Z), hD_notA e.1 h1D⟩
          · right
            have h1n1 : e.1 ∉ C1 := fun hm => h1Z ((hD_iff e.1 h1D).1.mp hm)
            have h1n2 : e.1 ∉ C2 := fun hm => h1Z ((hD_iff e.1 h1D).2.mp hm)
            have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left h1n1
            have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left h1n2
            by_cases h2A : e.2 ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h21, h2A⟩)
        · by_cases h2D : e.2 ∈ D
          · by_cases h2Z : e.2 ∈ Z
            · right
              simp only [mix1, Finset.mem_union, Finset.mem_sdiff]
              exact Or.inr ⟨Or.inl ((hD_iff e.2 h2D).1.mpr h2Z), hD_notA e.2 h2D⟩
            · left
              have h2n1 : e.2 ∉ C1 := fun hm => h2Z ((hD_iff e.2 h2D).1.mp hm)
              have h2n2 : e.2 ∉ C2 := fun hm => h2Z ((hD_iff e.2 h2D).2.mp hm)
              have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right h2n1
              have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right h2n2
              by_cases h1A : e.1 ∈ A
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h11, h1A⟩)
          · have hb := hBip e he h1D h2D
            by_cases h1S : e.1 ∈ S
            · have h1A : e.1 ∈ A := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
              have h2nA : e.2 ∉ A := fun hm => (hb.mp h1S) (Finset.mem_sdiff.mp hm).1
              by_cases h11 : e.1 ∈ C1
              · by_cases h12 : e.1 ∈ C2
                · left; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
                · right
                  have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left h12
                  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h22, h2nA⟩)
              · right
                have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left h11
                exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h21, h2nA⟩)
            · have h1nA : e.1 ∉ A := fun hm => h1S (Finset.mem_sdiff.mp hm).1
              have h2S : e.2 ∈ S := by tauto
              have h2A : e.2 ∈ A := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
              by_cases h21 : e.2 ∈ C1
              · by_cases h22 : e.2 ∈ C2
                · right; exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
                · left
                  have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right h22
                  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h12, h1nA⟩)
              · left
                have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right h21
                exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h11, h1nA⟩)
      have hcov2 : ∀ e ∈ G, e.1 ∈ mix2 C1 C2 ∨ e.2 ∈ mix2 C1 C2 := by
        intro e he
        by_cases h1D : e.1 ∈ D
        · by_cases h1Z : e.1 ∈ Z
          · left
            simp only [mix2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
            exact Or.inr ⟨⟨(hD_iff e.1 h1D).1.mpr h1Z, (hD_iff e.1 h1D).2.mpr h1Z⟩, hD_notA e.1 h1D⟩
          · right
            have h1n1 : e.1 ∉ C1 := fun hm => h1Z ((hD_iff e.1 h1D).1.mp hm)
            have h1n2 : e.1 ∉ C2 := fun hm => h1Z ((hD_iff e.1 h1D).2.mp hm)
            have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left h1n1
            have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left h1n2
            by_cases h2A : e.2 ∈ A
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h21, h2A⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2A⟩)
        · by_cases h2D : e.2 ∈ D
          · by_cases h2Z : e.2 ∈ Z
            · right
              simp only [mix2, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              exact Or.inr ⟨⟨(hD_iff e.2 h2D).1.mpr h2Z, (hD_iff e.2 h2D).2.mpr h2Z⟩, hD_notA e.2 h2D⟩
            · left
              have h2n1 : e.2 ∉ C1 := fun hm => h2Z ((hD_iff e.2 h2D).1.mp hm)
              have h2n2 : e.2 ∉ C2 := fun hm => h2Z ((hD_iff e.2 h2D).2.mp hm)
              have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right h2n1
              have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right h2n2
              by_cases h1A : e.1 ∈ A
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h11, h1A⟩)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1A⟩)
          · have hb := hBip e he h1D h2D
            by_cases h1S : e.1 ∈ S
            · have h1A : e.1 ∈ A := Finset.mem_sdiff.mpr ⟨h1S, h1D⟩
              have h2nA : e.2 ∉ A := fun hm => (hb.mp h1S) (Finset.mem_sdiff.mp hm).1
              by_cases h21 : e.2 ∈ C1
              · by_cases h22 : e.2 ∈ C2
                · right; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h21, h22⟩, h2nA⟩)
                · left
                  have h12 : e.1 ∈ C2 := (hC2.1 e he).resolve_right h22
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h12, h1A⟩)
              · left
                have h11 : e.1 ∈ C1 := (hC1.1 e he).resolve_right h21
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h11, h1A⟩)
            · have h1nA : e.1 ∉ A := fun hm => h1S (Finset.mem_sdiff.mp hm).1
              have h2S : e.2 ∈ S := by tauto
              have h2A : e.2 ∈ A := Finset.mem_sdiff.mpr ⟨h2S, h2D⟩
              by_cases h11 : e.1 ∈ C1
              · by_cases h12 : e.1 ∈ C2
                · left; exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h11, h12⟩, h1nA⟩)
                · right
                  have h22 : e.2 ∈ C2 := (hC2.1 e he).resolve_left h12
                  exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h22, h2A⟩)
              · right
                have h21 : e.2 ∈ C1 := (hC1.1 e he).resolve_left h11
                exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h21, h2A⟩)
      have hsum_eq : (mix1 C1 C2).sum w + (mix2 C1 C2).sum w = C1.sum w + C2.sum w := by
        have hrew : ∀ X : Finset (Fin N), X.sum w =
            (Finset.univ : Finset (Fin N)).sum (fun u => if u ∈ X then w u else 0) := by
          intro X
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hrew, hrew, hrew, hrew, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        by_cases huA : u ∈ A <;> by_cases h1 : u ∈ C1 <;> by_cases h2 : u ∈ C2 <;>
          simp [mix1, mix2, huA, h1, h2]
      have hw1_le : C1.sum w ≤ (mix1 C1 C2).sum w := hC1.2.1 _ hcov1
      have hw2_le : C2.sum w ≤ (mix2 C1 C2).sum w := hC2.2.1 _ hcov2
      have hw12 : C1.sum w = C2.sum w := Nat.le_antisymm (hC1.2.1 _ hC2.1) (hC2.2.1 _ hC1.1)
      have hwm1 : (mix1 C1 C2).sum w = C1.sum w := by omega
      have hwm2 : (mix2 C1 C2).sum w = C1.sum w := by omega
      have hsub_inter1 : C1 ∩ C2 ⊆ mix1 C1 C2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨h1, h2⟩
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, huA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ h1, huA⟩)
      have hsub_inter2 : C1 ∩ C2 ⊆ mix2 C1 C2 := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨h1, h2⟩
        by_cases huA : u ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1, huA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, huA⟩)
      have hsub_un1 : mix1 C1 C2 ⊆ C1 ∪ C2 := by
        intro u hu
        simp only [mix1, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hu ⊢
        tauto
      have hsub_un2 : mix2 C1 C2 ⊆ C1 ∪ C2 := by
        intro u hu
        simp only [mix2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hu ⊢
        tauto
      have hZ_m1 : mix1 C1 C2 ∩ D = Z := by
        ext u
        simp only [Finset.mem_inter, mix1, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hm, huD⟩
          rcases hm with ⟨⟨h1, _⟩, _⟩ | ⟨h1 | h2, _⟩
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).2.mp h2
        · intro huZ
          have huD : u ∈ D := hZD huZ
          exact ⟨Or.inr ⟨Or.inl ((hD_iff u huD).1.mpr huZ), hD_notA u huD⟩, huD⟩
      have hZ_m2 : mix2 C1 C2 ∩ D = Z := by
        ext u
        simp only [Finset.mem_inter, mix2, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro ⟨hm, huD⟩
          rcases hm with ⟨h1 | h2, _⟩ | ⟨⟨h1, _⟩, _⟩
          · exact (hD_iff u huD).1.mp h1
          · exact (hD_iff u huD).2.mp h2
          · exact (hD_iff u huD).1.mp h1
        · intro huZ
          have huD : u ∈ D := hZD huZ
          exact ⟨Or.inr ⟨⟨(hD_iff u huD).1.mpr huZ, (hD_iff u huD).2.mpr huZ⟩, hD_notA u huD⟩, huD⟩
      refine ⟨⟨⟨hcov1, fun B hB => hwm1 ▸ hC1.2.1 B hB,
        Finset.Subset.trans (Finset.subset_inter hC1.2.2.1 hC2.2.2.1) hsub_inter1,
        Finset.disjoint_of_subset_right hsub_un1 (Finset.disjoint_union_right.mpr ⟨hC1.2.2.2, hC2.2.2.2⟩)⟩,
        hZ_m1⟩,
        ⟨⟨hcov2, fun B hB => hwm2 ▸ hC1.2.1 B hB,
        Finset.Subset.trans (Finset.subset_inter hC1.2.2.1 hC2.2.2.1) hsub_inter2,
        Finset.disjoint_of_subset_right hsub_un2 (Finset.disjoint_union_right.mpr ⟨hC1.2.2.2, hC2.2.2.2⟩)⟩,
        hZ_m2⟩⟩
    have hPermZ_ne : PermZ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hcover_ex : ∀ σ ∈ PermZ, ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧ ∀ i j, p i j ∈ C ↔ σ i = j := by
      intro σ hσ
      exact (mem_cfilter.mp hσ).2
    choose C_of hC_sel hC_Z hC_read using hcover_ex
    have hex_min : ∃ Cmin : Finset (Fin N), sel Cmin ∧ Cmin ∩ D = Z ∧
        ∀ σ (hσ : σ ∈ PermZ),
          (∀ i : Fin n, (i, σ i) ∉ P → p i (σ i) ∈ Cmin) ∧
          (∀ i j : Fin n, (i, j) ∈ P → p i j ∈ Cmin → σ i = j) := by
      have hfold : ∀ T : Finset (Equiv.Perm (Fin n)), T.Nonempty → T ⊆ PermZ →
          ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧
            ∀ σ ∈ T,
              (∀ i : Fin n, (i, σ i) ∉ P → p i (σ i) ∈ C) ∧
              (∀ i j : Fin n, (i, j) ∈ P → p i j ∈ C → σ i = j) := by
        intro T
        induction T using Finset.induction with
        | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
        | insert σ0 T' hnot ih =>
          intro _ hsub
          have hσ0 : σ0 ∈ PermZ := hsub (Finset.mem_insert_self σ0 T')
          by_cases hT' : T' = ∅
          · subst hT'
            refine ⟨C_of σ0 hσ0, hC_sel σ0 hσ0, hC_Z σ0 hσ0, ?_⟩
            intro σ hσ
            have heq : σ = σ0 := Finset.mem_singleton.mp hσ
            subst heq
            exact ⟨fun i _ => (hC_read σ hσ0 i (σ i)).mpr rfl,
              fun i j _ hm => (hC_read σ hσ0 i j).mp hm⟩
          · obtain ⟨C', hC'sel, hC'Z, hC'prop⟩ :=
              ih (Finset.nonempty_iff_ne_empty.mpr hT')
                (Finset.Subset.trans (Finset.subset_insert σ0 T') hsub)
            have hm := (hmix_closed (C_of σ0 hσ0) C' (hC_sel σ0 hσ0) (hC_Z σ0 hσ0) hC'sel hC'Z).1
            refine ⟨mix1 (C_of σ0 hσ0) C', hm.1, hm.2, ?_⟩
            intro σ hσ
            rcases Finset.mem_insert.mp hσ with rfl | hσ'
            · constructor
              · intro i hnP
                have hnotA : p i (σ i) ∉ A := by
                  intro hmem
                  exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ((hC_read σ hσ0 i (σ i)).mpr rfl), hnotA⟩)
              · intro i j hP hmem
                have hA : p i j ∈ A := (Finset.mem_filter.mp hP).2
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact (hC_read σ hσ0 i j).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).1
                · exact False.elim ((Finset.mem_sdiff.mp hR).2 hA)
            · constructor
              · intro i hnP
                have hnotA : p i (σ i) ∉ A := by
                  intro hmem
                  exact hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
                exact Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ((hC'prop σ hσ').1 i hnP), hnotA⟩)
              · intro i j hP hmem
                have hA : p i j ∈ A := (Finset.mem_filter.mp hP).2
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact (hC'prop σ hσ').2 i j hP (Finset.mem_inter.mp (Finset.mem_inter.mp hL).1).2
                · exact False.elim ((Finset.mem_sdiff.mp hR).2 hA)
      obtain ⟨Cmin, h1, h2, h3⟩ := hfold PermZ hPermZ_ne (Finset.Subset.refl _)
      exact ⟨Cmin, h1, h2, fun σ hσ => h3 σ hσ⟩
    have hex_max : ∃ Cmax : Finset (Fin N), sel Cmax ∧ Cmax ∩ D = Z ∧
        ∀ σ (hσ : σ ∈ PermZ),
          (∀ i : Fin n, (i, σ i) ∈ P → p i (σ i) ∈ Cmax) ∧
          (∀ i j : Fin n, (i, j) ∉ P → p i j ∈ Cmax → σ i = j) := by
      have hfold : ∀ T : Finset (Equiv.Perm (Fin n)), T.Nonempty → T ⊆ PermZ →
          ∃ C : Finset (Fin N), sel C ∧ C ∩ D = Z ∧
            ∀ σ ∈ T,
              (∀ i : Fin n, (i, σ i) ∈ P → p i (σ i) ∈ C) ∧
              (∀ i j : Fin n, (i, j) ∉ P → p i j ∈ C → σ i = j) := by
        intro T
        induction T using Finset.induction with
        | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
        | insert σ0 T' hnot ih =>
          intro _ hsub
          have hσ0 : σ0 ∈ PermZ := hsub (Finset.mem_insert_self σ0 T')
          by_cases hT' : T' = ∅
          · subst hT'
            refine ⟨C_of σ0 hσ0, hC_sel σ0 hσ0, hC_Z σ0 hσ0, ?_⟩
            intro σ hσ
            have heq : σ = σ0 := Finset.mem_singleton.mp hσ
            subst heq
            exact ⟨fun i _ => (hC_read σ hσ0 i (σ i)).mpr rfl,
              fun i j _ hm => (hC_read σ hσ0 i j).mp hm⟩
          · obtain ⟨C', hC'sel, hC'Z, hC'prop⟩ :=
              ih (Finset.nonempty_iff_ne_empty.mpr hT')
                (Finset.Subset.trans (Finset.subset_insert σ0 T') hsub)
            have hm := (hmix_closed (C_of σ0 hσ0) C' (hC_sel σ0 hσ0) (hC_Z σ0 hσ0) hC'sel hC'Z).2
            refine ⟨mix2 (C_of σ0 hσ0) C', hm.1, hm.2, ?_⟩
            intro σ hσ
            rcases Finset.mem_insert.mp hσ with rfl | hσ'
            · constructor
              · intro i hP
                have hA : p i (σ i) ∈ A := (Finset.mem_filter.mp hP).2
                exact Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ ((hC_read σ hσ0 i (σ i)).mpr rfl), hA⟩)
              · intro i j hnP hmem
                have hnotA : p i j ∉ A := fun hm => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact False.elim (hnotA (Finset.mem_inter.mp hL).2)
                · exact (hC_read σ hσ0 i j).mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hR).1).1
            · constructor
              · intro i hP
                have hA : p i (σ i) ∈ A := (Finset.mem_filter.mp hP).2
                exact Finset.mem_union_left _
                  (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ((hC'prop σ hσ').1 i hP), hA⟩)
              · intro i j hnP hmem
                have hnotA : p i j ∉ A := fun hm => hnP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
                rcases Finset.mem_union.mp hmem with hL | hR
                · exact False.elim (hnotA (Finset.mem_inter.mp hL).2)
                · exact (hC'prop σ hσ').2 i j hnP (Finset.mem_inter.mp (Finset.mem_sdiff.mp hR).1).2
      obtain ⟨Cmax, h1, h2, h3⟩ := hfold PermZ hPermZ_ne (Finset.Subset.refl _)
      exact ⟨Cmax, h1, h2, fun σ hσ => h3 σ hσ⟩
    obtain ⟨Cmin, hCmin_sel, hCmin_Z, hCmin_prop⟩ := hex_min
    obtain ⟨Cmax, hCmax_sel, hCmax_Z, hCmax_prop⟩ := hex_max
    obtain ⟨σmin, hσmin_read⟩ := hSound Cmin hCmin_sel
    obtain ⟨σmax, hσmax_read⟩ := hSound Cmax hCmax_sel
    have hσmin_mem : σmin ∈ PermZ :=
      mem_cfilter.mpr ⟨Finset.mem_univ _, Cmin, hCmin_sel, hCmin_Z, hσmin_read⟩
    have hσmax_mem : σmax ∈ PermZ :=
      mem_cfilter.mpr ⟨Finset.mem_univ _, Cmax, hCmax_sel, hCmax_Z, hσmax_read⟩
    have hchoice : ∀ σ ∈ PermZ, ∀ i : Fin n, σ i = σmin i ∨ σ i = σmax i := by
      intro σ hσ i
      by_cases hP : (i, σ i) ∈ P
      · right
        have hm : p i (σ i) ∈ Cmax := (hCmax_prop σ hσ).1 i hP
        exact ((hσmax_read i (σ i)).mp hm).symm
      · left
        have hm : p i (σ i) ∈ Cmin := (hCmin_prop σ hσ).1 i hP
        exact ((hσmin_read i (σ i)).mp hm).symm
    have hmax_in_P : ∀ i : Fin n, σmin i ≠ σmax i → (i, σmax i) ∈ P := by
      intro i hne
      by_contra hnP
      have hm : p i (σmax i) ∈ Cmax := (hσmax_read i (σmax i)).mpr rfl
      exact hne ((hCmax_prop σmin hσmin_mem).2 i (σmax i) hnP hm)
    have hmin_not_P : ∀ i : Fin n, σmin i ≠ σmax i → (i, σmin i) ∉ P := by
      intro i hne hP
      have hm : p i (σmin i) ∈ Cmin := (hσmin_read i (σmin i)).mpr rfl
      exact hne ((hCmin_prop σmax hσmax_mem).2 i (σmin i) hP hm).symm
    set π : Equiv.Perm (Fin n) := σmin⁻¹ * σmax
    set Move := (Finset.univ : Finset (Fin n)).filter (fun x => π x ≠ x)
    set Orbs := Move.image (orbitOf π)
    have hmove_iff : ∀ x : Fin n, x ∈ Move ↔ σmin x ≠ σmax x := by
      intro x
      dsimp only [Move]
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, π, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      constructor
      · intro hne heq
        apply hne
        rw [← heq]
        simp
      · intro hne heq
        apply hne
        have := congrArg σmin heq
        simpa using this.symm
    have h2c : 2 * Orbs.card ≤ Move.card := two_mul_orbits_le_move π
    have hMove_le : Move.card ≤ n := by
      have := Finset.card_le_univ Move
      simpa using this
    have horb_const : ∀ σ ∈ PermZ, ∀ x y : Fin n,
        y ∈ orbitOf π x → (σ x = σmax x ↔ σ y = σmax y) := by
      have hstep : ∀ σ ∈ PermZ, ∀ z : Fin n, σ z = σmax z → σ (π z) = σmax (π z) := by
        intro σ hσ z hz
        by_cases hfix : π z = z
        · rw [hfix]; exact hz
        · have hmin_eq : σmin (π z) = σmax z := by
            simp [π, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
          have hne : σ (π z) ≠ σmin (π z) := by
            rw [hmin_eq, ← hz]
            intro heq
            exact hfix (σ.injective heq)
          exact (hchoice σ hσ (π z)).resolve_left hne
      have hpow_step : ∀ σ ∈ PermZ, ∀ k : Nat, ∀ x : Fin n,
          σ x = σmax x → σ ((π ^ k) x) = σmax ((π ^ k) x) := by
        intro σ hσ k
        induction k with
        | zero => intro x hx; simpa using hx
        | succ k ih =>
          intro x hx
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hstep σ hσ ((π ^ k) x) (ih x hx)
      intro σ hσ x y hy
      constructor
      · intro hx
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hy
        rcases hy with ⟨k, _, rfl⟩
        exact hpow_step σ hσ k x hx
      · intro hy_eq
        have hx : x ∈ orbitOf π y := (orbit_eq_of_mem π hy).symm ▸ mem_orbit_self π x
        simp only [orbitOf, Finset.mem_image, Finset.mem_range] at hx
        rcases hx with ⟨k, _, rfl⟩
        exact hpow_step σ hσ k y hy_eq
    have hcard_le : PermZ.card ≤ 2 ^ Orbs.card := by
      have hle : PermZ.card ≤ Orbs.powerset.card := by
        apply Finset.card_le_card_of_injOn (fun σ => Orbs.filter (fun O => ∀ x ∈ O, σ x = σmax x))
        · intro σ _
          rw [Finset.mem_coe, Finset.mem_powerset]
          exact Finset.filter_subset _ _
        · intro σ1 hσ1 σ2 hσ2 heq
          simp only [Finset.mem_coe] at hσ1 hσ2
          dsimp only at heq
          apply Equiv.ext
          intro x
          by_cases hxm : x ∈ Move
          · have hO : orbitOf π x ∈ Orbs := Finset.mem_image.mpr ⟨x, hxm, rfl⟩
            have hiff : orbitOf π x ∈ Orbs.filter (fun O => ∀ z ∈ O, σ1 z = σmax z) ↔
                orbitOf π x ∈ Orbs.filter (fun O => ∀ z ∈ O, σ2 z = σmax z) := by
              rw [heq]
            simp only [Finset.mem_filter, hO, true_and] at hiff
            by_cases h1 : σ1 x = σmax x
            · have hall1 : ∀ z ∈ orbitOf π x, σ1 z = σmax z :=
                fun z hz => (horb_const σ1 hσ1 x z hz).mp h1
              have h2 : σ2 x = σmax x := hiff.mp hall1 x (mem_orbit_self π x)
              exact h1.trans h2.symm
            · have h2 : σ2 x ≠ σmax x := by
                intro h2eq
                have hall2 : ∀ z ∈ orbitOf π x, σ2 z = σmax z :=
                  fun z hz => (horb_const σ2 hσ2 x z hz).mp h2eq
                exact h1 (hiff.mpr hall2 x (mem_orbit_self π x))
              have e1 : σ1 x = σmin x := (hchoice σ1 hσ1 x).resolve_right h1
              have e2 : σ2 x = σmin x := (hchoice σ2 hσ2 x).resolve_right h2
              exact e1.trans e2.symm
          · have hfix : σmin x = σmax x := by
              by_contra hne
              exact hxm ((hmove_iff x).mpr hne)
            have e1 : σ1 x = σmax x := by
              rcases hchoice σ1 hσ1 x with h | h
              · exact h.trans hfix
              · exact h
            have e2 : σ2 x = σmax x := by
              rcases hchoice σ2 hσ2 x with h | h
              · exact h.trans hfix
              · exact h
            exact e1.trans e2.symm
      rw [Finset.card_powerset] at hle
      exact hle
    have hcomp_card : (Finset.univ.filter (fun i : Fin n => i ∉ Move)).card = n - Move.card := by
      have hd : Disjoint Move (Finset.univ.filter (fun i : Fin n => i ∉ Move)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_filter.mp hx2).2 hx1
      have hu : Move ∪ Finset.univ.filter (fun i : Fin n => i ∉ Move) = Finset.univ := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hs := Finset.card_union_of_disjoint hd
      rw [hu, Finset.card_univ, Fintype.card_fin] at hs
      omega
    have hmiss_max : (Finset.univ.filter (fun i : Fin n => (i, σmax i) ∉ P)).card ≤ n - 2 * Orbs.card := by
      have hsub : Finset.univ.filter (fun i : Fin n => (i, σmax i) ∉ P) ⊆
          Finset.univ.filter (fun i : Fin n => i ∉ Move) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hm
        exact hi (hmax_in_P i ((hmove_iff i).mp hm))
      have hc := Finset.card_le_card hsub
      rw [hcomp_card] at hc
      omega
    have hmiss_min : (Finset.univ.filter (fun i : Fin n => (i, σmin i) ∈ P)).card ≤ n - 2 * Orbs.card := by
      have hsub : Finset.univ.filter (fun i : Fin n => (i, σmin i) ∈ P) ⊆
          Finset.univ.filter (fun i : Fin n => i ∉ Move) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        intro hm
        exact hmin_not_P i ((hmove_iff i).mp hm) hi
      have hc := Finset.card_le_card hsub
      rw [hcomp_card] at hc
      omega
    exact ⟨Orbs.card, σmin, σmax, hσmin_mem, hσmax_mem, hcard_le, by omega, hmiss_max, hmiss_min⟩

lemma main_core :
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
        (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N)),
        (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
        2 ^ (D.card + (31 * n) / 64 + 1) ≤ n.factorial →
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        let selected := fun (C : Finset (Fin N)) =>
          cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
        let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
          ∀ i j, (p i j ∈ C ↔ σ i = j)
        (∀ C, selected C → ∃ σ : Equiv.Perm (Fin n), reads C σ) →
        (∀ σ : Equiv.Perm (Fin n), ∃ C, selected C ∧ reads C σ) →
        let P := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => p e.1 e.2 ∈ S \ D)
        let M := if 2 * P.card ≤ n ^ 2 then P else Finset.univ \ P
        ∃ σ : Equiv.Perm (Fin n),
          (Finset.univ.filter (fun i : Fin n => (i, σ i) ∉ M)).card ≤ n / 32 ∧
          2 ^ (n / 4) ≤ 2 * (cfilter
            (fun Z => ∃ C, selected C ∧ C ∩ D = Z ∧ reads C σ) D.powerset).card := by
  refine ⟨10000, ?_⟩
  intro n hn N G w p D S I O hBip hBud cov selected reads hSound hComp P M
  have hM_card : 2 * M.card ≤ n ^ 2 := by
    by_cases hP : 2 * P.card ≤ n ^ 2
    · simp [M, if_pos hP, hP]
    · simp only [M, if_neg hP]
      have hc : (Finset.univ \ P).card = n ^ 2 - P.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, sq]
      have hPle : P.card ≤ n ^ 2 := by
        have := Finset.card_le_univ P
        simpa [Fintype.card_prod, Fintype.card_fin, sq] using this
      omega
  let PermZ : Finset (Fin N) → Finset (Equiv.Perm (Fin n)) := fun Z =>
    cfilter (fun σ : Equiv.Perm (Fin n) => ∃ C, selected C ∧ C ∩ D = Z ∧ reads C σ) Finset.univ
  set Good := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => (Finset.univ.filter (fun i : Fin n => (i, σ i) ∉ M)).card ≤ n / 32)
  set Small := cfilter (fun Z : Finset (Fin N) => (PermZ Z).card ≤ 2 ^ ((31 * n) / 64)) D.powerset
  set Large := cfilter (fun Z : Finset (Fin N) => 2 ^ ((31 * n) / 64) < (PermZ Z).card) D.powerset
  have hlarge_prop : ∀ Z ∈ Large,
      (PermZ Z).card ≤ 2 ^ (n / 2) ∧ ∃ σ ∈ Good, σ ∈ PermZ Z := by
    intro Z hZ
    have hZD : Z ⊆ D := Finset.mem_powerset.mp (mem_cfilter.mp hZ).1
    have hZgt : 2 ^ ((31 * n) / 64) < (PermZ Z).card := (mem_cfilter.mp hZ).2
    have hstr := pattern_structure G w p D S I O hBip hSound Z hZD
    change PermZ Z = ∅ ∨
      ∃ (c : Nat) (σmin σmax : Equiv.Perm (Fin n)),
        σmin ∈ PermZ Z ∧ σmax ∈ PermZ Z ∧
        (PermZ Z).card ≤ 2 ^ c ∧
        2 * c ≤ n ∧
        (Finset.univ.filter (fun i : Fin n => (i, σmax i) ∉ P)).card ≤ n - 2 * c ∧
        (Finset.univ.filter (fun i : Fin n => (i, σmin i) ∈ P)).card ≤ n - 2 * c at hstr
    rcases hstr with hemp | ⟨c, σmin, σmax, hmin_mem, hmax_mem, hcard_c, h2c, hmiss_max, hmiss_min⟩
    · have h0 : (PermZ Z).card = 0 := by rw [hemp]; rfl
      rw [h0] at hZgt
      exact False.elim (Nat.not_lt_zero _ hZgt)
    · have hc_gt : (31 * n) / 64 < c := by
        by_contra hle
        push Not at hle
        have h1 : 2 ^ c ≤ 2 ^ ((31 * n) / 64) := Nat.pow_le_pow_right (by decide) hle
        omega
      have hc_half : c ≤ n / 2 := by omega
      have hcard_half : (PermZ Z).card ≤ 2 ^ (n / 2) :=
        Nat.le_trans hcard_c (Nat.pow_le_pow_right (by decide) hc_half)
      have hrem : n - 2 * c ≤ n / 32 := by omega
      refine ⟨hcard_half, ?_⟩
      by_cases hP : 2 * P.card ≤ n ^ 2
      · refine ⟨σmax, ?_, hmax_mem⟩
        simp only [Good, M, if_pos hP, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Nat.le_trans hmiss_max hrem
      · refine ⟨σmin, ?_, hmin_mem⟩
        simp only [Good, M, if_neg hP, Finset.mem_filter, Finset.mem_univ, true_and]
        have hfeq : Finset.univ.filter (fun i : Fin n => (i, σmin i) ∉ Finset.univ \ P) =
            Finset.univ.filter (fun i : Fin n => (i, σmin i) ∈ P) := by
          ext i
          simp [Finset.mem_sdiff]
        rw [hfeq]
        exact Nat.le_trans hmiss_min hrem
  have hcov_all : (Finset.univ : Finset (Equiv.Perm (Fin n))) ⊆
      Small.biUnion PermZ ∪ Large.biUnion PermZ := by
    intro σ _
    rcases hComp σ with ⟨C, hCsel, hCread⟩
    set Z := C ∩ D
    have hZD : Z ∈ D.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
    have hσZ : σ ∈ PermZ Z := mem_cfilter.mpr ⟨Finset.mem_univ _, C, hCsel, rfl, hCread⟩
    by_cases hle : (PermZ Z).card ≤ 2 ^ ((31 * n) / 64)
    · exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨Z, mem_cfilter.mpr ⟨hZD, hle⟩, hσZ⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨Z, mem_cfilter.mpr ⟨hZD, Nat.lt_of_not_ge hle⟩, hσZ⟩)
  have hsmall_bound : (Small.biUnion PermZ).card ≤ 2 ^ (D.card + (31 * n) / 64) := by
    calc
      (Small.biUnion PermZ).card ≤ Small.sum (fun Z => (PermZ Z).card) := Finset.card_biUnion_le
      _ ≤ Small.sum (fun _ => 2 ^ ((31 * n) / 64)) := by
        apply Finset.sum_le_sum
        intro Z hZ
        exact (mem_cfilter.mp hZ).2
      _ = Small.card * 2 ^ ((31 * n) / 64) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D.powerset.card * 2 ^ ((31 * n) / 64) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card (cfilter_subset _ _))
      _ = 2 ^ (D.card + (31 * n) / 64) := by rw [Finset.card_powerset, Nat.pow_add]
  have hlarge_bound : (Large.biUnion PermZ).card ≤ Large.card * 2 ^ (n / 2) := by
    calc
      (Large.biUnion PermZ).card ≤ Large.sum (fun Z => (PermZ Z).card) := Finset.card_biUnion_le
      _ ≤ Large.sum (fun _ => 2 ^ (n / 2)) := by
        apply Finset.sum_le_sum
        intro Z hZ
        exact (hlarge_prop Z hZ).1
      _ = Large.card * 2 ^ (n / 2) := by rw [Finset.sum_const, smul_eq_mul]
  have hfact_le : n.factorial ≤ 2 * Large.card * 2 ^ (n / 2) := by
    have h1 : n.factorial ≤ (Small.biUnion PermZ).card + (Large.biUnion PermZ).card := by
      calc
        n.factorial = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        _ ≤ (Small.biUnion PermZ ∪ Large.biUnion PermZ).card := Finset.card_le_card hcov_all
        _ ≤ (Small.biUnion PermZ).card + (Large.biUnion PermZ).card := Finset.card_union_le _ _
    have h2 : 2 * 2 ^ (D.card + (31 * n) / 64) ≤ n.factorial := by
      have hpow : 2 ^ (D.card + (31 * n) / 64 + 1) = 2 * 2 ^ (D.card + (31 * n) / 64) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [← hpow]
      exact hBud
    have hmul2 : 2 * Large.card * 2 ^ (n / 2) = 2 * (Large.card * 2 ^ (n / 2)) := by ring
    omega
  have hLarge_ne : Large.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty] at hfact_le
    have := Nat.factorial_pos n
    omega
  have hgood_ex : ∀ Z ∈ Large, ∃ σ ∈ Good, σ ∈ PermZ Z :=
    fun Z hZ => (hlarge_prop Z hZ).2
  choose σext hσext_good hσext_mem using hgood_ex
  have hGood_ne : Good.Nonempty := by
    rcases hLarge_ne with ⟨Z0, hZ0⟩
    exact ⟨σext Z0 hZ0, hσext_good Z0 hZ0⟩
  let freq : Equiv.Perm (Fin n) → Nat := fun σ =>
    (cfilter (fun Z => ∃ C, selected C ∧ C ∩ D = Z ∧ reads C σ) D.powerset).card
  obtain ⟨σbest, hσbest_good, hσbest_max⟩ := Finset.exists_max_image Good freq hGood_ne
  have hLarge_le : Large.card ≤ Good.card * freq σbest := by
    let f : Finset (Fin N) → Equiv.Perm (Fin n) := fun Z =>
      if hZ : Z ∈ Large then σext Z hZ else σbest
    have hmaps : ∀ Z ∈ Large, f Z ∈ Good := by
      intro Z hZ
      simp only [f, dif_pos hZ]
      exact hσext_good Z hZ
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc
      Good.sum (fun σ => (Large.filter (fun Z => f Z = σ)).card)
        ≤ Good.sum (fun σ => freq σ) := by
          apply Finset.sum_le_sum
          intro σ _
          apply Finset.card_le_card
          intro Z hZ
          simp only [Finset.mem_filter] at hZ
          have hZL : Z ∈ Large := hZ.1
          have hfeq : σext Z hZL = σ := by
            have := hZ.2
            simp only [f, dif_pos hZL] at this
            exact this
          have hσin : σ ∈ PermZ Z := hfeq ▸ hσext_mem Z hZL
          exact mem_cfilter.mpr ⟨(mem_cfilter.mp hZL).1, (mem_cfilter.mp hσin).2⟩
      _ ≤ Good.sum (fun _ => freq σbest) :=
          Finset.sum_le_sum (fun σ hσ => hσbest_max σ hσ)
      _ = Good.card * freq σbest := by rw [Finset.sum_const, smul_eq_mul]
  have hGood_bound : Good.card * 2 ^ (n / 2 + n / 4) ≤ n.factorial :=
    goodPerms_bound hn M hM_card
  have hGood_pos : 0 < Good.card := Finset.card_pos.mpr hGood_ne
  have hcomb : Good.card * 2 ^ (n / 2) * 2 ^ (n / 4) ≤ Good.card * 2 ^ (n / 2) * (2 * freq σbest) := by
    calc
      Good.card * 2 ^ (n / 2) * 2 ^ (n / 4)
        = Good.card * 2 ^ (n / 2 + n / 4) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ ≤ n.factorial := hGood_bound
      _ ≤ 2 * Large.card * 2 ^ (n / 2) := hfact_le
      _ ≤ 2 * (Good.card * freq σbest) * 2 ^ (n / 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hLarge_le)
      _ = Good.card * 2 ^ (n / 2) * (2 * freq σbest) := by ring
  have hfreq_ge : 2 ^ (n / 4) ≤ 2 * freq σbest :=
    Nat.le_of_mul_le_mul_left hcomb (Nat.mul_pos hGood_pos (Nat.pow_pos (by decide)))
  refine ⟨σbest, ?_, hfreq_ge⟩
  exact (Finset.mem_filter.mp hσbest_good).2

lemma main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
      let V := Fin n
      ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
        (p : V → V → Fin N) (D S I O : Finset (Fin N)),
        (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
        2 ^ (D.card + (31*n)/64 + 1) ≤ n.factorial →
        let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
        let selected := fun (C : Finset (Fin N)) =>
          cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
        let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
          ∀ i j, (p i j ∈ C ↔ σ i = j)
        (∀ C, selected C → ∃ σ : Equiv.Perm V, reads C σ) →
        (∀ σ : Equiv.Perm V, ∃ C, selected C ∧ reads C σ) →
        let P := Finset.univ.filter (fun e : V × V => p e.1 e.2 ∈ S \ D)
        let M := if 2 * P.card ≤ n ^ 2 then P else Finset.univ \ P
        ∃ σ : Equiv.Perm V,
          (Finset.univ.filter (fun i : V => (i, σ i) ∉ M)).card ≤ n / 32 ∧
          2 ^ (n / 4) ≤ 2 * (D.powerset.filter
            (fun Z => ∃ C, selected C ∧ C ∩ D = Z ∧ reads C σ)).card := by
  obtain ⟨n₀, hcore⟩ := main_core
  refine ⟨n₀, ?_⟩
  intro n hn V N G w p D S I O hBip hBud cov selected reads hSound hComp P M
  obtain ⟨σ, h1, h2⟩ := hcore n hn N G w p D S I O hBip hBud hSound hComp
  refine ⟨σ, ?_, ?_⟩
  · convert h1 using 20
  · unfold cfilter at h2
    convert h2 using 20

end PEqualNP.Outside.L_pcx_484_aux

theorem PEqualNP.Outside.L_pcx_484 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n →
  let V := Fin n
  ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    2 ^ (D.card + (31*n)/64 + 1) ≤ n.factorial →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let selected := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, (p i j ∈ C ↔ σ i = j)
    (∀ C, selected C → ∃ σ : Equiv.Perm V, reads C σ) →
    (∀ σ : Equiv.Perm V, ∃ C, selected C ∧ reads C σ) →
    let P := Finset.univ.filter (fun e : V × V => p e.1 e.2 ∈ S \ D)
    let M := if 2 * P.card ≤ n ^ 2 then P else Finset.univ \ P
    ∃ σ : Equiv.Perm V,
      (Finset.univ.filter (fun i : V => (i, σ i) ∉ M)).card ≤ n / 32 ∧
      2 ^ (n / 4) ≤ 2 * (D.powerset.filter
        (fun Z => ∃ C, selected C ∧ C ∩ D = Z ∧ reads C σ)).card := by
  exact PEqualNP.Outside.L_pcx_484_aux.main
