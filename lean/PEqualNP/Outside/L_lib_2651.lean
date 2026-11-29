import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2651

open Finset

private theorem transport {k l r : ℕ} {L R : Type} [Fintype L] [Fintype R]
    (hl : Fintype.card L = l) (hr : Fintype.card R = r) (g : Finset (Fin k) → ℕ)
    (p : L → (Fin k ⊕ R) → Prop) (u : L → ℕ) (w : R → ℕ) (c : ℕ)
    (H : ∀ X : Finset (Fin k),
      (∃ (A : Finset L) (B : Finset R),
        (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) ∧
          A.sum u + B.sum w + g X = c) ∧
      ∀ (A : Finset L) (B : Finset R),
        (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) →
          c ≤ A.sum u + B.sum w + g X) :
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin k),
        (∃ (A : Finset (Fin l)) (B : Finset (Fin r)),
          (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) ∧
          A.sum u + B.sum w + g X = c) ∧
          ∀ (A : Finset (Fin l)) (B : Finset (Fin r)),
            (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) →
            c ≤ A.sum u + B.sum w + g X := by
  classical
  subst hl hr
  have eL : L ≃ Fin (Fintype.card L) := Fintype.equivFin L
  have eR : R ≃ Fin (Fintype.card R) := Fintype.equivFin R
  have key : ∀ (X : Finset (Fin k)) (A : Finset L) (B : Finset R),
      (∀ e ∈ (univ.filter (fun e : Fin (Fintype.card L) × (Fin k ⊕ Fin (Fintype.card R)) =>
          p (eL.symm e.1) (Sum.map id eR.symm e.2))),
        e.1 ∈ A.map eL.toEmbedding ∨
          e.2.elim (fun i => i ∈ X) (fun h => h ∈ B.map eR.toEmbedding)) ↔
      (∀ a y, p a y → a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) := by
    intro X A B
    constructor
    · intro h a y hp
      have h1 := h (eL a, Sum.map id eR y) (by
        rcases y with i | b <;> simpa using hp)
      rcases y with i | b <;> simpa using h1
    · intro h e he
      rcases e with ⟨a', y'⟩
      simp only [mem_filter, mem_univ, true_and] at he
      have h1 := h _ _ he
      rcases y' with i | b <;> simpa using h1
  have sA : ∀ A : Finset L, (A.map eL.toEmbedding).sum (fun a => u (eL.symm a)) = A.sum u := by
    intro A
    rw [Finset.sum_map]
    simp
  have sB : ∀ B : Finset R, (B.map eR.toEmbedding).sum (fun a => w (eR.symm a)) = B.sum w := by
    intro B
    rw [Finset.sum_map]
    simp
  refine ⟨univ.filter (fun e : Fin (Fintype.card L) × (Fin k ⊕ Fin (Fintype.card R)) =>
          p (eL.symm e.1) (Sum.map id eR.symm e.2)),
    fun a => u (eL.symm a), fun b => w (eR.symm b), c, fun X => ⟨?_, ?_⟩⟩
  · obtain ⟨A, B, hleg, hc⟩ := (H X).1
    exact ⟨A.map eL.toEmbedding, B.map eR.toEmbedding, (key X A B).2 hleg, by
      rw [sA, sB]; exact hc⟩
  · intro A' B' hleg
    have hA : A' = (A'.map eL.symm.toEmbedding).map eL.toEmbedding := by ext x; simp
    have hB : B' = (B'.map eR.symm.toEmbedding).map eR.toEmbedding := by ext x; simp
    rw [hA, hB] at hleg
    have h2 := (H X).2 _ _ ((key X _ _).1 hleg)
    rw [← sA, ← sB, ← hA, ← hB] at h2
    exact h2

private theorem card_sub (k q : ℕ) :
    Fintype.card {T : Finset (Fin k) // 2 ≤ T.card ∧ T.card ≤ q}
      = ∑ h ∈ Icc 2 q, Nat.choose k h := by
  rw [Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Icc 2 q)
    (fun T hT => by
      have := (mem_filter.1 hT).2
      exact mem_Icc.2 this)]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := mem_Icc.1 hh
  have e : (univ.filter (fun T : Finset (Fin k) => 2 ≤ T.card ∧ T.card ≤ q)).filter
      (fun T => T.card = h) = powersetCard h univ := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    constructor
    · rintro ⟨_, h2⟩
      exact h2
    · intro h2
      exact ⟨by omega, h2⟩
  rw [e, card_powersetCard, card_univ, Fintype.card_fin]

private theorem hockey (k h s : ℕ) (hs : s ≤ k) :
    ∑ j ∈ range s, Nat.choose (k - 1 - j) h + Nat.choose (k - s) (h + 1)
      = Nat.choose k (h + 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ]
    have e1 : k - s = (k - 1 - s) + 1 := by omega
    have e2 : k - (s + 1) = k - 1 - s := by omega
    rw [e1, Nat.choose_succ_succ'] at ih'
    rw [e2]
    omega

private theorem count_meet (k h : ℕ) (Y : Finset (Fin k)) :
    ((powersetCard (h + 1) (univ : Finset (Fin k))).filter (fun T => ¬ Disjoint T Y)).card
      = ∑ j ∈ range Y.card, Nat.choose (k - 1 - j) h := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := powersetCard (h + 1) (univ : Finset (Fin k))) (fun T => Disjoint T Y)
  have h2 : (powersetCard (h + 1) (univ : Finset (Fin k))).filter (fun T => Disjoint T Y)
      = powersetCard (h + 1) Yᶜ := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨Finset.subset_compl_iff_disjoint_right.2 b, a⟩
    · rintro ⟨a, b⟩
      exact ⟨b, Finset.subset_compl_iff_disjoint_right.1 a⟩
  have hY : Y.card ≤ k := by simpa using Finset.card_le_univ Y
  have h3 := hockey k h Y.card hY
  rw [h2, card_powersetCard, card_powersetCard, card_compl, card_univ, Fintype.card_fin] at h1
  omega

private theorem tail (G : ℕ → ℕ) (hG : ∀ j, G (j + 1) ≤ G j) (s t : ℕ) :
    ∑ j ∈ range t, (if s ≤ j then G j - G (j + 1) else 0) + G (max s t) = G s := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have := hG t
    by_cases h : s ≤ t
    · rw [if_pos h]
      rw [max_eq_right h] at ih
      rw [max_eq_right (by omega : s ≤ t + 1)]
      omega
    · rw [if_neg h]
      rw [max_eq_left (by omega : t ≤ s)] at ih
      rw [max_eq_left (by omega : t + 1 ≤ s)]
      omega

private theorem hinge (G : ℕ → ℕ) (hG : ∀ j, G (j + 1) ≤ G j) (t : ℕ)
    (h0 : ∀ j, t ≤ j → G j = 0) (s : ℕ) :
    ∑ j ∈ range t, (G j - G (j + 1)) * min (j + 1) s = ∑ i ∈ range s, G i := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 := tail G hG s t
    rw [h0 (max s t) (le_max_right _ _)] at h1
    rw [← h1, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : s ≤ j
    · rw [if_pos h]
      have e : min (j + 1) (s + 1) = min (j + 1) s + 1 := by omega
      rw [e, mul_add, mul_one]
    · rw [if_neg h]
      have e : min (j + 1) (s + 1) = min (j + 1) s := by omega
      rw [e, add_zero]

private def Gam (k q : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ h ∈ Ioc q k, c h * Nat.choose (k - 1 - j) (h - 1)

private def bb (k q : ℕ) (c : ℕ → ℕ) (j : ℕ) : ℕ := Gam k q c j - Gam k q c (j + 1)

private theorem gam_anti (k q : ℕ) (c : ℕ → ℕ) (j : ℕ) : Gam k q c (j + 1) ≤ Gam k q c j := by
  unfold Gam
  apply Finset.sum_le_sum
  intro h _
  exact Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega))

private theorem gam_zero (k t : ℕ) (c : ℕ → ℕ) (ht : t < k) (j : ℕ) (hj : t ≤ j) :
    Gam k (k - t) c j = 0 := by
  unfold Gam
  apply Finset.sum_eq_zero
  intro h hh
  have := mem_Ioc.1 hh
  rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]

private theorem large_sum (k t : ℕ) (ht : t < k) (c : ℕ → ℕ)
    (supports : Finset (Finset (Fin k))) (hs : ∀ T, T ∈ supports ↔ 2 ≤ T.card)
    (Y : Finset (Fin k)) :
    ∑ T ∈ supports.filter (fun T => ¬ T.card ≤ k - t),
        (if ¬ Disjoint T Y then c T.card else 0)
      = ∑ i ∈ range Y.card, Gam k (k - t) c i := by
  have hmaps : ∀ T ∈ supports.filter (fun T => ¬ T.card ≤ k - t), T.card ∈ Ioc (k - t) k := by
    intro T hT
    have h1 := (mem_filter.1 hT).2
    have h2 : T.card ≤ k := by simpa using Finset.card_le_univ T
    exact mem_Ioc.2 ⟨by omega, h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold Gam
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h hh
  have hh' := mem_Ioc.1 hh
  rw [← Finset.mul_sum]
  obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← count_meet k h' Y]
  have hS : (supports.filter (fun T => ¬ T.card ≤ k - t)).filter (fun T => T.card = h' + 1)
      = powersetCard (h' + 1) univ := by
    ext T
    simp only [mem_filter, hs, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨_, h2⟩
      exact h2
    · intro h2
      exact ⟨⟨by omega, by omega⟩, h2⟩
  rw [hS, Finset.card_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  have hc := (mem_powersetCard.1 hT).2
  rw [hc]
  split_ifs <;> simp

end PEqualNP.Outside.L_lib_2651

namespace PEqualNP.Outside.L_lib_2651

open Finset

private abbrev Sub (k q : ℕ) := {T : Finset (Fin k) // 2 ≤ T.card ∧ T.card ≤ q}

private def u1 (k : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k))) (i : Fin k) : ℕ :=
  1 + ∑ T ∈ supports, if i ∈ T then c T.card else 0

private def Phi (k t q : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    (Y : Finset (Fin k)) : ℕ :=
  ∑ i : Fin k, (if i ∈ Y then 0 else u1 k c supports i)
    + ∑ j : Fin t, bb k q c j.val * (k - (j.val + 1) + min (j.val + 1) Y.card)
    + ∑ T : Sub k q, (if ¬ Disjoint T.1 Y then c T.1.card else 0)

private def gg (k : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    (X : Finset (Fin k)) : ℕ :=
  X.card + ∑ T ∈ supports, c T.card * ((T ∩ X).card - 1)

private def c0 (k t q : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k))) : ℕ :=
  ∑ i : Fin k, u1 k c supports i + ∑ j : Fin t, bb k q c j.val * (k - (j.val + 1))

private theorem gg_mono (k : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    {Y X : Finset (Fin k)} (h : Y ⊆ X) : gg k c supports Y ≤ gg k c supports X := by
  unfold gg
  apply Nat.add_le_add (Finset.card_le_card h)
  apply Finset.sum_le_sum
  intro T _
  apply Nat.mul_le_mul_left
  exact Nat.sub_le_sub_right
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl _) h)) 1

private theorem KI (k t : ℕ) (ht : t < k) (c : ℕ → ℕ)
    (supports : Finset (Finset (Fin k))) (hs : ∀ T, T ∈ supports ↔ 2 ≤ T.card)
    (Y : Finset (Fin k)) :
    Phi k t (k - t) c supports Y + gg k c supports Y = c0 k t (k - t) c supports := by
  have ha : ∑ i : Fin k, (if i ∈ Y then 0 else u1 k c supports i) + ∑ i ∈ Y, u1 k c supports i
      = ∑ i : Fin k, u1 k c supports i := by
    have e : ∑ i ∈ Y, u1 k c supports i
        = ∑ i : Fin k, (if i ∈ Y then u1 k c supports i else 0) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  have hb : ∑ i ∈ Y, u1 k c supports i
      = Y.card + ∑ T ∈ supports, c T.card * (T ∩ Y).card := by
    unfold u1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul, Finset.inter_comm, mul_comm]
  have hc : ∑ T ∈ supports, c T.card * (T ∩ Y).card
      = ∑ T ∈ supports, c T.card * ((T ∩ Y).card - 1)
        + ∑ T ∈ supports, (if ¬ Disjoint T Y then c T.card else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro T _
    by_cases hd : Disjoint T Y
    · rw [if_neg (not_not.2 hd), Finset.disjoint_iff_inter_eq_empty.1 hd]
      simp
    · rw [if_pos hd]
      have hpos : (T ∩ Y).card ≠ 0 := by
        intro h0
        exact hd (Finset.disjoint_iff_inter_eq_empty.2 (Finset.card_eq_zero.1 h0))
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      rw [hm, Nat.succ_sub_one, Nat.succ_eq_add_one, mul_add, mul_one]
  have hd : ∑ T ∈ supports, (if ¬ Disjoint T Y then c T.card else 0)
      = ∑ T : Sub k (k - t), (if ¬ Disjoint T.1 Y then c T.1.card else 0)
        + ∑ T ∈ supports.filter (fun T => ¬ T.card ≤ k - t),
            (if ¬ Disjoint T Y then c T.card else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not supports (fun T => T.card ≤ k - t)]
    congr 1
    exact Finset.sum_subtype _ (fun T => by simp only [mem_filter, hs]) _
  have he := large_sum k t ht c supports hs Y
  have hf : ∑ j : Fin t, bb k (k - t) c j.val * min (j.val + 1) Y.card
      = ∑ i ∈ range Y.card, Gam k (k - t) c i := by
    rw [Fin.sum_univ_eq_sum_range (fun j => bb k (k - t) c j * min (j + 1) Y.card) t]
    exact hinge _ (gam_anti k (k - t) c) t (gam_zero k t c ht) Y.card
  have hg : ∑ j : Fin t, bb k (k - t) c j.val * (k - (j.val + 1) + min (j.val + 1) Y.card)
      = ∑ j : Fin t, bb k (k - t) c j.val * (k - (j.val + 1))
        + ∑ j : Fin t, bb k (k - t) c j.val * min (j.val + 1) Y.card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add]
  unfold Phi gg c0
  omega

end PEqualNP.Outside.L_lib_2651

namespace PEqualNP.Outside.L_lib_2651

open Finset

private inductive Adj (k t q : ℕ) : Fin k ⊕ Fin t → (Fin k ⊕ ((Fin k × Fin t) ⊕ Sub k q)) → Prop
  | port (i : Fin k) : Adj k t q (Sum.inl i) (Sum.inl i)
  | mate (i : Fin k) (j : Fin t) : Adj k t q (Sum.inl i) (Sum.inr (Sum.inl (i, j)))
  | extra (i : Fin k) (j : Fin t) : Adj k t q (Sum.inr j) (Sum.inr (Sum.inl (i, j)))
  | sub (T : Sub k q) (i : Fin k) (h : i ∈ T.1) : Adj k t q (Sum.inl i) (Sum.inr (Sum.inr T))

private def uu (k t q : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k))) :
    Fin k ⊕ Fin t → ℕ :=
  Sum.elim (u1 k c supports) (fun j => bb k q c j.val * (k - (j.val + 1)))

private def ww (k t q : ℕ) (c : ℕ → ℕ) : (Fin k × Fin t) ⊕ Sub k q → ℕ :=
  Sum.elim (fun p => bb k q c p.2.val) (fun T => c T.1.card)

private theorem sum_split {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset (α ⊕ β)) (f : α ⊕ β → ℕ) :
    A.sum f = ∑ a, (if Sum.inl a ∈ A then f (Sum.inl a) else 0)
      + ∑ b, (if Sum.inr b ∈ A then f (Sum.inr b) else 0) := by
  have h := Fintype.sum_sum_type (fun x : α ⊕ β => if x ∈ A then f x else 0)
  rw [Finset.sum_ite_mem, Finset.univ_inter] at h
  exact h

private theorem cost_split (k t q : ℕ) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    (A : Finset (Fin k ⊕ Fin t)) (B : Finset ((Fin k × Fin t) ⊕ Sub k q)) :
    A.sum (uu k t q c supports) + B.sum (ww k t q c)
      = ∑ i : Fin k, (if Sum.inl i ∈ A then u1 k c supports i else 0)
        + ∑ j : Fin t, ((if Sum.inr j ∈ A then bb k q c j.val * (k - (j.val + 1)) else 0)
            + ∑ i : Fin k, (if Sum.inl (i, j) ∈ B then bb k q c j.val else 0))
        + ∑ T : Sub k q, (if Sum.inr T ∈ B then c T.1.card else 0) := by
  rw [sum_split A, sum_split B, Fintype.sum_prod_type_right, Finset.sum_add_distrib]
  simp only [uu, ww, Sum.elim_inl, Sum.elim_inr]
  omega

private theorem lower (k t : ℕ) (ht : t < k) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    (X : Finset (Fin k))
    (A : Finset (Fin k ⊕ Fin t)) (B : Finset ((Fin k × Fin t) ⊕ Sub k (k - t)))
    (hleg : ∀ a y, Adj k t (k - t) a y →
      a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) :
    ∃ Y : Finset (Fin k), Y ⊆ X ∧ Phi k t (k - t) c supports Y
      ≤ A.sum (uu k t (k - t) c supports) + B.sum (ww k t (k - t) c) := by
  obtain ⟨Y, hYm⟩ : ∃ Y : Finset (Fin k), ∀ i, i ∈ Y ↔ Sum.inl i ∉ A :=
    ⟨univ.filter (fun i => Sum.inl i ∉ A), fun i => by simp⟩
  refine ⟨Y, ?_, ?_⟩
  · intro i hi
    rcases hleg _ _ (Adj.port i) with h | h
    · exact absurd h ((hYm i).1 hi)
    · exact h
  · rw [cost_split]
    unfold Phi
    apply Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : Sum.inl i ∈ A
      · rw [if_pos h, if_neg (fun h' => (hYm i).1 h' h)]
      · rw [if_neg h, if_pos ((hYm i).2 h)]
    · apply Finset.sum_le_sum
      intro j _
      by_cases h : Sum.inr j ∈ A
      · rw [if_pos h]
        have h1 : Y.card * bb k (k - t) c j.val
            ≤ ∑ i : Fin k, (if Sum.inl (i, j) ∈ B then bb k (k - t) c j.val else 0) := by
          calc Y.card * bb k (k - t) c j.val = ∑ i ∈ Y, bb k (k - t) c j.val := by
                rw [Finset.sum_const, smul_eq_mul]
            _ = ∑ i : Fin k, (if i ∈ Y then bb k (k - t) c j.val else 0) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ ≤ _ := Finset.sum_le_sum (fun i _ => by
                by_cases hi : i ∈ Y
                · rw [if_pos hi]
                  rcases hleg _ _ (Adj.mate i j) with h' | h'
                  · exact absurd h' ((hYm i).1 hi)
                  · rw [if_pos (show Sum.inl (i, j) ∈ B from h')]
                · rw [if_neg hi]
                  exact Nat.zero_le _)
        have h2 : bb k (k - t) c j.val * min (j.val + 1) Y.card
            ≤ Y.card * bb k (k - t) c j.val := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (min_le_right _ _)
        rw [mul_add]
        omega
      · rw [if_neg h, zero_add]
        have hall : ∀ i : Fin k, Sum.inl (i, j) ∈ B := fun i =>
          (hleg _ _ (Adj.extra i j)).resolve_left h
        simp only [hall, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        rw [mul_comm]
        apply Nat.mul_le_mul_right
        have := j.isLt
        omega
    · apply Finset.sum_le_sum
      intro T _
      by_cases hd : Disjoint T.1 Y
      · rw [if_neg (not_not.2 hd)]
        exact Nat.zero_le _
      · rw [if_pos hd]
        obtain ⟨i, hiT, hiY⟩ := Finset.not_disjoint_iff.1 hd
        rcases hleg _ _ (Adj.sub T i hiT) with h' | h'
        · exact absurd h' ((hYm i).1 hiY)
        · rw [if_pos (show Sum.inr T ∈ B from h')]

private theorem upper (k t : ℕ) (ht : t < k) (c : ℕ → ℕ) (supports : Finset (Finset (Fin k)))
    (X : Finset (Fin k)) :
    ∃ (A : Finset (Fin k ⊕ Fin t)) (B : Finset ((Fin k × Fin t) ⊕ Sub k (k - t))),
      (∀ a y, Adj k t (k - t) a y →
        a ∈ A ∨ Sum.elim (fun i => i ∈ X) (fun h => h ∈ B) y) ∧
      A.sum (uu k t (k - t) c supports) + B.sum (ww k t (k - t) c)
        = Phi k t (k - t) c supports X := by
  obtain ⟨A, hA1, hA2⟩ : ∃ A : Finset (Fin k ⊕ Fin t),
      (∀ i, Sum.inl i ∈ A ↔ i ∉ X) ∧ (∀ j : Fin t, Sum.inr j ∈ A ↔ X.card ≤ j.val + 1) := by
    classical
    exact ⟨univ.filter (fun a =>
      Sum.elim (fun i => i ∉ X) (fun j : Fin t => X.card ≤ j.val + 1) a),
      fun i => by simp, fun j => by simp⟩
  obtain ⟨B, hB1, hB2⟩ : ∃ B : Finset ((Fin k × Fin t) ⊕ Sub k (k - t)),
      (∀ i j, Sum.inl (i, j) ∈ B ↔ (i ∈ X ∨ j.val + 1 < X.card)) ∧
      (∀ T : Sub k (k - t), Sum.inr T ∈ B ↔ ¬ Disjoint T.1 X) := by
    classical
    exact ⟨univ.filter (fun y =>
      Sum.elim (fun p : Fin k × Fin t => p.1 ∈ X ∨ p.2.val + 1 < X.card)
        (fun T : Sub k (k - t) => ¬ Disjoint T.1 X) y),
      fun i j => by simp, fun T => by simp⟩
  refine ⟨A, B, ?_, ?_⟩
  · intro a y h
    cases h with
    | port i =>
      by_cases hi : i ∈ X
      · exact Or.inr hi
      · exact Or.inl ((hA1 i).2 hi)
    | mate i j =>
      by_cases hi : i ∈ X
      · exact Or.inr ((hB1 i j).2 (Or.inl hi))
      · exact Or.inl ((hA1 i).2 hi)
    | extra i j =>
      by_cases hj : X.card ≤ j.val + 1
      · exact Or.inl ((hA2 j).2 hj)
      · exact Or.inr ((hB1 i j).2 (Or.inr (by omega)))
    | sub T i hT =>
      by_cases hi : i ∈ X
      · exact Or.inr ((hB2 T).2 (Finset.not_disjoint_iff.2 ⟨i, hT, hi⟩))
      · exact Or.inl ((hA1 i).2 hi)
  · rw [cost_split]
    unfold Phi
    congr 1
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ X
      · rw [if_pos hi, if_neg (fun h => (hA1 i).1 h hi)]
      · rw [if_neg hi, if_pos ((hA1 i).2 hi)]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hj : X.card ≤ j.val + 1
      · rw [if_pos ((hA2 j).2 hj)]
        have e : X.card * bb k (k - t) c j.val
            = ∑ i : Fin k, (if Sum.inl (i, j) ∈ B then bb k (k - t) c j.val else 0) := by
          calc X.card * bb k (k - t) c j.val = ∑ i ∈ X, bb k (k - t) c j.val := by
                rw [Finset.sum_const, smul_eq_mul]
            _ = ∑ i : Fin k, (if i ∈ X then bb k (k - t) c j.val else 0) := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = _ := Finset.sum_congr rfl (fun i _ => by
                by_cases hi : i ∈ X
                · rw [if_pos hi, if_pos ((hB1 i j).2 (Or.inl hi))]
                · rw [if_neg hi, if_neg (fun h => by
                    rcases (hB1 i j).1 h with h' | h'
                    · exact hi h'
                    · omega)])
        rw [← e, Nat.min_eq_right hj, mul_add, mul_comm X.card]
      · rw [if_neg (fun h => hj ((hA2 j).1 h)), zero_add]
        have hall : ∀ i : Fin k, Sum.inl (i, j) ∈ B := fun i =>
          (hB1 i j).2 (Or.inr (by omega))
        simp only [hall, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
        rw [Nat.min_eq_left (by omega), mul_comm]
        congr 1
        have := j.isLt
        omega
    · apply Finset.sum_congr rfl
      intro T _
      by_cases hd : Disjoint T.1 X
      · rw [if_neg (fun h => (hB2 T).1 h hd), if_neg (not_not.2 hd)]
      · rw [if_pos ((hB2 T).2 hd), if_pos hd]

private theorem core (k t : ℕ) (ht : t < k) (c : ℕ → ℕ) [dE : DecidableEq (Fin k)]
    (supports : Finset (Finset (Fin k))) (hs : ∀ T, T ∈ supports ↔ 2 ≤ T.card)
    (g : Finset (Fin k) → ℕ)
    (hg : ∀ X, g X = X.card + ∑ T ∈ supports, c T.card * ((T ∩ X).card - 1)) :
    ∃ (E : Finset (Fin (k + t) × (Fin k ⊕ Fin (k * t + ∑ h ∈ Icc 2 (k - t), Nat.choose k h))))
      (u : Fin (k + t) → ℕ) (w : Fin (k * t + ∑ h ∈ Icc 2 (k - t), Nat.choose k h) → ℕ)
      (c : ℕ),
      ∀ X : Finset (Fin k),
        (∃ (A : Finset (Fin (k + t)))
            (B : Finset (Fin (k * t + ∑ h ∈ Icc 2 (k - t), Nat.choose k h))),
          (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) ∧
          A.sum u + B.sum w + g X = c) ∧
          ∀ (A : Finset (Fin (k + t)))
            (B : Finset (Fin (k * t + ∑ h ∈ Icc 2 (k - t), Nat.choose k h))),
            (∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)) →
            c ≤ A.sum u + B.sum w + g X := by
  obtain rfl : dE = instDecidableEqFin k := Subsingleton.elim _ _
  have hg' : g = gg k c supports := funext hg
  subst hg'
  apply transport (L := Fin k ⊕ Fin t) (R := (Fin k × Fin t) ⊕ Sub k (k - t))
    (by simp)
    (by rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_sub])
    (gg k c supports) (Adj k t (k - t)) (uu k t (k - t) c supports) (ww k t (k - t) c)
    (c0 k t (k - t) c supports)
  intro X
  constructor
  · obtain ⟨A, B, hleg, hcost⟩ := upper k t ht c supports X
    exact ⟨A, B, hleg, by rw [hcost]; exact KI k t ht c supports hs X⟩
  · intro A B hleg
    obtain ⟨Y, hYX, hle⟩ := lower k t ht c supports X A B hleg
    have h1 := KI k t ht c supports hs Y
    have h2 := gg_mono k c supports hYX
    omega

end PEqualNP.Outside.L_lib_2651

theorem PEqualNP.Outside.L_lib_2651 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  let supports := (Finset.univ : S).powerset.filter (fun T => 2 ≤ T.card)
  ∀ c : ℕ → ℕ,
    let g := fun X : S => X.card + ∑ T ∈ supports, c T.card * ((T ∩ X).card - 1)
    ∀ t : ℕ, t < k →
      let q := k - t
      host (k+t) (k*t + ∑ h ∈ Finset.Icc 2 q, Nat.choose k h) g) := by
  intro k S host supports c g t ht q
  exact PEqualNP.Outside.L_lib_2651.core k t ht c
    (dE := fun a b => Classical.propDecidable (a = b)) supports
    (fun T => by
      simp only [supports, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and])
    g (fun X => rfl)
