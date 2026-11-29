import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2741

open Finset
open Classical

variable {k : ℕ}

noncomputable def gs {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ) (X : Finset (Fin k)) : ℕ :=
  ∑ a, if N a ⊆ X then 0 else u a

def Menu (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (t : ℚ) (X : Finset (Fin k)) : Prop :=
  (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)

def pr (x w : Fin k → ℕ) (g : Finset (Fin k) → ℕ) (t : ℚ) (X : Finset (Fin k)) : ℚ :=
  ((X.sum x + g X : ℕ) : ℚ) + t * ((X.sum w : ℕ) : ℚ)

def Agr (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (c : ℕ)
    (g : Finset (Fin k) → ℕ) : Prop :=
  ∀ t X, ((∀ Y, pr x w g t X ≤ pr x w g t Y) ↔ Menu β R t X) ∧
    (Menu β R t X → pr x w g t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i))

theorem pr_eq (x w hn : Fin k → ℕ) (β : Fin k → ℚ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (g : Finset (Fin k) → ℕ) (t : ℚ) (X : Finset (Fin k)) :
    pr x w g t X = ((g X + X.sum hn : ℕ) : ℚ) + ∑ i ∈ X, (w i : ℚ) * (t - β i) := by
  have e : (∑ i ∈ X, (x i : ℚ)) + t * ∑ i ∈ X, (w i : ℚ)
      = ∑ i ∈ X, (hn i : ℚ) + ∑ i ∈ X, (w i : ℚ) * (t - β i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by rw [hhn]; ring)
  unfold pr
  push_cast
  linarith

theorem sum_mem_eq (X : Finset (Fin k)) (f : Fin k → ℚ) :
    ∑ i ∈ X, f i = ∑ i, if i ∈ X then f i else 0 := by
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem pen_nonneg (w : Fin k → ℕ) (β : Fin k → ℚ) (t : ℚ) (X : Finset (Fin k)) :
    ∑ i, (w i : ℚ) * min 0 (t - β i) ≤ ∑ i ∈ X, (w i : ℚ) * (t - β i) := by
  rw [sum_mem_eq X]
  apply Finset.sum_le_sum
  intro i _
  have hw0 : (0:ℚ) ≤ w i := Nat.cast_nonneg _
  split_ifs
  · exact mul_le_mul_of_nonneg_left (min_le_right _ _) hw0
  · exact mul_nonpos_of_nonneg_of_nonpos hw0 (min_le_left _ _)

theorem pen_zero_iff (w : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ) (t : ℚ)
    (X : Finset (Fin k)) :
    ∑ i ∈ X, (w i : ℚ) * (t - β i) = ∑ i, (w i : ℚ) * min 0 (t - β i) ↔
      (∀ i, t < β i → i ∈ X) ∧ (∀ i, β i < t → i ∉ X) := by
  rw [sum_mem_eq X, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi hX => ?_⟩
      · by_contra hX
        have h' := h i (Finset.mem_univ _)
        rw [if_neg hX, min_eq_right (by linarith)] at h'
        have hw0 : (0:ℚ) < w i := by exact_mod_cast hw i
        have := mul_neg_of_pos_of_neg hw0 (by linarith : t - β i < 0)
        linarith
      · have h' := h i (Finset.mem_univ _)
        rw [if_pos hX, min_eq_left (by linarith), mul_zero, sub_zero] at h'
        have hw0 : (0:ℚ) < w i := by exact_mod_cast hw i
        have := mul_pos hw0 (by linarith : 0 < t - β i)
        linarith
    · rintro ⟨h1, h2⟩ i _
      by_cases hX : i ∈ X
      · rw [if_pos hX]
        have : t - β i ≤ 0 := by
          by_contra hc; exact h2 i (by linarith) hX
        rw [min_eq_right this]; ring
      · rw [if_neg hX]
        have : 0 ≤ t - β i := by
          by_contra hc; exact hX (h1 i (by linarith))
        rw [min_eq_left this]; ring
  · intro i _
    have hw0 : (0:ℚ) ≤ w i := Nat.cast_nonneg _
    split_ifs
    · have := mul_le_mul_of_nonneg_left (min_le_right 0 (t - β i)) hw0; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hw0 (min_le_left 0 (t - β i)); linarith

theorem menu_above (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
    (hβ : ∀ i j, R i j → β i = β j) (t : ℚ) : ∃ M : Finset (Fin k), Menu β R t M := by
  refine ⟨Finset.univ.filter (fun i => t < β i), fun i hi => by simp [hi],
    fun i hi => by simp; linarith, fun i j hR hi => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  rw [← hβ i j hR]; exact hi

theorem agr_facts (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hβ : ∀ i j, R i j → β i = β j) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (g : Finset (Fin k) → ℕ) (hagr : Agr x w β R c g) :
    (∀ t X, Menu β R t X → g X + X.sum hn = c) ∧
    (∀ t X, (∀ i, t < β i → i ∈ X) → (∀ i, β i < t → i ∉ X) →
      c ≤ g X + X.sum hn ∧
        (¬ (∀ i j, R i j → i ∈ X → j ∈ X) → c + 1 ≤ g X + X.sum hn)) := by
  have hmenu : ∀ t X, Menu β R t X → g X + X.sum hn = c := by
    intro t X hm
    have h1 := (hagr t X).2 hm
    rw [pr_eq x w hn β hhn, (pen_zero_iff w hw β t X).2 ⟨hm.1, hm.2.1⟩] at h1
    have : ((g X + X.sum hn : ℕ) : ℚ) = (c : ℚ) := by linarith
    exact_mod_cast this
  refine ⟨hmenu, fun t X h1 h2 => ?_⟩
  obtain ⟨M, hM⟩ := menu_above β R hβ t
  have hMmin := (hagr t M).1.2 hM
  have hMval := (hagr t M).2 hM
  have hpX := pr_eq x w hn β hhn g t X
  rw [(pen_zero_iff w hw β t X).2 ⟨h1, h2⟩] at hpX
  constructor
  · have h3 := hMmin X
    have : (c : ℚ) ≤ ((g X + X.sum hn : ℕ) : ℚ) := by linarith
    exact_mod_cast this
  · intro hnc
    have hnm : ¬ Menu β R t X := fun hm => hnc hm.2.2
    have h3 := mt (hagr t X).1.1 hnm
    obtain ⟨Y, hY⟩ := not_forall.1 h3
    have hY' := not_le.1 hY
    have h4 := hMmin Y
    have : (c : ℚ) < ((g X + X.sum hn : ℕ) : ℚ) := by linarith
    have : c < g X + X.sum hn := by exact_mod_cast this
    omega

theorem agr_of (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hβ : ∀ i j, R i j → β i = β j) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (g : Finset (Fin k) → ℕ)
    (h1 : ∀ X, c ≤ g X + X.sum hn)
    (h2 : ∀ X, g X + X.sum hn = c ↔ ∀ i j, R i j → i ∈ X → j ∈ X) : Agr x w β R c g := by
  intro t X
  have hB : ∀ Y, (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i) ≤ pr x w g t Y := by
    intro Y
    rw [pr_eq x w hn β hhn]
    have := pen_nonneg w β t Y
    have : (c : ℚ) ≤ ((g Y + Y.sum hn : ℕ) : ℚ) := by exact_mod_cast h1 Y
    linarith
  have hmenu : ∀ Z, Menu β R t Z →
      pr x w g t Z = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t - β i) := by
    intro Z hm
    rw [pr_eq x w hn β hhn, (pen_zero_iff w hw β t Z).2 ⟨hm.1, hm.2.1⟩, (h2 Z).2 hm.2.2]
  refine ⟨⟨fun hmin => ?_, fun hm Y => by rw [hmenu X hm]; exact hB Y⟩, hmenu X⟩
  obtain ⟨M, hM⟩ := menu_above β R hβ t
  have hle := hmin M
  rw [hmenu M hM, pr_eq x w hn β hhn] at hle
  have hp := pen_nonneg w β t X
  have hc' : (c : ℚ) ≤ ((g X + X.sum hn : ℕ) : ℚ) := by exact_mod_cast h1 X
  have e1 : ((g X + X.sum hn : ℕ) : ℚ) = c := by linarith
  have e2 : ∑ i ∈ X, (w i : ℚ) * (t - β i) = ∑ i, (w i : ℚ) * min 0 (t - β i) := by linarith
  have e1' : g X + X.sum hn = c := by exact_mod_cast e1
  obtain ⟨a1, a2⟩ := (pen_zero_iff w hw β t X).1 e2
  exact ⟨a1, a2, (h2 X).1 e1'⟩

end PEqualNP.Outside.L_lib_2741

namespace PEqualNP.Outside.L_lib_2741

open Finset
open Classical

variable {k : ℕ}

def Rel (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (i j : Fin k) : Prop := β i < β j ∨ R i j

def Pre (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) : Prop :=
  (∀ i, R i i) ∧ (∀ i j z, R i j → R j z → R i z) ∧ (∀ i j, R i j → β i = β j)

def Cov (R : Fin k → Fin k → Prop) (i j : Fin k) : Prop :=
  R i j ∧ ¬ R j i ∧ ¬ ∃ m, (R i m ∧ ¬ R m i) ∧ (R m j ∧ ¬ R j m)

theorem rel_trans {β : Fin k → ℚ} {R : Fin k → Fin k → Prop}
    (htrans : ∀ i j z, R i j → R j z → R i z) (hβ : ∀ i j, R i j → β i = β j)
    {i j z : Fin k} (h1 : Rel β R i j) (h2 : Rel β R j z) : Rel β R i z := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (by rw [← hβ j z h2]; exact h1)
  · rcases h2 with h2 | h2
    · exact Or.inl (by rw [hβ i j h1]; exact h2)
    · exact Or.inr (htrans i j z h1 h2)

theorem rel_le {β : Fin k → ℚ} {R : Fin k → Fin k → Prop} (hβ : ∀ i j, R i j → β i = β j)
    {i j : Fin k} (h : Rel β R i j) : β i ≤ β j := by
  rcases h with h | h
  · exact le_of_lt h
  · exact le_of_eq (hβ i j h)

theorem rel_R {β : Fin k → ℚ} {R : Fin k → Fin k → Prop}
    {i j : Fin k} (h : Rel β R i j) (h' : β j ≤ β i) : R i j := by
  rcases h with h | h
  · exact absurd h (not_lt.2 h')
  · exact h

theorem exists_finset (p : Fin k → Prop) : ∃ S : Finset (Fin k), ∀ z, z ∈ S ↔ p z :=
  ⟨Finset.univ.filter p, fun z => by simp⟩

noncomputable def Ws {l : ℕ} (u : Fin l → ℕ) (P : Fin l → Prop) : ℕ :=
  ∑ a, if P a then u a else 0

theorem Ws_mono {l : ℕ} (u : Fin l → ℕ) (P Q : Fin l → Prop)
    (h : ∀ a, 0 < u a → P a → Q a) : Ws u P ≤ Ws u Q := by
  unfold Ws
  apply Finset.sum_le_sum
  intro a _
  by_cases hP : P a
  · rcases Nat.eq_zero_or_pos (u a) with h0 | h0
    · simp [h0]
    · rw [if_pos hP, if_pos (h a h0 hP)]
  · rw [if_neg hP]; exact Nat.zero_le _

theorem Ws_congr {l : ℕ} (u : Fin l → ℕ) (P Q : Fin l → Prop)
    (h : ∀ a, 0 < u a → (P a ↔ Q a)) : Ws u P = Ws u Q :=
  le_antisymm (Ws_mono u P Q (fun a ha hp => (h a ha).1 hp))
    (Ws_mono u Q P (fun a ha hq => (h a ha).2 hq))

theorem Ws_split {l : ℕ} (u : Fin l → ℕ) (P Q : Fin l → Prop) :
    Ws u P = Ws u (fun a => P a ∧ Q a) + Ws u (fun a => P a ∧ ¬ Q a) := by
  unfold Ws
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

theorem Ws_ge {l : ℕ} (u : Fin l → ℕ) (P : Fin l → Prop) (a : Fin l) (h : P a) :
    u a ≤ Ws u P := by
  unfold Ws
  have h3 := Finset.single_le_sum (f := fun a => if P a then u a else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  simp only [if_pos h] at h3
  exact h3

theorem gs_diff {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)
    (A B : Finset (Fin k)) (hAB : A ⊆ B) :
    gs N u A = gs N u B + Ws u (fun a => N a ⊆ B ∧ ¬ N a ⊆ A) := by
  unfold gs Ws
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hA : N a ⊆ A
  · have hB : N a ⊆ B := hA.trans hAB
    simp [hA, hB]
  · by_cases hB : N a ⊆ B <;> simp [hA, hB]

theorem sum_split (hn : Fin k → ℕ) (S T D : Finset (Fin k)) (hST : S ⊆ T)
    (hD : ∀ j, j ∈ D ↔ j ∈ T ∧ j ∉ S) : T.sum hn = S.sum hn + D.sum hn := by
  have : D = T \ S := by ext j; rw [hD, Finset.mem_sdiff]
  rw [this, add_comm]; exact (Finset.sum_sdiff hST).symm

def Facts (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (hn : Fin k → ℕ) (c : ℕ)
    (g : Finset (Fin k) → ℕ) : Prop :=
  (∀ t X, Menu β R t X → g X + X.sum hn = c) ∧
    (∀ t X, (∀ i, t < β i → i ∈ X) → (∀ i, β i < t → i ∉ X) →
      c ≤ g X + X.sum hn ∧
        (¬ (∀ i j, R i j → i ∈ X → j ∈ X) → c + 1 ≤ g X + X.sum hn))

def Own {l : ℕ} (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (N : Fin l → Finset (Fin k))
    (i0 : Fin k) (a : Fin l) : Prop :=
  (∀ j ∈ N a, Rel β R i0 j) ∧ ∃ o ∈ N a, R o i0

def OwnC {l : ℕ} (β : Fin k → ℚ) (R : Fin k → Fin k → Prop) (N : Fin l → Finset (Fin k))
    (C : Finset (Fin k)) (a : Fin l) : Prop :=
  (∃ o ∈ N a, o ∈ C) ∧ ∀ j ∈ N a, ∀ i ∈ C, Rel β R i j

def badC (R : Fin k → Fin k → Prop) (C X : Finset (Fin k)) : Prop :=
  (∃ p ∈ C, p ∈ X) ∧ ((∃ q ∈ C, q ∉ X) ∨
    ∃ i ∈ C, ∃ d, Cov R i d ∧ ∀ d', R d d' → R d' d → d' ∉ X)

section Host

variable {β : Fin k → ℚ} {R : Fin k → Fin k → Prop} {hn : Fin k → ℕ} {c : ℕ} {l : ℕ}
  {N : Fin l → Finset (Fin k)} {u : Fin l → ℕ}

theorem menu_up (hP : Pre β R) (o : Fin k) (U U' : Finset (Fin k))
    (hU : ∀ j, j ∈ U ↔ Rel β R o j) (hU' : ∀ j, j ∈ U' ↔ Rel β R o j ∧ ¬ Rel β R j o) :
    Menu β R (β o) U ∧ Menu β R (β o) U' := by
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  have rt : ∀ {i j z}, Rel β R i j → Rel β R j z → Rel β R i z :=
    fun h1 h2 => rel_trans htrans hβ h1 h2
  have ltrel : ∀ {i j}, β i < β j → ¬ Rel β R j i :=
    fun h h' => absurd (rel_le hβ h') (not_le.2 h)
  exact ⟨⟨fun i hi => (hU i).2 (Or.inl hi), fun i hi hm => ltrel hi ((hU i).1 hm),
      fun i j hR hi => (hU j).2 (rt ((hU i).1 hi) (Or.inr hR))⟩,
    ⟨fun i hi => (hU' i).2 ⟨Or.inl hi, ltrel hi⟩, fun i hi hm => ltrel hi ((hU' i).1 hm).1,
      fun i j hR hi => (hU' j).2 ⟨rt ((hU' i).1 hi).1 (Or.inr hR),
        fun hjo => ((hU' i).1 hi).2 (rt (Or.inr hR) hjo)⟩⟩⟩

theorem root (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (a : Fin l) (hu : 0 < u a)
    (hne : (N a).Nonempty) : ∃ o ∈ N a, ∀ j ∈ N a, Rel β R o j := by
  have hP' := hP
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  have rt : ∀ {i j z}, Rel β R i j → Rel β R j z → Rel β R i z :=
    fun h1 h2 => rel_trans htrans hβ h1 h2
  have ltrel : ∀ {i j}, β i < β j → ¬ Rel β R j i :=
    fun h h' => absurd (rel_le hβ h') (not_le.2 h)
  obtain ⟨o, ho, hmin⟩ := Finset.exists_min_image (N a)
    (fun j => (Finset.univ.filter (fun z => Rel β R z j)).card) hne
  have hmin' : ∀ j ∈ N a, Rel β R j o → Rel β R o j := by
    intro j hj hjo
    have hsub : Finset.univ.filter (fun z => Rel β R z j) ⊆
        Finset.univ.filter (fun z => Rel β R z o) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact rt hz hjo
    have heq := Finset.eq_of_subset_of_card_le hsub (hmin j hj)
    have hoo : o ∈ Finset.univ.filter (fun z => Rel β R z o) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Or.inr (hrefl o)
    rw [← heq] at hoo
    simpa using hoo
  obtain ⟨F, hF1⟩ := exists_finset (fun j => Rel β R o j)
  obtain ⟨F', hF'⟩ := exists_finset (fun j => Rel β R o j ∧ ¬ Rel β R j o)
  obtain ⟨G, hG⟩ := exists_finset (fun j => Rel β R j o → Rel β R o j)
  obtain ⟨G', hG'⟩ := exists_finset (fun j => ¬ Rel β R j o)
  obtain ⟨mF, mF'⟩ := menu_up hP' o F F' hF1 hF'
  have mG : Menu β R (β o) G := ⟨fun i hi => (hG i).2 (fun _ => Or.inl hi),
    fun i hi hm => ltrel hi ((hG i).1 hm (Or.inl hi)),
    fun i j hR hi => (hG j).2 (fun hjo => rt ((hG i).1 hi (rt (Or.inr hR) hjo)) (Or.inr hR))⟩
  have mG' : Menu β R (β o) G' := ⟨fun i hi => (hG' i).2 (ltrel hi),
    fun i hi hm => (hG' i).1 hm (Or.inl hi),
    fun i j hR hi => (hG' j).2 (fun hjo => (hG' i).1 hi (rt (Or.inr hR) hjo))⟩
  have e1 := hF.1 _ _ mF
  have e2 := hF.1 _ _ mF'
  have e3 := hF.1 _ _ mG
  have e4 := hF.1 _ _ mG'
  have sF : F' ⊆ F := fun j hj => (hF1 j).2 ((hF' j).1 hj).1
  have sG : G' ⊆ G := fun j hj => (hG j).2 (fun h => absurd h ((hG' j).1 hj))
  obtain ⟨D, hD⟩ := exists_finset (fun j => Rel β R o j ∧ Rel β R j o)
  have h5 := sum_split hn F' F D sF (fun j => by
    rw [hD, hF1, hF']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h.2 h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by by_contra h3; exact h2 ⟨h1, h3⟩⟩)
  have h6 := sum_split hn G' G D sG (fun j => by
    rw [hD, hG, hG']
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun _ => h1, fun h => h h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : Rel β R j o := by
        by_contra h; exact h2 h
      exact ⟨h1 h3, h3⟩)
  have h7 := gs_diff N u F' F sF
  have h8 := gs_diff N u G' G sG
  have heq : Ws u (fun a => N a ⊆ F ∧ ¬ N a ⊆ F') = Ws u (fun a => N a ⊆ G ∧ ¬ N a ⊆ G') := by
    omega
  have key : N a ⊆ F := by
    by_contra hnF
    have hlt : Ws u (fun a => N a ⊆ F ∧ ¬ N a ⊆ F') <
        Ws u (fun a => N a ⊆ G ∧ ¬ N a ⊆ G') := by
      unfold Ws
      apply Finset.sum_lt_sum
      · intro b _
        by_cases hb : N b ⊆ F ∧ ¬ N b ⊆ F'
        · have hb' : N b ⊆ G ∧ ¬ N b ⊆ G' :=
            ⟨fun j hj => (hG j).2 (fun _ => (hF1 j).1 (hb.1 hj)),
              fun hsub => hb.2 (fun j hj => (hF' j).2 ⟨(hF1 j).1 (hb.1 hj), (hG' j).1 (hsub hj)⟩)⟩
          rw [if_pos hb, if_pos hb']
        · rw [if_neg hb]; exact Nat.zero_le _
      · refine ⟨a, Finset.mem_univ _, ?_⟩
        have ha' : N a ⊆ G ∧ ¬ N a ⊆ G' :=
          ⟨fun j hj => (hG j).2 (hmin' j hj), fun hsub => (hG' o).1 (hsub ho) (Or.inr (hrefl o))⟩
        rw [if_neg (fun h => hnF h.1), if_pos ha']
        exact hu
    omega
  exact ⟨o, ho, fun j hj => (hF1 j).1 (key hj)⟩

theorem own_core (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (i0 : Fin k)
    (X C : Finset (Fin k)) (hC : ∀ j, j ∈ C ↔ R i0 j ∧ R j i0) :
    ∃ Y : Finset (Fin k), (∀ i, β i0 < β i → i ∈ Y) ∧ (∀ i, β i < β i0 → i ∉ Y) ∧
      (∀ j, j ∈ Y ↔ (Rel β R i0 j ∧ ¬ Rel β R j i0) ∨ (j ∈ C ∧ j ∈ X)) ∧
      Ws u (fun a => Own β R N i0 a ∧ ∀ j ∈ N a, R j i0 → j ∈ X) + gs N u Y + Y.sum hn
        = c + ∑ j ∈ C, (if j ∈ X then hn j else 0) := by
  have hP' := hP
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  have ltrel : ∀ {i j}, β i < β j → ¬ Rel β R j i :=
    fun h h' => absurd (rel_le hβ h') (not_le.2 h)
  obtain ⟨U, hU⟩ := exists_finset (fun j => Rel β R i0 j)
  obtain ⟨U', hU'⟩ := exists_finset (fun j => Rel β R i0 j ∧ ¬ Rel β R j i0)
  obtain ⟨Y, hY⟩ := exists_finset
    (fun j => (Rel β R i0 j ∧ ¬ Rel β R j i0) ∨ (j ∈ C ∧ j ∈ X))
  have e1 := hF.1 _ _ (menu_up hP' i0 U U' hU hU').2
  have sU : U' ⊆ Y := fun j hj => (hY j).2 (Or.inl ((hU' j).1 hj))
  have h7 := gs_diff N u U' Y sU
  have hW : Ws u (fun a => N a ⊆ Y ∧ ¬ N a ⊆ U') =
      Ws u (fun a => Own β R N i0 a ∧ ∀ j ∈ N a, R j i0 → j ∈ X) := by
    apply Ws_congr
    intro a _
    constructor
    · rintro ⟨h1, h2⟩
      have hrel : ∀ j ∈ N a, Rel β R i0 j := by
        intro j hj
        rcases (hY j).1 (h1 hj) with h | h
        · exact h.1
        · exact Or.inr ((hC j).1 h.1).1
      refine ⟨⟨hrel, ?_⟩, ?_⟩
      · obtain ⟨j, hj, hjU⟩ := Finset.not_subset.1 h2
        rcases (hY j).1 (h1 hj) with h | h
        · exact absurd ((hU' j).2 h) hjU
        · exact ⟨j, hj, ((hC j).1 h.1).2⟩
      · intro j hj hji
        rcases (hY j).1 (h1 hj) with h | h
        · exact absurd (Or.inr hji) h.2
        · exact h.2
    · rintro ⟨⟨h1, o, ho, hoi⟩, h3⟩
      refine ⟨fun j hj => ?_, fun hsub => ?_⟩
      · by_cases hji : Rel β R j i0
        · have hRji : R j i0 := rel_R hji (rel_le hβ (h1 j hj))
          have hRij : R i0 j := rel_R (h1 j hj) (rel_le hβ hji)
          exact (hY j).2 (Or.inr ⟨(hC j).2 ⟨hRij, hRji⟩, h3 j hj hRji⟩)
        · exact (hY j).2 (Or.inl ⟨h1 j hj, hji⟩)
      · exact ((hU' o).1 (hsub ho)).2 (Or.inr hoi)
  have h5 : Y.sum hn = U'.sum hn + ∑ j ∈ C, (if j ∈ X then hn j else 0) := by
    rw [← Finset.sum_filter]
    apply sum_split hn U' Y _ sU
    intro j
    rw [Finset.mem_filter, hY, hU']
    constructor
    · rintro ⟨hjC, hjX⟩
      exact ⟨Or.inr ⟨hjC, hjX⟩, fun h => h.2 (Or.inr ((hC j).1 hjC).2)⟩
    · rintro ⟨h | h, h'⟩
      · exact absurd h h'
      · exact h
  refine ⟨Y, fun i hi => (hY i).2 (Or.inl ⟨Or.inl hi, ltrel hi⟩), fun i hi hm => ?_, hY, by omega⟩
  rcases (hY i).1 hm with h | h
  · exact ltrel hi h.1
  · have := hβ _ _ ((hC i).1 h.1).1; linarith

theorem own_total (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (i0 : Fin k)
    (C : Finset (Fin k)) (hC : ∀ j, j ∈ C ↔ R i0 j ∧ R j i0) :
    Ws u (Own β R N i0) = C.sum hn := by
  obtain ⟨Y, h1, h2, hY, hsum⟩ := own_core hP hF i0 Finset.univ C hC
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  have hcl : ∀ i j, R i j → i ∈ Y → j ∈ Y := by
    intro i j hR hi
    have hi0 : Rel β R i0 i := by
      rcases (hY i).1 hi with h | h
      · exact h.1
      · exact Or.inr ((hC i).1 h.1).1
    have hj0 : Rel β R i0 j := rel_trans htrans hβ hi0 (Or.inr hR)
    by_cases hji : Rel β R j i0
    · exact (hY j).2 (Or.inr ⟨(hC j).2 ⟨rel_R hj0 (rel_le hβ hji), rel_R hji (rel_le hβ hj0)⟩,
        Finset.mem_univ _⟩)
    · exact (hY j).2 (Or.inl ⟨hj0, hji⟩)
  have e := hF.1 _ _ ⟨h1, h2, hcl⟩
  have e2 : Ws u (fun a => Own β R N i0 a ∧ ∀ j ∈ N a, R j i0 → j ∈ (Finset.univ : Finset (Fin k)))
      = Ws u (Own β R N i0) :=
    Ws_congr u _ _ (fun a _ => ⟨fun h => h.1, fun h => ⟨h, fun j _ _ => Finset.mem_univ _⟩⟩)
  have e3 : ∑ j ∈ C, (if j ∈ (Finset.univ : Finset (Fin k)) then hn j else 0) = C.sum hn :=
    Finset.sum_congr rfl (fun j _ => by rw [if_pos (Finset.mem_univ _)])
  omega

theorem own_bound (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (i0 : Fin k)
    (X C : Finset (Fin k)) (hC : ∀ j, j ∈ C ↔ R i0 j ∧ R j i0) :
    (∑ j ∈ C, if j ∈ X then 0 else hn j) +
      (if (∃ p ∈ C, p ∈ X) ∧ (∃ q ∈ C, q ∉ X) then 1 else 0)
      ≤ Ws u (fun a => Own β R N i0 a ∧ ¬ N a ⊆ X) := by
  obtain ⟨Y, h1, h2, hY, hsum⟩ := own_core hP hF i0 X C hC
  have hA2 := hF.2 (β i0) Y h1 h2
  have htot := own_total hP hF i0 C hC
  have hsp := Ws_split u (Own β R N i0) (fun a => ∀ j ∈ N a, R j i0 → j ∈ X)
  beta_reduce at hsp
  have hmono : Ws u (fun a => Own β R N i0 a ∧ ¬ ∀ j ∈ N a, R j i0 → j ∈ X) ≤
      Ws u (fun a => Own β R N i0 a ∧ ¬ N a ⊆ X) :=
    Ws_mono _ _ _ (fun a _ h => ⟨h.1, fun hs => h.2 (fun j hj _ => hs hj)⟩)
  have hsumC : C.sum hn = (∑ j ∈ C, if j ∈ X then hn j else 0) +
      ∑ j ∈ C, if j ∈ X then 0 else hn j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  split_ifs with hpart
  · obtain ⟨⟨p, hpC, hpX⟩, q, hqC, hqX⟩ := hpart
    have hnc : ¬ (∀ i j, R i j → i ∈ Y → j ∈ Y) := by
      intro hcl
      have hpY : p ∈ Y := (hY p).2 (Or.inr ⟨hpC, hpX⟩)
      have hpq : R p q := htrans _ _ _ ((hC p).1 hpC).2 ((hC q).1 hqC).1
      rcases (hY q).1 (hcl p q hpq hpY) with h | h
      · exact h.2 (Or.inr ((hC q).1 hqC).2)
      · exact hqX h.2
    have := hA2.2 hnc
    omega
  · have := hA2.1
    omega

theorem link (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (i0 d : Fin k)
    (hcov : Cov R i0 d) :
    ∃ a, 0 < u a ∧ Own β R N i0 a ∧ ∃ d' ∈ N a, R d d' ∧ R d' d := by
  by_contra hno
  have hno' : ∀ a, 0 < u a → Own β R N i0 a → ∀ d' ∈ N a, ¬ (R d d' ∧ R d' d) := by
    intro a hu ho d' hd' hdd; exact hno ⟨a, hu, ho, d', hd', hdd⟩
  have hP' := hP
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  have rt : ∀ {i j z}, Rel β R i j → Rel β R j z → Rel β R i z :=
    fun h1 h2 => rel_trans htrans hβ h1 h2
  have ltrel : ∀ {i j}, β i < β j → ¬ Rel β R j i :=
    fun h h' => absurd (rel_le hβ h') (not_le.2 h)
  obtain ⟨hid, hndi, hnom⟩ := hcov
  obtain ⟨Up, hUp⟩ := exists_finset (fun j => Rel β R i0 j)
  obtain ⟨U', hU'⟩ := exists_finset (fun j => Rel β R i0 j ∧ ¬ Rel β R j i0)
  obtain ⟨Y, hY⟩ := exists_finset (fun j => Rel β R i0 j ∧ ¬ (R d j ∧ R j d))
  obtain ⟨D, hD⟩ := exists_finset (fun j => R d j ∧ R j d)
  have e1 := hF.1 _ _ (menu_up hP' i0 Up U' hUp hU').1
  have hβd : β i0 = β d := hβ _ _ hid
  have hal1 : ∀ i, β i0 < β i → i ∈ Y := fun i hi =>
    (hY i).2 ⟨Or.inl hi, fun h => by have := hβ _ _ h.1; linarith⟩
  have hal2 : ∀ i, β i < β i0 → i ∉ Y := fun i hi hm => ltrel hi ((hY i).1 hm).1
  have hnc : ¬ (∀ i j, R i j → i ∈ Y → j ∈ Y) := by
    intro hcl
    have hi0 : i0 ∈ Y := (hY i0).2 ⟨Or.inr (hrefl i0), fun h => hndi h.1⟩
    exact ((hY d).1 (hcl i0 d hid hi0)).2 ⟨hrefl d, hrefl d⟩
  have e2 := (hF.2 (β i0) Y hal1 hal2).2 hnc
  have sY : Y ⊆ Up := fun j hj => (hUp j).2 ((hY j).1 hj).1
  have h7 := gs_diff N u Y Up sY
  have h5 := sum_split hn Y Up D sY (fun j => by
    rw [hD, hUp, hY]
    constructor
    · intro h; exact ⟨rt (Or.inr hid) (Or.inr h.1), fun h' => h'.2 h⟩
    · rintro ⟨h1, h2⟩; by_contra h3; exact h2 ⟨h1, h3⟩)
  have htot := own_total hP' hF d D hD
  have hW : Ws u (fun a => N a ⊆ Up ∧ ¬ N a ⊆ Y) = Ws u (Own β R N d) := by
    apply Ws_congr
    intro a hu
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, hj, hjY⟩ := Finset.not_subset.1 h2
      have hjUp := (hUp j).1 (h1 hj)
      have hjD : R d j ∧ R j d := by
        by_contra h; exact hjY ((hY j).2 ⟨hjUp, h⟩)
      obtain ⟨o, ho, hroot⟩ := root hP' hF a hu ⟨j, hj⟩
      have hio : Rel β R i0 o := (hUp o).1 (h1 ho)
      have hoj : Rel β R o j := hroot j hj
      have hβj : β j = β d := (hβ _ _ hjD.2)
      have b1 := rel_le hβ hio
      have b2 := rel_le hβ hoj
      have hRio : R i0 o := rel_R hio (by linarith)
      have hRoj : R o j := rel_R hoj (by linarith)
      have hRod : R o d := htrans _ _ _ hRoj hjD.2
      by_cases hoi : R o i0
      · exact absurd hjD (hno' a hu ⟨fun j' hj' => (hUp j').1 (h1 hj'), o, ho, hoi⟩ j hj)
      · by_cases hdo : R d o
        · exact ⟨fun j' hj' => rt (Or.inr hdo) (hroot j' hj'), o, ho, hRod⟩
        · exact absurd ⟨o, ⟨hRio, hoi⟩, ⟨hRod, hdo⟩⟩ hnom
    · rintro ⟨h1, o, ho, hod⟩
      refine ⟨fun j hj => (hUp j).2 (rt (Or.inr hid) (h1 j hj)), fun hsub => ?_⟩
      have hdo : R d o := rel_R (h1 o ho) (le_of_eq (hβ _ _ hod))
      exact ((hY o).1 (hsub ho)).2 ⟨hdo, hod⟩
  omega

theorem ownC_iff (hP : Pre β R) (i0 : Fin k) (C : Finset (Fin k))
    (hC : ∀ j, j ∈ C ↔ R i0 j ∧ R j i0) (a : Fin l) :
    OwnC β R N C a ↔ Own β R N i0 a := by
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  constructor
  · rintro ⟨⟨o, ho, hoC⟩, h2⟩
    exact ⟨fun j hj => h2 j hj i0 ((hC i0).2 ⟨hrefl i0, hrefl i0⟩), o, ho, ((hC o).1 hoC).2⟩
  · rintro ⟨h1, o, ho, hoi⟩
    exact ⟨⟨o, ho, (hC o).2 ⟨rel_R (h1 o ho) (le_of_eq (hβ _ _ hoi)), hoi⟩⟩,
      fun j hj i hi => rel_trans htrans hβ (Or.inr ((hC i).1 hi).2) (h1 j hj)⟩

theorem cl_eq (hP : Pre β R) (cl : Fin k → Finset (Fin k))
    (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i) {i j : Fin k} (hj : j ∈ cl i) : cl j = cl i := by
  obtain ⟨hrefl, htrans, hβ⟩ := hP
  obtain ⟨h1, h2⟩ := (hcl i j).1 hj
  ext z
  rw [hcl, hcl]
  exact ⟨fun h => ⟨htrans _ _ _ h1 h.1, htrans _ _ _ h.2 h2⟩,
    fun h => ⟨htrans _ _ _ h2 h.1, htrans _ _ _ h.2 h1⟩⟩

theorem sum_classes (hP : Pre β R) (cl : Fin k → Finset (Fin k))
    (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i) (classes : Finset (Finset (Fin k)))
    (hcls : ∀ C, C ∈ classes ↔ ∃ i, C = cl i) (f : Fin k → ℕ) :
    ∑ C ∈ classes, ∑ j ∈ C, f j = ∑ j, f j := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := cl) (s := Finset.univ) (t := classes)
    (fun j _ => (hcls _).2 ⟨j, rfl⟩) f]
  apply Finset.sum_congr rfl
  intro C hC
  obtain ⟨i, rfl⟩ := (hcls C).1 hC
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj; exact cl_eq hP cl hcl hj
  · intro h; rw [← h]; exact (hcl j j).2 ⟨hP.1 j, hP.1 j⟩

theorem global (hP : Pre β R) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k))
    (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i) (classes : Finset (Finset (Fin k)))
    (hcls : ∀ C, C ∈ classes ↔ ∃ i, C = cl i) (X : Finset (Fin k))
    (lb : Finset (Fin k) → ℕ)
    (hlb : ∀ C ∈ classes, (∑ j ∈ C, if j ∈ X then 0 else hn j) + lb C
      ≤ Ws u (fun a => OwnC β R N C a ∧ ¬ N a ⊆ X)) :
    c + ∑ C ∈ classes, lb C ≤ gs N u X + X.sum hn := by
  have hβ := hP.2.2
  have step1 : ∑ C ∈ classes, Ws u (fun a => OwnC β R N C a ∧ ¬ N a ⊆ X) ≤ gs N u X := by
    unfold Ws gs
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    by_cases hX : N a ⊆ X
    · rw [if_pos hX]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro C _
      rw [if_neg (fun h => h.2 hX)]
    · rw [if_neg hX]
      by_cases hex : ∃ C0 ∈ classes, OwnC β R N C0 a
      · obtain ⟨C0, hC0, hown0⟩ := hex
        rw [Finset.sum_eq_single C0]
        · split_ifs <;> simp
        · intro C hC hne
          rw [if_neg]
          rintro ⟨hown, _⟩
          apply hne
          obtain ⟨i, rfl⟩ := (hcls C).1 hC
          obtain ⟨i', rfl⟩ := (hcls C0).1 hC0
          obtain ⟨⟨o, ho, hoC⟩, h2⟩ := hown
          obtain ⟨⟨o', ho', hoC'⟩, h2'⟩ := hown0
          have r1 : Rel β R o o' := h2 o' ho' o hoC
          have r2 : Rel β R o' o := h2' o ho o' hoC'
          have R1 : R o o' := rel_R r1 (rel_le hβ r2)
          have R2 : R o' o := rel_R r2 (rel_le hβ r1)
          rw [← cl_eq hP cl hcl hoC, ← cl_eq hP cl hcl hoC']
          exact cl_eq hP cl hcl ((hcl o' o).2 ⟨R2, R1⟩)
        · intro h; exact absurd hC0 h
      · apply le_trans (le_of_eq (Finset.sum_eq_zero _)) (Nat.zero_le _)
        intro C hC
        rw [if_neg (fun h => hex ⟨C, hC, h.1⟩)]
  have step2 : ∑ C ∈ classes, (∑ j ∈ C, if j ∈ X then 0 else hn j) + X.sum hn = c := by
    rw [sum_classes hP cl hcl classes hcls (fun j => if j ∈ X then 0 else hn j), ← hc]
    have : X.sum hn = ∑ j, if j ∈ X then hn j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have step3 : ∑ C ∈ classes, ((∑ j ∈ C, if j ∈ X then 0 else hn j) + lb C) ≤
      ∑ C ∈ classes, Ws u (fun a => OwnC β R N C a ∧ ¬ N a ⊆ X) := Finset.sum_le_sum hlb
  rw [Finset.sum_add_distrib] at step3
  omega

theorem cov_left (htrans : ∀ i j z, R i j → R j z → R i z) {i i0 d : Fin k}
    (h1 : R i0 i) (h2 : R i i0) (hc : Cov R i d) : Cov R i0 d :=
  ⟨htrans _ _ _ h1 hc.1, fun h => hc.2.1 (htrans _ _ _ h h1),
    fun ⟨m, ⟨a1, a2⟩, a3⟩ => hc.2.2 ⟨m, ⟨htrans _ _ _ h2 a1, fun h => a2 (htrans _ _ _ h h2)⟩, a3⟩⟩

theorem class_bound (hP : Pre β R) (hF : Facts β R hn c (gs N u))
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (i0 : Fin k) (X : Finset (Fin k)) :
    (∑ j ∈ cl i0, if j ∈ X then 0 else hn j) + (if badC R (cl i0) X then 1 else 0)
      ≤ Ws u (fun a => OwnC β R N (cl i0) a ∧ ¬ N a ⊆ X) := by
  have hC := hcl i0
  rw [Ws_congr u _ (fun a => Own β R N i0 a ∧ ¬ N a ⊆ X)
    (fun a _ => by rw [ownC_iff hP i0 (cl i0) hC])]
  have hb := own_bound hP hF i0 X (cl i0) hC
  by_cases hpart : (∃ p ∈ cl i0, p ∈ X) ∧ (∃ q ∈ cl i0, q ∉ X)
  · rw [if_pos hpart] at hb
    split_ifs <;> omega
  · rw [if_neg hpart] at hb
    by_cases hbad : badC R (cl i0) X
    · rw [if_pos hbad]
      obtain ⟨hhit, hq | ⟨i, hi, d, hcov, hd⟩⟩ := hbad
      · exact absurd ⟨hhit, hq⟩ hpart
      · have hfull : ∀ j ∈ cl i0, j ∈ X := by
          intro j hj
          by_contra hjX
          exact hpart ⟨hhit, j, hj, hjX⟩
        have hz : (∑ j ∈ cl i0, if j ∈ X then 0 else hn j) = 0 :=
          Finset.sum_eq_zero (fun j hj => by rw [if_pos (hfull j hj)])
        rw [hz]
        have hcov0 : Cov R i0 d := cov_left hP.2.1 ((hC i).1 hi).1 ((hC i).1 hi).2 hcov
        obtain ⟨a, hu, hown, d', hd', hdd⟩ := link hP hF i0 d hcov0
        have hnX : ¬ N a ⊆ X := fun hs => hd d' hdd.1 hdd.2 (hs hd')
        have h3 := Ws_ge u (fun a => Own β R N i0 a ∧ ¬ N a ⊆ X) a ⟨hown, hnX⟩
        omega
    · rw [if_neg hbad]; omega

theorem bad_global (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (classes : Finset (Finset (Fin k))) (hcls : ∀ C, C ∈ classes ↔ ∃ i, C = cl i)
    (X : Finset (Fin k)) :
    c + ∑ C ∈ classes, (if badC R C X then 1 else 0) ≤ gs N u X + X.sum hn :=
  global hP hc cl hcl classes hcls X (fun C => if badC R C X then 1 else 0)
    (fun C hC => by
      obtain ⟨i, rfl⟩ := (hcls C).1 hC
      exact class_bound hP hF cl hcl i X)

theorem bad_one (hP : Pre β R) (hF : Facts β R hn c (gs N u)) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (i0 : Fin k) (X : Finset (Fin k)) (hbad : badC R (cl i0) X) :
    c + 1 ≤ gs N u X + X.sum hn := by
  have h := bad_global hP hF hc cl hcl (Finset.univ.image cl)
    (fun C => by simp only [Finset.mem_image, Finset.mem_univ, true_and]; exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩) X
  have h2 : (if badC R (cl i0) X then 1 else 0) ≤
      ∑ C ∈ Finset.univ.image cl, (if badC R C X then 1 else 0) :=
    Finset.single_le_sum (f := fun C => if badC R C X then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem cl (Finset.mem_univ i0))
  rw [if_pos hbad] at h2
  omega

end Host

end PEqualNP.Outside.L_lib_2741

namespace PEqualNP.Outside.L_lib_2741

open Finset
open Classical

variable {k : ℕ}

theorem tau_host (hn : Fin k → ℕ) (τ : Fin k → Finset (Fin k)) :
    ∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ), ∀ X,
      gs N u X = ∑ i, (if i ∈ X then 0 else hn i - 1) + ∑ i, (if τ i ⊆ X then 0 else 1) := by
  refine ⟨k + k, Fin.append (fun i => {i}) τ, Fin.append (fun i => hn i - 1) (fun _ => 1),
    fun X => ?_⟩
  unfold gs
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Finset.singleton_subset_iff]

theorem tau_special (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (τ : Fin k → Finset (Fin k)) (ha : ∀ i, i ∈ τ i) (hb : ∀ i, ∀ j ∈ τ i, R i j)
    (hcl : ∀ X : Finset (Fin k), (∀ i ∈ X, τ i ⊆ X) → ∀ i j, R i j → i ∈ X → j ∈ X)
    (X0 : Finset (Fin k)) (b0 : Fin k) (h0 : ∀ i ∈ X0, i ≠ b0 → τ i ⊆ X0) :
    ∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ),
      Agr x w β R c (gs N u) ∧ gs N u X0 + X0.sum hn ≤ c + 1 := by
  obtain ⟨l, N, u, hg⟩ := tau_host hn τ
  have hval : ∀ X, gs N u X + X.sum hn =
      c + ∑ i, (if i ∈ X ∧ ¬ τ i ⊆ X then 1 else 0) := by
    intro X
    have h1 : X.sum hn = ∑ j, if j ∈ X then hn j else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [hg, h1, ← hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hp := hpos i
    by_cases hi : i ∈ X
    · rw [if_pos hi, if_pos hi]
      by_cases ht : τ i ⊆ X
      · rw [if_pos ht, if_neg (fun h => h.2 ht)]; omega
      · rw [if_neg ht, if_pos ⟨hi, ht⟩]; omega
    · have ht : ¬ τ i ⊆ X := fun h => hi (h (ha i))
      rw [if_neg hi, if_neg ht, if_neg hi, if_neg (fun h => hi h.1)]; omega
  refine ⟨l, N, u, agr_of x w hn hw β R hP.2.2 c hhn (gs N u)
    (fun X => by rw [hval]; omega) (fun X => ?_), ?_⟩
  · rw [hval]
    constructor
    · intro h
      have h0' : ∑ i, (if i ∈ X ∧ ¬ τ i ⊆ X then 1 else 0) = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at h0'
      apply hcl X
      intro i hi
      by_contra ht
      have h3 := h0' i (Finset.mem_univ _)
      rw [if_pos ⟨hi, ht⟩] at h3
      exact one_ne_zero h3
    · intro h
      have h3 : ∑ i, (if i ∈ X ∧ ¬ τ i ⊆ X then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨hi, ht⟩
        exact ht (fun j hj => h i j (hb i j hj) hi)
      omega
  · rw [hval]
    have h3 : ∑ i, (if i ∈ X0 ∧ ¬ τ i ⊆ X0 then 1 else 0) ≤ ∑ i, (if i = b0 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ X0 ∧ ¬ τ i ⊆ X0
      · have hib : i = b0 := by
          by_contra hne; exact hi.2 (h0 i hi.1 hne)
        rw [if_pos hi, if_pos hib]
      · rw [if_neg hi]; exact Nat.zero_le _
    have h4 : ∑ i : Fin k, (if i = b0 then 1 else 0) = 1 := by simp
    omega

theorem pair_host (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (a b : Fin k) (hab : a ≠ b) (h1 : R a b) (h2 : R b a) :
    ∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ),
      Agr x w β R c (gs N u) ∧ gs N u {a, b} + (hn a + hn b) ≤ c + 1 := by
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : Fin k → Finset (Fin k), τ a = {a, b} ∧
      ∀ i, i ≠ a → ∀ j, j ∈ τ i ↔ R i j :=
    ⟨fun i => if i = a then {a, b} else Finset.univ.filter (R i), by simp,
      fun i hi j => by simp [hi]⟩
  obtain ⟨l, N, u, hA, hv⟩ := tau_special x w hn hw β R hP c hhn hpos hc τ
    (fun i => by
      by_cases hi : i = a
      · rw [hi, hτ1]; simp
      · exact (hτ2 i hi i).2 (hrefl i))
    (fun i j hj => by
      by_cases hi : i = a
      · rw [hi, hτ1] at hj
        rw [hi]
        rcases Finset.mem_insert.1 hj with h | h
        · rw [h]; exact hrefl _
        · rw [Finset.mem_singleton.1 h]; exact h1
      · exact (hτ2 i hi j).1 hj)
    (fun X hX i j hR hi => by
      by_cases hia : i = a
      · have hsub := hX i hi
        rw [hia, hτ1] at hsub
        have hbX : b ∈ X := hsub (by simp)
        rw [hia] at hR
        exact hX b hbX ((hτ2 b (Ne.symm hab) j).2 (htrans _ _ _ h2 hR))
      · exact hX i hi ((hτ2 i hia j).2 hR))
    {a, b} b
    (fun i hi hne => by
      have hia : i = a := by
        rcases Finset.mem_insert.1 hi with h | h
        · exact h
        · exact absurd (Finset.mem_singleton.1 h) hne
      rw [hia, hτ1])
  rw [Finset.sum_pair hab] at hv
  exact ⟨l, N, u, hA, hv⟩

theorem class_host (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (d2 : Fin k) (Y : Finset (Fin k)) (hY : ∀ j, j ∈ Y ↔ (R d2 j ∧ R j d2 → j = d2)) :
    ∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ),
      Agr x w β R c (gs N u) ∧ gs N u Y + Y.sum hn ≤ c + 1 := by
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ : Fin k → Finset (Fin k),
      (∀ i, (R d2 i ∧ R i d2) → ∀ j, j ∈ τ i ↔ R i j) ∧
      (∀ i, ¬ (R d2 i ∧ R i d2) → ∀ j, j ∈ τ i ↔ R i j ∧ j ∈ Y) :=
    ⟨fun i => if (R d2 i ∧ R i d2) then Finset.univ.filter (R i)
        else Finset.univ.filter (fun j => R i j ∧ j ∈ Y),
      fun i hi j => by simp [hi], fun i hi j => by simp [hi]⟩
  refine tau_special x w hn hw β R hP c hhn hpos hc τ ?_ ?_ ?_ Y d2 ?_
  · intro i
    by_cases hi : R d2 i ∧ R i d2
    · exact (hτ1 i hi i).2 (hrefl i)
    · exact (hτ2 i hi i).2 ⟨hrefl i, (hY i).2 (fun h => absurd h hi)⟩
  · intro i j hj
    by_cases hi : R d2 i ∧ R i d2
    · exact (hτ1 i hi j).1 hj
    · exact ((hτ2 i hi j).1 hj).1
  · intro X hX i j hR hiX
    by_cases hi : R d2 i ∧ R i d2
    · exact hX i hiX ((hτ1 i hi j).2 hR)
    · by_cases hj : j ∈ Y
      · exact hX i hiX ((hτ2 i hi j).2 ⟨hR, hj⟩)
      · have hjD : R d2 j ∧ R j d2 := by
          by_contra h; exact hj ((hY j).2 (fun h' => absurd h' h))
        have hd2 : d2 ∈ τ i :=
          (hτ2 i hi d2).2 ⟨htrans _ _ _ hR hjD.2, (hY d2).2 (fun _ => rfl)⟩
        have hd2X := hX i hiX hd2
        exact hX d2 hd2X ((hτ1 d2 ⟨hrefl d2, hrefl d2⟩ j).2 hjD.1)
  · intro i hi hne j hj
    have hnD : ¬ (R d2 i ∧ R i d2) := fun h => hne ((hY i).1 hi h)
    exact ((hτ2 i hnD j).1 hj).2

theorem sub_char (M : Finset (Fin k)) (a b c : Fin k) (hP : M ⊆ {a, b, c})
    (S : Finset (Fin k)) :
    M ⊆ S ↔ (a ∈ M → a ∈ S) ∧ (b ∈ M → b ∈ S) ∧ (c ∈ M → c ∈ S) := by
  constructor
  · intro h
    exact ⟨fun x => h x, fun x => h x, fun x => h x⟩
  · rintro ⟨h1, h2, h3⟩ j hj
    rcases Finset.mem_insert.1 (hP hj) with h | h
    · rw [h] at hj ⊢; exact h1 hj
    · rcases Finset.mem_insert.1 h with h | h
      · rw [h] at hj ⊢; exact h2 hj
      · rw [Finset.mem_singleton.1 h] at hj ⊢; exact h3 hj

theorem ie_point (M : Finset (Fin k)) (v : ℕ) (a b c : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (if M ⊆ {a, b, c} then 0 else v) + (if M ⊆ {a} then 0 else v) +
      (if M ⊆ {b} then 0 else v) + (if M ⊆ {c} then 0 else v)
    ≤ (if M ⊆ {a, b} then 0 else v) + (if M ⊆ {a, c} then 0 else v) +
      (if M ⊆ {b, c} then 0 else v) + (if M ⊆ ∅ then 0 else v) := by
  by_cases hP : M ⊆ {a, b, c}
  · have hs := sub_char M a b c hP
    have e1 : M ⊆ {a} ↔ b ∉ M ∧ c ∉ M := by
      rw [hs]
      simp only [Finset.mem_singleton, hab.symm, hac.symm, imp_false, imp_true_iff, true_and]
    have e2 : M ⊆ {b} ↔ a ∉ M ∧ c ∉ M := by
      rw [hs]
      simp only [Finset.mem_singleton, hab, hbc.symm, imp_false, imp_true_iff, true_and,
        and_true]
    have e3 : M ⊆ {c} ↔ a ∉ M ∧ b ∉ M := by
      rw [hs]
      simp only [Finset.mem_singleton, hac, hbc, imp_false, imp_true_iff, and_true]
    have e4 : M ⊆ {a, b} ↔ c ∉ M := by
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, hac.symm, hbc.symm, true_or, or_true,
        or_self, imp_false, imp_true_iff, true_and]
    have e5 : M ⊆ {a, c} ↔ b ∉ M := by
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, hab.symm, hbc, true_or, or_true,
        or_self, imp_false, imp_true_iff, true_and, and_true]
    have e6 : M ⊆ {b, c} ↔ a ∉ M := by
      rw [hs]
      simp only [Finset.mem_insert, Finset.mem_singleton, hab, hac, true_or, or_true,
        or_self, imp_false, imp_true_iff, and_true]
    have e7 : M ⊆ ∅ ↔ a ∉ M ∧ b ∉ M ∧ c ∉ M := by
      rw [hs]
      simp only [Finset.notMem_empty, imp_false]
    rw [if_pos hP, if_congr e1 rfl rfl, if_congr e2 rfl rfl, if_congr e3 rfl rfl,
      if_congr e4 rfl rfl, if_congr e5 rfl rfl, if_congr e6 rfl rfl, if_congr e7 rfl rfl]
    by_cases ha : a ∈ M <;> by_cases hb : b ∈ M <;> by_cases hc : c ∈ M <;>
      simp only [ha, hb, hc, not_true_eq_false, not_false_eq_true, and_true, and_false,
        true_and, false_and, and_self, if_true, if_false] <;> omega
  · have hn : ∀ S : Finset (Fin k), S ⊆ {a, b, c} → ¬ M ⊆ S := fun S hS h => hP (h.trans hS)
    rw [if_neg hP, if_neg (hn {a} (by simp)), if_neg (hn {b} (by simp)),
      if_neg (hn {c} (by simp)), if_neg (hn {a, b} (by intro z; simp; tauto)),
      if_neg (hn {a, c} (by intro z; simp; tauto)),
      if_neg (hn {b, c} (by intro z; simp; tauto)), if_neg (hn ∅ (by simp))]

theorem ie {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ) (a b c : Fin k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    gs N u {a, b, c} + gs N u {a} + gs N u {b} + gs N u {c}
      ≤ gs N u {a, b} + gs N u {a, c} + gs N u {b, c} + gs N u ∅ := by
  unfold gs
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun e _ => ie_point (N e) (u e) a b c hab hac hbc)

end PEqualNP.Outside.L_lib_2741

namespace PEqualNP.Outside.L_lib_2741

open Finset
open Classical

variable {k : ℕ}

theorem no_triple (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)
    (hagr : Agr x w β R c (gs N u))
    (hopt : ∀ (m : ℕ) (V : Fin m → Finset (Fin k)) (v : Fin m → ℕ),
      Agr x w β R c (gs V v) → ∀ X, gs N u X ≤ gs V v X)
    (i0 a b c' : Fin k) (ha : a ∈ cl i0) (hb : b ∈ cl i0) (hc' : c' ∈ cl i0)
    (hab : a ≠ b) (hac : a ≠ c') (hbc : b ≠ c')
    (hbad : badC R (cl i0) {a, b, c'}) : False := by
  have hF : Facts β R hn c (gs N u) := agr_facts x w hn hw β R hP.2.2 c hhn (gs N u) hagr
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  have Rab : ∀ {p q}, p ∈ cl i0 → q ∈ cl i0 → R p q :=
    fun hp hq => htrans _ _ _ ((hcl _ _).1 hp).2 ((hcl _ _).1 hq).1
  have l3 := bad_one hP hF hc cl hcl i0 {a, b, c'} hbad
  have la := bad_one hP hF hc cl hcl i0 {a}
    ⟨⟨a, ha, by simp⟩, Or.inl ⟨b, hb, by simp [hab.symm]⟩⟩
  have lb := bad_one hP hF hc cl hcl i0 {b}
    ⟨⟨b, hb, by simp⟩, Or.inl ⟨a, ha, by simp [hab]⟩⟩
  have lc := bad_one hP hF hc cl hcl i0 {c'}
    ⟨⟨c', hc', by simp⟩, Or.inl ⟨a, ha, by simp [hac]⟩⟩
  obtain ⟨l1, N1, u1, hA1, hv1⟩ :=
    pair_host x w hn hw β R hP c hhn hpos hc a b hab (Rab ha hb) (Rab hb ha)
  obtain ⟨l2, N2, u2, hA2, hv2⟩ :=
    pair_host x w hn hw β R hP c hhn hpos hc a c' hac (Rab ha hc') (Rab hc' ha)
  obtain ⟨l3', N3, u3, hA3, hv3⟩ :=
    pair_host x w hn hw β R hP c hhn hpos hc b c' hbc (Rab hb hc') (Rab hc' hb)
  have o1 := hopt _ _ _ hA1 {a, b}
  have o2 := hopt _ _ _ hA2 {a, c'}
  have o3 := hopt _ _ _ hA3 {b, c'}
  obtain ⟨t, ht⟩ : ∃ t : ℚ, ∀ i, β i ≤ t :=
    ⟨∑ i, |β i|, fun i => le_trans (le_abs_self _)
      (Finset.single_le_sum (f := fun i => |β i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i))⟩
  have l0 := hF.1 t ∅ ⟨fun i hi => absurd hi (not_lt.2 (ht i)),
    fun i _ => Finset.notMem_empty i, fun i j _ hi => absurd hi (Finset.notMem_empty i)⟩
  have hie := ie N u a b c' hab hac hbc
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at l3
  rw [Finset.sum_singleton] at la lb lc
  rw [Finset.sum_empty] at l0
  omega

theorem no_fat_succ (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)
    (hagr : Agr x w β R c (gs N u))
    (hopt : ∀ (m : ℕ) (V : Fin m → Finset (Fin k)) (v : Fin m → ℕ),
      Agr x w β R c (gs V v) → ∀ X, gs N u X ≤ gs V v X)
    (i0 d : Fin k) (hcov : Cov R i0 d) (h2 : 2 ≤ (cl d).card) : False := by
  have hF : Facts β R hn c (gs N u) := agr_facts x w hn hw β R hP.2.2 c hhn (gs N u) hagr
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  obtain ⟨a0, hu0, hown0, d', hd', hdd⟩ := link hP hF i0 d hcov
  have hd'cl : d' ∈ cl d := (hcl d d').2 hdd
  obtain ⟨d2, hd2, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (cl d).card) d'
  obtain ⟨hd2a, hd2b⟩ := (hcl d d2).1 hd2
  obtain ⟨Y, hY⟩ := exists_finset (fun j => (R d2 j ∧ R j d2 → j = d2))
  obtain ⟨l1, N1, u1, hA1, hv1⟩ := class_host x w hn hw β R hP c hhn hpos hc d2 Y hY
  have o1 := hopt _ _ _ hA1 Y
  have hne_cl : cl i0 ≠ cl d := by
    intro h
    have hd : d ∈ cl i0 := by rw [h]; exact (hcl d d).2 ⟨hrefl d, hrefl d⟩
    exact hcov.2.1 ((hcl i0 d).1 hd).2
  have hcls : ∀ C, C ∈ Finset.univ.image cl ↔ ∃ i, C = cl i := fun C => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  have hd'Y : d' ∉ Y := fun h =>
    hne.symm ((hY d').1 h ⟨htrans _ _ _ hd2b hdd.1, htrans _ _ _ hdd.2 hd2a⟩)
  have hlb : ∀ C ∈ Finset.univ.image cl, (∑ j ∈ C, if j ∈ Y then 0 else hn j) +
      (if C = cl i0 ∨ C = cl d then 1 else 0)
      ≤ Ws u (fun a => OwnC β R N C a ∧ ¬ N a ⊆ Y) := by
    intro C hC
    obtain ⟨i, rfl⟩ := (hcls C).1 hC
    have hcb := class_bound hP hF cl hcl i Y
    by_cases h1 : cl i = cl i0
    · rw [if_pos (Or.inl h1), h1]
      have hz : (∑ j ∈ cl i0, if j ∈ Y then 0 else hn j) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          rw [if_pos]
          refine (hY j).2 (fun h => ?_)
          exfalso
          exact hcov.2.1 (htrans _ _ _ hd2a (htrans _ _ _ h.1 ((hcl i0 j).1 hj).2)))
      rw [hz]
      have hnY : ¬ N a0 ⊆ Y := fun hs => hd'Y (hs hd')
      have h3 := Ws_ge u (fun a => OwnC β R N (cl i0) a ∧ ¬ N a ⊆ Y) a0
        ⟨(ownC_iff hP i0 (cl i0) (hcl i0) a0).2 hown0, hnY⟩
      omega
    · by_cases h2' : cl i = cl d
      · rw [if_pos (Or.inr h2')]
        have hbad : badC R (cl i) Y := by
          rw [h2']
          exact ⟨⟨d2, hd2, (hY d2).2 (fun _ => rfl)⟩, Or.inl ⟨d', hd'cl, hd'Y⟩⟩
        rw [if_pos hbad] at hcb
        exact hcb
      · rw [if_neg (fun h => h.elim h1 h2')]
        have h4 : (if badC R (cl i) Y then 1 else 0) ≥ 0 := Nat.zero_le _
        omega
  have hg := global (N := N) (u := u) hP hc cl hcl _ hcls Y _ hlb
  have hsum : 1 + 1 ≤ ∑ C ∈ Finset.univ.image cl, (if C = cl i0 ∨ C = cl d then 1 else 0) := by
    have hsub : ({cl i0, cl d} : Finset (Finset (Fin k))) ⊆ Finset.univ.image cl := by
      intro C hC
      rcases Finset.mem_insert.1 hC with h | h
      · rw [h]; exact Finset.mem_image_of_mem cl (Finset.mem_univ _)
      · rw [Finset.mem_singleton.1 h]; exact Finset.mem_image_of_mem cl (Finset.mem_univ _)
    have h5 := Finset.sum_le_sum_of_subset
      (f := fun C => if C = cl i0 ∨ C = cl d then 1 else 0) hsub
    rw [Finset.sum_pair hne_cl] at h5
    simp only [eq_self_iff_true, true_or, or_true, if_true] at h5
    exact h5
  omega

theorem forward (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ)
    (hagr : Agr x w β R c (gs N u))
    (hopt : ∀ (m : ℕ) (V : Fin m → Finset (Fin k)) (v : Fin m → ℕ),
      Agr x w β R c (gs V v) → ∀ X, gs N u X ≤ gs V v X) :
    (∀ i, (cl i).card ≤ 3) ∧ (∀ i j, Cov R i j → (cl j).card = 1 ∧ (cl i).card ≤ 2) := by
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  have triple : ∀ i, 3 ≤ (cl i).card → ∃ a b c', a ∈ cl i ∧ b ∈ cl i ∧ c' ∈ cl i ∧
      a ≠ b ∧ a ≠ c' ∧ b ≠ c' ∧ ((cl i).card ≤ 3 ∨ ∃ q ∈ cl i, q ∉ ({a, b, c'} : Finset (Fin k))) := by
    intro i h3
    obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨a, b, c', hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
    refine ⟨a, b, c', hT (by simp), hT (by simp), hT (by simp), hab, hac, hbc, ?_⟩
    by_cases h4 : (cl i).card ≤ 3
    · exact Or.inl h4
    · right
      by_contra hno
      apply h4
      rw [← hcard]
      apply Finset.card_le_card
      intro q hq
      by_contra hqT
      exact hno ⟨q, hq, hqT⟩
  constructor
  · intro i
    by_contra h
    obtain ⟨a, b, c', ha, hb, hc', hab, hac, hbc, h4 | ⟨q, hq, hqT⟩⟩ := triple i (by omega)
    · exact h h4
    · exact no_triple x w hn hw β R hP c hhn hpos hc cl hcl N u hagr hopt i a b c' ha hb hc'
        hab hac hbc ⟨⟨a, ha, by simp⟩, Or.inl ⟨q, hq, hqT⟩⟩
  · intro i j hcov
    constructor
    · by_contra h
      have hj : j ∈ cl j := (hcl j j).2 ⟨hrefl j, hrefl j⟩
      have h1 : 0 < (cl j).card := Finset.card_pos.2 ⟨j, hj⟩
      exact no_fat_succ x w hn hw β R hP c hhn hpos hc cl hcl N u hagr hopt i j hcov (by omega)
    · by_contra h
      obtain ⟨a, b, c', ha, hb, hc', hab, hac, hbc, _⟩ := triple i (by omega)
      refine no_triple x w hn hw β R hP c hhn hpos hc cl hcl N u hagr hopt i a b c' ha hb hc'
        hab hac hbc ⟨⟨a, ha, by simp⟩, Or.inr ⟨i, (hcl i i).2 ⟨hrefl i, hrefl i⟩, j, hcov,
          fun d' h1 h2 hd' => ?_⟩⟩
      have hd'i : d' ∈ cl i := by
        rcases Finset.mem_insert.1 hd' with h | h
        · rw [h]; exact ha
        · rcases Finset.mem_insert.1 h with h | h
          · rw [h]; exact hb
          · rw [Finset.mem_singleton.1 h]; exact hc'
      exact hcov.2.1 (htrans _ _ _ h1 ((hcl i d').1 hd'i).2)

end PEqualNP.Outside.L_lib_2741

namespace PEqualNP.Outside.L_lib_2741

open Finset
open Classical

variable {k : ℕ}

theorem nobad_iff {β : Fin k → ℚ} {R : Fin k → Fin k → Prop} (hP : Pre β R)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (X : Finset (Fin k)) :
    (∀ i0, ¬ badC R (cl i0) X) ↔ ∀ i j, R i j → i ∈ X → j ∈ X := by
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  constructor
  · intro h
    have full : ∀ p, p ∈ X → ∀ q, R p q → R q p → q ∈ X := by
      intro p hp q h1 h2
      by_contra hq
      exact h p ⟨⟨p, (hcl p p).2 ⟨hrefl p, hrefl p⟩, hp⟩, Or.inl ⟨q, (hcl p q).2 ⟨h1, h2⟩, hq⟩⟩
    have key : ∀ n, ∀ i j, (Finset.univ.filter (fun z => R i z ∧ R z j)).card ≤ n →
        R i j → i ∈ X → j ∈ X := by
      intro n
      induction n with
      | zero =>
        intro i j hcard hR _
        exfalso
        have hi : i ∈ Finset.univ.filter (fun z => R i z ∧ R z j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hrefl i, hR⟩
        have := Finset.card_pos.2 ⟨i, hi⟩
        omega
      | succ n ih =>
        intro i j hcard hR hiX
        by_cases hji : R j i
        · exact full i hiX j hR hji
        · by_cases hm : ∃ m, (R i m ∧ ¬ R m i) ∧ (R m j ∧ ¬ R j m)
          · obtain ⟨m, ⟨him, hmi⟩, hmj, hjm⟩ := hm
            have c1 : (Finset.univ.filter (fun z => R i z ∧ R z m)).card <
                (Finset.univ.filter (fun z => R i z ∧ R z j)).card := by
              apply Finset.card_lt_card
              refine ⟨fun z hz => ?_, fun hsup => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                exact ⟨hz.1, htrans _ _ _ hz.2 hmj⟩
              · have hj : j ∈ Finset.univ.filter (fun z => R i z ∧ R z j) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hR, hrefl j⟩
                have := hsup hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact hjm this.2
            have c2 : (Finset.univ.filter (fun z => R m z ∧ R z j)).card <
                (Finset.univ.filter (fun z => R i z ∧ R z j)).card := by
              apply Finset.card_lt_card
              refine ⟨fun z hz => ?_, fun hsup => ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
                exact ⟨htrans _ _ _ him hz.1, hz.2⟩
              · have hi : i ∈ Finset.univ.filter (fun z => R i z ∧ R z j) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  exact ⟨hrefl i, hR⟩
                have := hsup hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
                exact hmi this.1
            have hmX := ih i m (by omega) him hiX
            exact ih m j (by omega) hmj hmX
          · have hcov : Cov R i j := ⟨hR, hji, hm⟩
            by_contra hjX
            apply h i
            exact ⟨⟨i, (hcl i i).2 ⟨hrefl i, hrefl i⟩, hiX⟩,
              Or.inr ⟨i, (hcl i i).2 ⟨hrefl i, hrefl i⟩, j, hcov,
                fun d' h1 h2 hd' => hjX (full d' hd' j h2 h1)⟩⟩
    exact fun i j hR hi => key _ i j le_rfl hR hi
  · rintro h i0 ⟨⟨p, hpC, hpX⟩, hq | ⟨i, hi, d, hcov, hd⟩⟩
    · obtain ⟨q, hqC, hqX⟩ := hq
      exact hqX (h p q (htrans _ _ _ ((hcl _ _).1 hpC).2 ((hcl _ _).1 hqC).1) hpX)
    · have hiX : i ∈ X := h p i (htrans _ _ _ ((hcl _ _).1 hpC).2 ((hcl _ _).1 hi).1) hpX
      exact hd d (hrefl d) (hrefl d) (h i d hcov.1 hiX)

theorem erase_sub (C : Finset (Fin k)) (p q r : Fin k)
    (hC : ∀ z, z ∈ C ↔ z = p ∨ z = q ∨ z = r) (hpq : p ≠ q) (hpr : p ≠ r)
    (X : Finset (Fin k)) : C.erase p ⊆ X ↔ q ∈ X ∧ r ∈ X := by
  constructor
  · intro h
    exact ⟨h (Finset.mem_erase.2 ⟨hpq.symm, (hC q).2 (Or.inr (Or.inl rfl))⟩),
      h (Finset.mem_erase.2 ⟨hpr.symm, (hC r).2 (Or.inr (Or.inr rfl))⟩)⟩
  · rintro ⟨hq, hr⟩ z hz
    obtain ⟨hzp, hzC⟩ := Finset.mem_erase.1 hz
    rcases (hC z).1 hzC with h | h | h
    · exact absurd h hzp
    · rw [h]; exact hq
    · rw [h]; exact hr

theorem key_count {β : Fin k → ℚ} {R : Fin k → Fin k → Prop} (hP : Pre β R)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (h3 : ∀ i, (cl i).card ≤ 3)
    (hcv : ∀ i j, Cov R i j → (cl j).card = 1 ∧ (cl i).card ≤ 2)
    (sc : Fin k → Finset (Fin k)) (hsc : ∀ i j, j ∈ sc i ↔ Cov R i j)
    (τ : Fin k → Finset (Fin k))
    (hτ3 : ∀ i, (cl i).card = 3 → τ i = (cl i).erase i)
    (hτmax : ∀ i, (cl i).card ≠ 3 → (∀ j ∈ cl i, j ≤ i) → τ i = cl i ∪ sc i)
    (hτnot : ∀ i, (cl i).card ≠ 3 → ¬ (∀ j ∈ cl i, j ≤ i) → τ i = cl i)
    (i0 : Fin k) (X : Finset (Fin k)) :
    ∑ i ∈ cl i0, (if τ i ⊆ X then 0 else 1) =
      ∑ i ∈ cl i0, (if i ∈ X then 0 else 1) + (if badC R (cl i0) X then 1 else 0) := by
  obtain ⟨hrefl, htrans, hβ⟩ := id hP
  have hi0 : i0 ∈ cl i0 := (hcl i0 i0).2 ⟨hrefl i0, hrefl i0⟩
  have hcleq : ∀ p ∈ cl i0, cl p = cl i0 := fun p hp => cl_eq hP cl hcl hp
  have hsucc : ∀ q ∈ cl i0,
      ((∃ i ∈ cl i0, ∃ d, Cov R i d ∧ ∀ d', R d d' → R d' d → d' ∉ X) ↔ ¬ sc q ⊆ X) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := (hcl i0 q).1 hq
    constructor
    · rintro ⟨i, hi, d, hcov, hd⟩ hsub
      obtain ⟨hi1, hi2⟩ := (hcl i0 i).1 hi
      have hqd : Cov R q d :=
        cov_left htrans (htrans _ _ _ hq2 hi1) (htrans _ _ _ hi2 hq1) hcov
      exact hd d (hrefl d) (hrefl d) (hsub ((hsc q d).2 hqd))
    · intro hns
      obtain ⟨d, hd, hdX⟩ := Finset.not_subset.1 hns
      have hcov := (hsc q d).1 hd
      refine ⟨q, hq, d, hcov, fun d' h1 h2 hd' => hdX ?_⟩
      have hcard := (hcv q d hcov).1
      have hdd : d' = d := Finset.card_le_one.1 (le_of_eq hcard) d' ((hcl d d').2 ⟨h1, h2⟩) d
        ((hcl d d).2 ⟨hrefl d, hrefl d⟩)
      rw [← hdd]; exact hd'
  have hcard_pos : 0 < (cl i0).card := Finset.card_pos.2 ⟨i0, hi0⟩
  have hc3 := h3 i0
  rcases (by omega : (cl i0).card = 1 ∨ (cl i0).card = 2 ∨ (cl i0).card = 3) with h1 | h2 | h3'
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
    have hpm : p ∈ cl i0 := by rw [hp]; simp
    have hclp : cl p = {p} := by rw [hcleq p hpm, hp]
    have hτp : τ p = {p} ∪ sc p := by
      rw [hτmax p (by rw [hclp]; simp) (by rw [hclp]; simp), hclp]
    have hbad : badC R (cl i0) X ↔ p ∈ X ∧ ¬ sc p ⊆ X := by
      unfold badC
      rw [hsucc p hpm, hp]
      constructor
      · rintro ⟨⟨p', hp', hp'X⟩, h | h⟩
        · obtain ⟨q, hq, hqX⟩ := h
          rw [Finset.mem_singleton] at hp' hq
          rw [hq] at hqX; rw [hp'] at hp'X; exact absurd hp'X hqX
        · rw [Finset.mem_singleton] at hp'; rw [hp'] at hp'X; exact ⟨hp'X, h⟩
      · rintro ⟨a1, a2⟩; exact ⟨⟨p, by simp, a1⟩, Or.inr a2⟩
    have hs : ∀ f : Fin k → ℕ, ∑ i ∈ cl i0, f i = f p := fun f => by
      rw [hp, Finset.sum_singleton]
    have hsub : {p} ∪ sc p ⊆ X ↔ p ∈ X ∧ sc p ⊆ X := by
      rw [Finset.union_subset_iff, Finset.singleton_subset_iff]
    rw [hs, hs, hτp, if_congr hbad rfl rfl, if_congr hsub rfl rfl]
    by_cases a1 : p ∈ X <;> by_cases a2 : sc p ⊆ X <;> simp [a1, a2]
  · obtain ⟨p, q, hpq, hpqeq⟩ := Finset.card_eq_two.1 h2
    wlog hlt : p < q generalizing p q
    · exact this q p hpq.symm (by rw [hpqeq, Finset.pair_comm])
        (lt_of_le_of_ne (not_lt.1 hlt) hpq.symm)
    have hpm : p ∈ cl i0 := by rw [hpqeq]; simp
    have hqm : q ∈ cl i0 := by rw [hpqeq]; simp
    have hclp : cl p = {p, q} := by rw [hcleq p hpm, hpqeq]
    have hclq : cl q = {p, q} := by rw [hcleq q hqm, hpqeq]
    have hcard2 : ({p, q} : Finset (Fin k)).card ≠ 3 := by rw [Finset.card_pair hpq]; omega
    have hτp : τ p = {p, q} := by
      rw [hτnot p (by rw [hclp]; exact hcard2)
        (by rw [hclp]; intro h; exact absurd (h q (by simp)) (not_le.2 hlt)), hclp]
    have hτq : τ q = {p, q} ∪ sc q := by
      rw [hτmax q (by rw [hclq]; exact hcard2) (by
        rw [hclq]
        intro j hj
        rcases Finset.mem_insert.1 hj with h | h
        · rw [h]; exact le_of_lt hlt
        · rw [Finset.mem_singleton.1 h]), hclq]
    have hbad : badC R (cl i0) X ↔
        (p ∈ X ∨ q ∈ X) ∧ (¬ (p ∈ X ∧ q ∈ X) ∨ ¬ sc q ⊆ X) := by
      unfold badC
      rw [hsucc q hqm, hpqeq]
      constructor
      · rintro ⟨⟨p', hp', hp'X⟩, h⟩
        refine ⟨?_, ?_⟩
        · rcases Finset.mem_insert.1 hp' with e | e
          · left; rw [← e]; exact hp'X
          · right; rw [← Finset.mem_singleton.1 e]; exact hp'X
        · rcases h with ⟨q', hq', hq'X⟩ | h
          · left
            rintro ⟨a1, a2⟩
            rcases Finset.mem_insert.1 hq' with e | e
            · rw [e] at hq'X; exact hq'X a1
            · rw [Finset.mem_singleton.1 e] at hq'X; exact hq'X a2
          · right; exact h
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · rcases h1 with a | a
          · exact ⟨p, by simp, a⟩
          · exact ⟨q, by simp, a⟩
        · rcases h2 with a | a
          · left
            by_cases a1 : p ∈ X
            · exact ⟨q, by simp, fun a2 => a ⟨a1, a2⟩⟩
            · exact ⟨p, by simp, a1⟩
          · right; exact a
    have hs : ∀ f : Fin k → ℕ, ∑ i ∈ cl i0, f i = f p + f q := fun f => by
      rw [hpqeq, Finset.sum_pair hpq]
    have hsub1 : ({p, q} : Finset (Fin k)) ⊆ X ↔ p ∈ X ∧ q ∈ X := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hsub2 : ({p, q} : Finset (Fin k)) ∪ sc q ⊆ X ↔ (p ∈ X ∧ q ∈ X) ∧ sc q ⊆ X := by
      rw [Finset.union_subset_iff, hsub1]
    rw [hs, hs, hτp, hτq, if_congr hbad rfl rfl, if_congr hsub2 rfl rfl, if_congr hsub1 rfl rfl]
    by_cases a1 : p ∈ X <;> by_cases a2 : q ∈ X <;> by_cases a3 : sc q ⊆ X <;>
      simp [a1, a2, a3]
  · obtain ⟨p, q, r, hpq, hpr, hqr, heq⟩ := Finset.card_eq_three.1 h3'
    have hmem : ∀ z, z ∈ cl i0 ↔ z = p ∨ z = q ∨ z = r := fun z => by rw [heq]; simp
    have hpm : p ∈ cl i0 := (hmem p).2 (Or.inl rfl)
    have hqm : q ∈ cl i0 := (hmem q).2 (Or.inr (Or.inl rfl))
    have hrm : r ∈ cl i0 := (hmem r).2 (Or.inr (Or.inr rfl))
    have hτp : τ p ⊆ X ↔ q ∈ X ∧ r ∈ X := by
      rw [hτ3 p (by rw [hcleq p hpm]; exact h3'), hcleq p hpm]
      exact erase_sub (cl i0) p q r hmem hpq hpr X
    have hτq : τ q ⊆ X ↔ p ∈ X ∧ r ∈ X := by
      rw [hτ3 q (by rw [hcleq q hqm]; exact h3'), hcleq q hqm]
      exact erase_sub (cl i0) q p r (fun z => by rw [hmem]; tauto) hpq.symm hqr X
    have hτr : τ r ⊆ X ↔ p ∈ X ∧ q ∈ X := by
      rw [hτ3 r (by rw [hcleq r hrm]; exact h3'), hcleq r hrm]
      exact erase_sub (cl i0) r p q (fun z => by rw [hmem]; tauto) hpr.symm hqr.symm X
    have hbad : badC R (cl i0) X ↔
        (p ∈ X ∨ q ∈ X ∨ r ∈ X) ∧ ¬ (p ∈ X ∧ q ∈ X ∧ r ∈ X) := by
      unfold badC
      constructor
      · rintro ⟨⟨p', hp', hp'X⟩, h⟩
        refine ⟨?_, ?_⟩
        · rcases (hmem p').1 hp' with e | e | e
          · rw [e] at hp'X; exact Or.inl hp'X
          · rw [e] at hp'X; exact Or.inr (Or.inl hp'X)
          · rw [e] at hp'X; exact Or.inr (Or.inr hp'X)
        · rcases h with ⟨q', hq', hq'X⟩ | ⟨i, hi, d, hcov, _⟩
          · rintro ⟨a1, a2, a3⟩
            rcases (hmem q').1 hq' with e | e | e
            · rw [e] at hq'X; exact hq'X a1
            · rw [e] at hq'X; exact hq'X a2
            · rw [e] at hq'X; exact hq'X a3
          · exfalso
            have h5 := (hcv i d hcov).2
            rw [hcleq i hi] at h5
            omega
      · rintro ⟨h1, h2⟩
        refine ⟨?_, Or.inl ?_⟩
        · rcases h1 with a | a | a
          · exact ⟨p, hpm, a⟩
          · exact ⟨q, hqm, a⟩
          · exact ⟨r, hrm, a⟩
        · by_cases a1 : p ∈ X
          · by_cases a2 : q ∈ X
            · exact ⟨r, hrm, fun a3 => h2 ⟨a1, a2, a3⟩⟩
            · exact ⟨q, hqm, a2⟩
          · exact ⟨p, hpm, a1⟩
    have hs : ∀ f : Fin k → ℕ, ∑ i ∈ cl i0, f i = f p + (f q + f r) := fun f => by
      rw [heq, Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr]
    rw [hs, hs, if_congr hτp rfl rfl, if_congr hτq rfl rfl, if_congr hτr rfl rfl,
      if_congr hbad rfl rfl]
    by_cases a1 : p ∈ X <;> by_cases a2 : q ∈ X <;> by_cases a3 : r ∈ X <;>
      simp [a1, a2, a3]

theorem backward (x w hn : Fin k → ℕ) (hw : ∀ i, 0 < w i) (β : Fin k → ℚ)
    (R : Fin k → Fin k → Prop) (hP : Pre β R) (c : ℕ)
    (hhn : ∀ i, (hn i : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hpos : ∀ i, 0 < hn i) (hc : ∑ i, hn i = c)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (h3 : ∀ i, (cl i).card ≤ 3)
    (hcv : ∀ i j, Cov R i j → (cl j).card = 1 ∧ (cl i).card ≤ 2) :
    ∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ), Agr x w β R c (gs N u) ∧
      ∀ (m : ℕ) (V : Fin m → Finset (Fin k)) (v : Fin m → ℕ),
        Agr x w β R c (gs V v) → ∀ X, gs N u X ≤ gs V v X := by
  obtain ⟨sc, hsc⟩ : ∃ sc : Fin k → Finset (Fin k), ∀ i j, j ∈ sc i ↔ Cov R i j :=
    ⟨fun i => Finset.univ.filter (Cov R i), fun i j => by simp⟩
  obtain ⟨τ, hτ3, hτmax, hτnot⟩ : ∃ τ : Fin k → Finset (Fin k),
      (∀ i, (cl i).card = 3 → τ i = (cl i).erase i) ∧
      (∀ i, (cl i).card ≠ 3 → (∀ j ∈ cl i, j ≤ i) → τ i = cl i ∪ sc i) ∧
      (∀ i, (cl i).card ≠ 3 → ¬ (∀ j ∈ cl i, j ≤ i) → τ i = cl i) :=
    ⟨fun i => if (cl i).card = 3 then (cl i).erase i
        else if (∀ j ∈ cl i, j ≤ i) then cl i ∪ sc i else cl i,
      fun i h => by
        show (if (cl i).card = 3 then (cl i).erase i
          else if (∀ j ∈ cl i, j ≤ i) then cl i ∪ sc i else cl i) = _
        rw [if_pos h],
      fun i h h' => by
        show (if (cl i).card = 3 then (cl i).erase i
          else if (∀ j ∈ cl i, j ≤ i) then cl i ∪ sc i else cl i) = _
        rw [if_neg h, if_pos h'],
      fun i h h' => by
        show (if (cl i).card = 3 then (cl i).erase i
          else if (∀ j ∈ cl i, j ≤ i) then cl i ∪ sc i else cl i) = _
        rw [if_neg h, if_neg h']⟩
  obtain ⟨l, N, u, hg⟩ := tau_host hn τ
  have hcls : ∀ C, C ∈ Finset.univ.image cl ↔ ∃ i, C = cl i := fun C => by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
  have hval : ∀ X, gs N u X + X.sum hn =
      c + ∑ C ∈ Finset.univ.image cl, (if badC R C X then 1 else 0) := by
    intro X
    have hB : ∑ i, (if τ i ⊆ X then 0 else 1) = ∑ i, (if i ∈ X then 0 else 1) +
        ∑ C ∈ Finset.univ.image cl, (if badC R C X then 1 else 0) := by
      rw [← sum_classes hP cl hcl _ hcls (fun i => if τ i ⊆ X then 0 else 1),
        ← sum_classes hP cl hcl _ hcls (fun i => if i ∈ X then 0 else 1),
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro C hC
      obtain ⟨i0, rfl⟩ := (hcls C).1 hC
      exact key_count hP cl hcl h3 hcv sc hsc τ hτ3 hτmax hτnot i0 X
    have hA : ∑ i, (if i ∈ X then 0 else hn i - 1) + ∑ i, (if i ∈ X then 0 else 1) +
        X.sum hn = c := by
      have h1 : X.sum hn = ∑ j, if j ∈ X then hn j else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, ← hc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hpos i
      split_ifs <;> omega
    rw [hg, hB]; omega
  refine ⟨l, N, u, agr_of x w hn hw β R hP.2.2 c hhn (gs N u)
    (fun X => by rw [hval]; omega) (fun X => ?_), ?_⟩
  · rw [hval]
    constructor
    · intro h
      have h0 : ∑ C ∈ Finset.univ.image cl, (if badC R C X then 1 else 0) = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at h0
      apply (nobad_iff hP cl hcl X).1
      intro i0 hbad
      have h5 := h0 (cl i0) ((hcls _).2 ⟨i0, rfl⟩)
      rw [if_pos hbad] at h5
      exact one_ne_zero h5
    · intro h
      have h0 : ∑ C ∈ Finset.univ.image cl, (if badC R C X then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro C hC
        obtain ⟨i0, rfl⟩ := (hcls C).1 hC
        rw [if_neg ((nobad_iff hP cl hcl X).2 h i0)]
      omega
  · intro m V v hV X
    have hFV : Facts β R hn c (gs V v) := agr_facts x w hn hw β R hP.2.2 c hhn (gs V v) hV
    have h5 := bad_global hP hFV hc cl hcl _ hcls X
    have h6 := hval X
    omega

theorem main (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop)
    (hw : ∀ i, 0 < w i) (hrefl : ∀ i, R i i) (htrans : ∀ i j z, R i j → R j z → R i z)
    (hβ : ∀ i j, R i j → β i = β j)
    (hh : ∀ i, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = (x i : ℚ) + β i * (w i : ℚ))
    (hsum : ∑ i, ((x i : ℚ) + β i * (w i : ℚ)) = (c : ℚ))
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i) :
    (∃ (l : ℕ) (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ), Agr x w β R c (gs N u) ∧
      ∀ (m : ℕ) (V : Fin m → Finset (Fin k)) (v : Fin m → ℕ), Agr x w β R c (gs V v) →
        ∀ X : Finset (Fin k), X.sum x + gs N u X ≤ X.sum x + gs V v X) ↔
    ((∀ i, (cl i).card ≤ 3) ∧ ∀ i j, Cov R i j → (cl j).card = 1 ∧ (cl i).card ≤ 2) := by
  choose hn hpos hhn using hh
  have hP : Pre β R := ⟨hrefl, htrans, hβ⟩
  have hc : ∑ i, hn i = c := by
    have h1 : ((∑ i, hn i : ℕ) : ℚ) = (c : ℚ) := by
      rw [← hsum]; push_cast; exact Finset.sum_congr rfl (fun i _ => hhn i)
    exact_mod_cast h1
  constructor
  · rintro ⟨l, N, u, hagr, hopt⟩
    exact forward x w hn hw β R hP c hhn hpos hc cl hcl N u hagr
      (fun m V v hV X => Nat.le_of_add_le_add_left (hopt m V v hV X))
  · rintro ⟨h3, hcv⟩
    obtain ⟨l, N, u, hagr, hopt⟩ := backward x w hn hw β R hP c hhn hpos hc cl hcl h3 hcv
    exact ⟨l, N, u, hagr, fun m V v hV X => Nat.add_le_add_left (hopt m V v hV X) _⟩

theorem gs_c {l : ℕ} (N : Fin l → Finset (Fin k)) (u : Fin l → ℕ) (X : Finset (Fin k))
    (d : DecidablePred (fun a => ¬ N a ⊆ X)) :
    (@Finset.filter _ (fun a => ¬ N a ⊆ X) d Finset.univ).sum u = gs N u X := by
  unfold gs
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : N a ⊆ X <;> simp [h]

theorem rhs_bridge (R : Fin k → Fin k → Prop) (hrefl : ∀ i, R i i)
    (htrans : ∀ i j z, R i j → R j z → R i z)
    (cl : Fin k → Finset (Fin k)) (hcl : ∀ i j, j ∈ cl i ↔ R i j ∧ R j i)
    (classes : Finset (Finset (Fin k))) (hcls : ∀ C, C ∈ classes ↔ ∃ i, cl i = C)
    (links : Finset (Finset (Fin k) × Finset (Fin k)))
    (hlinks : ∀ e, e ∈ links ↔ (e.1 ∈ classes ∧ e.2 ∈ classes) ∧
      ((∃ i ∈ e.1, ∃ j ∈ e.2, R i j ∧ ¬ R j i) ∧
        ¬ ∃ M ∈ classes, (∃ i ∈ e.1, ∃ j ∈ M, R i j ∧ ¬ R j i) ∧
          (∃ i ∈ M, ∃ j ∈ e.2, R i j ∧ ¬ R j i))) :
    ((∀ C ∈ classes, C.card ≤ 3) ∧ (∀ e ∈ links, e.2.card = 1 ∧ e.1.card ≤ 2)) ↔
    ((∀ i, (cl i).card ≤ 3) ∧ ∀ i j, Cov R i j → (cl j).card = 1 ∧ (cl i).card ≤ 2) := by
  have ltc : ∀ i j, (∃ a ∈ cl i, ∃ b ∈ cl j, R a b ∧ ¬ R b a) ↔ (R i j ∧ ¬ R j i) := by
    intro i j
    constructor
    · rintro ⟨a, ha, b, hb, hab, hba⟩
      obtain ⟨a1, a2⟩ := (hcl i a).1 ha
      obtain ⟨b1, b2⟩ := (hcl j b).1 hb
      exact ⟨htrans _ _ _ a1 (htrans _ _ _ hab b2),
        fun h => hba (htrans _ _ _ b2 (htrans _ _ _ h a1))⟩
    · rintro ⟨h1, h2⟩
      exact ⟨i, (hcl i i).2 ⟨hrefl i, hrefl i⟩, j, (hcl j j).2 ⟨hrefl j, hrefl j⟩, h1, h2⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => h1 _ ((hcls _).2 ⟨i, rfl⟩), fun i j hcov => ?_⟩
    exact h2 (cl i, cl j) ((hlinks _).2 ⟨⟨(hcls _).2 ⟨i, rfl⟩, (hcls _).2 ⟨j, rfl⟩⟩,
      (ltc i j).2 ⟨hcov.1, hcov.2.1⟩, fun ⟨M, hM, hm1, hm2⟩ => by
        obtain ⟨m, rfl⟩ := (hcls M).1 hM
        exact hcov.2.2 ⟨m, (ltc i m).1 hm1, (ltc m j).1 hm2⟩⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨fun C hC => by obtain ⟨i, rfl⟩ := (hcls C).1 hC; exact h1 i, fun e he => ?_⟩
    obtain ⟨C, D⟩ := e
    obtain ⟨⟨hC, hD⟩, hlt, hno⟩ := (hlinks (C, D)).1 he
    dsimp only at hC hD hlt hno ⊢
    obtain ⟨i, rfl⟩ := (hcls C).1 hC
    obtain ⟨j, rfl⟩ := (hcls D).1 hD
    have h12 := (ltc i j).1 hlt
    exact h2 i j ⟨h12.1, h12.2, fun ⟨m, hm1, hm2⟩ =>
      hno ⟨cl m, (hcls _).2 ⟨m, rfl⟩, (ltc i m).2 hm1, (ltc m j).2 hm2⟩⟩

end PEqualNP.Outside.L_lib_2741

theorem PEqualNP.Outside.L_lib_2741 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ (k c : ℕ) (x w : Fin k → ℕ) (β : Fin k → ℚ) (R : Fin k → Fin k → Prop),
  (∀ i, 0 < w i) → (∀ i, R i i) → (∀ i j z, R i j → R j z → R i z) →
  (∀ i j, R i j → β i = β j) →
  let S := Finset (Fin k)
  let h := fun i => (x i : ℚ) + β i * (w i : ℚ)
  let cost := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) (X : S) =>
    X.sum x + (Finset.univ.filter (fun a => ¬ N a ⊆ X)).sum u
  let agrees := fun (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ) =>
    let price := fun (t : ℚ) (X : S) =>
      ((cost l N u X : ℕ) : ℚ) +
        t * ((X.sum w : ℕ) : ℚ)
    let menu := fun (t : ℚ) (X : S) => (∀ i, t < β i → i ∈ X) ∧
      (∀ i, β i < t → i ∉ X) ∧ (∀ i j, R i j → i ∈ X → j ∈ X)
    ∀ t X, ((∀ Y, price t X ≤ price t Y) ↔ menu t X) ∧
      (menu t X → price t X = (c : ℚ) + ∑ i, (w i : ℚ) * min 0 (t-β i))
  let cls := fun i => Finset.univ.filter (fun j => R i j ∧ R j i)
  let classes := Finset.univ.image cls
  let pos := Finset.univ.filter (fun i => 0 < h i)
  let ltC := fun (C D : S) => ∃ i ∈ C, ∃ j ∈ D, R i j ∧ ¬ R j i
  let links := (classes ×ˢ classes).filter
    (fun e => ltC e.1 e.2 ∧ ¬ ∃ M ∈ classes, ltC e.1 M ∧ ltC M e.2)
  (∀ i, ∃ n : ℕ, 0 < n ∧ (n : ℚ) = h i) → (∑ i, h i) = (c : ℚ) →
    ( (∃ (l : ℕ) (N : Fin l → S) (u : Fin l → ℕ), agrees l N u ∧
        ∀ (m : ℕ) (V : Fin m → S) (v : Fin m → ℕ), agrees m V v →
          ∀ X : S, cost l N u X ≤ cost m V v X) ↔
      (∀ C ∈ classes, C.card ≤ 3) ∧
      (∀ e ∈ links, e.2.card = 1 ∧ e.1.card ≤ 2) )) := by
  intro k c x w β R hw hrefl htrans hβ
  dsimp only
  intro hh hsum
  simp only [PEqualNP.Outside.L_lib_2741.gs_c]
  refine Iff.trans (PEqualNP.Outside.L_lib_2741.main k c x w β R hw hrefl htrans hβ hh hsum
    (fun i => @Finset.filter _ (fun j => R i j ∧ R j i) (fun _ => Classical.propDecidable _)
      Finset.univ)
    (fun i j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
    (Iff.symm (PEqualNP.Outside.L_lib_2741.rhs_bridge R hrefl htrans _
      (fun i j => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) _
      (fun C => by simp only [Finset.mem_image, Finset.mem_univ, true_and]) _
      (fun e => by simp only [Finset.mem_filter, Finset.mem_product])))
