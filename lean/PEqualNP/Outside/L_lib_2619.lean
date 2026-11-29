import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2619

open Finset

private theorem exists_finset {α : Type*} [Fintype α] (p : α → Prop) :
    ∃ S : Finset α, ∀ z, z ∈ S ↔ p z := by
  classical
  exact ⟨Finset.univ.filter p, fun z => by simp⟩

private theorem insert_c {α : Type*} [DecidableEq α] (i : α) (X : Finset α) :
    @insert _ _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) i X
      = insert i X := by
  ext x
  simp only [Finset.mem_insert]

private theorem sdiff_c {α : Type*} [DecidableEq α] (A B : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b))) A B
      = A \ B := by
  ext x
  simp only [Finset.mem_sdiff]

private def Mu {α : Type*} (f : Finset α → ℤ) (T : Finset α) : ℤ :=
  ∑ Y ∈ T.powerset, (-1 : ℤ) ^ (T.card - Y.card) * f Y

private theorem mu_insert {α : Type*} [DecidableEq α] (f : Finset α → ℤ) (a : α) (T : Finset α)
    (ha : a ∉ T) : Mu f (insert a T) = Mu (fun Y => f (insert a Y) - f Y) T := by
  unfold Mu
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Y hY
  have hYT := Finset.mem_powerset.1 hY
  have haY : a ∉ Y := fun h => ha (hYT h)
  have hle := Finset.card_le_card hYT
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haY]
  have e1 : T.card + 1 - Y.card = (T.card - Y.card) + 1 := by omega
  have e2 : T.card + 1 - (Y.card + 1) = T.card - Y.card := by omega
  rw [e1, e2, pow_succ]
  ring

private theorem zeta_mu {α : Type*} [DecidableEq α] (T : Finset α) :
    ∀ f : Finset α → ℤ, ∑ Z ∈ T.powerset, Mu f Z = f T := by
  induction T using Finset.induction_on with
  | empty => intro f; simp [Mu]
  | insert a T ha ih =>
    intro f
    rw [Finset.sum_powerset_insert ha, ih f]
    have h2 : ∑ Z ∈ T.powerset, Mu f (insert a Z)
        = ∑ Z ∈ T.powerset, Mu (fun Y => f (insert a Y) - f Y) Z := by
      apply Finset.sum_congr rfl
      intro Z hZ
      exact mu_insert f a Z (fun h => ha (Finset.mem_powerset.1 hZ h))
    rw [h2, ih]
    ring

private theorem mu_zeta {α : Type*} [DecidableEq α] (T : Finset α) :
    ∀ f m : Finset α → ℤ, (∀ Y, Y ⊆ T → f Y = ∑ Z ∈ Y.powerset, m Z) → Mu f T = m T := by
  induction T using Finset.induction_on with
  | empty =>
    intro f m h
    have h0 := h ∅ (Finset.Subset.refl _)
    simp [Mu] at h0 ⊢
    exact h0
  | insert a T ha ih =>
    intro f m h
    rw [mu_insert f a T ha]
    apply ih _ (fun Z => m (insert a Z))
    intro Y hY
    have haY : a ∉ Y := fun h' => ha (hY h')
    show f (insert a Y) - f Y = ∑ Z ∈ Y.powerset, m (insert a Z)
    rw [h (insert a Y) (Finset.insert_subset_insert a hY),
      h Y (hY.trans (Finset.subset_insert a T)), Finset.sum_powerset_insert haY]
    ring

private def Legal {k l r : ℕ} (E : Finset (Fin l × (Fin k ⊕ Fin r))) (X : Finset (Fin k))
    (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)

private def Host (k l r : ℕ) (g : Finset (Fin k) → ℕ) : Prop :=
  ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
    ∀ X : Finset (Fin k),
      (∃ A B, Legal E X A B ∧ A.sum u + B.sum w + g X = c) ∧
        ∀ A B, Legal E X A B → c ≤ A.sum u + B.sum w + g X

private def Loss {k : ℕ} (g : Finset (Fin k) → ℕ) (Y : Finset (Fin k)) : ℤ :=
  (g Finset.univ : ℤ) - (g (Finset.univ \ Y) : ℤ)

private def Excess {k : ℕ} (g : Finset (Fin k) → ℕ) (Y : Finset (Fin k)) : ℤ :=
  (∑ i ∈ Y, Loss g {i}) - Loss g Y

private def Mass {k : ℕ} (g : Finset (Fin k) → ℕ) (T : Finset (Fin k)) : ℤ :=
  Mu (Excess g) T

private theorem mono {k : ℕ} {g : Finset (Fin k) → ℕ}
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    {X Y : Finset (Fin k)} (h : X ⊆ Y) : g X ≤ g Y := by
  have key : ∀ D : Finset (Fin k), g X ≤ g (X ∪ D) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [Finset.union_insert]
      by_cases ha : a ∈ X ∪ D
      · rw [Finset.insert_eq_of_mem ha]; exact ih
      · exact ih.trans (hinc _ a ha).le
  have h2 := key Y
  rwa [Finset.union_eq_right.2 h] at h2

private theorem mate {k l r : ℕ} {g : Finset (Fin k) → ℕ} (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    {E : Finset (Fin l × (Fin k ⊕ Fin r))} {u : Fin l → ℕ} {w : Fin r → ℕ} {c : ℕ}
    (H : ∀ X : Finset (Fin k),
      (∃ A B, Legal E X A B ∧ A.sum u + B.sum w + g X = c) ∧
        ∀ A B, Legal E X A B → c ≤ A.sum u + B.sum w + g X) (i : Fin k) :
    ∃ a : Fin l, (a, (Sum.inl i : Fin k ⊕ Fin r)) ∈ E ∧
      ∀ j, (a, (Sum.inl j : Fin k ⊕ Fin r)) ∈ E → j = i := by
  by_contra hcon
  have hcon' : ∀ a : Fin l, (a, (Sum.inl i : Fin k ⊕ Fin r)) ∈ E →
      ∃ j, (a, (Sum.inl j : Fin k ⊕ Fin r)) ∈ E ∧ j ≠ i := by
    intro a ha
    by_contra h2
    apply hcon
    refine ⟨a, ha, fun j hj => ?_⟩
    by_contra hne
    exact h2 ⟨j, hj, hne⟩
  obtain ⟨A, B, hleg, hc⟩ := (H {i}).1
  have hpos : 0 < g {i} := by
    have h3 := hinc ∅ i (Finset.notMem_empty i)
    rw [hg0] at h3
    simpa using h3
  have hleg0 : Legal E ∅ A B := by
    intro e he
    rcases hleg e he with h | h
    · exact Or.inl h
    · obtain ⟨a, t⟩ := e
      cases t with
      | inl j =>
        have hj : j = i := Finset.mem_singleton.1 h
        rw [hj] at he
        obtain ⟨j', hj', hne⟩ := hcon' a he
        rcases hleg _ hj' with h' | h'
        · exact Or.inl h'
        · exact absurd (Finset.mem_singleton.1 h') hne
      | inr h' => exact Or.inr h
  have h4 := (H ∅).2 A B hleg0
  rw [hg0] at h4
  omega

private theorem part1 {k l r : ℕ} {g : Finset (Fin k) → ℕ} (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    (hH : Host k l r g) : k ≤ l := by
  obtain ⟨E, u, w, c, H⟩ := hH
  choose σ h1 h2 using mate hg0 hinc H
  have hinj : Function.Injective σ := by
    intro i j hij
    have h3 := h1 j
    rw [← hij] at h3
    exact (h2 i j h3).symm
  simpa using Fintype.card_le_of_injective σ hinj

private theorem structure_lemma {k r : ℕ} {g : Finset (Fin k) → ℕ} (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    (hH : Host k k r g) :
    ∃ (u' : Fin k → ℕ) (N : Fin r → Finset (Fin k)) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : Finset (Fin k),
        ∑ i ∈ Xᶜ, u' i + ∑ h ∈ Finset.univ.filter (fun h => ¬ Disjoint (N h) X), w h + g X = c := by
  obtain ⟨E, u, w, c, H⟩ := hH
  choose σ h1 h2 using mate hg0 hinc H
  have hinj : Function.Injective σ := by
    intro i j hij
    have h3 := h1 j
    rw [← hij] at h3
    exact (h2 i j h3).symm
  have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.1 hinj
  have hport : ∀ a j, (a, (Sum.inl j : Fin k ⊕ Fin r)) ∈ E → a = σ j := by
    intro a j he
    obtain ⟨i', rfl⟩ := hsurj a
    rw [h2 i' j he]
  choose N hN using fun h : Fin r =>
    exists_finset (fun i : Fin k => (σ i, (Sum.inr h : Fin k ⊕ Fin r)) ∈ E)
  refine ⟨fun i => u (σ i), N, w, c, ?_⟩
  intro X
  obtain ⟨A, B, hleg, hc⟩ := (H X).1
  have hi : ∀ i, i ∉ X → σ i ∈ A := by
    intro i hiX
    rcases hleg _ (h1 i) with h | h
    · exact h
    · exact absurd h hiX
  have hii : ∀ i, i ∈ X → σ i ∉ A := by
    intro i hiX hA
    have hleg' : Legal E (X.erase i) A B := by
      intro e he
      rcases hleg e he with h | h
      · exact Or.inl h
      · obtain ⟨a, t⟩ := e
        cases t with
        | inl j =>
          by_cases hji : j = i
          · rw [hji] at he
            have h5 := hport a i he
            left
            show a ∈ A
            rw [h5]
            exact hA
          · right
            exact Finset.mem_erase.2 ⟨hji, h⟩
        | inr h' => exact Or.inr h
    have hb := (H (X.erase i)).2 A B hleg'
    have h6 := hinc (X.erase i) i (Finset.notMem_erase i X)
    rw [Finset.insert_erase hiX] at h6
    omega
  have hA : A = Xᶜ.map ⟨σ, hinj⟩ := by
    ext a
    obtain ⟨i, rfl⟩ := hsurj a
    simp only [Finset.mem_map, Finset.mem_compl, Function.Embedding.coeFn_mk]
    constructor
    · intro ha
      exact ⟨i, fun hx => hii i hx ha, rfl⟩
    · rintro ⟨j, hj, hje⟩
      rw [← hje]
      exact hi j hj
  show ∑ i ∈ Xᶜ, u (σ i) + ∑ h ∈ Finset.univ.filter (fun h => ¬ Disjoint (N h) X), w h + g X = c
  obtain ⟨B0, hB0⟩ : ∃ B0 : Finset (Fin r),
      B0 = Finset.univ.filter (fun h => ¬ Disjoint (N h) X) := ⟨_, rfl⟩
  rw [← hB0]
  have hB : B0 ⊆ B := by
    intro h hh
    rw [hB0, Finset.mem_filter, Finset.not_disjoint_iff] at hh
    obtain ⟨-, i, hiN, hiX⟩ := hh
    rcases hleg _ ((hN h i).1 hiN) with h' | h'
    · exact absurd h' (hii i hiX)
    · exact h'
  have hleg2 : Legal E X A B0 := by
    intro e he
    rcases hleg e he with h | h
    · exact Or.inl h
    · obtain ⟨a, t⟩ := e
      cases t with
      | inl j => exact Or.inr h
      | inr h' =>
        by_cases haA : a ∈ A
        · exact Or.inl haA
        · right
          obtain ⟨i, rfl⟩ := hsurj a
          have hiX : i ∈ X := by
            by_contra hx
            exact haA (hi i hx)
          show h' ∈ B0
          rw [hB0, Finset.mem_filter, Finset.not_disjoint_iff]
          exact ⟨Finset.mem_univ _, i, (hN h' i).2 he, hiX⟩
  have hb := (H X).2 A B0 hleg2
  have hle : B0.sum w ≤ B.sum w := Finset.sum_le_sum_of_subset hB
  have hsum : A.sum u = ∑ i ∈ Xᶜ, u (σ i) := by
    rw [hA, Finset.sum_map]
    rfl
  show ∑ i ∈ Xᶜ, u (σ i) + B0.sum w + g X = c
  omega

private theorem forward_alg {k r : ℕ} {g : Finset (Fin k) → ℕ} (u' : Fin k → ℕ)
    (N : Fin r → Finset (Fin k)) (w : Fin r → ℕ) (c : ℕ)
    (F : ∀ X : Finset (Fin k),
      ∑ i ∈ Xᶜ, u' i + ∑ h ∈ Finset.univ.filter (fun h => ¬ Disjoint (N h) X), w h + g X = c) :
    ∀ T, Mass g T = ∑ h, if N h = T ∧ 2 ≤ (N h).card then (w h : ℤ) else 0 := by
  have gZ : ∀ X : Finset (Fin k), (g X : ℤ) = c - ∑ i ∈ Xᶜ, (u' i : ℤ)
      - ∑ h, (if ¬ Disjoint (N h) X then (w h : ℤ) else 0) := by
    intro X
    have h1 := F X
    rw [Finset.sum_filter] at h1
    have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
    push_cast at h2
    linarith
  have loss : ∀ Y : Finset (Fin k), Loss g Y = ∑ i ∈ Y, (u' i : ℤ)
      - ∑ h, (if (N h).Nonempty ∧ N h ⊆ Y then (w h : ℤ) else 0) := by
    intro Y
    unfold Loss
    rw [gZ Finset.univ, gZ (Finset.univ \ Y)]
    have e1 : (Finset.univ : Finset (Fin k))ᶜ = ∅ := Finset.compl_univ
    have e2 : (Finset.univ \ Y)ᶜ = Y := by
      rw [← Finset.compl_eq_univ_sdiff, compl_compl]
    rw [e1, e2, Finset.sum_empty]
    have e3 : ∑ h, (if (N h).Nonempty ∧ N h ⊆ Y then (w h : ℤ) else 0)
        = ∑ h, (if ¬ Disjoint (N h) Finset.univ then (w h : ℤ) else 0)
          - ∑ h, (if ¬ Disjoint (N h) (Finset.univ \ Y) then (w h : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro h _
      have d2 : Disjoint (N h) (Finset.univ \ Y) ↔ N h ⊆ Y := by
        rw [Finset.disjoint_left]
        simp [Finset.subset_iff]
      rcases (N h).eq_empty_or_nonempty with he | hn
      · simp [he]
      · have d1 : ¬ Disjoint (N h) Finset.univ := by
          rw [Finset.not_disjoint_iff]
          obtain ⟨x, hx⟩ := hn
          exact ⟨x, hx, Finset.mem_univ x⟩
        by_cases hs : N h ⊆ Y
        · rw [if_pos ⟨hn, hs⟩, if_pos d1, if_neg (not_not.2 (d2.2 hs))]
          ring
        · rw [if_neg (fun h' => hs h'.2), if_pos d1, if_pos (fun h' => hs (d2.1 h'))]
          ring
    linarith
  have excess : ∀ Y : Finset (Fin k), Excess g Y
      = ∑ h, (if N h ⊆ Y ∧ 2 ≤ (N h).card then (w h : ℤ) else 0) := by
    intro Y
    unfold Excess
    simp only [loss, Finset.sum_singleton]
    rw [Finset.sum_sub_distrib, Finset.sum_comm]
    have per : ∀ h, (if N h ⊆ Y ∧ 2 ≤ (N h).card then (w h : ℤ) else 0)
        = (if (N h).Nonempty ∧ N h ⊆ Y then (w h : ℤ) else 0)
          - ∑ i ∈ Y, (if (N h).Nonempty ∧ N h ⊆ {i} then (w h : ℤ) else 0) := by
      intro h
      rcases Nat.lt_or_ge (N h).card 2 with hc | hc
      · rcases (by omega : (N h).card = 0 ∨ (N h).card = 1) with h0 | h1
        · have he := Finset.card_eq_zero.1 h0
          simp [he]
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
          simp [ha]
      · have hn : (N h).Nonempty := Finset.card_pos.1 (by omega)
        have hns : ∀ i : Fin k, ¬ (N h ⊆ {i}) := by
          intro i hs
          have h3 := Finset.card_le_card hs
          rw [Finset.card_singleton] at h3
          omega
        simp [hn, hns, hc]
    have e4 : ∑ h, (if N h ⊆ Y ∧ 2 ≤ (N h).card then (w h : ℤ) else 0)
        = ∑ h, (if (N h).Nonempty ∧ N h ⊆ Y then (w h : ℤ) else 0)
          - ∑ h, ∑ i ∈ Y, (if (N h).Nonempty ∧ N h ⊆ {i} then (w h : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun h _ => per h)
    linarith
  have zform : ∀ Y : Finset (Fin k), Excess g Y
      = ∑ Z ∈ Y.powerset, ∑ h, (if N h = Z ∧ 2 ≤ (N h).card then (w h : ℤ) else 0) := by
    intro Y
    rw [excess, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hc : 2 ≤ (N h).card
    · simp only [hc, and_true]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_powerset]
    · simp [hc]
  intro T
  exact mu_zeta T (Excess g) _ (fun Y _ => zform Y)

private theorem forward {k r : ℕ} {g : Finset (Fin k) → ℕ} (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    (hH : Host k k r g) (Pos : Finset (Finset (Fin k)))
    (hPos : ∀ T, T ∈ Pos ↔ 0 < Mass g T) :
    (∀ T, 0 ≤ Mass g T) ∧ Pos.card ≤ r := by
  obtain ⟨u', N, w, c, F⟩ := structure_lemma hg0 hinc hH
  have hm := forward_alg u' N w c F
  constructor
  · intro T
    rw [hm]
    apply Finset.sum_nonneg
    intro h _
    split_ifs
    · exact Int.natCast_nonneg _
    · exact le_refl _
  · have hsub : Pos ⊆ Finset.univ.image N := by
      intro T hT
      rw [hPos, hm] at hT
      by_contra hcon
      have h0 : ∑ h, (if N h = T ∧ 2 ≤ (N h).card then (w h : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro h _
        rw [if_neg]
        rintro ⟨hh, -⟩
        apply hcon
        rw [← hh]
        exact Finset.mem_image_of_mem N (Finset.mem_univ h)
      omega
    calc Pos.card ≤ (Finset.univ.image N).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp

private theorem enum {k r : ℕ} (Pos : Finset (Finset (Fin k))) (hr : Pos.card ≤ r) :
    ∃ N : Fin r → Finset (Fin k), ∀ F : Finset (Fin k) → ℤ, F ∅ = 0 →
      (∀ Z, Z ∉ Pos → F Z = 0) → ∑ h, F (N h) = ∑ Z, F Z := by
  classical
  have hcard : Fintype.card Pos ≤ Fintype.card (Fin r) := by simpa using hr
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  obtain ⟨N, hN1, hN2⟩ : ∃ N : Fin r → Finset (Fin k),
      (∀ T : Pos, N (ι T) = T) ∧ (∀ h, (¬ ∃ T : Pos, ι T = h) → N h = ∅) := by
    refine ⟨fun h => if hh : ∃ T : Pos, ι T = h then (hh.choose : Finset (Fin k)) else ∅, ?_, ?_⟩
    · intro T
      have hh : ∃ T' : Pos, ι T' = ι T := ⟨T, rfl⟩
      show (if hh : ∃ T' : Pos, ι T' = ι T then (hh.choose : Finset (Fin k)) else ∅) = T
      rw [dif_pos hh]
      exact congrArg Subtype.val (ι.injective hh.choose_spec)
    · intro h hh
      show (if hh : ∃ T' : Pos, ι T' = h then (hh.choose : Finset (Fin k)) else ∅) = ∅
      rw [dif_neg hh]
  refine ⟨N, ?_⟩
  intro F hF0 hF
  have h1 : ∑ h ∈ Finset.univ.map ι, F (N h) = ∑ h, F (N h) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro h _ hh
    have h3 : ¬ ∃ T : Pos, ι T = h := by
      rintro ⟨T, rfl⟩
      exact hh (Finset.mem_map_of_mem _ (Finset.mem_univ _))
    rw [hN2 h h3, hF0]
  have h2 : ∑ Z ∈ Pos, F Z = ∑ Z, F Z := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro Z _ hZ
    exact hF Z hZ
  rw [← h1, ← h2, Finset.sum_map, ← Finset.sum_coe_sort Pos F]
  apply Finset.sum_congr rfl
  intro T _
  rw [hN1 T]

private theorem backward {k r : ℕ} {g : Finset (Fin k) → ℕ} (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    (hnn : ∀ T, 0 ≤ Mass g T) (Pos : Finset (Finset (Fin k)))
    (hPos : ∀ T, T ∈ Pos ↔ 0 < Mass g T) (hr : Pos.card ≤ r) : Host k k r g := by
  obtain ⟨N, hN⟩ := enum Pos hr
  obtain ⟨E, hE⟩ := exists_finset (fun e : Fin k × (Fin k ⊕ Fin r) =>
    e.2.elim (fun j => e.1 = j) (fun h => e.1 ∈ N h))
  have hLpos : ∀ i, 0 < Loss g {i} := by
    intro i
    unfold Loss
    have h1 := hinc (Finset.univ \ {i}) i (by simp)
    have e : insert i (Finset.univ \ {i}) = (Finset.univ : Finset (Fin k)) := by
      ext x
      by_cases hx : x = i <;> simp [hx]
    rw [e] at h1
    omega
  obtain ⟨u, hu⟩ : ∃ u : Fin k → ℕ, ∀ i, (u i : ℤ) = Loss g {i} :=
    ⟨fun i => (Loss g {i}).toNat, fun i => Int.toNat_of_nonneg (hLpos i).le⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℕ, ∀ h, (w h : ℤ) = Mass g (N h) :=
    ⟨fun h => (Mass g (N h)).toNat, fun h => Int.toNat_of_nonneg (hnn _)⟩
  have KI : ∀ A : Finset (Fin k), ∀ B0 : Finset (Fin r), (∀ h, h ∈ B0 ↔ ¬ N h ⊆ A) →
      A.sum u + B0.sum w + g Aᶜ = Finset.univ.sum u := by
    intro A B0 hB0
    have hZ : ∀ Y, Excess g Y = ∑ Z ∈ Y.powerset, Mass g Z :=
      fun Y => (zeta_mu Y (Excess g)).symm
    have hLoss : ∀ Y, Loss g Y = ∑ i ∈ Y, (u i : ℤ) - ∑ Z ∈ Y.powerset, Mass g Z := by
      intro Y
      have h1 := hZ Y
      unfold Excess at h1
      simp only [hu]
      linarith
    have hgu : (g Finset.univ : ℤ) = Loss g Finset.univ := by
      unfold Loss
      simp [hg0]
    have hgA : (g Aᶜ : ℤ) = g Finset.univ - Loss g A := by
      unfold Loss
      rw [Finset.compl_eq_univ_sdiff]
      ring
    have hsum := hN (fun Z => if Z ⊆ A then 0 else Mass g Z) (by simp) (by
      intro Z hZ'
      have h1 : ¬ 0 < Mass g Z := fun h => hZ' ((hPos Z).2 h)
      have h2 := hnn Z
      show (if Z ⊆ A then 0 else Mass g Z) = 0
      split_ifs
      · rfl
      · omega)
    have hsum' : ∑ h, (if N h ⊆ A then 0 else Mass g (N h))
        = ∑ Z, (if Z ⊆ A then 0 else Mass g Z) := hsum
    have hfil : ∑ h ∈ B0, (w h : ℤ) = ∑ h, (if N h ⊆ A then 0 else Mass g (N h)) := by
      have e : B0 = Finset.univ.filter (fun h => ¬ N h ⊆ A) := by
        ext h
        simp [hB0]
      rw [e, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro h _
      rw [hw]
      by_cases hs : N h ⊆ A <;> simp [hs]
    have hpow : ∑ Z ∈ A.powerset, Mass g Z = ∑ Z, (if Z ⊆ A then Mass g Z else 0) := by
      rw [← Finset.sum_filter]
      congr 1
      ext Z
      simp
    have hall : ∑ Z ∈ (Finset.univ : Finset (Fin k)).powerset, Mass g Z = ∑ Z, Mass g Z := by
      rw [Finset.powerset_univ]
    have hsplit : ∑ Z, Mass g Z = ∑ Z, (if Z ⊆ A then Mass g Z else 0)
        + ∑ Z, (if Z ⊆ A then 0 else Mass g Z) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro Z _
      split_ifs <;> simp
    have hLU := hLoss Finset.univ
    have hLA := hLoss A
    have hfin : ((A.sum u + B0.sum w + g Aᶜ : ℕ) : ℤ) = ((Finset.univ.sum u : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hfin
  obtain ⟨Bf, hBf⟩ : ∃ Bf : Finset (Fin k) → Finset (Fin r), ∀ A h, h ∈ Bf A ↔ ¬ N h ⊆ A :=
    ⟨fun A => Finset.univ.filter (fun h => ¬ N h ⊆ A), fun A h => by simp⟩
  unfold Host
  refine ⟨E, u, w, Finset.univ.sum u, fun X => ⟨⟨Xᶜ, Bf Xᶜ, ?_, ?_⟩, ?_⟩⟩
  · intro e he
    obtain ⟨a, t⟩ := e
    have h1 := (hE _).1 he
    cases t with
    | inl j =>
      have h2 : a = j := h1
      by_cases hx : j ∈ X
      · exact Or.inr hx
      · left
        show a ∈ Xᶜ
        rw [h2]
        exact Finset.mem_compl.2 hx
    | inr h =>
      have h2 : a ∈ N h := h1
      by_cases hs : N h ⊆ Xᶜ
      · exact Or.inl (hs h2)
      · right
        show h ∈ Bf Xᶜ
        exact (hBf _ _).2 hs
  · have h1 := KI Xᶜ (Bf Xᶜ) (hBf _)
    rwa [compl_compl] at h1
  · intro A B hleg
    have hXA : Aᶜ ⊆ X := by
      intro j hj
      rcases hleg (j, Sum.inl j) ((hE _).2 rfl) with h | h
      · exact absurd h (Finset.mem_compl.1 hj)
      · exact h
    have hB : Bf A ⊆ B := by
      intro h hh
      rw [hBf] at hh
      by_contra hB
      apply hh
      intro a ha
      rcases hleg (a, Sum.inr h) ((hE _).2 ha) with h' | h'
      · exact h'
      · exact absurd h' hB
    have h1 := KI A (Bf A) (hBf _)
    have h2 := mono hinc hXA
    have h3 : (Bf A).sum w ≤ B.sum w := Finset.sum_le_sum_of_subset hB
    omega

private theorem main (k : ℕ) (g : Finset (Fin k) → ℕ) (hg0 : g ∅ = 0)
    (hinc : ∀ (X : Finset (Fin k)) (i : Fin k), i ∉ X → g X < g (insert i X))
    (Pos : Finset (Finset (Fin k))) (hPos : ∀ T, T ∈ Pos ↔ 0 < Mass g T) :
    (∀ l r : ℕ, Host k l r g → k ≤ l) ∧
      ∀ r : ℕ, Host k k r g ↔ (∀ T, 0 ≤ Mass g T) ∧ Pos.card ≤ r :=
  ⟨fun _ _ hH => part1 hg0 hinc hH, fun _ =>
    ⟨fun hH => forward hg0 hinc hH Pos hPos,
      fun h => backward hg0 hinc h.1 Pos hPos h.2⟩⟩

end PEqualNP.Outside.L_lib_2619


theorem PEqualNP.Outside.L_lib_2619 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : ℕ,
  let S := Finset (Fin k)
  let full : S := Finset.univ
  let host := fun (l r : ℕ) (g : S → ℕ) =>
    ∃ (E : Finset (Fin l × (Fin k ⊕ Fin r))) (u : Fin l → ℕ) (w : Fin r → ℕ) (c : ℕ),
      ∀ X : S,
        let legal := fun (A : Finset (Fin l)) (B : Finset (Fin r)) =>
          ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)
        let cost := fun (A : Finset (Fin l)) (B : Finset (Fin r)) => A.sum u + B.sum w
        (∃ A B, legal A B ∧ cost A B + g X = c) ∧
          ∀ A B, legal A B → c ≤ cost A B + g X
  ∀ g : S → ℕ, g ∅ = 0 → (∀ X : S, ∀ i : Fin k, i ∉ X → g X < g (insert i X)) →
    let loss := fun Y : S => (g full : ℤ) - (g (full \ Y) : ℤ)
    let excess := fun Y : S => (∑ i ∈ Y, loss {i}) - loss Y
    let mass := fun T : S => ∑ Y ∈ T.powerset, (-1 : ℤ) ^ (T.card - Y.card) * excess Y
    (∀ l r : ℕ, host l r g → k ≤ l) ∧
      ∀ r : ℕ, host k r g ↔ (∀ T : S, 0 ≤ mass T) ∧
        (full.powerset.filter (fun T => 0 < mass T)).card ≤ r) := by
  intro k
  dsimp only
  intro g hg0 hinc
  simp only [PEqualNP.Outside.L_lib_2619.insert_c] at hinc
  simp only [PEqualNP.Outside.L_lib_2619.sdiff_c]
  exact PEqualNP.Outside.L_lib_2619.main k g hg0 hinc _ (by
    intro T
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.2 (Finset.subset_univ _), h⟩⟩)
