import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2845_aux

open Classical

private def rowsC {r c : Nat} (S : Finset (Fin r × Fin c)) : Nat :=
  ((Finset.univ : Finset (Fin r)).filter (fun i =>
    (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S)).card

private def colsC {r c : Nat} (S : Finset (Fin r × Fin c)) : Nat :=
  ((Finset.univ : Finset (Fin c)).filter (fun j =>
    (∃ i, (i, j) ∈ S) ∧ ∃ i : Fin r, (i, j) ∉ S)).card

private def okP {r c : Nat} (Z : Finset (Fin r × Fin c)) : Prop :=
  (∀ i j k, ((i, j) ∈ Z ↔ (i, k) ∈ Z)) ∨
  (∀ i j k, ((j, i) ∈ Z ↔ (k, i) ∈ Z))

private def treeP {α : Type*} [Fintype α] [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  Finset.univ ∈ T ∧ (∀ S ∈ T, S.Nonempty) ∧
  (∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S ∨ Disjoint S U) ∧
  ∀ S ∈ T, 2 ≤ S.card →
    ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S

private def fitsP {r c : Nat} (B : Nat) : Prop :=
  ∃ T : Finset (Finset (Fin r × Fin c)), treeP T ∧
    ∃ (code : Finset (Fin r × Fin c) → Finset (Fin r × Fin c) → Fin B)
      (read : Finset (Fin r × Fin c) → Fin B → Finset (Fin r × Fin c) → Prop),
      ∀ S ∈ T, ∀ X Y : Finset (Fin r × Fin c), X ⊆ S → Disjoint S Y →
        (okP (X ∪ Y) ↔ read S (code S X) Y)

private lemma bool_flip_step {a b a0 b0 s1 s2 : Bool}
    (h1 : (if s1 then b else a) = (if s2 then b0 else a0))
    (h2 : (if s1 then a else b) = (if s2 then a0 else b0))
    (hd : a0 ≠ b0) : a ≠ b ∧ (a == s1) = (a0 == s2) := by
  cases a <;> cases b <;> cases a0 <;> cases b0 <;> cases s1 <;> cases s2 <;> simp_all

private lemma rowsC_compl {r c : Nat} (S : Finset (Fin r × Fin c)) :
    rowsC (Finset.univ \ S) = rowsC S := by
  dsimp only [rowsC]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
  exact ⟨fun ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩ => ⟨⟨j2, h2⟩, ⟨j1, h1⟩⟩,
         fun ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩ => ⟨⟨j2, h2⟩, ⟨j1, h1⟩⟩⟩

private lemma colsC_compl {r c : Nat} (S : Finset (Fin r × Fin c)) :
    colsC (Finset.univ \ S) = colsC S := by
  dsimp only [colsC]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, not_not]
  exact ⟨fun ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩ => ⟨⟨i2, h2⟩, ⟨i1, h1⟩⟩,
         fun ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩ => ⟨⟨i2, h2⟩, ⟨i1, h1⟩⟩⟩

private lemma rowsC_le_r {r c : Nat} (S : Finset (Fin r × Fin c)) : rowsC S ≤ r := by
  dsimp only [rowsC]
  calc ((Finset.univ : Finset (Fin r)).filter _).card ≤ (Finset.univ : Finset (Fin r)).card :=
        Finset.card_filter_le _ _
    _ = r := by simp

private lemma colsC_le_c {r c : Nat} (S : Finset (Fin r × Fin c)) : colsC S ≤ c := by
  dsimp only [colsC]
  calc ((Finset.univ : Finset (Fin c)).filter _).card ≤ (Finset.univ : Finset (Fin c)).card :=
        Finset.card_filter_le _ _
    _ = c := by simp

private lemma tree_row_bound {r c a b : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (T : Finset (Finset (Fin r × Fin c))) (hT : treeP T)
    (hrow : ∀ S ∈ T, rowsC S ≤ a) (hcol : ∀ S ∈ T, colsC S ≤ b) (hb : b < c) :
    2 * r ≤ 3 * a := by
  let FullRow := T.filter (fun S => ∃ i : Fin r, ∀ j : Fin c, (i, j) ∈ S)
  have huniv_mem : Finset.univ ∈ FullRow := by
    refine Finset.mem_filter.mpr ⟨hT.1, ⟨⟨0, by omega⟩, fun j => Finset.mem_univ _⟩⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image FullRow Finset.card ⟨Finset.univ, huniv_mem⟩
  rcases Finset.mem_filter.mp hS_mem with ⟨hST, ⟨i0, hi0⟩⟩
  have hS_ge2 : 2 ≤ S.card := by
    have hsub : (Finset.univ : Finset (Fin c)).image (fun j => (i0, j)) ⊆ S := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨j, _, rfl⟩
      exact hi0 j
    have hinj : Function.Injective (fun j : Fin c => (i0, j)) := fun _ _ h => (Prod.mk.inj h).2
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc1
    omega
  obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT.2.2.2 S hST hS_ge2
  have hL_lt : L.card < S.card := by
    have hRpos : 0 < R.card := Finset.card_pos.mpr (hT.2.1 R hRT)
    have hsum : L.card + R.card = S.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hR_lt : R.card < S.card := by
    have hLpos : 0 < L.card := Finset.card_pos.mpr (hT.2.1 L hLT)
    have hsum : L.card + R.card = S.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hL_not_full : ∀ i : Fin r, ∃ j : Fin c, (i, j) ∉ L := by
    intro i
    by_contra hall
    have hfull : ∀ j : Fin c, (i, j) ∈ L := fun j => by by_contra hn; exact hall ⟨j, hn⟩
    have hmem : L ∈ FullRow := Finset.mem_filter.mpr ⟨hLT, ⟨i, hfull⟩⟩
    have := hS_min L hmem
    omega
  have hR_not_full : ∀ i : Fin r, ∃ j : Fin c, (i, j) ∉ R := by
    intro i
    by_contra hall
    have hfull : ∀ j : Fin c, (i, j) ∈ R := fun j => by by_contra hn; exact hall ⟨j, hn⟩
    have hmem : R ∈ FullRow := Finset.mem_filter.mpr ⟨hRT, ⟨i, hfull⟩⟩
    have := hS_min R hmem
    omega
  have hS_touches_all : ∀ i : Fin r, ∃ j : Fin c, (i, j) ∈ S := by
    intro i
    by_contra hnone
    have hmiss : ∀ j : Fin c, (i, j) ∉ S := fun j hj => hnone ⟨j, hj⟩
    have hcolS : colsC S = c := by
      dsimp only [colsC]
      have heq : ((Finset.univ : Finset (Fin c)).filter (fun j =>
          (∃ i', (i', j) ∈ S) ∧ ∃ i' : Fin r, (i', j) ∉ S)) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨i0, hi0 j⟩, ⟨i, hmiss j⟩⟩
      rw [heq, Finset.card_univ, Fintype.card_fin]
    have := hcol S hST
    omega
  let pL : Fin r → Prop := fun i => (∃ j, (i, j) ∈ L) ∧ ∃ j : Fin c, (i, j) ∉ L
  let pR : Fin r → Prop := fun i => (∃ j, (i, j) ∈ R) ∧ ∃ j : Fin c, (i, j) ∉ R
  let pS : Fin r → Prop := fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S
  have htwo : ∀ i : Fin r,
      2 ≤ (if pL i then 1 else 0) + (if pR i then 1 else 0) + (if pS i then 1 else 0) := by
    intro i
    obtain ⟨jL, hjL⟩ := hL_not_full i
    obtain ⟨jR, hjR⟩ := hR_not_full i
    obtain ⟨jS, hjS⟩ := hS_touches_all i
    by_cases h1 : ∃ j, (i, j) ∈ L <;> by_cases h2 : ∃ j, (i, j) ∈ R
    · have hp1 : pL i := ⟨h1, ⟨jL, hjL⟩⟩
      have hp2 : pR i := ⟨h2, ⟨jR, hjR⟩⟩
      simp only [hp1, hp2, ↓reduceIte]; omega
    · have hp1 : pL i := ⟨h1, ⟨jL, hjL⟩⟩
      have hjL_notS : (i, jL) ∉ S := by
        rw [← hunion, Finset.mem_union]
        rintro (h | h)
        · exact hjL h
        · exact h2 ⟨jL, h⟩
      have hp3 : pS i := ⟨⟨jS, hjS⟩, ⟨jL, hjL_notS⟩⟩
      simp only [hp1, hp3, ↓reduceIte]; omega
    · have hp2 : pR i := ⟨h2, ⟨jR, hjR⟩⟩
      have hjR_notS : (i, jR) ∉ S := by
        rw [← hunion, Finset.mem_union]
        rintro (h | h)
        · exact h1 ⟨jR, h⟩
        · exact hjR h
      have hp3 : pS i := ⟨⟨jS, hjS⟩, ⟨jR, hjR_notS⟩⟩
      simp only [hp2, hp3, ↓reduceIte]; omega
    · exfalso
      rw [← hunion, Finset.mem_union] at hjS
      rcases hjS with h | h
      · exact h1 ⟨jS, h⟩
      · exact h2 ⟨jS, h⟩
  have hsum_ge : 2 * r ≤ rowsC L + rowsC R + rowsC S := by
    have h1 : (∑ _i : Fin r, (2 : Nat)) ≤
        ∑ i : Fin r, ((if pL i then 1 else 0) + (if pR i then 1 else 0) + (if pS i then 1 else 0)) :=
      Finset.sum_le_sum fun i _ => htwo i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at h1
    change r * 2 ≤ rowsC L + rowsC R + rowsC S at h1
    omega
  have hLle := hrow L hLT
  have hRle := hrow R hRT
  have hSle := hrow S hST
  omega

private def transposeSet {r c : Nat} (S : Finset (Fin r × Fin c)) : Finset (Fin c × Fin r) :=
  S.image Prod.swap

private lemma transpose_invol {r c : Nat} (S : Finset (Fin r × Fin c)) :
    transposeSet (transposeSet S) = S := by
  ext ⟨i, j⟩
  simp [transposeSet]

private lemma transpose_inj {r c : Nat} :
    Function.Injective (transposeSet (r := r) (c := c)) := by
  intro A B h
  rw [← transpose_invol A, ← transpose_invol B, h]

private lemma rowsC_transpose {r c : Nat} (S : Finset (Fin r × Fin c)) :
    rowsC (transposeSet S) = colsC S := by
  dsimp only [rowsC, colsC, transposeSet]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i1, ⟨a1, b1, h1, hb1, ha1⟩⟩, ⟨i2, h2⟩⟩
    subst hb1; subst ha1
    exact ⟨⟨a1, h1⟩, ⟨i2, fun hm => h2 ⟨i2, b1, hm, rfl, rfl⟩⟩⟩
  · rintro ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
    exact ⟨⟨i1, ⟨i1, j, h1, rfl, rfl⟩⟩, ⟨i2, by rintro ⟨a, b, hm, hb, ha⟩; subst hb; subst ha; exact h2 hm⟩⟩

private lemma colsC_transpose {r c : Nat} (S : Finset (Fin r × Fin c)) :
    colsC (transposeSet S) = rowsC S := by
  have := rowsC_transpose (transposeSet S)
  rw [transpose_invol] at this
  exact this.symm

private lemma tree_transpose {r c : Nat} (T : Finset (Finset (Fin r × Fin c))) (hT : treeP T) :
    treeP (T.image transposeSet) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨Finset.univ, hT.1, ?_⟩
    ext ⟨j, i⟩; simp [transposeSet]
  · intro S hS
    rcases Finset.mem_image.mp hS with ⟨A, hAT, rfl⟩
    obtain ⟨x, hx⟩ := hT.2.1 A hAT
    exact ⟨x.swap, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  · intro S hS U hU
    rcases Finset.mem_image.mp hS with ⟨A, hAT, rfl⟩
    rcases Finset.mem_image.mp hU with ⟨B, hBT, rfl⟩
    rcases hT.2.2.1 A hAT B hBT with h1 | h2 | h3
    · exact Or.inl (Finset.image_subset_image h1)
    · exact Or.inr (Or.inl (Finset.image_subset_image h2))
    · right; right
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, hb, heq⟩
      have hab : b = a := Prod.swap_injective heq
      exact Finset.disjoint_left.mp h3 ha (hab ▸ hb)
  · intro S hS hcard
    rcases Finset.mem_image.mp hS with ⟨A, hAT, rfl⟩
    have hcardA : 2 ≤ A.card := by
      rwa [transposeSet, Finset.card_image_of_injective _ Prod.swap_injective] at hcard
    obtain ⟨L, hLT, R, hRT, hdisj, hunion⟩ := hT.2.2.2 A hAT hcardA
    refine ⟨transposeSet L, Finset.mem_image.mpr ⟨L, hLT, rfl⟩,
            transposeSet R, Finset.mem_image.mpr ⟨R, hRT, rfl⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨b, hb, heq⟩
      exact Finset.disjoint_left.mp hdisj ha (Prod.swap_injective heq ▸ hb)
    · simp only [transposeSet, ← Finset.image_union, hunion]

private lemma peel_tree {α : Type*} [DecidableEq α] :
    ∀ (m : Nat) (S : Finset α), S.card = m → S.Nonempty →
      ∃ T : Finset (Finset α),
        S ∈ T ∧ (∀ U ∈ T, U.Nonempty ∧ U ⊆ S) ∧
        (∀ U ∈ T, ∀ W ∈ T, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W) ∧
        (∀ U ∈ T, 2 ≤ U.card → ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = U) := by
  intro m
  induction m with
  | zero =>
    intro S hcard hne
    have := Finset.card_pos.mpr hne
    omega
  | succ m ih =>
    intro S hcard hne
    by_cases hm : m = 0
    · refine ⟨{S}, Finset.mem_singleton_self S, ?_, ?_, ?_⟩
      · intro U hU; rw [Finset.mem_singleton.mp hU]; exact ⟨hne, Finset.Subset.refl _⟩
      · intro U hU W hW; rw [Finset.mem_singleton.mp hU, Finset.mem_singleton.mp hW]; exact Or.inl (Finset.Subset.refl _)
      · intro U hU hc; rw [Finset.mem_singleton.mp hU] at hc; omega
    · obtain ⟨x, hx⟩ := hne
      let S' := S.erase x
      have hcard' : S'.card = m := by rw [Finset.card_erase_of_mem hx, hcard]; omega
      have hne' : S'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨T', hS'T', hsub', hlam', hsp'⟩ := ih S' hcard' hne'
      let T := insert S (insert {x} T')
      refine ⟨T, Finset.mem_insert_self _ _, ?_, ?_, ?_⟩
      · intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU1
        · exact ⟨⟨x, hx⟩, Finset.Subset.refl _⟩
        · rcases Finset.mem_insert.mp hU1 with rfl | hU2
          · exact ⟨Finset.singleton_nonempty x, Finset.singleton_subset_iff.mpr hx⟩
          · obtain ⟨hneU, hsubU⟩ := hsub' U hU2
            exact ⟨hneU, Finset.Subset.trans hsubU (Finset.erase_subset x S)⟩
      · intro U hU W hW
        rcases Finset.mem_insert.mp hU with hUeq | hU1
        · rw [hUeq]
          rcases Finset.mem_insert.mp hW with hWeq | hW1
          · rw [hWeq]; exact Or.inl (Finset.Subset.refl _)
          · rcases Finset.mem_insert.mp hW1 with hWeq | hW2
            · rw [hWeq]; exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hx))
            · exact Or.inr (Or.inl (Finset.Subset.trans (hsub' W hW2).2 (Finset.erase_subset x S)))
        · rcases Finset.mem_insert.mp hW with hWeq | hW1
          · rw [hWeq]
            rcases Finset.mem_insert.mp hU1 with hUeq | hU2
            · rw [hUeq]; exact Or.inl (Finset.singleton_subset_iff.mpr hx)
            · exact Or.inl (Finset.Subset.trans (hsub' U hU2).2 (Finset.erase_subset x S))
          · rcases Finset.mem_insert.mp hU1 with hUeq | hU2 <;>
            rcases Finset.mem_insert.mp hW1 with hWeq | hW2
            · rw [hUeq, hWeq]; exact Or.inl (Finset.Subset.refl _)
            · rw [hUeq]; right; right
              rw [Finset.disjoint_singleton_left]
              intro hxm
              exact (Finset.mem_erase.mp ((hsub' W hW2).2 hxm)).1 rfl
            · rw [hWeq]; right; right
              rw [Finset.disjoint_singleton_right]
              intro hxm
              exact (Finset.mem_erase.mp ((hsub' U hU2).2 hxm)).1 rfl
            · exact hlam' U hU2 W hW2
      · intro U hU hc
        rcases Finset.mem_insert.mp hU with hUeq | hU1
        · rw [hUeq]
          refine ⟨{x}, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
                  S', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hS'T'), ?_, ?_⟩
          · rw [Finset.disjoint_singleton_left]; exact Finset.notMem_erase x S
          · rw [Finset.singleton_union, Finset.insert_erase hx]
        · rcases Finset.mem_insert.mp hU1 with hUeq | hU2
          · rw [hUeq] at hc; simp at hc
          · obtain ⟨L, hLT', R, hRT', hd, hu⟩ := hsp' U hU2 hc
            exact ⟨L, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hLT'),
                   R, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hRT'), hd, hu⟩

private lemma blocks_tree {α : Type*} [Fintype α] [DecidableEq α]
    {k : Nat} (hk : 0 < k) (f : α → Fin k)
    (hsurj : ∀ t : Fin k, ∃ x : α, f x = t) :
    ∃ T : Finset (Finset α), treeP T ∧
      ∀ U ∈ T,
        (∃ t : Fin k, U ⊆ Finset.univ.filter (fun x => f x = t)) ∨
        (∃ m : Nat, m < k ∧ U = Finset.univ.filter (fun x => m ≤ (f x).val)) := by
  let B : Fin k → Finset α := fun t => Finset.univ.filter (fun x => f x = t)
  have hBne : ∀ t : Fin k, (B t).Nonempty := fun t => by
    obtain ⟨x, hx⟩ := hsurj t
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  have hpeel : ∀ t : Fin k, ∃ Tt : Finset (Finset α),
      B t ∈ Tt ∧ (∀ U ∈ Tt, U.Nonempty ∧ U ⊆ B t) ∧
      (∀ U ∈ Tt, ∀ W ∈ Tt, U ⊆ W ∨ W ⊆ U ∨ Disjoint U W) ∧
      (∀ U ∈ Tt, 2 ≤ U.card → ∃ L ∈ Tt, ∃ R ∈ Tt, Disjoint L R ∧ L ∪ R = U) :=
    fun t => peel_tree (B t).card (B t) rfl (hBne t)
  choose Tb hBmem hBsub hBlam hBsp using hpeel
  let suf : Fin k → Finset α := fun t => Finset.univ.filter (fun x => t.val ≤ (f x).val)
  let T : Finset (Finset α) := (Finset.univ.image suf) ∪ (Finset.univ.biUnion Tb)
  have hB_disj : ∀ t1 t2 : Fin k, t1 ≠ t2 → Disjoint (B t1) (B t2) := by
    intro t1 t2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)
  refine ⟨T, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩)
    ext x; simp only [suf, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Nat.zero_le _
  · intro U hU
    rcases Finset.mem_union.mp hU with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
      obtain ⟨x, hx⟩ := hsurj t
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hx]⟩⟩
    · rcases Finset.mem_biUnion.mp h2 with ⟨t, _, hUt⟩
      exact (hBsub t U hUt).1
  · intro U hU W hW
    rcases Finset.mem_union.mp hU with hU1 | hU2 <;>
    rcases Finset.mem_union.mp hW with hW1 | hW2
    · rcases Finset.mem_image.mp hU1 with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.mp hW1 with ⟨t2, _, rfl⟩
      by_cases hle : t1.val ≤ t2.val
      · right; left; intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans hle (Finset.mem_filter.mp hx).2⟩
      · left; intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_trans (by omega) (Finset.mem_filter.mp hx).2⟩
    · rcases Finset.mem_image.mp hU1 with ⟨t1, _, rfl⟩
      rcases Finset.mem_biUnion.mp hW2 with ⟨t2, _, hWt⟩
      by_cases hle : t1.val ≤ t2.val
      · right; left; intro x hx
        have hfx := (Finset.mem_filter.mp ((hBsub t2 W hWt).2 hx)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hfx]; exact hle⟩
      · right; right; rw [Finset.disjoint_left]
        intro x hxU hxW
        have h1 := (Finset.mem_filter.mp hxU).2
        have h2 := (Finset.mem_filter.mp ((hBsub t2 W hWt).2 hxW)).2
        omega
    · rcases Finset.mem_biUnion.mp hU2 with ⟨t1, _, hUt⟩
      rcases Finset.mem_image.mp hW1 with ⟨t2, _, rfl⟩
      by_cases hle : t2.val ≤ t1.val
      · left; intro x hx
        have hfx := (Finset.mem_filter.mp ((hBsub t1 U hUt).2 hx)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by rw [hfx]; exact hle⟩
      · right; right; rw [Finset.disjoint_left]
        intro x hxU hxW
        have h1 := (Finset.mem_filter.mp ((hBsub t1 U hUt).2 hxU)).2
        have h2 := (Finset.mem_filter.mp hxW).2
        omega
    · rcases Finset.mem_biUnion.mp hU2 with ⟨t1, _, hUt⟩
      rcases Finset.mem_biUnion.mp hW2 with ⟨t2, _, hWt⟩
      by_cases heq : t1 = t2
      · subst heq; exact hBlam t1 U hUt W hWt
      · right; right
        exact Disjoint.mono (hBsub t1 U hUt).2 (hBsub t2 W hWt).2 (hB_disj t1 t2 heq)
  · intro U hU hc
    rcases Finset.mem_union.mp hU with hU1 | hU2
    · rcases Finset.mem_image.mp hU1 with ⟨t, _, rfl⟩
      by_cases hlast : t.val + 1 < k
      · let t' : Fin k := ⟨t.val + 1, hlast⟩
        refine ⟨B t, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hBmem t⟩),
                suf t', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t', Finset.mem_univ t', rfl⟩),
                ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          simp only [t'] at h2
          omega
        · ext x
          simp only [B, suf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, t', Fin.ext_iff]
          omega
      · have hsuf_eq : suf t = B t := by
          ext x
          simp only [B, suf, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          have := (f x).isLt
          omega
        rw [hsuf_eq] at hc ⊢
        obtain ⟨L, hLT, R, hRT, hd, hu⟩ := hBsp t (B t) (hBmem t) hc
        exact ⟨L, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hLT⟩),
               R, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hRT⟩), hd, hu⟩
    · rcases Finset.mem_biUnion.mp hU2 with ⟨t, _, hUt⟩
      obtain ⟨L, hLT, R, hRT, hd, hu⟩ := hBsp t U hUt hc
      exact ⟨L, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hLT⟩),
             R, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hRT⟩), hd, hu⟩
  · intro U hU
    rcases Finset.mem_union.mp hU with hU1 | hU2
    · rcases Finset.mem_image.mp hU1 with ⟨t, _, rfl⟩
      exact Or.inr ⟨t.val, t.isLt, rfl⟩
    · rcases Finset.mem_biUnion.mp hU2 with ⟨t, _, hUt⟩
      exact Or.inl ⟨t, (hBsub t U hUt).2⟩

private def pickArm (x y : Fin 3) : Fin 3 :=
  if x ≠ 2 ∧ y ≠ 2 then
    if x = 0 ∧ y = 0 then 1
    else if x = 1 ∧ y = 1 then 0
    else 2
  else if x ≠ 0 ∧ y ≠ 0 then 0
  else 1

private lemma pickArm_ne_left (x y : Fin 3) : pickArm x y ≠ x := by
  fin_cases x <;> fin_cases y <;> decide

private lemma pickArm_ne_right (x y : Fin 3) : pickArm x y ≠ y := by
  fin_cases x <;> fin_cases y <;> decide

private lemma card_mod3_ne (r : Nat) (t : Fin 3) :
    ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 ≠ t.val)).card ≤ r - r / 3 := by
  have hge : r / 3 ≤ ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 = t.val)).card := by
    let φ : Fin (r / 3) → Fin r := fun k => ⟨3 * k.val + t.val, by have := k.isLt; have := t.isLt; omega⟩
    have hinj : Function.Injective φ := by
      intro k1 k2 h
      have hv := congrArg Fin.val h
      simp only [φ] at hv
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image φ ⊆ (Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 = t.val) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [φ]; have := t.isLt; omega
    calc r / 3 = (Finset.univ.image φ).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.card_le_card hsub
  have hsum : ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 = t.val)).card +
      ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 ≠ t.val)).card = r := by
    have hdisj : Disjoint ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 = t.val))
        ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 ≠ t.val)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 = t.val)) ∪
        ((Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 ≠ t.val)) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact Classical.em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

private lemma part1_iff {r c a b : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (ha : 0 < a) (hb : 0 < b) :
    (∃ T : Finset (Finset (Fin r × Fin c)), treeP T ∧ ∀ S ∈ T, rowsC S ≤ a ∧ colsC S ≤ b) ↔
    (r ≤ a ∨ c ≤ b ∨ (2 * r ≤ 3 * a ∧ 2 * c ≤ 3 * b)) := by
  constructor
  · rintro ⟨T, hT, hbd⟩
    by_cases hra : r ≤ a
    · exact Or.inl hra
    · by_cases hcb : c ≤ b
      · exact Or.inr (Or.inl hcb)
      · right; right
        constructor
        · exact tree_row_bound hr hc T hT (fun S hS => (hbd S hS).1) (fun S hS => (hbd S hS).2) (by omega)
        · have hTt := tree_transpose T hT
          have hrowt : ∀ S ∈ T.image transposeSet, rowsC S ≤ b := by
            intro S hS; rcases Finset.mem_image.mp hS with ⟨A, hAT, rfl⟩
            rw [rowsC_transpose]; exact (hbd A hAT).2
          have hcolt : ∀ S ∈ T.image transposeSet, colsC S ≤ a := by
            intro S hS; rcases Finset.mem_image.mp hS with ⟨A, hAT, rfl⟩
            rw [colsC_transpose]; exact (hbd A hAT).1
          exact tree_row_bound hc hr (T.image transposeSet) hTt hrowt hcolt (by omega)
  · rintro (hra | hcb | ⟨h2r, h2c⟩)
    · obtain ⟨T, hT, hstruct⟩ := blocks_tree (by omega : 0 < c) (fun p : Fin r × Fin c => p.2)
        (fun j => ⟨(⟨0, by omega⟩, j), rfl⟩)
      refine ⟨T, hT, fun S hS => ⟨le_trans (rowsC_le_r S) hra, ?_⟩⟩
      rcases hstruct S hS with ⟨j0, hsub⟩ | ⟨m, _, rfl⟩
      · have hle : colsC S ≤ 1 := by
          dsimp only [colsC]
          have hsub1 : ((Finset.univ : Finset (Fin c)).filter (fun j =>
              (∃ i, (i, j) ∈ S) ∧ ∃ i : Fin r, (i, j) ∉ S)) ⊆ {j0} := by
            intro j hj
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2.1
            have := (Finset.mem_filter.mp (hsub hi)).2
            exact Finset.mem_singleton.mpr this
          exact le_trans (Finset.card_le_card hsub1) (by simp)
        omega
      · have hz : colsC (Finset.univ.filter (fun p : Fin r × Fin c => m ≤ p.2.val)) = 0 := by
          dsimp only [colsC]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _
          rintro ⟨⟨i1, h1⟩, ⟨i2, h2⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
        omega
    · obtain ⟨T, hT, hstruct⟩ := blocks_tree (by omega : 0 < r) (fun p : Fin r × Fin c => p.1)
        (fun i => ⟨(i, ⟨0, by omega⟩), rfl⟩)
      refine ⟨T, hT, fun S hS => ⟨?_, le_trans (colsC_le_c S) hcb⟩⟩
      rcases hstruct S hS with ⟨i0, hsub⟩ | ⟨m, _, rfl⟩
      · have hle : rowsC S ≤ 1 := by
          dsimp only [rowsC]
          have hsub1 : ((Finset.univ : Finset (Fin r)).filter (fun i =>
              (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S)) ⊆ {i0} := by
            intro i hi
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2.1
            have := (Finset.mem_filter.mp (hsub hj)).2
            exact Finset.mem_singleton.mpr this
          exact le_trans (Finset.card_le_card hsub1) (by simp)
        omega
      · have hz : rowsC (Finset.univ.filter (fun p : Fin r × Fin c => m ≤ p.1.val)) = 0 := by
          dsimp only [rowsC]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _
          rintro ⟨⟨j1, h1⟩, ⟨j2, h2⟩⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact h2 h1
        omega
    · let arm : Fin r × Fin c → Fin 3 := fun p =>
        pickArm ⟨p.1.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨p.2.val % 3, Nat.mod_lt _ (by omega)⟩
      have hsurj : ∀ t : Fin 3, ∃ p : Fin r × Fin c, arm p = t := by
        intro t
        fin_cases t
        · exact ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), by change pickArm 1 1 = 0; decide⟩
        · exact ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), by change pickArm 0 0 = 1; decide⟩
        · exact ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change pickArm 0 1 = 2; decide⟩
      obtain ⟨T, hT, hstruct⟩ := blocks_tree (by omega : 0 < 3) arm hsurj
      have harm_row_bound : ∀ (t : Fin 3) (U : Finset (Fin r × Fin c)),
          U ⊆ Finset.univ.filter (fun p => arm p = t) → rowsC U ≤ a := by
        intro t U hU
        have hsub : ((Finset.univ : Finset (Fin r)).filter (fun i =>
            (∃ j, (i, j) ∈ U) ∧ ∃ j : Fin c, (i, j) ∉ U)) ⊆
            (Finset.univ : Finset (Fin r)).filter (fun i : Fin r => i.val % 3 ≠ t.val) := by
          intro i hi
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2.1
          have htj : pickArm ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩ = t :=
            (Finset.mem_filter.mp (hU hj)).2
          have hne := pickArm_ne_left ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
          rw [htj] at hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          intro heq
          exact hne (Fin.ext heq.symm)
        have hc1 := le_trans (Finset.card_le_card hsub) (card_mod3_ne r t)
        dsimp only [rowsC]
        omega
      have harm_col_bound : ∀ (t : Fin 3) (U : Finset (Fin r × Fin c)),
          U ⊆ Finset.univ.filter (fun p => arm p = t) → colsC U ≤ b := by
        intro t U hU
        have hsub : ((Finset.univ : Finset (Fin c)).filter (fun j =>
            (∃ i, (i, j) ∈ U) ∧ ∃ i : Fin r, (i, j) ∉ U)) ⊆
            (Finset.univ : Finset (Fin c)).filter (fun j : Fin c => j.val % 3 ≠ t.val) := by
          intro j hj
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2.1
          have hti : pickArm ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩ = t :=
            (Finset.mem_filter.mp (hU hi)).2
          have hne := pickArm_ne_right ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 3, Nat.mod_lt _ (by omega)⟩
          rw [hti] at hne
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
          intro heq
          exact hne (Fin.ext heq.symm)
        have hc1 := le_trans (Finset.card_le_card hsub) (card_mod3_ne c t)
        dsimp only [colsC]
        omega
      refine ⟨T, hT, fun S hS => ?_⟩
      rcases hstruct S hS with ⟨t, hsub⟩ | ⟨m, hm, rfl⟩
      · exact ⟨harm_row_bound t S hsub, harm_col_bound t S hsub⟩
      · have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hm_cases with rfl | rfl | rfl
        · have heq : Finset.univ.filter (fun p : Fin r × Fin c => 0 ≤ (arm p).val) = Finset.univ := by
            ext p; simp
          rw [heq]
          have hr0 : rowsC (Finset.univ : Finset (Fin r × Fin c)) = 0 := by simp [rowsC]
          have hc0 : colsC (Finset.univ : Finset (Fin r × Fin c)) = 0 := by simp [colsC]
          omega
        · have heq : Finset.univ.filter (fun p : Fin r × Fin c => 1 ≤ (arm p).val) =
              Finset.univ \ Finset.univ.filter (fun p : Fin r × Fin c => arm p = 0) := by
            ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.ext_iff]
            simp; omega
          rw [heq, rowsC_compl, colsC_compl]
          exact ⟨harm_row_bound 0 _ (Finset.Subset.refl _), harm_col_bound 0 _ (Finset.Subset.refl _)⟩
        · have hsub : Finset.univ.filter (fun p : Fin r × Fin c => 2 ≤ (arm p).val) ⊆
              Finset.univ.filter (fun p : Fin r × Fin c => arm p = 2) := by
            intro p hp
            have h1 := (Finset.mem_filter.mp hp).2
            have h2 := (arm p).isLt
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, Fin.ext (by omega)⟩
          exact ⟨harm_row_bound 2 _ hsub, harm_col_bound 2 _ hsub⟩

private lemma fits_upper {r c : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) :
    let d := min (min r c) (max ((2 * r + 2) / 3) ((2 * c + 2) / 3))
    fitsP (r := r) (c := c) (3 * 2 ^ d + 1) := by
  intro d
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hcond : r ≤ d ∨ c ≤ d ∨ (2 * r ≤ 3 * d ∧ 2 * c ≤ 3 * d) := by
    dsimp only [d]; omega
  obtain ⟨T, hT, hbd⟩ := (part1_iff hr hc hd_pos hd_pos).mpr hcond
  let V := Fin r × Fin c
  let Rsplit : Finset V → Finset (Fin r) := fun S =>
    Finset.univ.filter (fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S)
  let Csplit : Finset V → Finset (Fin c) := fun S =>
    Finset.univ.filter (fun j => (∃ i, (i, j) ∈ S) ∧ ∃ i : Fin r, (i, j) ∉ S)
  let rowValid : Finset V → Finset V → Prop := fun S X =>
    ∀ i j1 j2, (i, j1) ∈ S → (i, j2) ∈ S → ((i, j1) ∈ X ↔ (i, j2) ∈ X)
  let colValid : Finset V → Finset V → Prop := fun S X =>
    ∀ j i1 i2, (i1, j) ∈ S → (i2, j) ∈ S → ((i1, j) ∈ X ↔ (i2, j) ∈ X)
  let rowSig : Finset V → Finset V → Option (Fin r → Bool) := fun S X =>
    if rowValid S X then
      some (fun i => if i ∈ Rsplit S then decide (∃ j, (i, j) ∈ X) else false)
    else none
  let colSig : Finset V → Finset V → Option (Fin c → Bool) := fun S X =>
    if colValid S X then
      some (fun j => if j ∈ Csplit S then decide (∃ i, (i, j) ∈ X) else false)
    else none
  let sig : Finset V → Finset V → Option (Fin r → Bool) × Option (Fin c → Bool) :=
    fun S X => (rowSig S X, colSig S X)
  have hok_row_iff : ∀ S X1 X2 Y : Finset V, X1 ⊆ S → X2 ⊆ S → Disjoint S Y →
      rowSig S X1 = rowSig S X2 →
      ((∀ i j k, (i, j) ∈ X1 ∪ Y ↔ (i, k) ∈ X1 ∪ Y) ↔
       (∀ i j k, (i, j) ∈ X2 ∪ Y ↔ (i, k) ∈ X2 ∪ Y)) := by
    have hdir : ∀ S X1 X2 Y : Finset V, X1 ⊆ S → X2 ⊆ S → Disjoint S Y →
        rowSig S X1 = rowSig S X2 →
        (∀ i j k, (i, j) ∈ X1 ∪ Y ↔ (i, k) ∈ X1 ∪ Y) →
        (∀ i j k, (i, j) ∈ X2 ∪ Y ↔ (i, k) ∈ X2 ∪ Y) := by
      intro S X1 X2 Y hX1 hX2 hSY hsig hrc1
      have hrv1 : rowValid S X1 := by
        intro i j1 j2 hj1 hj2
        have h1 := hrc1 i j1 j2
        have hn1 : (i, j1) ∉ Y := Finset.disjoint_left.mp hSY hj1
        have hn2 : (i, j2) ∉ Y := Finset.disjoint_left.mp hSY hj2
        simpa [Finset.mem_union, hn1, hn2] using h1
      have hrv2 : rowValid S X2 := by
        by_contra hn
        simp [rowSig, hrv1, hn] at hsig
      have hfeq : (fun i => if i ∈ Rsplit S then decide (∃ j, (i, j) ∈ X1) else false) =
          (fun i => if i ∈ Rsplit S then decide (∃ j, (i, j) ∈ X2) else false) := by
        simp only [rowSig, hrv1, hrv2, ↓reduceIte, Option.some.injEq] at hsig
        exact hsig
      intro i j k
      by_cases hfull : ∀ j', (i, j') ∈ S
      · have hn1 : (i, j) ∉ Y := Finset.disjoint_left.mp hSY (hfull j)
        have hn2 : (i, k) ∉ Y := Finset.disjoint_left.mp hSY (hfull k)
        simp only [Finset.mem_union, hn1, hn2, or_false]
        exact hrv2 i j k (hfull j) (hfull k)
      · by_cases hemp : ∀ j', (i, j') ∉ S
        · have hn1 : (i, j) ∉ X1 := fun h => hemp j (hX1 h)
          have hn2 : (i, k) ∉ X1 := fun h => hemp k (hX1 h)
          have hn3 : (i, j) ∉ X2 := fun h => hemp j (hX2 h)
          have hn4 : (i, k) ∉ X2 := fun h => hemp k (hX2 h)
          simpa [Finset.mem_union, hn1, hn2, hn3, hn4] using hrc1 i j k
        · have hi_sp : i ∈ Rsplit S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
            · by_contra hn; exact hemp fun j' h => hn ⟨j', h⟩
            · by_contra hn; exact hfull fun j' => by by_contra h; exact hn ⟨j', h⟩
          have hbit : (∃ j', (i, j') ∈ X1) ↔ (∃ j', (i, j') ∈ X2) := by
            have := congrFun hfeq i
            simp only [hi_sp, ↓reduceIte, decide_eq_decide] at this
            exact this
          have hmem_eq : ∀ j', (i, j') ∈ X1 ∪ Y ↔ (i, j') ∈ X2 ∪ Y := by
            intro j'
            by_cases hj'S : (i, j') ∈ S
            · have hnY : (i, j') ∉ Y := Finset.disjoint_left.mp hSY hj'S
              simp only [Finset.mem_union, hnY, or_false]
              have h1 : (i, j') ∈ X1 ↔ ∃ j'', (i, j'') ∈ X1 :=
                ⟨fun h => ⟨j', h⟩, fun ⟨j'', hj''⟩ => (hrv1 i j' j'' hj'S (hX1 hj'')).mpr hj''⟩
              have h2 : (i, j') ∈ X2 ↔ ∃ j'', (i, j'') ∈ X2 :=
                ⟨fun h => ⟨j', h⟩, fun ⟨j'', hj''⟩ => (hrv2 i j' j'' hj'S (hX2 hj'')).mpr hj''⟩
              exact h1.trans (hbit.trans h2.symm)
            · have hn1 : (i, j') ∉ X1 := fun h => hj'S (hX1 h)
              have hn2 : (i, j') ∉ X2 := fun h => hj'S (hX2 h)
              simp [Finset.mem_union, hn1, hn2]
          rw [← hmem_eq j, ← hmem_eq k]
          exact hrc1 i j k
    intro S X1 X2 Y hX1 hX2 hSY hsig
    exact ⟨hdir S X1 X2 Y hX1 hX2 hSY hsig, hdir S X2 X1 Y hX2 hX1 hSY hsig.symm⟩
  have hok_col_iff : ∀ S X1 X2 Y : Finset V, X1 ⊆ S → X2 ⊆ S → Disjoint S Y →
      colSig S X1 = colSig S X2 →
      ((∀ j i1 i2, (i1, j) ∈ X1 ∪ Y ↔ (i2, j) ∈ X1 ∪ Y) ↔
       (∀ j i1 i2, (i1, j) ∈ X2 ∪ Y ↔ (i2, j) ∈ X2 ∪ Y)) := by
    have hdir : ∀ S X1 X2 Y : Finset V, X1 ⊆ S → X2 ⊆ S → Disjoint S Y →
        colSig S X1 = colSig S X2 →
        (∀ j i1 i2, (i1, j) ∈ X1 ∪ Y ↔ (i2, j) ∈ X1 ∪ Y) →
        (∀ j i1 i2, (i1, j) ∈ X2 ∪ Y ↔ (i2, j) ∈ X2 ∪ Y) := by
      intro S X1 X2 Y hX1 hX2 hSY hsig hcc1
      have hcv1 : colValid S X1 := by
        intro j i1 i2 hi1 hi2
        have h1 := hcc1 j i1 i2
        have hn1 : (i1, j) ∉ Y := Finset.disjoint_left.mp hSY hi1
        have hn2 : (i2, j) ∉ Y := Finset.disjoint_left.mp hSY hi2
        simpa [Finset.mem_union, hn1, hn2] using h1
      have hcv2 : colValid S X2 := by
        by_contra hn
        simp [colSig, hcv1, hn] at hsig
      have hfeq : (fun j => if j ∈ Csplit S then decide (∃ i, (i, j) ∈ X1) else false) =
          (fun j => if j ∈ Csplit S then decide (∃ i, (i, j) ∈ X2) else false) := by
        simp only [colSig, hcv1, hcv2, ↓reduceIte, Option.some.injEq] at hsig
        exact hsig
      intro j i1 i2
      by_cases hfull : ∀ i', (i', j) ∈ S
      · have hn1 : (i1, j) ∉ Y := Finset.disjoint_left.mp hSY (hfull i1)
        have hn2 : (i2, j) ∉ Y := Finset.disjoint_left.mp hSY (hfull i2)
        simp only [Finset.mem_union, hn1, hn2, or_false]
        exact hcv2 j i1 i2 (hfull i1) (hfull i2)
      · by_cases hemp : ∀ i', (i', j) ∉ S
        · have hn1 : (i1, j) ∉ X1 := fun h => hemp i1 (hX1 h)
          have hn2 : (i2, j) ∉ X1 := fun h => hemp i2 (hX1 h)
          have hn3 : (i1, j) ∉ X2 := fun h => hemp i1 (hX2 h)
          have hn4 : (i2, j) ∉ X2 := fun h => hemp i2 (hX2 h)
          simpa [Finset.mem_union, hn1, hn2, hn3, hn4] using hcc1 j i1 i2
        · have hj_sp : j ∈ Csplit S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_, ?_⟩
            · by_contra hn; exact hemp fun i' h => hn ⟨i', h⟩
            · by_contra hn; exact hfull fun i' => by by_contra h; exact hn ⟨i', h⟩
          have hbit : (∃ i', (i', j) ∈ X1) ↔ (∃ i', (i', j) ∈ X2) := by
            have := congrFun hfeq j
            simp only [hj_sp, ↓reduceIte, decide_eq_decide] at this
            exact this
          have hmem_eq : ∀ i', (i', j) ∈ X1 ∪ Y ↔ (i', j) ∈ X2 ∪ Y := by
            intro i'
            by_cases hi'S : (i', j) ∈ S
            · have hnY : (i', j) ∉ Y := Finset.disjoint_left.mp hSY hi'S
              simp only [Finset.mem_union, hnY, or_false]
              have h1 : (i', j) ∈ X1 ↔ ∃ i'', (i'', j) ∈ X1 :=
                ⟨fun h => ⟨i', h⟩, fun ⟨i'', hi''⟩ => (hcv1 j i' i'' hi'S (hX1 hi'')).mpr hi''⟩
              have h2 : (i', j) ∈ X2 ↔ ∃ i'', (i'', j) ∈ X2 :=
                ⟨fun h => ⟨i', h⟩, fun ⟨i'', hi''⟩ => (hcv2 j i' i'' hi'S (hX2 hi'')).mpr hi''⟩
              exact h1.trans (hbit.trans h2.symm)
            · have hn1 : (i', j) ∉ X1 := fun h => hi'S (hX1 h)
              have hn2 : (i', j) ∉ X2 := fun h => hi'S (hX2 h)
              simp [Finset.mem_union, hn1, hn2]
          rw [← hmem_eq i1, ← hmem_eq i2]
          exact hcc1 j i1 i2
    intro S X1 X2 Y hX1 hX2 hSY hsig
    exact ⟨hdir S X1 X2 Y hX1 hX2 hSY hsig, hdir S X2 X1 Y hX2 hX1 hSY hsig.symm⟩
  have hImg_card : ∀ S ∈ T, (S.powerset.image (sig S)).card ≤ 3 * 2 ^ d + 1 := by
    intro S hST
    have hrS : (Rsplit S).card ≤ d := (hbd S hST).1
    have hcS : (Csplit S).card ≤ d := (hbd S hST).2
    let Img := S.powerset.image (sig S)
    let I00 := Img.filter (fun p => p.1.isNone ∧ p.2.isNone)
    let I10 := Img.filter (fun p => p.1.isSome ∧ p.2.isNone)
    let I01 := Img.filter (fun p => p.1.isNone ∧ p.2.isSome)
    let I11 := Img.filter (fun p => p.1.isSome ∧ p.2.isSome)
    have hcov : Img ⊆ I00 ∪ (I10 ∪ (I01 ∪ I11)) := by
      intro p hp
      rcases p with ⟨p1, p2⟩
      cases p1 <;> cases p2 <;> simp [I00, I10, I01, I11, hp]
    have h00 : I00.card ≤ 1 := by
      have hsub : I00 ⊆ {(none, none)} := by
        intro ⟨p1, p2⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨_, h1, h2⟩
        cases p1 <;> cases p2 <;> simp at h1 h2 ⊢
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hrow_map_le : ∀ (Sub : Finset (Option (Fin r → Bool) × Option (Fin c → Bool))),
        Sub ⊆ Img → (∀ p ∈ Sub, p.1.isSome) →
        (Sub.image Prod.fst).card ≤ 2 ^ d := by
      intro Sub hSub hsome
      let φ : (Rsplit S → Bool) → Option (Fin r → Bool) := fun f =>
        some (fun i => if hi : i ∈ Rsplit S then f ⟨i, hi⟩ else false)
      have hsub_img : Sub.image Prod.fst ⊆ Finset.univ.image φ := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨p, hpSub, rfl⟩
        rcases Finset.mem_image.mp (hSub hpSub) with ⟨X, _, rfl⟩
        have hrv : rowValid S X := by
          have hs := hsome (sig S X) hpSub
          by_contra hn
          simp [sig, rowSig, hn] at hs
        refine Finset.mem_image.mpr ⟨fun i => decide (∃ j, (i.val, j) ∈ X), Finset.mem_univ _, ?_⟩
        dsimp only [φ, sig, rowSig]
        rw [if_pos hrv]
        congr 1; try (funext i; split_ifs <;> rfl)
      calc (Sub.image Prod.fst).card ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Rsplit S → Bool)).card := Finset.card_image_le
        _ = 2 ^ (Rsplit S).card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hrS
    have hcol_map_le : ∀ (Sub : Finset (Option (Fin r → Bool) × Option (Fin c → Bool))),
        Sub ⊆ Img → (∀ p ∈ Sub, p.2.isSome) →
        (Sub.image Prod.snd).card ≤ 2 ^ d := by
      intro Sub hSub hsome
      let φ : (Csplit S → Bool) → Option (Fin c → Bool) := fun f =>
        some (fun j => if hj : j ∈ Csplit S then f ⟨j, hj⟩ else false)
      have hsub_img : Sub.image Prod.snd ⊆ Finset.univ.image φ := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨p, hpSub, rfl⟩
        rcases Finset.mem_image.mp (hSub hpSub) with ⟨X, _, rfl⟩
        have hcv : colValid S X := by
          have hs := hsome (sig S X) hpSub
          by_contra hn
          simp [sig, colSig, hn] at hs
        refine Finset.mem_image.mpr ⟨fun j => decide (∃ i, (i, j.val) ∈ X), Finset.mem_univ _, ?_⟩
        dsimp only [φ, sig, colSig]
        rw [if_pos hcv]
        congr 1; try (funext j; split_ifs <;> rfl)
      calc (Sub.image Prod.snd).card ≤ (Finset.univ.image φ).card := Finset.card_le_card hsub_img
        _ ≤ (Finset.univ : Finset (Csplit S → Bool)).card := Finset.card_image_le
        _ = 2 ^ (Csplit S).card := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hcS
    have h10 : I10.card ≤ 2 ^ d := by
      have hinj : Set.InjOn Prod.fst (I10 : Set (Option (Fin r → Bool) × Option (Fin c → Bool))) := by
        intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have hb1 : b1 = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.2
        have hb2 : b2 = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.2
        exact Prod.ext heq (hb1.trans hb2.symm)
      rw [← Finset.card_image_of_injOn hinj]
      exact hrow_map_le I10 (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.1)
    have h01 : I01.card ≤ 2 ^ d := by
      have hinj : Set.InjOn Prod.snd (I01 : Set (Option (Fin r → Bool) × Option (Fin c → Bool))) := by
        intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have ha1 : a1 = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h1).2.1
        have ha2 : a2 = none := Option.isNone_iff_eq_none.mp (Finset.mem_filter.mp h2).2.1
        exact Prod.ext (ha1.trans ha2.symm) heq
      rw [← Finset.card_image_of_injOn hinj]
      exact hcol_map_le I01 (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.2)
    have h11 : I11.card ≤ 2 ^ d := by
      by_cases hrf : ∃ i0 : Fin r, ∀ j : Fin c, (i0, j) ∈ S
      · by_cases hcf : ∃ j0 : Fin c, ∀ i : Fin r, (i, j0) ∈ S
        · obtain ⟨i0, hi0⟩ := hrf
          obtain ⟨j0, hj0⟩ := hcf
          have hsub2 : I11 ⊆ {sig S ∅, sig S S} := by
            intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hpImg, h1, h2⟩
            rcases Finset.mem_image.mp hpImg with ⟨X, hXpow, rfl⟩
            have hXS : X ⊆ S := Finset.mem_powerset.mp hXpow
            have hrv : rowValid S X := by by_contra hn; simp [sig, rowSig, hn] at h1
            have hcv : colValid S X := by by_contra hn; simp [sig, colSig, hn] at h2
            have hall_iff : ∀ p' ∈ S, p' ∈ X ↔ (i0, j0) ∈ X := by
              rintro ⟨i, j⟩ hij
              exact (hrv i j j0 hij (hj0 i)).trans (hcv j0 i i0 (hj0 i) (hi0 j0))
            by_cases h00m : (i0, j0) ∈ X
            · have hXS_eq : X = S := by
                ext p'; constructor
                · intro hp'; exact hXS hp'
                · intro hp'; exact (hall_iff p' hp').mpr h00m
              rw [hXS_eq]; simp
            · have hXe : X = ∅ := by
                ext p'; simp only [Finset.notMem_empty, iff_false]
                intro hp'; exact h00m ((hall_iff p' (hXS hp')).mp hp')
              rw [hXe]; simp
          have h2le : 2 ≤ 2 ^ d := by
            have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd_pos
            simpa using this
          exact le_trans (Finset.card_le_card hsub2) (le_trans (Finset.card_le_two) h2le)
        · have hinj : Set.InjOn Prod.snd (I11 : Set (Option (Fin r → Bool) × Option (Fin c → Bool))) := by
            intro p1 hp1 p2 hp2 heq
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp1).1 with ⟨X1, hX1p, rfl⟩
            rcases Finset.mem_image.mp (Finset.mem_filter.mp hp2).1 with ⟨X2, hX2p, rfl⟩
            have hX1 : X1 ⊆ S := Finset.mem_powerset.mp hX1p
            have hX2 : X2 ⊆ S := Finset.mem_powerset.mp hX2p
            have hcv1 : colValid S X1 := by by_contra hn; have := (Finset.mem_filter.mp hp1).2.2; simp [sig, colSig, hn] at this
            have hcv2 : colValid S X2 := by by_contra hn; have := (Finset.mem_filter.mp hp2).2.2; simp [sig, colSig, hn] at this
            have hXeq : X1 = X2 := by
              ext ⟨i, j⟩
              by_cases hij : (i, j) ∈ S
              · have hj_sp : j ∈ Csplit S := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hij⟩, ?_⟩
                  by_contra hn; exact hcf ⟨j, fun i' => by by_contra hm; exact hn ⟨i', hm⟩⟩
                have hfeq : (fun j' => if j' ∈ Csplit S then decide (∃ i', (i', j') ∈ X1) else false) =
                    (fun j' => if j' ∈ Csplit S then decide (∃ i', (i', j') ∈ X2) else false) := by
                  simp only [sig, colSig, hcv1, hcv2, ↓reduceIte, Option.some.injEq] at heq
                  exact heq
                have hbit : (∃ i', (i', j) ∈ X1) ↔ (∃ i', (i', j) ∈ X2) := by
                  have := congrFun hfeq j
                  simp only [hj_sp, ↓reduceIte, decide_eq_decide] at this
                  exact this
                have h1 : (i, j) ∈ X1 ↔ ∃ i', (i', j) ∈ X1 :=
                  ⟨fun h => ⟨i, h⟩, fun ⟨i', hi'⟩ => (hcv1 j i i' hij (hX1 hi')).mpr hi'⟩
                have h2 : (i, j) ∈ X2 ↔ ∃ i', (i', j) ∈ X2 :=
                  ⟨fun h => ⟨i, h⟩, fun ⟨i', hi'⟩ => (hcv2 j i i' hij (hX2 hi')).mpr hi'⟩
                exact h1.trans (hbit.trans h2.symm)
              · exact iff_of_false (fun h => hij (hX1 h)) (fun h => hij (hX2 h))
            rw [hXeq]
          rw [← Finset.card_image_of_injOn hinj]
          exact hcol_map_le I11 (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.2)
      · have hinj : Set.InjOn Prod.fst (I11 : Set (Option (Fin r → Bool) × Option (Fin c → Bool))) := by
          intro p1 hp1 p2 hp2 heq
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hp1).1 with ⟨X1, hX1p, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_filter.mp hp2).1 with ⟨X2, hX2p, rfl⟩
          have hX1 : X1 ⊆ S := Finset.mem_powerset.mp hX1p
          have hX2 : X2 ⊆ S := Finset.mem_powerset.mp hX2p
          have hrv1 : rowValid S X1 := by by_contra hn; have := (Finset.mem_filter.mp hp1).2.1; simp [sig, rowSig, hn] at this
          have hrv2 : rowValid S X2 := by by_contra hn; have := (Finset.mem_filter.mp hp2).2.1; simp [sig, rowSig, hn] at this
          have hXeq : X1 = X2 := by
            ext ⟨i, j⟩
            by_cases hij : (i, j) ∈ S
            · have hi_sp : i ∈ Rsplit S := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hij⟩, ?_⟩
                by_contra hn; exact hrf ⟨i, fun j' => by by_contra hm; exact hn ⟨j', hm⟩⟩
              have hfeq : (fun i' => if i' ∈ Rsplit S then decide (∃ j', (i', j') ∈ X1) else false) =
                  (fun i' => if i' ∈ Rsplit S then decide (∃ j', (i', j') ∈ X2) else false) := by
                simp only [sig, rowSig, hrv1, hrv2, ↓reduceIte, Option.some.injEq] at heq
                exact heq
              have hbit : (∃ j', (i, j') ∈ X1) ↔ (∃ j', (i, j') ∈ X2) := by
                have := congrFun hfeq i
                simp only [hi_sp, ↓reduceIte, decide_eq_decide] at this
                exact this
              have h1 : (i, j) ∈ X1 ↔ ∃ j', (i, j') ∈ X1 :=
                ⟨fun h => ⟨j, h⟩, fun ⟨j', hj'⟩ => (hrv1 i j j' hij (hX1 hj')).mpr hj'⟩
              have h2 : (i, j) ∈ X2 ↔ ∃ j', (i, j') ∈ X2 :=
                ⟨fun h => ⟨j, h⟩, fun ⟨j', hj'⟩ => (hrv2 i j j' hij (hX2 hj')).mpr hj'⟩
              exact h1.trans (hbit.trans h2.symm)
            · exact iff_of_false (fun h => hij (hX1 h)) (fun h => hij (hX2 h))
          rw [hXeq]
        rw [← Finset.card_image_of_injOn hinj]
        exact hrow_map_le I11 (Finset.filter_subset _ _) (fun p hp => (Finset.mem_filter.mp hp).2.1)
    have h1 := Finset.card_le_card hcov
    have h2 := Finset.card_union_le I00 (I10 ∪ (I01 ∪ I11))
    have h3 := Finset.card_union_le I10 (I01 ∪ I11)
    have h4 := Finset.card_union_le I01 I11
    change Img.card ≤ 3 * 2 ^ d + 1
    omega
  let code : Finset V → Finset V → Fin (3 * 2 ^ d + 1) := fun S X =>
    if hST : S ∈ T then
      if hXS : X ⊆ S then
        let Img := S.powerset.image (sig S)
        let e : Img ≃ Fin Img.card := Fintype.equivFinOfCardEq (Fintype.card_coe Img)
        Fin.castLE (hImg_card S hST) (e ⟨sig S X, Finset.mem_image.mpr ⟨X, Finset.mem_powerset.mpr hXS, rfl⟩⟩)
      else ⟨0, by omega⟩
    else ⟨0, by omega⟩
  let read : Finset V → Fin (3 * 2 ^ d + 1) → Finset V → Prop := fun S k Y =>
    ∃ X : Finset V, X ⊆ S ∧ code S X = k ∧ okP (X ∪ Y)
  refine ⟨T, hT, code, read, ?_⟩
  intro S hST X Y hXS hSY
  constructor
  · intro hok
    exact ⟨X, hXS, rfl, hok⟩
  · rintro ⟨X', hX'S, hcode, hok'⟩
    have hsig_eq : sig S X' = sig S X := by
      simp only [code, hST, hXS, hX'S, ↓reduceDIte] at hcode
      have hv := congrArg Fin.val hcode
      simp only [Fin.val_castLE] at hv
      have hfin := Fin.ext hv
      have hsub := (Fintype.equivFinOfCardEq (Fintype.card_coe (S.powerset.image (sig S)))).injective hfin
      exact congrArg Subtype.val hsub
    have h1 := hok_row_iff S X' X Y hX'S hXS hSY (congrArg Prod.fst hsig_eq)
    have h2 := hok_col_iff S X' X Y hX'S hXS hSY (congrArg Prod.snd hsig_eq)
    rcases hok' with hr' | hc'
    · exact Or.inl (h1.mp hr')
    · exact Or.inr (h2.mp hc')

private lemma fooling_row_bound {r c B : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c)
    (S : Finset (Fin r × Fin c))
    (code : Finset (Fin r × Fin c) → Fin B)
    (read : Fin B → Finset (Fin r × Fin c) → Prop)
    (hcor : ∀ X Y : Finset (Fin r × Fin c), X ⊆ S → Disjoint S Y →
      (okP (X ∪ Y) ↔ read (code X) Y)) :
    (2 ^ rowsC S ≤ B + 1) ∧ (rowsC S < r → 2 ^ rowsC S ≤ B) := by
  let V := Fin r × Fin c
  let Rsplit : Finset (Fin r) :=
    Finset.univ.filter (fun i => (∃ j, (i, j) ∈ S) ∧ ∃ j : Fin c, (i, j) ∉ S)
  let Xof : (Rsplit → Bool) → Finset V := fun α =>
    S.filter (fun p => if hi : p.1 ∈ Rsplit then α ⟨p.1, hi⟩ = true else false)
  have hXsub : ∀ α, Xof α ⊆ S := fun α => Finset.filter_subset _ _
  let Yof : (Rsplit → Bool) → Bool → Finset V := fun α bg =>
    (Finset.univ \ S).filter (fun p => if hi : p.1 ∈ Rsplit then α ⟨p.1, hi⟩ = true else bg = true)
  have hYdisj : ∀ α bg, Disjoint S (Yof α bg) := by
    intro α bg
    rw [Finset.disjoint_left]
    intro p hpS hpY
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hpY).1).2 hpS
  have hmem_XY : ∀ α β bg (i : Fin r) (j : Fin c),
      (i, j) ∈ Xof β ∪ Yof α bg ↔
        if hi : i ∈ Rsplit then
          (if (i, j) ∈ S then β ⟨i, hi⟩ = true else α ⟨i, hi⟩ = true)
        else ((i, j) ∉ S ∧ bg = true) := by
    intro α β bg i j
    by_cases hij : (i, j) ∈ S <;> by_cases hi : i ∈ Rsplit
    · simp [Xof, Yof, hij, hi]
    · simp [Xof, Yof, hij, hi]
    · simp [Xof, Yof, hij, hi]
    · simp [Xof, Yof, hij, hi]
  have hdiag : ∀ α bg, okP (Xof α ∪ Yof α bg) := by
    intro α bg
    left
    intro i j k
    rw [hmem_XY, hmem_XY]
    by_cases hi : i ∈ Rsplit
    · simp only [hi, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hi, ↓reduceDIte]
      have hconst : ((i, j) ∈ S) ↔ ((i, k) ∈ S) := by
        by_contra hne
        apply hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
        · by_cases h1 : (i, j) ∈ S
          · exact ⟨j, h1⟩
          · exact ⟨k, by by_contra h2; exact hne (iff_of_false h1 h2)⟩
        · by_cases h1 : (i, j) ∈ S
          · exact ⟨k, by intro h2; exact hne (iff_of_true h1 h2)⟩
          · exact ⟨j, h1⟩
      simp [hconst]
  have hoff_not_row : ∀ α β bg, α ≠ β → ¬ (∀ i j k, (i, j) ∈ Xof β ∪ Yof α bg ↔ (i, k) ∈ Xof β ∪ Yof α bg) := by
    intro α β bg hne hrc
    have hex : ∃ i : Rsplit, α i ≠ β i := by
      by_contra hall
      apply hne; funext i; by_contra h; exact hall ⟨i, h⟩
    obtain ⟨⟨i, hi⟩, hdiff⟩ := hex
    obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := (Finset.mem_filter.mp hi).2
    have h1 := hrc i j1 j2
    rw [hmem_XY, hmem_XY] at h1
    simp only [hi, ↓reduceDIte, hj1, hj2, ↓reduceIte] at h1
    apply hdiff
    cases hα : α ⟨i, hi⟩ <;> cases hβ : β ⟨i, hi⟩ <;> simp [hα, hβ] at h1 ⊢
  have hcol_forced : ∀ α β bg, code (Xof α) = code (Xof β) → α ≠ β →
      ∀ j i1 i2, (i1, j) ∈ Xof β ∪ Yof α bg ↔ (i2, j) ∈ Xof β ∪ Yof α bg := by
    intro α β bg hceq hne
    have hok : okP (Xof β ∪ Yof α bg) := by
      rw [hcor (Xof β) (Yof α bg) (hXsub β) (hYdisj α bg), ← hceq,
          ← hcor (Xof α) (Yof α bg) (hXsub α) (hYdisj α bg)]
      exact hdiag α bg
    rcases hok with hrc | hcc
    · exact False.elim (hoff_not_row α β bg hne hrc)
    · exact hcc
  have hlt_inj : rowsC S < r → Function.Injective (fun α => code (Xof α)) := by
    intro hlt α β hceq
    by_contra hne
    have hex_out : ∃ i0 : Fin r, i0 ∉ Rsplit := by
      by_contra hall
      have heq : Rsplit = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]; by_contra h; exact hall ⟨i, h⟩
      have : rowsC S = r := by change Rsplit.card = r; rw [heq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i0, hi0⟩ := hex_out
    have hpos : Rsplit.Nonempty := by
      by_contra hemp
      have heq : Rsplit = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      apply hne; funext ⟨i, hi⟩; rw [heq] at hi; exact False.elim (Finset.notMem_empty i hi)
    obtain ⟨i1, hi1⟩ := hpos
    obtain ⟨⟨j1, hj1⟩, ⟨j2, hj2⟩⟩ := (Finset.mem_filter.mp hi1).2
    by_cases hfull : ∀ j : Fin c, (i0, j) ∈ S
    · have hcc := hcol_forced α β false hceq hne
      have h1 := hcc j1 i1 i0
      have h2 := hcc j2 i1 i0
      rw [hmem_XY, hmem_XY] at h1 h2
      simp only [hi1, hi0, ↓reduceDIte, hj1, hj2, hfull j1, hfull j2, ↓reduceIte, not_true_eq_false, false_and] at h1 h2
      have hba : ∀ i : Rsplit, α i = false ∧ β i = false := by
        intro ⟨i, hi⟩
        obtain ⟨⟨ja, hja⟩, ⟨jb, hjb⟩⟩ := (Finset.mem_filter.mp hi).2
        have ha := hcc ja i i0
        have hb := hcc jb i i0
        rw [hmem_XY, hmem_XY] at ha hb
        simp only [hi, hi0, ↓reduceDIte, hja, hjb, hfull ja, hfull jb, ↓reduceIte, not_true_eq_false, false_and] at ha hb
        exact ⟨Bool.eq_false_iff.mpr (by simpa using hb), Bool.eq_false_iff.mpr (by simpa using ha)⟩
      apply hne; funext i; rw [(hba i).1, (hba i).2]
    · have hemp : ∀ j : Fin c, (i0, j) ∉ S := by
        intro j hj
        apply hi0
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ⟨j, hj⟩, ?_⟩
        by_contra hn; exact hfull fun j' => by by_contra h; exact hn ⟨j', h⟩
      have hcc0 := hcol_forced α β false hceq hne j1 i1 i0
      have hcc1 := hcol_forced α β true hceq hne j1 i1 i0
      rw [hmem_XY, hmem_XY] at hcc0 hcc1
      simp only [hi1, hi0, ↓reduceDIte, hj1, hemp j1, ↓reduceIte, not_false_eq_true, true_and] at hcc0 hcc1
      simp at hcc0 hcc1
      rw [hcc0] at hcc1
      exact Bool.false_ne_true hcc1
  constructor
  · by_cases hlt : rowsC S < r
    · have hle := Fintype.card_le_of_injective _ (hlt_inj hlt)
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hle
      change 2 ^ rowsC S ≤ B at hle
      omega
    · have hall_sp : ∀ i : Fin r, i ∈ Rsplit := by
        have heq_card : Rsplit.card = r := by
          have hle := rowsC_le_r S
          change Rsplit.card ≤ r at hle
          change ¬ Rsplit.card < r at hlt
          omega
        have heq : Rsplit = Finset.univ := Finset.eq_univ_of_card Rsplit (by simpa using heq_card)
        intro i; rw [heq]; exact Finset.mem_univ i
      let j0 : Fin c := ⟨0, by omega⟩
      let mask0 : Rsplit → Bool := fun i => decide ((i.val, j0) ∈ S)
      have hcol_unique : ∀ α β : Rsplit → Bool, code (Xof α) = code (Xof β) → α ≠ β →
          α = mask0 ∨ α = (fun i => !(mask0 i)) := by
        intro α β hceq hne
        have hcc1 := hcol_forced α β false hceq hne j0
        have hcc2 := hcol_forced β α false hceq.symm hne.symm j0
        have hex : ∃ i0 : Rsplit, α i0 ≠ β i0 := by
          by_contra hall; apply hne; funext i; by_contra h; exact hall ⟨i, h⟩
        obtain ⟨i0, hdiff⟩ := hex
        have hstep : ∀ i : Rsplit, (α i == mask0 i) = (α i0 == mask0 i0) := by
          intro i
          have h1 := hcc1 i.val i0.val
          have h2 := hcc2 i.val i0.val
          rw [hmem_XY, hmem_XY] at h1 h2
          simp only [i.property, i0.property, ↓reduceDIte] at h1 h2
          have h1b : (if mask0 i then β i else α i) = (if mask0 i0 then β i0 else α i0) := by
            apply Bool.eq_iff_iff.mpr
            by_cases hs1 : (i.val, j0) ∈ S <;> by_cases hs2 : (i0.val, j0) ∈ S <;>
              simpa [mask0, hs1, hs2] using h1
          have h2b : (if mask0 i then α i else β i) = (if mask0 i0 then α i0 else β i0) := by
            apply Bool.eq_iff_iff.mpr
            by_cases hs1 : (i.val, j0) ∈ S <;> by_cases hs2 : (i0.val, j0) ∈ S <;>
              simpa [mask0, hs1, hs2] using h2
          exact (bool_flip_step h1b h2b hdiff).2
        cases h0 : (α i0 == mask0 i0)
        · right
          funext i
          have hi := hstep i
          rw [h0] at hi
          cases ha : α i <;> cases hm : mask0 i <;> simp_all
        · left
          funext i
          have hi := hstep i
          rw [h0] at hi
          cases ha : α i <;> cases hm : mask0 i <;> simp_all
      let Dom : Finset (Rsplit → Bool) := Finset.univ.erase mask0
      have hinj_dom : Set.InjOn (fun α => code (Xof α)) (↑Dom : Set _) := by
        intro α hα β hβ hceq
        by_contra hne
        have hαm : α ≠ mask0 := (Finset.mem_erase.mp hα).1
        have hβm : β ≠ mask0 := (Finset.mem_erase.mp hβ).1
        have h1 := hcol_unique α β hceq hne
        have h2 := hcol_unique β α hceq.symm (Ne.symm hne)
        have hαeq : α = fun i => !(mask0 i) := h1.resolve_left hαm
        have hβeq : β = fun i => !(mask0 i) := h2.resolve_left hβm
        exact hne (hαeq.trans hβeq.symm)
      have hcard_le : Dom.card ≤ B := by
        calc Dom.card = (Dom.image (fun α => code (Xof α))).card := (Finset.card_image_of_injOn hinj_dom).symm
          _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = B := by simp
      have hdom_card : Dom.card + 1 = 2 ^ rowsC S := by
        have h1 := Finset.card_erase_add_one (Finset.mem_univ mask0)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at h1
        exact h1
      omega
  · intro hlt
    have hle := Fintype.card_le_of_injective _ (hlt_inj hlt)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin] at hle
    exact hle

private lemma fits_lower {r c B : Nat} (hr : 2 ≤ r) (hc : 2 ≤ c) (hf : fitsP (r := r) (c := c) B) :
    let d := min (min r c) (max ((2 * r + 2) / 3) ((2 * c + 2) / 3))
    2 ^ d ≤ B + 1 ∧ (r = c → 3 ≤ r → 2 ^ d ≤ B) := by
  intro d
  obtain ⟨T, hT, code, read, hcor⟩ := hf
  have hTne : T.Nonempty := ⟨Finset.univ, hT.1⟩
  obtain ⟨S1, hS1T, hS1max⟩ := Finset.exists_max_image T rowsC hTne
  obtain ⟨S2, hS2T, hS2max⟩ := Finset.exists_max_image T colsC hTne
  let a := rowsC S1
  let b := colsC S2
  have ha_pos : 0 < a := by
    obtain ⟨Smin, hSminT, hSmin_card⟩ := Finset.exists_min_image T Finset.card hTne
    have hc1 : Smin.card = 1 := by
      have hpos := Finset.card_pos.mpr (hT.2.1 Smin hSminT)
      by_contra hne1
      obtain ⟨L, hLT, R, hRT, hd, hu⟩ := hT.2.2.2 Smin hSminT (by omega)
      have hRpos := Finset.card_pos.mpr (hT.2.1 R hRT)
      have hsum : L.card + R.card = Smin.card := by rw [← Finset.card_union_of_disjoint hd, hu]
      have := hSmin_card L hLT
      omega
    obtain ⟨⟨i0, j0⟩, hSmin_eq⟩ := Finset.card_eq_one.mp hc1
    have hr1 : 1 ≤ rowsC Smin := by
      dsimp only [rowsC]
      refine Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ?_, ?_⟩⟩
      · exact ⟨j0, by rw [hSmin_eq]; exact Finset.mem_singleton_self _⟩
      · let j1 : Fin c := if j0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne : j1 ≠ j0 := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : j0.val = 0 <;> simp [j1, h0] at hv <;> omega
        refine ⟨j1, ?_⟩
        rw [hSmin_eq, Finset.mem_singleton]
        intro h; exact hne (Prod.mk.inj h).2
    exact lt_of_lt_of_le (by omega) (le_trans hr1 (hS1max Smin hSminT))
  have hb_pos : 0 < b := by
    obtain ⟨Smin, hSminT, hSmin_card⟩ := Finset.exists_min_image T Finset.card hTne
    have hc1 : Smin.card = 1 := by
      have hpos := Finset.card_pos.mpr (hT.2.1 Smin hSminT)
      by_contra hne1
      obtain ⟨L, hLT, R, hRT, hd, hu⟩ := hT.2.2.2 Smin hSminT (by omega)
      have hRpos := Finset.card_pos.mpr (hT.2.1 R hRT)
      have hsum : L.card + R.card = Smin.card := by rw [← Finset.card_union_of_disjoint hd, hu]
      have := hSmin_card L hLT
      omega
    obtain ⟨⟨i0, j0⟩, hSmin_eq⟩ := Finset.card_eq_one.mp hc1
    have hc_1 : 1 ≤ colsC Smin := by
      dsimp only [colsC]
      refine Finset.card_pos.mpr ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ j0, ?_, ?_⟩⟩
      · exact ⟨i0, by rw [hSmin_eq]; exact Finset.mem_singleton_self _⟩
      · let i1 : Fin r := if i0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hne : i1 ≠ i0 := by
          intro h; have hv := congrArg Fin.val h
          by_cases h0 : i0.val = 0 <;> simp [i1, h0] at hv <;> omega
        refine ⟨i1, ?_⟩
        rw [hSmin_eq, Finset.mem_singleton]
        intro h; exact hne (Prod.mk.inj h).1
    exact lt_of_lt_of_le (by omega) (le_trans hc_1 (hS2max Smin hSminT))
  have hbudget := (part1_iff hr hc ha_pos hb_pos).mp ⟨T, hT, fun S hS => ⟨hS1max S hS, hS2max S hS⟩⟩
  have hge_d : d ≤ a ∨ d ≤ b := by dsimp only [d]; omega
  rcases hge_d with hda | hdb
  · have hfb := fooling_row_bound hr hc S1 (code S1) (read S1) (hcor S1 hS1T)
    have hfb1 : 2 ^ a ≤ B + 1 := hfb.1
    have hfb2 : a < r → 2 ^ a ≤ B := hfb.2
    have hpow : 2 ^ d ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hda
    constructor
    · omega
    · intro hrc hr3
      have hd_lt : d < r := by dsimp only [d]; omega
      by_cases halt : a < r
      · exact le_trans hpow (hfb2 halt)
      · have har : r ≤ a := by omega
        have hd1 : d + 1 ≤ a := by omega
        have h2d : 2 * 2 ^ d ≤ 2 ^ a := by
          calc 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) hd1
        have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
  · have hcor_t : ∀ X Y : Finset (Fin c × Fin r), X ⊆ transposeSet S2 → Disjoint (transposeSet S2) Y →
        (okP (X ∪ Y) ↔ read S2 (code S2 (transposeSet X)) (transposeSet Y)) := by
      intro X Y hX hY
      have hX' : transposeSet X ⊆ S2 := by
        rw [← transpose_invol S2]; exact Finset.image_subset_image hX
      have hY' : Disjoint S2 (transposeSet Y) := by
        rw [Finset.disjoint_left]
        intro p hpS hpY
        rcases Finset.mem_image.mp hpY with ⟨q, hqY, rfl⟩
        exact Finset.disjoint_left.mp hY (Finset.mem_image.mpr ⟨q.swap, hpS, by simp⟩) hqY
      rw [← hcor S2 hS2T (transposeSet X) (transposeSet Y) hX' hY']
      have hu : transposeSet X ∪ transposeSet Y = transposeSet (X ∪ Y) := by
        simp [transposeSet, Finset.image_union]
      rw [hu]
      dsimp only [okP]
      have hmem_t : ∀ (i : Fin r) (j : Fin c), (i, j) ∈ transposeSet (X ∪ Y) ↔ (j, i) ∈ X ∪ Y := by
        intro i j
        simp only [transposeSet, Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
        exact ⟨fun ⟨a, b, hm, h1, h2⟩ => by subst h1; subst h2; exact hm, fun hm => ⟨j, i, hm, rfl, rfl⟩⟩
      simp only [hmem_t]
      exact or_comm
    have hfb := fooling_row_bound hc hr (transposeSet S2) (fun X => code S2 (transposeSet X))
      (fun k Y => read S2 k (transposeSet Y)) hcor_t
    rw [rowsC_transpose] at hfb
    have hfb1 : 2 ^ b ≤ B + 1 := hfb.1
    have hfb2 : b < c → 2 ^ b ≤ B := hfb.2
    have hpow : 2 ^ d ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hdb
    constructor
    · omega
    · intro hrc hr3
      have hd_lt : d < c := by dsimp only [d]; omega
      by_cases hblt : b < c
      · exact le_trans hpow (hfb2 hblt)
      · have hbc : c ≤ b := by omega
        have hd1 : d + 1 ≤ b := by omega
        have h2d : 2 * 2 ^ d ≤ 2 ^ b := by
          calc 2 * 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ, Nat.mul_comm]
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hd1
        have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega

end PEqualNP.Outside.L_lib_2845_aux

theorem PEqualNP.Outside.L_lib_2845 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ r c : Nat, 2 ≤ r → 2 ≤ c →
    let V := Fin r × Fin c
    let ok := fun Z : Finset V =>
      (∀ i j k, ((i,j) ∈ Z ↔ (i,k) ∈ Z)) ∨
      (∀ i j k, ((j,i) ∈ Z ↔ (k,i) ∈ Z))
    let rows := fun S : Finset V =>
      ((Finset.univ : Finset (Fin r)).filter (fun i =>
        (∃ j, (i,j) ∈ S) ∧ ∃ j : Fin c, (i,j) ∉ S)).card
    let cols := fun S : Finset V =>
      ((Finset.univ : Finset (Fin c)).filter (fun j =>
        (∃ i, (i,j) ∈ S) ∧ ∃ i : Fin r, (i,j) ∉ S)).card
    let tree := fun (T : Finset (Finset V)) =>
      Finset.univ ∈ T ∧ (∀ S ∈ T, S.Nonempty) ∧
      (∀ S ∈ T, ∀ U ∈ T, S ⊆ U ∨ U ⊆ S ∨ Disjoint S U) ∧
      ∀ S ∈ T, 2 ≤ S.card →
        ∃ L ∈ T, ∃ R ∈ T, Disjoint L R ∧ L ∪ R = S
    let fits := fun (B : Nat) =>
      ∃ T : Finset (Finset V), tree T ∧
        ∃ (code : Finset V → Finset V → Fin B)
          (read : Finset V → Fin B → Finset V → Prop),
          ∀ S ∈ T, ∀ X Y : Finset V, X ⊆ S → Disjoint S Y →
            (ok (X ∪ Y) ↔ read S (code S X) Y)
    let d := min (min r c) (max ((2*r+2)/3) ((2*c+2)/3))
    (∀ a b : Nat, 0 < a → 0 < b →
      ((∃ T : Finset (Finset V), tree T ∧ ∀ S ∈ T, rows S ≤ a ∧ cols S ≤ b) ↔
        (r ≤ a ∨ c ≤ b ∨ (2*r ≤ 3*a ∧ 2*c ≤ 3*b)))) ∧
    fits (3*2^d+1) ∧ ∀ B, fits B →
      2^d ≤ B+1 ∧ (r = c → 3 ≤ r → 2^d ≤ B) := by
  intro r c hr hc
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    have h := PEqualNP.Outside.L_lib_2845_aux.part1_iff hr hc ha hb
    dsimp only [PEqualNP.Outside.L_lib_2845_aux.treeP, PEqualNP.Outside.L_lib_2845_aux.rowsC,
      PEqualNP.Outside.L_lib_2845_aux.colsC] at h
    convert h
  · have h := PEqualNP.Outside.L_lib_2845_aux.fits_upper hr hc
    dsimp only [PEqualNP.Outside.L_lib_2845_aux.fitsP, PEqualNP.Outside.L_lib_2845_aux.treeP,
      PEqualNP.Outside.L_lib_2845_aux.okP] at h
    convert h
  · intro B hB
    have hB' : PEqualNP.Outside.L_lib_2845_aux.fitsP (r := r) (c := c) B := by
      dsimp only [PEqualNP.Outside.L_lib_2845_aux.fitsP, PEqualNP.Outside.L_lib_2845_aux.treeP,
        PEqualNP.Outside.L_lib_2845_aux.okP]
      convert hB
    exact PEqualNP.Outside.L_lib_2845_aux.fits_lower hr hc hB'
