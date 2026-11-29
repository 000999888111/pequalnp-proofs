import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3054

private lemma fin3_other_ne {c p a b : Fin 3} (hcp : c ≠ p) (hac : a ≠ c) (hbc : b ≠ c)
    (hab : a ≠ b) : a = p ↔ b ≠ p := by
  fin_cases c <;> fin_cases p <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma grid_no_disjoint_card {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (M : Finset (α × β))
    (hsub : M ⊆ A ×ˢ B)
    (hnd : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 ∨ p.2 = q.2) :
    M.card ≤ max A.card B.card := by
  by_cases hemp : M = ∅
  · subst hemp; simp
  · obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    by_cases hrow : ∀ p ∈ M, p.1 = p0.1
    · have hMsub : M ⊆ ({p0.1} : Finset α) ×ˢ B := by
        intro p hp
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (hrow p hp),
          (Finset.mem_product.mp (hsub hp)).2⟩
      calc M.card ≤ (({p0.1} : Finset α) ×ˢ B).card := Finset.card_le_card hMsub
        _ = B.card := by simp
        _ ≤ max A.card B.card := le_max_right _ _
    · push_neg at hrow
      obtain ⟨p1, hp1, hne1⟩ := hrow
      have hp12 : p1.2 = p0.2 := (hnd p1 hp1 p0 hp0).resolve_left hne1
      have hcol : ∀ p ∈ M, p.2 = p0.2 := by
        intro p hp
        by_contra hne2
        have h1 : p.1 = p0.1 := (hnd p hp p0 hp0).resolve_right hne2
        have h2 : p.1 = p1.1 := (hnd p hp p1 hp1).resolve_right (by rw [hp12]; exact hne2)
        exact hne1 (h2.symm.trans h1)
      have hMsub : M ⊆ A ×ˢ ({p0.2} : Finset β) := by
        intro p hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,
          Finset.mem_singleton.mpr (hcol p hp)⟩
      calc M.card ≤ (A ×ˢ ({p0.2} : Finset β)).card := Finset.card_le_card hMsub
        _ = A.card := by simp
        _ ≤ max A.card B.card := le_max_left _ _

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (T : Finset α) (c : α → ℕ) :
    (∑ y ∈ T, c y) ^ 2 ≤ T.card * ∑ y ∈ T, (c y) ^ 2 := by
  suffices h : ((∑ y ∈ T, c y : ℕ) : ℤ) ^ 2 ≤ (T.card : ℤ) * (∑ y ∈ T, (c y) ^ 2 : ℕ) by
    exact_mod_cast h
  have hnn : (0 : ℤ) ≤ ∑ y ∈ T, ∑ z ∈ T, ((c y : ℤ) - (c z : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ y ∈ T, ∑ z ∈ T, ((c y : ℤ) - (c z : ℤ)) ^ 2 =
      2 * ((T.card : ℤ) * ∑ y ∈ T, (c y : ℤ) ^ 2 - (∑ y ∈ T, (c y : ℤ)) ^ 2) := by
    have h1 : ∀ y ∈ T, ∑ z ∈ T, ((c y : ℤ) - (c z : ℤ)) ^ 2 =
        (T.card : ℤ) * (c y : ℤ) ^ 2 - 2 * (c y : ℤ) * (∑ z ∈ T, (c z : ℤ)) +
        ∑ z ∈ T, (c z : ℤ) ^ 2 := by
      intro y _
      have : ∀ z : α, ((c y : ℤ) - (c z : ℤ)) ^ 2 =
          (c y : ℤ) ^ 2 - 2 * (c y : ℤ) * (c z : ℤ) + (c z : ℤ) ^ 2 := fun z => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp] at hnn
  push_cast
  linarith

private lemma fiber_pairs_cauchy {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    S.card ^ 2 ≤ (S.image f).card *
      ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  let T := S.image f
  let c : β → ℕ := fun y => (S.filter (fun x => f x = y)).card
  have hsum : ∑ y ∈ T, c y = S.card := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := T)
      (fun x hx => Finset.mem_image_of_mem f hx)
    exact h.symm
  have hsq : ∑ y ∈ T, (c y) ^ 2 = ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
    have hdisj : ∀ y1 ∈ T, ∀ y2 ∈ T, y1 ≠ y2 →
        Disjoint (S.filter (fun x => f x = y1) ×ˢ S.filter (fun x => f x = y1))
                 (S.filter (fun x => f x = y2) ×ˢ S.filter (fun x => f x = y2)) := by
      intro y1 _ y2 _ hne
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      have e1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have e2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      exact hne (e1.symm.trans e2)
    have hunion : (S ×ˢ S).filter (fun p => f p.1 = f p.2) =
        T.biUnion (fun y => S.filter (fun x => f x = y) ×ˢ S.filter (fun x => f x = y)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, T, Finset.mem_image]
      constructor
      · rintro ⟨⟨hp1, hp2⟩, heq⟩
        exact ⟨f p.1, ⟨p.1, hp1, rfl⟩, ⟨hp1, rfl⟩, ⟨hp2, heq.symm⟩⟩
      · rintro ⟨y, _, ⟨hp1, e1⟩, ⟨hp2, e2⟩⟩
        exact ⟨⟨hp1, hp2⟩, e1.trans e2.symm⟩
    rw [hunion, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_product, sq]
  rw [← hsum, ← hsq]
  exact sq_sum_le_card_mul_sum_sq T c

private lemma pairs_eq_diag_add_offdiag {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card =
    S.card + ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2)).card := by
  let P := (S ×ˢ S).filter (fun p => f p.1 = f p.2)
  let D := P.filter (fun p => p.1 = p.2)
  let O := P.filter (fun p => p.1 ≠ p.2)
  have hdisj : Disjoint D O := by
    apply Finset.disjoint_left.mpr
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : P = D ∪ O := by
    ext p
    simp only [D, O, Finset.mem_union, Finset.mem_filter]
    tauto
  have hD : D.card = S.card := by
    have hD_eq : D = S.image (fun x => (x, x)) := by
      ext p
      simp only [D, P, Finset.mem_filter, Finset.mem_product, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, heq⟩
        exact ⟨p.1, h1, Prod.ext rfl heq⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨⟨hx, hx⟩, rfl⟩, rfl⟩
    rw [hD_eq, Finset.card_image_of_injective]
    intro x y heq
    exact congrArg Prod.fst heq
  have hO : O = (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ f p.1 = f p.2) := by
    ext p
    simp only [O, P, Finset.mem_filter]
    tauto
  rw [show ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card = P.card from rfl,
      hu, Finset.card_union_of_disjoint hdisj, hD, hO]

-- Elementary pure-algebra AM-GM on Finset: (S.card : ℝ)^S.card * ∏ a <= (∑ a)^S.card
private lemma am_gm_finset {α : Type*} [DecidableEq α] :
    ∀ (k : ℕ) (S : Finset α) (a : α → ℝ), S.card = k → (∀ x ∈ S, 0 ≤ a x) →
      (S.card : ℝ) ^ S.card * (∏ x ∈ S, a x) ≤ (∑ x ∈ S, a x) ^ S.card := by
  intro k
  induction k with
  | zero =>
    intro S a hcard _
    have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hemp; simp
  | succ k ih =>
    intro S a hcard hnn
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      simp
    · have hSpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      let A : ℝ := (∑ x ∈ S, a x) / (k + 1 : ℝ)
      have hA_sum : ∑ x ∈ S, a x = (k + 1 : ℝ) * A := by
        dsimp only [A]; field_simp
      have hA_nn : 0 ≤ A := div_nonneg (Finset.sum_nonneg hnn) (le_of_lt hSpos)
      have hex_le : ∃ j ∈ S, a j ≤ A := by
        by_contra hall
        push_neg at hall
        have hgt : ∑ x ∈ S, A < ∑ x ∈ S, a x :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hgt
        push_cast at hgt
        linarith
      have hex_ge : ∃ l ∈ S, A ≤ a l := by
        by_contra hall
        push_neg at hall
        have hlt : ∑ x ∈ S, a x < ∑ x ∈ S, A :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hall
        rw [Finset.sum_const, nsmul_eq_mul, hcard] at hlt
        push_cast at hlt
        linarith
      obtain ⟨j, hj, hja⟩ := hex_le
      obtain ⟨l, hl, hla⟩ := hex_ge
      by_cases hjl : j = l
      · subst hjl
        have heq : a j = A := le_antisymm hja hla
        let S' := S.erase j
        have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hj, hcard]; omega
        have hS'sum : ∑ x ∈ S', a x = (k : ℝ) * A := by
          have h := Finset.add_sum_erase S a hj
          rw [heq, hA_sum] at h
          linarith
        have hih := ih S' a hS'card (fun x hx => hnn x (Finset.mem_of_mem_erase hx))
        rw [hS'card, hS'sum] at hih
        have hprod : ∏ x ∈ S, a x = A * ∏ x ∈ S', a x := by
          rw [← Finset.mul_prod_erase S a hj, heq]
        rw [hcard, hA_sum, hprod]
        have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by
          have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          positivity
        have hstep : ∏ x ∈ S', a x ≤ A ^ k := by
          have h1 : (k : ℝ) ^ k * ∏ x ∈ S', a x ≤ (k : ℝ) ^ k * A ^ k := by
            rw [← mul_pow]; exact hih
          exact le_of_mul_le_mul_left h1 hkpos
        have h2 : A * ∏ x ∈ S', a x ≤ A ^ (k + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left hstep hA_nn
        have h3 : ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (A * ∏ x ∈ S', a x) ≤
            ((k + 1 : ℕ) : ℝ) ^ (k + 1) * A ^ (k + 1) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : ((k + 1 : ℕ) : ℝ) ^ (k + 1) * A ^ (k + 1) = ((k + 1 : ℝ) * A) ^ (k + 1) := by
          push_cast; rw [mul_pow]
        linarith
      · let S' := S.erase j
        have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hj, hcard]; omega
        have hlS' : l ∈ S' := Finset.mem_erase.mpr ⟨Ne.symm hjl, hl⟩
        let a' : α → ℝ := fun x => if x = l then a j + a l - A else a x
        have ha'_nn : ∀ x ∈ S', 0 ≤ a' x := by
          intro x hx
          dsimp only [a']
          split_ifs
          · linarith [hnn j hj]
          · exact hnn x (Finset.mem_of_mem_erase hx)
        have ha'_sum : ∑ x ∈ S', a' x = (k : ℝ) * A := by
          have h1 : ∑ x ∈ S', a' x = (a j + a l - A) + ∑ x ∈ S'.erase l, a x := by
            rw [← Finset.add_sum_erase S' a' hlS']
            congr 1
            · simp [a']
            · apply Finset.sum_congr rfl
              intro x hx
              have hne := (Finset.mem_erase.mp hx).1
              simp [a', hne]
          have h2 : ∑ x ∈ S, a x = a j + (a l + ∑ x ∈ S'.erase l, a x) := by
            rw [← Finset.add_sum_erase S a hj, ← Finset.add_sum_erase S' a hlS']
          rw [hA_sum] at h2
          linarith
        have hih := ih S' a' hS'card ha'_nn
        rw [hS'card, ha'_sum] at hih
        have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by
          have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          positivity
        have hstep : ∏ x ∈ S', a' x ≤ A ^ k := by
          have h1 : (k : ℝ) ^ k * ∏ x ∈ S', a' x ≤ (k : ℝ) ^ k * A ^ k := by
            rw [← mul_pow]; exact hih
          exact le_of_mul_le_mul_left h1 hkpos
        have hprod_eq : ∏ x ∈ S', a' x = (a j + a l - A) * ∏ x ∈ S'.erase l, a x := by
          rw [← Finset.mul_prod_erase S' a' hlS']
          congr 1
          · simp [a']
          · apply Finset.prod_congr rfl
            intro x hx
            have hne := (Finset.mem_erase.mp hx).1
            simp [a', hne]
        have hprodS : ∏ x ∈ S, a x = (a j * a l) * ∏ x ∈ S'.erase l, a x := by
          rw [← Finset.mul_prod_erase S a hj, ← Finset.mul_prod_erase S' a hlS', mul_assoc]
        have hpair : a j * a l ≤ A * (a j + a l - A) := by
          have : 0 ≤ (A - a j) * (a l - A) := mul_nonneg (by linarith) (by linarith)
          linarith
        have hrest_nn : 0 ≤ ∏ x ∈ S'.erase l, a x :=
          Finset.prod_nonneg (fun x hx => hnn x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        have hprod_le : ∏ x ∈ S, a x ≤ A ^ (k + 1) := by
          calc ∏ x ∈ S, a x
              = (a j * a l) * ∏ x ∈ S'.erase l, a x := hprodS
            _ ≤ (A * (a j + a l - A)) * ∏ x ∈ S'.erase l, a x :=
                mul_le_mul_of_nonneg_right hpair hrest_nn
            _ = A * ∏ x ∈ S', a' x := by rw [hprod_eq, mul_assoc]
            _ ≤ A * A ^ k := mul_le_mul_of_nonneg_left hstep hA_nn
            _ = A ^ (k + 1) := by rw [pow_succ']
        rw [hcard, hA_sum]
        have h3 : ((k + 1 : ℕ) : ℝ) ^ (k + 1) * (∏ x ∈ S, a x) ≤
            ((k + 1 : ℕ) : ℝ) ^ (k + 1) * A ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hprod_le (by positivity)
        have h4 : ((k + 1 : ℕ) : ℝ) ^ (k + 1) * A ^ (k + 1) = ((k + 1 : ℝ) * A) ^ (k + 1) := by
          push_cast; rw [mul_pow]
        linarith

-- Clean versions of F, good, row
private def isF {m : ℕ} (s l t r : Fin (2 * m + 2)) (D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) : Prop :=
  D.card = 2 * (2 * m + 1) ∧
  ∃ f : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
    f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
    ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
     (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
    ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
      (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
      (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

private def goodClean {m : ℕ} (s t : Fin (2 * m + 2))
    (D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) : Prop :=
  ∃ (c p : Fin 3) (left right : Fin (2 * m + 2) → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

private def rowClean {m : ℕ} (D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (i : Fin (2 * m + 2)) : Finset (Fin (2 * m + 2)) :=
  Finset.univ.filter (fun j => (i, j) ∈ D)

private lemma not_good_of_st_path {m : ℕ} (s t : Fin (2 * m + 2))
    (D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (f : Fin (2 * m + 2) → (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)))
    (h0 : f 0 = Sum.inl s) (hlast : f (Fin.last (2 * m + 1)) = Sum.inr t)
    (hedges : ∀ i : Fin (2 * m + 1), ∃ e ∈ D,
      (f i.castSucc = Sum.inl e.1 ∧ f i.succ = Sum.inr e.2) ∨
      (f i.castSucc = Sum.inr e.2 ∧ f i.succ = Sum.inl e.1)) :
    ¬ goodClean s t D := by
  rintro ⟨c, p, left, right, hcp, hs, ht, hne_c, hcol⟩
  let val : Fin (2 * m + 2) → Fin 3 := fun k =>
    match f k with
    | Sum.inl u => left u
    | Sum.inr v => right v
  have hval_ne_c : ∀ k, val k ≠ c := by
    intro k
    dsimp only [val]
    cases hf : f k with
    | inl u => exact (hne_c u).1
    | inr v => exact (hne_c v).2
  have hval_step : ∀ i : Fin (2 * m + 1), val i.castSucc ≠ val i.succ := by
    intro i
    obtain ⟨e, heD, h1 | h2⟩ := hedges i
    · dsimp only [val]; rw [h1.1, h1.2]; exact hcol e heD
    · dsimp only [val]; rw [h2.1, h2.2]; exact (hcol e heD).symm
  have hpar : ∀ (k : ℕ) (hk : k < 2 * m + 2), val ⟨k, hk⟩ = p ↔ k % 2 = 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0' : (⟨0, hk⟩ : Fin (2 * m + 2)) = 0 := rfl
      rw [h0']
      dsimp only [val]
      rw [h0]
      simp [hs]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hval_step ⟨k, by omega⟩
      have hiff := fin3_other_ne hcp (hval_ne_c ⟨k + 1, hk⟩) (hval_ne_c ⟨k, by omega⟩) hstep.symm
      rw [hiff, ne_eq, hprev]
      omega
  have hfin := hpar (2 * m + 1) (by omega)
  have hlast_eq : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) := rfl
  rw [hlast_eq] at hfin
  have hodd : (2 * m + 1) % 2 = 1 := by omega
  have hp : val (Fin.last (2 * m + 1)) = p := hfin.mpr hodd
  dsimp only [val] at hp
  rw [hlast] at hp
  exact ht hp

-- Helper 1: build left bijection gL placing (s, l) at 0 and (i1, i2) at 1
private lemma exists_gL {m : ℕ} (hm : 2 ≤ m)
    (s l i1 i2 : Fin (2 * m + 2))
    (hsl : s ≠ l) (hi1s : i1 ≠ s) (hi1l : i1 ≠ l)
    (hi2s : i2 ≠ s) (hi2l : i2 ≠ l) (hi12 : i1 ≠ i2) :
    ∃ gL : (Fin 2 × Fin (m + 1)) ≃ Fin (2 * m + 2),
      gL (0, 0) = s ∧ gL (1, 0) = l ∧
      gL (0, ⟨1, by omega⟩) = i1 ∧ gL (1, ⟨1, by omega⟩) = i2 := by
  let Lfixed : Finset (Fin (2 * m + 2)) := {s, l, i1, i2}
  have hLfixed_card : Lfixed.card = 4 := by
    have : Lfixed = insert s (insert l (insert i1 {i2})) := rfl
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hi12]
    · simp [hi1l.symm, hi2l.symm]
    · simp [hsl, hi1s.symm, hi2s.symm]
  let Lrest : Finset (Fin (2 * m + 2)) := Finset.univ \ Lfixed
  have hLrest_card : Lrest.card = 2 * (m - 1) := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * m + 2))) Lfixed
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hLfixed_card] at h1
    change (Finset.univ \ Lfixed).card = 2 * (m - 1)
    omega
  have heL_card : Fintype.card (Fin 2 × Fin (m - 1)) = Fintype.card { v : Fin (2 * m + 2) // v ∈ Lrest } := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hLrest_card]
  let eL : (Fin 2 × Fin (m - 1)) ≃ { v : Fin (2 * m + 2) // v ∈ Lrest } := Fintype.equivOfCardEq heL_card
  let gLfun : Fin 2 × Fin (m + 1) → Fin (2 * m + 2) := fun ⟨j, q⟩ =>
    if h0 : q.val = 0 then (if j = 0 then s else l)
    else if h1 : q.val = 1 then (if j = 0 then i1 else i2)
    else (eL (j, ⟨q.val - 2, by have := q.isLt; omega⟩)).val
  have hgL_inj : Function.Injective gLfun := by
    rintro ⟨j1, q1⟩ ⟨j2, q2⟩ heq
    have hq1lt := q1.isLt
    have hq2lt := q2.isLt
    have hnotL : ∀ x : Fin 2 × Fin (m - 1), (eL x).val ∉ Lfixed := fun x =>
      (Finset.mem_sdiff.mp (eL x).property).2
    have hm_s : s ∈ Lfixed := by simp [Lfixed]
    have hm_l : l ∈ Lfixed := by simp [Lfixed]
    have hm_i1 : i1 ∈ Lfixed := by simp [Lfixed]
    have hm_i2 : i2 ∈ Lfixed := by simp [Lfixed]
    dsimp only [gLfun] at heq
    by_cases hq10 : q1.val = 0 <;> by_cases hq20 : q2.val = 0
    · simp only [dif_pos hq10, dif_pos hq20] at heq
      have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all
      have hq : q1 = q2 := Fin.ext (by omega)
      exact Prod.ext hj hq
    · simp only [dif_pos hq10, dif_neg hq20] at heq
      by_cases hq21 : q2.val = 1
      · simp only [dif_pos hq21] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp_all [hi1s.symm, hi2s.symm, hi1l.symm, hi2l.symm]
      · simp only [dif_neg hq21] at heq
        exfalso; apply hnotL (j2, ⟨q2.val - 2, by omega⟩); rw [← heq]
        fin_cases j1 <;> simp [hm_s, hm_l]
    · simp only [dif_neg hq10, dif_pos hq20] at heq
      by_cases hq11 : q1.val = 1
      · simp only [dif_pos hq11] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp_all [hi1s, hi2s, hi1l, hi2l]
      · simp only [dif_neg hq11] at heq
        exfalso; apply hnotL (j1, ⟨q1.val - 2, by omega⟩); rw [heq]
        fin_cases j2 <;> simp [hm_s, hm_l]
    · simp only [dif_neg hq10, dif_neg hq20] at heq
      by_cases hq11 : q1.val = 1 <;> by_cases hq21 : q2.val = 1
      · simp only [dif_pos hq11, dif_pos hq21] at heq
        have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all
        have hq : q1 = q2 := Fin.ext (by omega)
        exact Prod.ext hj hq
      · simp only [dif_pos hq11, dif_neg hq21] at heq
        exfalso; apply hnotL (j2, ⟨q2.val - 2, by omega⟩); rw [← heq]
        fin_cases j1 <;> simp [hm_i1, hm_i2]
      · simp only [dif_neg hq11, dif_pos hq21] at heq
        exfalso; apply hnotL (j1, ⟨q1.val - 2, by omega⟩); rw [heq]
        fin_cases j2 <;> simp [hm_i1, hm_i2]
      · simp only [dif_neg hq11, dif_neg hq21] at heq
        have hsub : eL (j1, ⟨q1.val - 2, by omega⟩) = eL (j2, ⟨q2.val - 2, by omega⟩) :=
          Subtype.ext heq
        have hp := eL.injective hsub
        have hj : j1 = j2 := congrArg Prod.fst hp
        have hqv : q1.val - 2 = q2.val - 2 := congrArg (fun x => x.2.val) hp
        have hq : q1 = q2 := Fin.ext (by omega)
        exact Prod.ext hj hq
  let gL : (Fin 2 × Fin (m + 1)) ≃ Fin (2 * m + 2) :=
    Equiv.ofBijective gLfun ((Fintype.bijective_iff_injective_and_card gLfun).mpr
      ⟨hgL_inj, by simp; omega⟩)
  refine ⟨gL, ?_, ?_, ?_, ?_⟩
  · change gLfun (0, 0) = s; simp [gLfun]
  · change gLfun (1, 0) = l; simp [gLfun]
  · change gLfun (0, ⟨1, by omega⟩) = i1; simp [gLfun]
  · change gLfun (1, ⟨1, by omega⟩) = i2; simp [gLfun]

-- Helper 2: build right bijection gR placing (u1, u2) at 0, (b, c) at 1, (r, t) at m
private lemma exists_gR {m : ℕ} (hm : 2 ≤ m)
    (t r u1 u2 b c : Fin (2 * m + 2))
    (htr : t ≠ r) (hbc : b ≠ c) (hbt : b ≠ t) (hbr : b ≠ r) (hct : c ≠ t) (hcr : c ≠ r)
    (hu1t : u1 ≠ t) (hu1r : u1 ≠ r) (hu1b : u1 ≠ b) (hu1c : u1 ≠ c)
    (hu2t : u2 ≠ t) (hu2r : u2 ≠ r) (hu2b : u2 ≠ b) (hu2c : u2 ≠ c) (hu12 : u1 ≠ u2) :
    ∃ gR : (Fin 2 × Fin (m + 1)) ≃ Fin (2 * m + 2),
      gR (0, 0) = u1 ∧ gR (1, 0) = u2 ∧
      gR (0, ⟨1, by omega⟩) = b ∧ gR (1, ⟨1, by omega⟩) = c ∧
      gR (0, ⟨m, by omega⟩) = r ∧ gR (1, ⟨m, by omega⟩) = t := by
  let Rfixed : Finset (Fin (2 * m + 2)) := {t, r, u1, u2, b, c}
  have hRfixed_card : Rfixed.card = 6 := by
    have : Rfixed = insert t (insert r (insert u1 (insert u2 (insert b {c})))) := rfl
    rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hbc]
    · simp [hu2b, hu2c]
    · simp [hu12, hu1b, hu1c]
    · simp [hu1r.symm, hu2r.symm, hbr.symm, hcr.symm]
    · simp [htr, hu1t.symm, hu2t.symm, hbt.symm, hct.symm]
  let Rrest : Finset (Fin (2 * m + 2)) := Finset.univ \ Rfixed
  have hRrest_card : Rrest.card = 2 * (m - 2) := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 * m + 2))) Rfixed
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin, hRfixed_card] at h1
    change (Finset.univ \ Rfixed).card = 2 * (m - 2)
    omega
  have heR_card : Fintype.card (Fin 2 × Fin (m - 2)) = Fintype.card { v : Fin (2 * m + 2) // v ∈ Rrest } := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hRrest_card]
  let eR : (Fin 2 × Fin (m - 2)) ≃ { v : Fin (2 * m + 2) // v ∈ Rrest } := Fintype.equivOfCardEq heR_card
  let gRfun : Fin 2 × Fin (m + 1) → Fin (2 * m + 2) := fun ⟨j, q⟩ =>
    if h0 : q.val = 0 then (if j = 0 then u1 else u2)
    else if h1 : q.val = 1 then (if j = 0 then b else c)
    else if hm' : q.val = m then (if j = 0 then r else t)
    else (eR (j, ⟨q.val - 2, by have := q.isLt; omega⟩)).val
  have hgR_inj : Function.Injective gRfun := by
    rintro ⟨j1, q1⟩ ⟨j2, q2⟩ heq
    have hq1lt := q1.isLt
    have hq2lt := q2.isLt
    have hnotR : ∀ x : Fin 2 × Fin (m - 2), (eR x).val ∉ Rfixed := fun x =>
      (Finset.mem_sdiff.mp (eR x).property).2
    have hm_u1 : u1 ∈ Rfixed := by simp [Rfixed]
    have hm_u2 : u2 ∈ Rfixed := by simp [Rfixed]
    have hm_b : b ∈ Rfixed := by simp [Rfixed]
    have hm_c : c ∈ Rfixed := by simp [Rfixed]
    have hm_r : r ∈ Rfixed := by simp [Rfixed]
    have hm_t : t ∈ Rfixed := by simp [Rfixed]
    dsimp only [gRfun] at heq
    by_cases hq10 : q1.val = 0 <;> by_cases hq20 : q2.val = 0
    · simp only [dif_pos hq10, dif_pos hq20] at heq
      have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all
      have hq : q1 = q2 := Fin.ext (by omega)
      exact Prod.ext hj hq
    · simp only [dif_pos hq10, dif_neg hq20] at heq
      by_cases hq21 : q2.val = 1
      · simp only [dif_pos hq21] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp_all [hu1b, hu1c, hu2b, hu2c]
      · simp only [dif_neg hq21] at heq
        by_cases hq2m : q2.val = m
        · simp only [dif_pos hq2m] at heq
          fin_cases j1 <;> fin_cases j2 <;> simp_all [hu1r, hu1t, hu2r, hu2t]
        · simp only [dif_neg hq2m] at heq
          exfalso; apply hnotR (j2, ⟨q2.val - 2, by omega⟩); rw [← heq]
          fin_cases j1 <;> simp [hm_u1, hm_u2]
    · simp only [dif_neg hq10, dif_pos hq20] at heq
      by_cases hq11 : q1.val = 1
      · simp only [dif_pos hq11] at heq
        fin_cases j1 <;> fin_cases j2 <;> simp_all [hu1b.symm, hu1c.symm, hu2b.symm, hu2c.symm]
      · simp only [dif_neg hq11] at heq
        by_cases hq1m : q1.val = m
        · simp only [dif_pos hq1m] at heq
          fin_cases j1 <;> fin_cases j2 <;> simp_all [hu1r.symm, hu1t.symm, hu2r.symm, hu2t.symm]
        · simp only [dif_neg hq1m] at heq
          exfalso; apply hnotR (j1, ⟨q1.val - 2, by omega⟩); rw [heq]
          fin_cases j2 <;> simp [hm_u1, hm_u2]
    · simp only [dif_neg hq10, dif_neg hq20] at heq
      by_cases hq11 : q1.val = 1 <;> by_cases hq21 : q2.val = 1
      · simp only [dif_pos hq11, dif_pos hq21] at heq
        have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all
        have hq : q1 = q2 := Fin.ext (by omega)
        exact Prod.ext hj hq
      · simp only [dif_pos hq11, dif_neg hq21] at heq
        by_cases hq2m : q2.val = m
        · simp only [dif_pos hq2m] at heq
          fin_cases j1 <;> fin_cases j2 <;> simp_all [hbr, hbt, hcr, hct]
        · simp only [dif_neg hq2m] at heq
          exfalso; apply hnotR (j2, ⟨q2.val - 2, by omega⟩); rw [← heq]
          fin_cases j1 <;> simp [hm_b, hm_c]
      · simp only [dif_neg hq11, dif_pos hq21] at heq
        by_cases hq1m : q1.val = m
        · simp only [dif_pos hq1m] at heq
          fin_cases j1 <;> fin_cases j2 <;> simp_all [hbr.symm, hbt.symm, hcr.symm, hct.symm]
        · simp only [dif_neg hq1m] at heq
          exfalso; apply hnotR (j1, ⟨q1.val - 2, by omega⟩); rw [heq]
          fin_cases j2 <;> simp [hm_b, hm_c]
      · simp only [dif_neg hq11, dif_neg hq21] at heq
        by_cases hq1m : q1.val = m <;> by_cases hq2m : q2.val = m
        · simp only [dif_pos hq1m, dif_pos hq2m] at heq
          have hj : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all [htr.symm]
          have hq : q1 = q2 := Fin.ext (by omega)
          exact Prod.ext hj hq
        · simp only [dif_pos hq1m, dif_neg hq2m] at heq
          exfalso; apply hnotR (j2, ⟨q2.val - 2, by omega⟩); rw [← heq]
          fin_cases j1 <;> simp [hm_r, hm_t]
        · simp only [dif_neg hq1m, dif_pos hq2m] at heq
          exfalso; apply hnotR (j1, ⟨q1.val - 2, by omega⟩); rw [heq]
          fin_cases j2 <;> simp [hm_r, hm_t]
        · simp only [dif_neg hq1m, dif_neg hq2m] at heq
          have hsub : eR (j1, ⟨q1.val - 2, by omega⟩) = eR (j2, ⟨q2.val - 2, by omega⟩) :=
            Subtype.ext heq
          have hp := eR.injective hsub
          have hj : j1 = j2 := congrArg Prod.fst hp
          have hqv : q1.val - 2 = q2.val - 2 := congrArg (fun x => x.2.val) hp
          have hq : q1 = q2 := Fin.ext (by omega)
          exact Prod.ext hj hq
  let gR : (Fin 2 × Fin (m + 1)) ≃ Fin (2 * m + 2) :=
    Equiv.ofBijective gRfun ((Fintype.bijective_iff_injective_and_card gRfun).mpr
      ⟨hgR_inj, by simp; omega⟩)
  refine ⟨gR, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change gRfun (0, 0) = u1; simp [gRfun]
  · change gRfun (1, 0) = u2; simp [gRfun]
  · change gRfun (0, ⟨1, by omega⟩) = b; simp [gRfun]
  · change gRfun (1, ⟨1, by omega⟩) = c; simp [gRfun]
  · change gRfun (0, ⟨m, by omega⟩) = r; dsimp only [gRfun]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl
  · change gRfun (1, ⟨m, by omega⟩) = t; dsimp only [gRfun]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos rfl]; rfl

-- Helper 3: build the swapped pair (D, H) from gL and gR
private lemma exists_swap_pair {m : ℕ} (hm : 2 ≤ m)
    (s l t r i1 i2 u1 u2 b c : Fin (2 * m + 2))
    (gL gR : (Fin 2 × Fin (m + 1)) ≃ Fin (2 * m + 2))
    (hgL00 : gL (0, 0) = s) (hgL10 : gL (1, 0) = l)
    (hgL01 : gL (0, ⟨1, by omega⟩) = i1) (hgL11 : gL (1, ⟨1, by omega⟩) = i2)
    (hgR00 : gR (0, 0) = u1) (hgR10 : gR (1, 0) = u2)
    (hgR01 : gR (0, ⟨1, by omega⟩) = b) (hgR11 : gR (1, ⟨1, by omega⟩) = c)
    (hgR0m : gR (0, ⟨m, by omega⟩) = r) (hgR1m : gR (1, ⟨m, by omega⟩) = t) :
    ∃ D H : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)),
      isF s l t r D ∧ isF s l t r H ∧ goodClean s t D ∧ ¬ goodClean s t H ∧
      rowClean D i1 = {u1, b} ∧ rowClean H i1 = {u1, c} ∧
      rowClean D i2 = {u2, c} ∧ rowClean H i2 = {u2, b} ∧
      ∀ v, v ≠ i1 → v ≠ i2 → rowClean D v = rowClean H v := by
  let fDfun : Fin 2 × Fin (2 * m + 2) → (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) := fun ⟨j, k⟩ =>
    if k.val % 2 = 0 then Sum.inl (gL (j, ⟨k.val / 2, by have := k.isLt; omega⟩))
    else Sum.inr (gR (j, ⟨k.val / 2, by have := k.isLt; omega⟩))
  have hfD_inj : Function.Injective fDfun := by
    rintro ⟨j1, k1⟩ ⟨j2, k2⟩ heq
    have hk1 := k1.isLt; have hk2 := k2.isLt
    dsimp only [fDfun] at heq
    by_cases h1 : k1.val % 2 = 0 <;> by_cases h2 : k2.val % 2 = 0
    · simp only [if_pos h1, if_pos h2] at heq
      have h := gL.injective (Sum.inl.inj heq)
      have hj : j1 = j2 := congrArg Prod.fst h
      have hq : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) h
      have hk : k1 = k2 := Fin.ext (by omega)
      exact Prod.ext hj hk
    · simp only [if_pos h1, if_neg h2] at heq; cases heq
    · simp only [if_neg h1, if_pos h2] at heq; cases heq
    · simp only [if_neg h1, if_neg h2] at heq
      have h := gR.injective (Sum.inr.inj heq)
      have hj : j1 = j2 := congrArg Prod.fst h
      have hq : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) h
      have hk : k1 = k2 := Fin.ext (by omega)
      exact Prod.ext hj hk
  let fD : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) :=
    Equiv.ofBijective fDfun ((Fintype.bijective_iff_injective_and_card fDfun).mpr
      ⟨hfD_inj, by simp; omega⟩)
  let swapAfter3 : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin 2 × Fin (2 * m + 2)) :=
    { toFun := fun p => if p.2.val < 3 then p else (1 - p.1, p.2)
      invFun := fun p => if p.2.val < 3 then p else (1 - p.1, p.2)
      left_inv := fun ⟨j, k⟩ => by
        by_cases hk : k.val < 3
        · simp [hk]
        · simp only [if_neg hk]; fin_cases j <;> simp
      right_inv := fun ⟨j, k⟩ => by
        by_cases hk : k.val < 3
        · simp [hk]
        · simp only [if_neg hk]; fin_cases j <;> simp }
  let fH : (Fin 2 × Fin (2 * m + 2)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) := swapAfter3.trans fD
  let edgeD : Fin 2 × Fin (2 * m + 1) → Fin (2 * m + 2) × Fin (2 * m + 2) := fun ⟨j, k⟩ =>
    if k.val % 2 = 0 then
      (gL (j, ⟨k.val / 2, by have := k.isLt; omega⟩),
       gR (j, ⟨k.val / 2, by have := k.isLt; omega⟩))
    else
      (gL (j, ⟨(k.val + 1) / 2, by have := k.isLt; omega⟩),
       gR (j, ⟨k.val / 2, by have := k.isLt; omega⟩))
  let edgeH : Fin 2 × Fin (2 * m + 1) → Fin (2 * m + 2) × Fin (2 * m + 2) := fun ⟨j, k⟩ =>
    if k.val = 2 then (gL (j, ⟨1, by omega⟩), gR (1 - j, ⟨1, by omega⟩))
    else if k.val < 2 then edgeD (j, k)
    else edgeD (1 - j, k)
  have hedgeD_inj : Function.Injective edgeD := by
    rintro ⟨j1, k1⟩ ⟨j2, k2⟩ heq
    have hk1 := k1.isLt; have hk2 := k2.isLt
    dsimp only [edgeD] at heq
    by_cases h1 : k1.val % 2 = 0 <;> by_cases h2 : k2.val % 2 = 0
    · simp only [if_pos h1, if_pos h2] at heq
      have hL := gL.injective (congrArg Prod.fst heq)
      have hj : j1 = j2 := congrArg Prod.fst hL
      have hq : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) hL
      have hk : k1 = k2 := Fin.ext (by omega)
      exact Prod.ext hj hk
    · simp only [if_pos h1, if_neg h2] at heq
      have hqL : k1.val / 2 = (k2.val + 1) / 2 := congrArg (fun x => x.2.val) (gL.injective (congrArg Prod.fst heq))
      have hqR : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) (gR.injective (congrArg Prod.snd heq))
      omega
    · simp only [if_neg h1, if_pos h2] at heq
      have hqL : (k1.val + 1) / 2 = k2.val / 2 := congrArg (fun x => x.2.val) (gL.injective (congrArg Prod.fst heq))
      have hqR : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) (gR.injective (congrArg Prod.snd heq))
      omega
    · simp only [if_neg h1, if_neg h2] at heq
      have hR := gR.injective (congrArg Prod.snd heq)
      have hj : j1 = j2 := congrArg Prod.fst hR
      have hq : k1.val / 2 = k2.val / 2 := congrArg (fun x => x.2.val) hR
      have hk : k1 = k2 := Fin.ext (by omega)
      exact Prod.ext hj hk
  have hedgeH_inj : Function.Injective edgeH := by
    rintro ⟨j1, k1⟩ ⟨j2, k2⟩ heq
    have hk1 := k1.isLt; have hk2 := k2.isLt
    dsimp only [edgeH] at heq
    have hD_val : ∀ (j : Fin 2) (k : Fin (2 * m + 1)),
        (gL.symm (edgeD (j, k)).1).2.val = (if k.val % 2 = 0 then k.val / 2 else (k.val + 1) / 2) ∧
        (gR.symm (edgeD (j, k)).2).2.val = k.val / 2 := by
      intro j k; dsimp only [edgeD]; by_cases hk : k.val % 2 = 0 <;> simp [hk]
    have hL2 : ∀ j : Fin 2,
        (gL.symm (gL (j, ⟨1, by omega⟩), gR (1 - j, ⟨1, by omega⟩)).1).2.val = 1 ∧
        (gR.symm (gL (j, ⟨1, by omega⟩), gR (1 - j, ⟨1, by omega⟩)).2).2.val = 1 := fun _ => by simp
    by_cases h1 : k1.val = 2 <;> by_cases h2 : k2.val = 2
    · simp only [if_pos h1, if_pos h2] at heq
      have hL := gL.injective (congrArg Prod.fst heq)
      have hj : j1 = j2 := congrArg Prod.fst hL
      have hk : k1 = k2 := Fin.ext (by omega)
      exact Prod.ext hj hk
    · simp only [if_pos h1, if_neg h2] at heq
      by_cases h2lt : k2.val < 2
      · simp only [if_pos h2lt] at heq
        have hR := congrArg (fun p => (gR.symm p.2).2.val) heq
        rw [(hL2 j1).2, (hD_val j2 k2).2] at hR; omega
      · simp only [if_neg h2lt] at heq
        have hL := congrArg (fun p => (gL.symm p.1).2.val) heq
        have hR := congrArg (fun p => (gR.symm p.2).2.val) heq
        rw [(hL2 j1).1, (hD_val (1 - j2) k2).1] at hL
        rw [(hL2 j1).2, (hD_val (1 - j2) k2).2] at hR
        split_ifs at hL <;> omega
    · simp only [if_neg h1, if_pos h2] at heq
      by_cases h1lt : k1.val < 2
      · simp only [if_pos h1lt] at heq
        have hR := congrArg (fun p => (gR.symm p.2).2.val) heq
        rw [(hL2 j2).2, (hD_val j1 k1).2] at hR; omega
      · simp only [if_neg h1lt] at heq
        have hL := congrArg (fun p => (gL.symm p.1).2.val) heq
        have hR := congrArg (fun p => (gR.symm p.2).2.val) heq
        rw [(hL2 j2).1, (hD_val (1 - j1) k1).1] at hL
        rw [(hL2 j2).2, (hD_val (1 - j1) k1).2] at hR
        split_ifs at hL <;> omega
    · simp only [if_neg h1, if_neg h2] at heq
      by_cases h1lt : k1.val < 2 <;> by_cases h2lt : k2.val < 2
      · simp only [if_pos h1lt, if_pos h2lt] at heq
        exact @hedgeD_inj (j1, k1) (j2, k2) heq
      · simp only [if_pos h1lt, if_neg h2lt] at heq
        have hp : (j1, k1) = (1 - j2, k2) := @hedgeD_inj (j1, k1) (1 - j2, k2) heq
        have hk : k1.val = k2.val := congrArg (fun x : Fin 2 × Fin (2 * m + 1) => x.2.val) hp
        omega
      · simp only [if_neg h1lt, if_pos h2lt] at heq
        have hp : (1 - j1, k1) = (j2, k2) := @hedgeD_inj (1 - j1, k1) (j2, k2) heq
        have hk : k1.val = k2.val := congrArg (fun x : Fin 2 × Fin (2 * m + 1) => x.2.val) hp
        omega
      · simp only [if_neg h1lt, if_neg h2lt] at heq
        have hp : (1 - j1, k1) = (1 - j2, k2) := @hedgeD_inj (1 - j1, k1) (1 - j2, k2) heq
        have hj : 1 - j1 = 1 - j2 := congrArg Prod.fst hp
        have hk : k1 = k2 := congrArg Prod.snd hp
        have hj' : j1 = j2 := by fin_cases j1 <;> fin_cases j2 <;> simp_all
        exact Prod.ext hj' hk
  let D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) := Finset.univ.image edgeD
  let H : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) := Finset.univ.image edgeH
  have hfD_end0 : fD (0, Fin.last (2 * m + 1)) = Sum.inr r := by
    change fDfun (0, Fin.last (2 * m + 1)) = Sum.inr r
    dsimp only [fDfun]
    simp only [Fin.val_last]
    rw [if_neg (by omega)]
    have hdiv : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hdiv, hgR0m]
  have hfD_end1 : fD (1, Fin.last (2 * m + 1)) = Sum.inr t := by
    change fDfun (1, Fin.last (2 * m + 1)) = Sum.inr t
    dsimp only [fDfun]
    simp only [Fin.val_last]
    rw [if_neg (by omega)]
    have hdiv : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hdiv, hgR1m]
  have hfD_0 : fD (0, 0) = Sum.inl s := by
    change fDfun (0, 0) = Sum.inl s
    dsimp only [fDfun]
    simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
    have h0 : (⟨0 / 2, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0, hgL00]
  have hfD_1 : fD (1, 0) = Sum.inl l := by
    change fDfun (1, 0) = Sum.inl l
    dsimp only [fDfun]
    simp only [Fin.val_zero, Nat.zero_mod, ↓reduceIte]
    have h0 : (⟨0 / 2, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
    rw [h0, hgL10]
  have hDF : isF s l t r D := by
    refine ⟨?_, fD, hfD_0, hfD_1, Or.inr ⟨hfD_end0, hfD_end1⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ hedgeD_inj]; simp
    · intro j k
      refine ⟨edgeD (j, k), Finset.mem_image_of_mem edgeD (Finset.mem_univ (j, k)), ?_⟩
      by_cases hk : k.val % 2 = 0
      · left
        have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
        have hd : (k.val + 1) / 2 = k.val / 2 := by omega
        change fDfun (j, k.castSucc) = Sum.inl (edgeD (j, k)).1 ∧
               fDfun (j, k.succ) = Sum.inr (edgeD (j, k)).2
        simp [fDfun, edgeD, hk, hk1, hd]
      · right
        have hk1 : (k.val + 1) % 2 = 0 := by omega
        change fDfun (j, k.castSucc) = Sum.inr (edgeD (j, k)).2 ∧
               fDfun (j, k.succ) = Sum.inl (edgeD (j, k)).1
        simp [fDfun, edgeD, hk, hk1]
  have hfH_edges : ∀ (j : Fin 2) (k : Fin (2 * m + 1)),
      (fH (j, k.castSucc) = Sum.inl (edgeH (j, k)).1 ∧ fH (j, k.succ) = Sum.inr (edgeH (j, k)).2) ∨
      (fH (j, k.castSucc) = Sum.inr (edgeH (j, k)).2 ∧ fH (j, k.succ) = Sum.inl (edgeH (j, k)).1) := by
    intro j k
    by_cases hk2 : k.val = 2
    · left
      have hlt3 : k.castSucc.val < 3 := by dsimp; omega
      have hge3 : ¬ (k.succ.val < 3) := by dsimp; omega
      have hs1 : swapAfter3 (j, k.castSucc) = (j, k.castSucc) := by
        change (if k.castSucc.val < 3 then (j, k.castSucc) else (1 - j, k.castSucc)) = _; exact if_pos hlt3
      have hs2 : swapAfter3 (j, k.succ) = (1 - j, k.succ) := by
        change (if k.succ.val < 3 then (j, k.succ) else (1 - j, k.succ)) = _; exact if_neg hge3
      have hev : k.val % 2 = 0 := by omega
      have hodd : (k.val + 1) % 2 ≠ 0 := by omega
      have hd1 : k.val / 2 = 1 := by omega
      have hd2 : (k.val + 1) / 2 = 1 := by omega
      change fDfun (swapAfter3 (j, k.castSucc)) = Sum.inl (edgeH (j, k)).1 ∧
             fDfun (swapAfter3 (j, k.succ)) = Sum.inr (edgeH (j, k)).2
      rw [hs1, hs2]
      simp [fDfun, edgeH, hk2, hev, hodd, hd1, hd2]
    · by_cases hklt : k.val < 2
      · have hlt1 : k.castSucc.val < 3 := by dsimp; omega
        have hlt2 : k.succ.val < 3 := by dsimp; omega
        have hs1 : swapAfter3 (j, k.castSucc) = (j, k.castSucc) := by
          change (if k.castSucc.val < 3 then (j, k.castSucc) else (1 - j, k.castSucc)) = _; exact if_pos hlt1
        have hs2 : swapAfter3 (j, k.succ) = (j, k.succ) := by
          change (if k.succ.val < 3 then (j, k.succ) else (1 - j, k.succ)) = _; exact if_pos hlt2
        have heH : edgeH (j, k) = edgeD (j, k) := by dsimp only [edgeH]; rw [if_neg hk2, if_pos hklt]
        by_cases hk : k.val % 2 = 0
        · left
          have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
          have hd : (k.val + 1) / 2 = k.val / 2 := by omega
          change fDfun (swapAfter3 (j, k.castSucc)) = Sum.inl (edgeH (j, k)).1 ∧
                 fDfun (swapAfter3 (j, k.succ)) = Sum.inr (edgeH (j, k)).2
          rw [hs1, hs2, heH]
          simp [fDfun, edgeD, hk, hk1, hd]
        · right
          have hk1 : (k.val + 1) % 2 = 0 := by omega
          change fDfun (swapAfter3 (j, k.castSucc)) = Sum.inr (edgeH (j, k)).2 ∧
                 fDfun (swapAfter3 (j, k.succ)) = Sum.inl (edgeH (j, k)).1
          rw [hs1, hs2, heH]
          simp [fDfun, edgeD, hk, hk1]
      · have hge1 : ¬ (k.castSucc.val < 3) := by dsimp; omega
        have hge2 : ¬ (k.succ.val < 3) := by dsimp; omega
        have hs1 : swapAfter3 (j, k.castSucc) = (1 - j, k.castSucc) := by
          change (if k.castSucc.val < 3 then (j, k.castSucc) else (1 - j, k.castSucc)) = _; exact if_neg hge1
        have hs2 : swapAfter3 (j, k.succ) = (1 - j, k.succ) := by
          change (if k.succ.val < 3 then (j, k.succ) else (1 - j, k.succ)) = _; exact if_neg hge2
        have heH : edgeH (j, k) = edgeD (1 - j, k) := by dsimp only [edgeH]; rw [if_neg hk2, if_neg hklt]
        by_cases hk : k.val % 2 = 0
        · left
          have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
          have hd : (k.val + 1) / 2 = k.val / 2 := by omega
          change fDfun (swapAfter3 (j, k.castSucc)) = Sum.inl (edgeH (j, k)).1 ∧
                 fDfun (swapAfter3 (j, k.succ)) = Sum.inr (edgeH (j, k)).2
          rw [hs1, hs2, heH]
          simp [fDfun, edgeD, hk, hk1, hd]
        · right
          have hk1 : (k.val + 1) % 2 = 0 := by omega
          change fDfun (swapAfter3 (j, k.castSucc)) = Sum.inr (edgeH (j, k)).2 ∧
                 fDfun (swapAfter3 (j, k.succ)) = Sum.inl (edgeH (j, k)).1
          rw [hs1, hs2, heH]
          simp [fDfun, edgeD, hk, hk1]
  have hfH_0 : fH (0, 0) = Sum.inl s := by
    have hlt0 : (0 : Fin (2 * m + 2)).val < 3 := by simp
    change fD (swapAfter3 (0, 0)) = Sum.inl s
    simp only [swapAfter3, Equiv.coe_fn_mk, if_pos hlt0]
    exact hfD_0
  have hfH_1 : fH (1, 0) = Sum.inl l := by
    have hlt0 : (0 : Fin (2 * m + 2)).val < 3 := by simp
    change fD (swapAfter3 (1, 0)) = Sum.inl l
    simp only [swapAfter3, Equiv.coe_fn_mk, if_pos hlt0]
    exact hfD_1
  have hfH_end0 : fH (0, Fin.last (2 * m + 1)) = Sum.inr t := by
    have hge3 : ¬ ((Fin.last (2 * m + 1)).val < 3) := by dsimp; omega
    have h10 : (1 - (0 : Fin 2)) = 1 := by decide
    change fD (swapAfter3 (0, Fin.last (2 * m + 1))) = Sum.inr t
    simp only [swapAfter3, Equiv.coe_fn_mk, if_neg hge3, h10]
    exact hfD_end1
  have hfH_end1 : fH (1, Fin.last (2 * m + 1)) = Sum.inr r := by
    have hge3 : ¬ ((Fin.last (2 * m + 1)).val < 3) := by dsimp; omega
    have h11 : (1 - (1 : Fin 2)) = 0 := by decide
    change fD (swapAfter3 (1, Fin.last (2 * m + 1))) = Sum.inr r
    simp only [swapAfter3, Equiv.coe_fn_mk, if_neg hge3, h11]
    exact hfD_end0
  have hHF : isF s l t r H := by
    refine ⟨?_, fH, hfH_0, hfH_1, Or.inl ⟨hfH_end0, hfH_end1⟩, fun j k =>
      ⟨edgeH (j, k), Finset.mem_image_of_mem edgeH (Finset.mem_univ (j, k)), hfH_edges j k⟩⟩
    rw [Finset.card_image_of_injective _ hedgeH_inj]; simp
  have hgoodD : goodClean s t D := by
    let col : Fin 2 × Fin (2 * m + 2) → Fin 3 := fun p =>
      if p.1 = 0 then (if p.2.val % 2 = 0 then 0 else 1)
      else (if p.2.val % 2 = 0 then 1 else 0)
    let left : Fin (2 * m + 2) → Fin 3 := fun u => col (fD.symm (Sum.inl u))
    let right : Fin (2 * m + 2) → Fin 3 := fun v => col (fD.symm (Sum.inr v))
    refine ⟨2, 1, left, right, by decide, ?_, ?_, ?_, ?_⟩
    · have h0 : fD.symm (Sum.inl s) = (0, 0) := fD.symm_apply_eq.mpr hfD_0.symm
      dsimp only [left]; rw [h0]
      dsimp only [col]; simp
    · have ht' : fD.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) :=
        fD.symm_apply_eq.mpr hfD_end1.symm
      dsimp only [right]; rw [ht']; dsimp only [col]
      have hodd : (2 * m + 1) % 2 ≠ 0 := by omega
      simp [hodd]
    · intro v; constructor <;> (dsimp only [left, right, col]; split_ifs <;> decide)
    · intro e heD
      obtain ⟨⟨j, k⟩, _, rfl⟩ := Finset.mem_image.mp heD
      by_cases hk : k.val % 2 = 0
      · have h1 : fD.symm (Sum.inl (edgeD (j, k)).1) = (j, k.castSucc) :=
          fD.symm_apply_eq.mpr (by change Sum.inl (edgeD (j, k)).1 = fDfun (j, k.castSucc); simp [fDfun, edgeD, hk])
        have h2 : fD.symm (Sum.inr (edgeD (j, k)).2) = (j, k.succ) :=
          fD.symm_apply_eq.mpr (by
            change Sum.inr (edgeD (j, k)).2 = fDfun (j, k.succ)
            have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
            have hd : (k.val + 1) / 2 = k.val / 2 := by omega
            simp [fDfun, edgeD, hk, hk1, hd])
        dsimp only [left, right]; rw [h1, h2]
        have hk1 : (k.val + 1) % 2 ≠ 0 := by omega
        dsimp only [col]; fin_cases j <;> simp [hk, hk1]
      · have h1 : fD.symm (Sum.inl (edgeD (j, k)).1) = (j, k.succ) :=
          fD.symm_apply_eq.mpr (by
            change Sum.inl (edgeD (j, k)).1 = fDfun (j, k.succ)
            have hk1 : (k.val + 1) % 2 = 0 := by omega
            simp [fDfun, edgeD, hk, hk1])
        have h2 : fD.symm (Sum.inr (edgeD (j, k)).2) = (j, k.castSucc) :=
          fD.symm_apply_eq.mpr (by change Sum.inr (edgeD (j, k)).2 = fDfun (j, k.castSucc); simp [fDfun, edgeD, hk])
        dsimp only [left, right]; rw [h1, h2]
        have hk1 : (k.val + 1) % 2 = 0 := by omega
        dsimp only [col]; fin_cases j <;> simp [hk, hk1]
  have hbadH : ¬ goodClean s t H :=
    not_good_of_st_path s t H (fun k => fH (0, k)) hfH_0 hfH_end0
      (fun k => ⟨edgeH (0, k), Finset.mem_image_of_mem edgeH (Finset.mem_univ (0, k)), hfH_edges 0 k⟩)
  have hrow_other : ∀ v, v ≠ i1 → v ≠ i2 → rowClean D v = rowClean H v := by
    intro v hv1 hv2
    ext w
    simp only [rowClean, Finset.mem_filter, Finset.mem_univ, true_and, D, H, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, k⟩, heq⟩
      have hk2 : k.val ≠ 2 := by
        intro h2
        have h1 : (edgeD (j, k)).1 = gL (j, ⟨1, by omega⟩) := by
          dsimp only [edgeD]; rw [if_pos (by omega)]
          have hq : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hq]
        have hv : v = gL (j, ⟨1, by omega⟩) := (congrArg Prod.fst heq).symm.trans h1
        fin_cases j
        · exact hv1 (hv.trans hgL01)
        · exact hv2 (hv.trans hgL11)
      by_cases hlt : k.val < 2
      · refine ⟨(j, k), ?_⟩
        dsimp only [edgeH]; rw [if_neg hk2, if_pos hlt]; exact heq
      · refine ⟨(1 - j, k), ?_⟩
        dsimp only [edgeH]; rw [if_neg hk2, if_neg hlt]
        have hjj : 1 - (1 - j) = j := by fin_cases j <;> decide
        rw [hjj]; exact heq
    · rintro ⟨⟨j, k⟩, heq⟩
      have hk2 : k.val ≠ 2 := by
        intro h2
        have h1 : (edgeH (j, k)).1 = gL (j, ⟨1, by omega⟩) := by dsimp only [edgeH]; rw [if_pos h2]
        have hv : v = gL (j, ⟨1, by omega⟩) := (congrArg Prod.fst heq).symm.trans h1
        fin_cases j
        · exact hv1 (hv.trans hgL01)
        · exact hv2 (hv.trans hgL11)
      by_cases hlt : k.val < 2
      · refine ⟨(j, k), ?_⟩
        dsimp only [edgeH] at heq; rw [if_neg hk2, if_pos hlt] at heq; exact heq
      · refine ⟨(1 - j, k), ?_⟩
        dsimp only [edgeH] at heq; rw [if_neg hk2, if_neg hlt] at heq; exact heq
  have hrowD_i1 : rowClean D i1 = {u1, b} := by
    ext w
    simp only [rowClean, Finset.mem_filter, Finset.mem_univ, true_and, D, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, k⟩, heq⟩
      have h1 := congrArg Prod.fst heq
      dsimp only [edgeD] at h1 heq
      by_cases hk : k.val % 2 = 0
      · rw [if_pos hk] at h1 heq
        have hL := gL.injective (h1.trans hgL01.symm)
        have hj : j = 0 := congrArg Prod.fst hL
        have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) hL
        subst hj; right
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := Fin.ext hq
        rw [this, hgR01] at h2; exact h2.symm
      · rw [if_neg hk] at h1 heq
        have hL := gL.injective (h1.trans hgL01.symm)
        have hj : j = 0 := congrArg Prod.fst hL
        have hq : (k.val + 1) / 2 = 1 := congrArg (fun x => x.2.val) hL
        subst hj; left
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [this, hgR00] at h2; exact h2.symm
    · rintro (rfl | rfl)
      · refine ⟨(0, ⟨1, by omega⟩), ?_⟩
        dsimp only [edgeD]; rw [if_neg (by omega)]; exact Prod.ext hgL01 hgR00
      · refine ⟨(0, ⟨2, by omega⟩), ?_⟩
        dsimp only [edgeD]; rw [if_pos (by omega)]; exact Prod.ext hgL01 hgR01
  have hrowH_i1 : rowClean H i1 = {u1, c} := by
    ext w
    simp only [rowClean, Finset.mem_filter, Finset.mem_univ, true_and, H, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, k⟩, heq⟩
      dsimp only [edgeH] at heq
      by_cases hk2 : k.val = 2
      · rw [if_pos hk2] at heq
        have hj : j = 0 := congrArg Prod.fst (gL.injective ((congrArg Prod.fst heq).trans hgL01.symm))
        subst hj; right
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have h10 : (1 - (0 : Fin 2)) = 1 := by decide
        rw [h10, hgR11] at h2; exact h2.symm
      · rw [if_neg hk2] at heq
        by_cases hlt : k.val < 2
        · rw [if_pos hlt] at heq
          have h1 := congrArg Prod.fst heq; dsimp only [edgeD] at h1 heq
          by_cases hk : k.val % 2 = 0
          · rw [if_pos hk] at h1
            have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL01.symm))
            omega
          · rw [if_neg hk] at h1 heq
            have hj : j = 0 := congrArg Prod.fst (gL.injective (h1.trans hgL01.symm))
            subst hj; left
            have h2 := congrArg Prod.snd heq; dsimp only at h2
            have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = 0 :=
              Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [this, hgR00] at h2; exact h2.symm
        · rw [if_neg hlt] at heq
          have h1 := congrArg Prod.fst heq; dsimp only [edgeD] at h1
          by_cases hk : k.val % 2 = 0
          · rw [if_pos hk] at h1
            have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL01.symm))
            omega
          · rw [if_neg hk] at h1
            have hq : (k.val + 1) / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL01.symm))
            omega
    · rintro (rfl | rfl)
      · refine ⟨(0, ⟨1, by omega⟩), ?_⟩
        dsimp only [edgeH]; rw [if_neg (by omega), if_pos (by omega)]
        dsimp only [edgeD]; rw [if_neg (by omega)]; exact Prod.ext hgL01 hgR00
      · refine ⟨(0, ⟨2, by omega⟩), ?_⟩
        dsimp only [edgeH]; rw [if_pos (by omega)]
        have h10 : (1 - (0 : Fin 2)) = 1 := by decide
        rw [h10]; exact Prod.ext hgL01 hgR11
  have hrowD_i2 : rowClean D i2 = {u2, c} := by
    ext w
    simp only [rowClean, Finset.mem_filter, Finset.mem_univ, true_and, D, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, k⟩, heq⟩
      have h1 := congrArg Prod.fst heq; dsimp only [edgeD] at h1 heq
      by_cases hk : k.val % 2 = 0
      · rw [if_pos hk] at h1 heq
        have hL := gL.injective (h1.trans hgL11.symm)
        have hj : j = 1 := congrArg Prod.fst hL
        have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) hL
        subst hj; right
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ := Fin.ext hq
        rw [this, hgR11] at h2; exact h2.symm
      · rw [if_neg hk] at h1 heq
        have hL := gL.injective (h1.trans hgL11.symm)
        have hj : j = 1 := congrArg Prod.fst hL
        have hq : (k.val + 1) / 2 = 1 := congrArg (fun x => x.2.val) hL
        subst hj; left
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = 0 :=
          Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [this, hgR10] at h2; exact h2.symm
    · rintro (rfl | rfl)
      · refine ⟨(1, ⟨1, by omega⟩), ?_⟩
        dsimp only [edgeD]; rw [if_neg (by omega)]; exact Prod.ext hgL11 hgR10
      · refine ⟨(1, ⟨2, by omega⟩), ?_⟩
        dsimp only [edgeD]; rw [if_pos (by omega)]; exact Prod.ext hgL11 hgR11
  have hrowH_i2 : rowClean H i2 = {u2, b} := by
    ext w
    simp only [rowClean, Finset.mem_filter, Finset.mem_univ, true_and, H, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, k⟩, heq⟩
      dsimp only [edgeH] at heq
      by_cases hk2 : k.val = 2
      · rw [if_pos hk2] at heq
        have hj : j = 1 := congrArg Prod.fst (gL.injective ((congrArg Prod.fst heq).trans hgL11.symm))
        subst hj; right
        have h2 := congrArg Prod.snd heq; dsimp only at h2
        have h11 : (1 - (1 : Fin 2)) = 0 := by decide
        rw [h11, hgR01] at h2; exact h2.symm
      · rw [if_neg hk2] at heq
        by_cases hlt : k.val < 2
        · rw [if_pos hlt] at heq
          have h1 := congrArg Prod.fst heq; dsimp only [edgeD] at h1 heq
          by_cases hk : k.val % 2 = 0
          · rw [if_pos hk] at h1
            have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL11.symm))
            omega
          · rw [if_neg hk] at h1 heq
            have hj : j = 1 := congrArg Prod.fst (gL.injective (h1.trans hgL11.symm))
            subst hj; left
            have h2 := congrArg Prod.snd heq; dsimp only at h2
            have : (⟨k.val / 2, by have := k.isLt; omega⟩ : Fin (m + 1)) = 0 :=
              Fin.ext (by simp only [Fin.val_zero]; omega)
            rw [this, hgR10] at h2; exact h2.symm
        · rw [if_neg hlt] at heq
          have h1 := congrArg Prod.fst heq; dsimp only [edgeD] at h1
          by_cases hk : k.val % 2 = 0
          · rw [if_pos hk] at h1
            have hq : k.val / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL11.symm))
            omega
          · rw [if_neg hk] at h1
            have hq : (k.val + 1) / 2 = 1 := congrArg (fun x => x.2.val) (gL.injective (h1.trans hgL11.symm))
            omega
    · rintro (rfl | rfl)
      · refine ⟨(1, ⟨1, by omega⟩), ?_⟩
        dsimp only [edgeH]; rw [if_neg (by omega), if_pos (by omega)]
        dsimp only [edgeD]; rw [if_neg (by omega)]; exact Prod.ext hgL11 hgR10
      · refine ⟨(1, ⟨2, by omega⟩), ?_⟩
        dsimp only [edgeH]; rw [if_pos (by omega)]
        have h11 : (1 - (1 : Fin 2)) = 0 := by decide
        rw [h11]; exact Prod.ext hgL11 hgR01
  exact ⟨D, H, hDF, hHF, hgoodD, hbadH, hrowD_i1, hrowH_i1, hrowD_i2, hrowH_i2, hrow_other⟩

-- Core swap lemma: no two disjoint marks
private lemma no_disjoint_marks {m : ℕ} (hm : 2 ≤ m)
    (s l t r : Fin (2 * m + 2)) (hsl : s ≠ l) (htr : t ≠ r)
    (I : Finset (Fin (2 * m + 2))) (hsI : s ∉ I) (hlI : l ∉ I)
    (width : Fin (2 * m + 2) → ℕ)
    (msg : (i : Fin (2 * m + 2)) → Finset (Fin (2 * m + 2)) → Fin (2 ^ (width i)))
    (hsep : ∀ D H, isF s l t r D → isF s l t r H →
      (∀ i ∈ I, msg i (rowClean D i) = msg i (rowClean H i)) →
      (∀ i, i ∉ I → rowClean D i = rowClean H i) → (goodClean s t D ↔ goodClean s t H))
    (b c : Fin (2 * m + 2)) (hbc : b ≠ c)
    (hbt : b ≠ t) (hbr : b ≠ r) (hct : c ≠ t) (hcr : c ≠ r)
    (i1 i2 u1 u2 : Fin (2 * m + 2))
    (hi1 : i1 ∈ I) (hi2 : i2 ∈ I) (hi12 : i1 ≠ i2)
    (hu1t : u1 ≠ t) (hu1r : u1 ≠ r) (hu1b : u1 ≠ b) (hu1c : u1 ≠ c)
    (hu2t : u2 ≠ t) (hu2r : u2 ≠ r) (hu2b : u2 ≠ b) (hu2c : u2 ≠ c)
    (hu12 : u1 ≠ u2)
    (hm1 : msg i1 {u1, b} = msg i1 {u1, c})
    (hm2 : msg i2 {u2, b} = msg i2 {u2, c}) :
    False := by
  obtain ⟨gL, hgL00, hgL10, hgL01, hgL11⟩ :=
    exists_gL hm s l i1 i2 hsl
      (fun h => hsI (h ▸ hi1)) (fun h => hlI (h ▸ hi1))
      (fun h => hsI (h ▸ hi2)) (fun h => hlI (h ▸ hi2)) hi12
  obtain ⟨gR, hgR00, hgR10, hgR01, hgR11, hgR0m, hgR1m⟩ :=
    exists_gR hm t r u1 u2 b c htr hbc hbt hbr hct hcr
      hu1t hu1r hu1b hu1c hu2t hu2r hu2b hu2c hu12
  obtain ⟨D, H, hDF, hHF, hgoodD, hbadH, hD1, hH1, hD2, hH2, hoth⟩ :=
    exists_swap_pair hm s l t r i1 i2 u1 u2 b c gL gR
      hgL00 hgL10 hgL01 hgL11 hgR00 hgR10 hgR01 hgR11 hgR0m hgR1m
  have hiff := hsep D H hDF hHF
    (fun i _ => by
      by_cases h1 : i = i1
      · subst h1; rw [hD1, hH1]; exact hm1
      · by_cases h2 : i = i2
        · subst h2; rw [hD2, hH2]; exact hm2.symm
        · rw [hoth i h1 h2])
    (fun i hi => hoth i (fun h => hi (h ▸ hi1)) (fun h => hi (h ▸ hi2)))
  exact hbadH (hiff.mp hgoodD)

private lemma main_clean {m : ℕ} (hm : 2 ≤ m)
    (s l t r : Fin (2 * m + 2)) (hsl : s ≠ l) (htr : t ≠ r)
    (I : Finset (Fin (2 * m + 2))) (hsI : s ∉ I) (hlI : l ∉ I)
    (width : Fin (2 * m + 2) → ℕ)
    (msg : (i : Fin (2 * m + 2)) → Finset (Fin (2 * m + 2)) → Fin (2 ^ (width i)))
    (hsep : ∀ D H, isF s l t r D → isF s l t r H →
      (∀ i ∈ I, msg i (rowClean D i) = msg i (rowClean H i)) →
      (∀ i, i ∉ I → rowClean D i = rowClean H i) → (goodClean s t D ↔ goodClean s t H)) :
    let R : Finset (Fin (2 * m + 2)) := (Finset.univ.erase t).erase r
    let N : ℕ := 2 * m
    let cnt := fun (i anchor : Fin (2 * m + 2)) =>
      ((R.erase anchor).image (fun v => msg i {anchor, v})).card
    let cap := I.card + max I.card (N - 2)
    (N - 1 : ℕ) * (∑ i ∈ I, ∑ u ∈ R, (1 : ℝ) / (cnt i u : ℝ)) ≤ (N : ℝ) * cap ∧
    (N - 1 : ℕ) * (∑ i ∈ I, (1 : ℝ) / (2 : ℝ) ^ (width i)) ≤ (cap : ℝ) ∧
    (I.card * (N - 1)) ^ I.card ≤ cap ^ I.card * 2 ^ (∑ i ∈ I, width i) := by
  intro R N cnt cap
  have hRcard : R.card = N := by
    have hr_mem : r ∈ (Finset.univ : Finset (Fin (2 * m + 2))).erase t :=
      Finset.mem_erase.mpr ⟨htr.symm, Finset.mem_univ r⟩
    rw [Finset.card_erase_of_mem hr_mem, Finset.card_erase_of_mem (Finset.mem_univ t),
        Finset.card_univ, Fintype.card_fin]
    omega
  have hNpos : 0 < N := by omega
  have hNm1_pos : 0 < N - 1 := by omega
  have hR_erase_card : ∀ u ∈ R, (R.erase u).card = N - 1 := by
    intro u hu
    rw [Finset.card_erase_of_mem hu, hRcard]
  have hcnt_pos : ∀ i ∈ I, ∀ u ∈ R, 0 < cnt i u := by
    intro i _ u hu
    apply Finset.card_pos.mpr
    apply Finset.Nonempty.image
    apply Finset.card_pos.mp
    rw [hR_erase_card u hu]; omega
  let offR : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
    (R ×ˢ R).filter (fun p => p.1 ≠ p.2)
  have hoffR_card : offR.card = N * (N - 1) := by
    have h1 := pairs_eq_diag_add_offdiag R (fun _ : Fin (2 * m + 2) => ())
    have hall : ((R ×ˢ R).filter (fun _ => () = ())).card = N * N := by
      simp [Finset.card_product, hRcard]
    have h2 : (R ×ˢ R).filter (fun p => p.1 ≠ p.2 ∧ () = ()) = offR := by
      ext p; simp [offR]
    rw [hall, h2] at h1
    have : N * N = N + N * (N - 1) := by
      cases N with
      | zero => omega
      | succ k => simp [Nat.mul_succ]; ring
    omega
  let M : Fin (2 * m + 2) × Fin (2 * m + 2) → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
    fun bc => (I ×ˢ ((R.erase bc.1).erase bc.2)).filter
      (fun iu => msg iu.1 {iu.2, bc.1} = msg iu.1 {iu.2, bc.2})
  have hM_le : ∀ bc ∈ offR, (M bc).card ≤ max I.card (N - 2) := by
    intro bc hbc
    have hbR : bc.1 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hbc).1).1
    have hcR : bc.2 ∈ R := (Finset.mem_product.mp (Finset.mem_filter.mp hbc).1).2
    have hne : bc.1 ≠ bc.2 := (Finset.mem_filter.mp hbc).2
    have hbt : bc.1 ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hbR).2).1
    have hbr : bc.1 ≠ r := (Finset.mem_erase.mp hbR).1
    have hct : bc.2 ≠ t := (Finset.mem_erase.mp (Finset.mem_erase.mp hcR).2).1
    have hcr : bc.2 ≠ r := (Finset.mem_erase.mp hcR).1
    have hBcard : ((R.erase bc.1).erase bc.2).card = N - 2 := by
      have hc_mem : bc.2 ∈ R.erase bc.1 := Finset.mem_erase.mpr ⟨hne.symm, hcR⟩
      rw [Finset.card_erase_of_mem hc_mem, hR_erase_card bc.1 hbR]; omega
    rw [← hBcard]
    apply grid_no_disjoint_card I ((R.erase bc.1).erase bc.2) (M bc)
    · exact Finset.filter_subset _ _
    · intro p hp q hq
      by_contra hboth
      push_neg at hboth
      have hp1 : p.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hp2 : p.2 ∈ (R.erase bc.1).erase bc.2 := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hq1 : q.1 ∈ I := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      have hq2 : q.2 ∈ (R.erase bc.1).erase bc.2 := (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      have hp2c : p.2 ≠ bc.2 := (Finset.mem_erase.mp hp2).1
      have hp2b : p.2 ≠ bc.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).1
      have hp2R : p.2 ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2).2).2
      have hq2c : q.2 ≠ bc.2 := (Finset.mem_erase.mp hq2).1
      have hq2b : q.2 ≠ bc.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).1
      have hq2R : q.2 ∈ R := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2
      exact no_disjoint_marks hm s l t r hsl htr I hsI hlI width msg hsep
        bc.1 bc.2 hne hbt hbr hct hcr p.1 q.1 p.2 q.2
        hp1 hq1 hboth.1
        (Finset.mem_erase.mp (Finset.mem_erase.mp hp2R).2).1 (Finset.mem_erase.mp hp2R).1 hp2b hp2c
        (Finset.mem_erase.mp (Finset.mem_erase.mp hq2R).2).1 (Finset.mem_erase.mp hq2R).1 hq2b hq2c
        hboth.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2
  have hdouble : ∑ i ∈ I, ∑ u ∈ R,
      (((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
        msg i {u, p.1} = msg i {u, p.2})).card =
      ∑ bc ∈ offR, (M bc).card := by
    let Q := ((I ×ˢ R) ×ˢ offR).filter (fun z =>
      z.1.2 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2 ∧ msg z.1.1 {z.1.2, z.2.1} = msg z.1.1 {z.1.2, z.2.2})
    have hL : Q.card = ∑ i ∈ I, ∑ u ∈ R,
        (((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
          msg i {u, p.1} = msg i {u, p.2})).card := by
      rw [← Finset.sum_product']
      have hfib : Q = (I ×ˢ R).biUnion (fun iu =>
          (((R.erase iu.2) ×ˢ (R.erase iu.2)).filter (fun p => p.1 ≠ p.2 ∧
            msg iu.1 {iu.2, p.1} = msg iu.1 {iu.2, p.2})).image (fun bc => (iu, bc))) := by
        ext ⟨iu, bc⟩
        simp only [Q, offR, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨⟨hi, hu⟩, ⟨⟨hb, hc⟩, hne⟩⟩, hub, huc, hmsg⟩
          exact ⟨iu, ⟨hi, hu⟩, bc, ⟨⟨⟨⟨hub.symm, hb⟩, ⟨huc.symm, hc⟩⟩, hne, hmsg⟩, rfl⟩⟩
        · rintro ⟨iu', ⟨hi, hu⟩, bc', ⟨⟨⟨⟨hub, hb⟩, ⟨huc, hc⟩⟩, hne, hmsg⟩, heq⟩⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hi, hu⟩, ⟨⟨hb, hc⟩, hne⟩⟩, hub.symm, huc.symm, hmsg⟩
      rw [hfib, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro iu _
        rw [Finset.card_image_of_injective]
        intro a b h; exact congrArg Prod.snd h
      · intro x _ y _ hne
        apply Finset.disjoint_left.mpr
        intro z hz1 hz2
        obtain ⟨_, _, h1⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hz2
        exact hne ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
    have hR' : Q.card = ∑ bc ∈ offR, (M bc).card := by
      have hfib : Q = offR.biUnion (fun bc => (M bc).image (fun iu => (iu, bc))) := by
        ext ⟨iu, bc⟩
        simp only [Q, M, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨⟨⟨hi, hu⟩, hbc⟩, hub, huc, hmsg⟩
          exact ⟨bc, hbc, iu, ⟨⟨⟨hi, ⟨huc, ⟨hub, hu⟩⟩⟩, hmsg⟩, rfl⟩⟩
        · rintro ⟨bc', hbc, iu', ⟨⟨⟨hi, ⟨huc, ⟨hub, hu⟩⟩⟩, hmsg⟩, heq⟩⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hi, hu⟩, hbc⟩, hub, huc, hmsg⟩
      rw [hfib, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro bc _
        rw [Finset.card_image_of_injective]
        intro a b h; exact congrArg Prod.fst h
      · intro x _ y _ hne
        apply Finset.disjoint_left.mpr
        intro z hz1 hz2
        obtain ⟨_, _, h1⟩ := Finset.mem_image.mp hz1
        obtain ⟨_, _, h2⟩ := Finset.mem_image.mp hz2
        exact hne ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
    rw [← hL, hR']
  have hoff_sum_le : ∑ bc ∈ offR, (M bc).card ≤ N * (N - 1) * max I.card (N - 2) := by
    calc ∑ bc ∈ offR, (M bc).card
        ≤ ∑ _bc ∈ offR, max I.card (N - 2) := Finset.sum_le_sum hM_le
      _ = offR.card * max I.card (N - 2) := by simp
      _ = N * (N - 1) * max I.card (N - 2) := by rw [hoffR_card]
  have hgoal1 : (N - 1 : ℕ) * (∑ i ∈ I, ∑ u ∈ R, (1 : ℝ) / (cnt i u : ℝ)) ≤ (N : ℝ) * cap := by
    have hpt : ∀ i ∈ I, ∀ u ∈ R,
        ((N - 1 : ℕ) : ℝ) ^ 2 / (cnt i u : ℝ) ≤
        ((N - 1 : ℕ) : ℝ) +
          ((((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
            msg i {u, p.1} = msg i {u, p.2})).card : ℝ) := by
      intro i hi u hu
      have hcs := fiber_pairs_cauchy (R.erase u) (fun v => msg i {u, v})
      have hsp := pairs_eq_diag_add_offdiag (R.erase u) (fun v => msg i {u, v})
      rw [hsp, hR_erase_card u hu] at hcs
      have hcpos : (0 : ℝ) < (cnt i u : ℝ) := Nat.cast_pos.mpr (hcnt_pos i hi u hu)
      rw [div_le_iff₀ hcpos]
      have hcsR : ((N - 1 : ℕ) : ℝ) ^ 2 ≤ (cnt i u : ℝ) *
          (((N - 1 : ℕ) : ℝ) +
            ((((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
              msg i {u, p.1} = msg i {u, p.2})).card : ℝ)) := by
        exact_mod_cast hcs
      linarith
    have hsum1 : ∑ i ∈ I, ∑ u ∈ R, ((N - 1 : ℕ) : ℝ) ^ 2 / (cnt i u : ℝ) ≤
        ∑ i ∈ I, ∑ u ∈ R, (((N - 1 : ℕ) : ℝ) +
          ((((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
            msg i {u, p.1} = msg i {u, p.2})).card : ℝ)) :=
      Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun u hu => hpt i hi u hu))
    have hlhs : ∑ i ∈ I, ∑ u ∈ R, ((N - 1 : ℕ) : ℝ) ^ 2 / (cnt i u : ℝ) =
        ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) * ∑ i ∈ I, ∑ u ∈ R, (1 : ℝ) / (cnt i u : ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro u _
      ring
    have hrhs : ∑ i ∈ I, ∑ u ∈ R, (((N - 1 : ℕ) : ℝ) +
          ((((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
            msg i {u, p.1} = msg i {u, p.2})).card : ℝ)) ≤
        ((N - 1 : ℕ) : ℝ) * ((N : ℝ) * (cap : ℝ)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hRcard]
      have hnat : (∑ i ∈ I, ∑ u ∈ R,
          (((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
            msg i {u, p.1} = msg i {u, p.2})).card) ≤ N * (N - 1) * max I.card (N - 2) := by
        rw [hdouble]; exact hoff_sum_le
      have hcast : (∑ i ∈ I, ∑ u ∈ R,
          ((((R.erase u) ×ˢ (R.erase u)).filter (fun p => p.1 ≠ p.2 ∧
            msg i {u, p.1} = msg i {u, p.2})).card : ℝ)) ≤
          (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((max I.card (N - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hcapR : (cap : ℝ) = (I.card : ℝ) + ((max I.card (N - 2) : ℕ) : ℝ) := by
        dsimp only [cap]; exact Nat.cast_add _ _
      rw [hcapR]
      linarith
    have hmul : ((N - 1 : ℕ) : ℝ) * (((N - 1 : ℕ) : ℝ) * ∑ i ∈ I, ∑ u ∈ R, (1 : ℝ) / (cnt i u : ℝ)) ≤
        ((N - 1 : ℕ) : ℝ) * ((N : ℝ) * (cap : ℝ)) := by linarith
    have hposR : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hNm1_pos
    exact le_of_mul_le_mul_left hmul hposR
  have hgoal2 : (N - 1 : ℕ) * (∑ i ∈ I, (1 : ℝ) / (2 : ℝ) ^ (width i)) ≤ (cap : ℝ) := by
    have hle_cnt : ∀ i ∈ I, ∀ u ∈ R, (1 : ℝ) / (2 : ℝ) ^ (width i) ≤ (1 : ℝ) / (cnt i u : ℝ) := by
      intro i hi u hu
      have hcard_le : cnt i u ≤ 2 ^ (width i) := by
        calc cnt i u ≤ (Finset.univ : Finset (Fin (2 ^ (width i)))).card := Finset.card_le_univ _
          _ = 2 ^ (width i) := by simp
      have hcpos : (0 : ℝ) < (cnt i u : ℝ) := Nat.cast_pos.mpr (hcnt_pos i hi u hu)
      have hcard_leR : (cnt i u : ℝ) ≤ (2 : ℝ) ^ (width i) := by exact_mod_cast hcard_le
      exact one_div_le_one_div_of_le hcpos hcard_leR
    have hsum2 : (N : ℝ) * ∑ i ∈ I, (1 : ℝ) / (2 : ℝ) ^ (width i) ≤
        ∑ i ∈ I, ∑ u ∈ R, (1 : ℝ) / (cnt i u : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      calc (N : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (width i))
          = ∑ _u ∈ R, ((1 : ℝ) / (2 : ℝ) ^ (width i)) := by simp [hRcard]
        _ ≤ ∑ u ∈ R, ((1 : ℝ) / (cnt i u : ℝ)) := Finset.sum_le_sum (fun u hu => hle_cnt i hi u hu)
    have hmul : (N : ℝ) * (((N - 1 : ℕ) : ℝ) * ∑ i ∈ I, (1 : ℝ) / (2 : ℝ) ^ (width i)) ≤
        (N : ℝ) * (cap : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hsum2 hnn
      linarith
    exact le_of_mul_le_mul_left hmul (Nat.cast_pos.mpr hNpos)
  have hgoal3 : (I.card * (N - 1)) ^ I.card ≤ cap ^ I.card * 2 ^ (∑ i ∈ I, width i) := by
    let z : Fin (2 * m + 2) → ℝ := fun i => (1 : ℝ) / (2 : ℝ) ^ (width i)
    have ham := am_gm_finset I.card I z rfl (fun _ _ => by positivity)
    have hprod_z : ∏ i ∈ I, z i = (1 : ℝ) / (2 : ℝ) ^ (∑ i ∈ I, width i) := by
      simp only [z, one_div, Finset.prod_inv_distrib, ← Finset.prod_pow_eq_pow_sum]
    have hmul_sum : ((N - 1 : ℕ) : ℝ) ^ I.card * (∑ i ∈ I, z i) ^ I.card ≤ (cap : ℝ) ^ I.card := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => by positivity)))
        hgoal2 I.card
    have hchain : ((I.card : ℝ) * ((N - 1 : ℕ) : ℝ)) ^ I.card *
        ((1 : ℝ) / (2 : ℝ) ^ (∑ i ∈ I, width i)) ≤ (cap : ℝ) ^ I.card := by
      rw [mul_pow, mul_assoc, ← hprod_z]
      calc (I.card : ℝ) ^ I.card * (((N - 1 : ℕ) : ℝ) ^ I.card * ∏ i ∈ I, z i)
          = ((N - 1 : ℕ) : ℝ) ^ I.card * ((I.card : ℝ) ^ I.card * ∏ i ∈ I, z i) := by ring
        _ ≤ ((N - 1 : ℕ) : ℝ) ^ I.card * (∑ i ∈ I, z i) ^ I.card :=
            mul_le_mul_of_nonneg_left ham (by positivity)
        _ ≤ (cap : ℝ) ^ I.card := hmul_sum
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (∑ i ∈ I, width i) := by positivity
    have hclear : ((I.card : ℝ) * ((N - 1 : ℕ) : ℝ)) ^ I.card ≤
        (cap : ℝ) ^ I.card * (2 : ℝ) ^ (∑ i ∈ I, width i) := by
      have h := mul_le_mul_of_nonneg_right hchain (le_of_lt h2pos)
      have hsimp : ((I.card : ℝ) * ((N - 1 : ℕ) : ℝ)) ^ I.card *
          ((1 : ℝ) / (2 : ℝ) ^ (∑ i ∈ I, width i)) * (2 : ℝ) ^ (∑ i ∈ I, width i) =
          ((I.card : ℝ) * ((N - 1 : ℕ) : ℝ)) ^ I.card := by field_simp
      linarith
    have hfinalR : (((I.card * (N - 1)) ^ I.card : ℕ) : ℝ) ≤
        ((cap ^ I.card * 2 ^ (∑ i ∈ I, width i) : ℕ) : ℝ) := by
      push_cast
      exact hclear
    exact_mod_cast hfinalR
  exact ⟨hgoal1, hgoal2, hgoal3⟩

private lemma mem_filter_classical {α : Type*} [Fintype α] (p : α → Prop) (x : α) :
    x ∈ (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable; Finset.univ.filter p) ↔ p x := by
  simp

private lemma filter_classical_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
      Finset.univ.filter p) = Finset.univ.filter p := by
  ext x; simp

private theorem main :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  let R := (Finset.univ : Finset V).erase t |>.erase r
  let N := n-2
  let row := fun (D : Finset E) (i : V) => Finset.univ.filter (fun j : V => (i,j) ∈ D)
  2 ≤ m → ∀ (I : Finset V) (width : V → ℕ)
    (msg : (i : V) → Finset V → Fin (2^(width i))),
    s ∉ I → l ∉ I →
    (∀ D ∈ F, ∀ H ∈ F,
      (∀ i ∈ I, msg i (row D i) = msg i (row H i)) →
      (∀ i : V, i ∉ I → row D i = row H i) → (good D ↔ good H)) →
    let cnt := fun (i anchor : V) =>
      ((R.erase anchor).image (fun v => msg i {anchor,v})).card
    let cap := I.card + max I.card (N-2)
    (N-1 : ℕ) * (∑ i ∈ I, ∑ u ∈ R, (1:ℝ) / (cnt i u : ℝ)) ≤ (N : ℝ) * cap ∧
    (N-1 : ℕ) * (∑ i ∈ I, (1:ℝ) / (2:ℝ)^(width i)) ≤ (cap : ℝ) ∧
    (I.card * (N-1))^I.card ≤ cap^I.card * 2^(∑ i ∈ I, width i) := by
  intro m
  dsimp only
  intro s l t r hsl htr hm I width msg hsI hlI hsep
  have hF_mem : ∀ D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)),
      (D ∈ (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
        Finset.univ.filter (fun D : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) =>
          D.card = 2 * (2 * m + 1) ∧ ∃ f : (Fin 2 × Fin (2 * m + 1 + 1)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
            f (0, 0) = Sum.inl s ∧ f (1, 0) = Sum.inl l ∧
            ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
             (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
            ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
              (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
              (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)))) ↔ isF s l t r D := by
    intro D
    rw [mem_filter_classical]
    rfl
  have hrow_eq : ∀ D i,
      (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
        Finset.univ.filter (fun j : Fin (2 * m + 2) => (i, j) ∈ D)) = rowClean D i := by
    intro D i
    exact filter_classical_eq (fun j => (i, j) ∈ D)
  have hsep_clean : ∀ D H, isF s l t r D → isF s l t r H →
      (∀ i ∈ I, msg i (rowClean D i) = msg i (rowClean H i)) →
      (∀ i, i ∉ I → rowClean D i = rowClean H i) → (goodClean s t D ↔ goodClean s t H) := by
    intro D H hDF hHF h1 h2
    apply hsep D ((hF_mem D).mpr hDF) H ((hF_mem H).mpr hHF)
    · intro i hi; rw [hrow_eq D i, hrow_eq H i]; exact h1 i hi
    · intro i hi; rw [hrow_eq D i, hrow_eq H i]; exact h2 i hi
  have hres := main_clean hm s l t r hsl htr I hsI hlI width msg hsep_clean
  let Rc : Finset (Fin (2 * m + 2)) := ((Finset.univ : Finset (Fin (2 * m + 2))).erase t).erase r
  have hR_eq : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
      (Finset.univ : Finset (Fin (2 * m + 2))).erase t |>.erase r) = Rc := by
    ext x; simp [Rc]
  have hpair_eq : ∀ u v : Fin (2 * m + 2),
      (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable; ({u, v} : Finset (Fin (2 * m + 2)))) =
      ({u, v} : Finset (Fin (2 * m + 2))) := by
    intro u v; ext z; simp
  have hcnt_eq : ∀ i u,
      (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
        ((Rc.erase u).image (fun v => msg i {u, v})).card) =
      ((Rc.erase u).image (fun v => msg i {u, v})).card := by
    intro i u
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, hpair_eq]
  dsimp only at hres ⊢
  have hN_eq : 2 * m + 1 + 1 - 2 = 2 * m := by omega
  rw [hN_eq]
  refine ⟨?_, hres.2.1, hres.2.2⟩
  have hsum_eq :
      (∑ i ∈ I, ∑ u ∈ (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
          (Finset.univ : Finset (Fin (2 * m + 2))).erase t |>.erase r),
        (1 : ℝ) / ((letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable;
          ((((Finset.univ : Finset (Fin (2 * m + 2))).erase t |>.erase r).erase u).image
            (fun v => msg i {u, v})).card) : ℝ)) =
      (∑ i ∈ I, ∑ u ∈ Rc,
        (1 : ℝ) / (((Rc.erase u).image (fun v => msg i {u, v})).card : ℝ)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [hR_eq]
    apply Finset.sum_congr rfl; intro u _
    rw [hcnt_eq i u]
  rw [hsum_eq]
  exact hres.1

end PEqualNP.Outside.L_lib_3054

theorem PEqualNP.Outside.L_lib_3054 :
letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  let R := (Finset.univ : Finset V).erase t |>.erase r
  let N := n-2
  let row := fun (D : Finset E) (i : V) => Finset.univ.filter (fun j : V => (i,j) ∈ D)
  2 ≤ m → ∀ (I : Finset V) (width : V → ℕ)
    (msg : (i : V) → Finset V → Fin (2^(width i))),
    s ∉ I → l ∉ I →
    (∀ D ∈ F, ∀ H ∈ F,
      (∀ i ∈ I, msg i (row D i) = msg i (row H i)) →
      (∀ i : V, i ∉ I → row D i = row H i) → (good D ↔ good H)) →
    let cnt := fun (i anchor : V) =>
      ((R.erase anchor).image (fun v => msg i {anchor,v})).card
    let cap := I.card + max I.card (N-2)
    (N-1 : ℕ) * (∑ i ∈ I, ∑ u ∈ R, (1:ℝ) / (cnt i u : ℝ)) ≤ (N : ℝ) * cap ∧
    (N-1 : ℕ) * (∑ i ∈ I, (1:ℝ) / (2:ℝ)^(width i)) ≤ (cap : ℝ) ∧
    (I.card * (N-1))^I.card ≤ cap^I.card * 2^(∑ i ∈ I, width i) :=
  PEqualNP.Outside.L_lib_3054.main
