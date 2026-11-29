import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_515_aux

open Classical

private noncomputable def joinP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private noncomputable def meetP {α : Type*} [Fintype α] [DecidableEq α]
    (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private def legalOf (b : Nat) (X : Finset (Fin b × Fin b)) : Prop :=
  ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i, j) ∈ X ↔ σ i = j

private noncomputable def graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => σ e.1 = e.2)

private lemma mem_graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    (i, j) ∈ graphOf σ ↔ σ i = j := by
  simp [graphOf]

private lemma graphOf_legal {b : Nat} (σ : Equiv.Perm (Fin b)) : legalOf b (graphOf σ) :=
  ⟨σ, mem_graphOf σ⟩

private lemma eq_graphOf_of_legal {b : Nat} {X : Finset (Fin b × Fin b)} {σ : Equiv.Perm (Fin b)}
    (h : ∀ i j, (i, j) ∈ X ↔ σ i = j) : X = graphOf σ := by
  ext ⟨i, j⟩
  rw [h i j, mem_graphOf]

private lemma graphOf_inj {b : Nat} : Function.Injective (@graphOf b) := by
  intro σ1 σ2 heq
  apply Equiv.ext
  intro i
  have h := congrArg (fun X => (i, σ1 i) ∈ X) heq
  simp [mem_graphOf] at h
  exact h.symm

private def isPiece {b : Nat} (P : Finset (Fin b × Fin b))
    (F : Finset (Finset (Fin b × Fin b))) : Prop :=
  F.Nonempty ∧ (∀ X ∈ F, legalOf b X) ∧
  ∀ X ∈ F, ∀ Y ∈ F, joinP P X Y ∈ F ∧ meetP P X Y ∈ F

private lemma card_perm_pres_finset {m : Nat} (A B : Finset (Fin m)) (hAB : A.card = B.card) :
    (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => ∀ k, p k ∈ B ↔ k ∈ A)).card =
      A.card.factorial * (m - A.card).factorial := by
  have hAc_card : (Finset.univ.filter (fun k : Fin m => k ∉ A)).card = m - A.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => k ∈ A)
    have hAeq : (Finset.univ.filter (fun k : Fin m => k ∈ A)).card = A.card := by
      congr 1; ext k; simp
    rw [hAeq, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hBc_card : (Finset.univ.filter (fun k : Fin m => k ∉ B)).card = m - B.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => k ∈ B)
    have hBeq : (Finset.univ.filter (fun k : Fin m => k ∈ B)).card = B.card := by
      congr 1; ext k; simp
    rw [hBeq, Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hcard1 : Fintype.card {k : Fin m // k ∈ A} = Fintype.card {k : Fin m // k ∈ B} := by
    simp [Fintype.card_subtype, hAB]
  have hcard2 : Fintype.card {k : Fin m // k ∉ A} = Fintype.card {k : Fin m // k ∉ B} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, hAc_card, hBc_card, hAB]
  let e1 : {k : Fin m // k ∈ A} ≃ {k : Fin m // k ∈ B} := Fintype.equivOfCardEq hcard1
  let e2 : {k : Fin m // k ∉ A} ≃ {k : Fin m // k ∉ B} := Fintype.equivOfCardEq hcard2
  let mkP : Equiv.Perm {k : Fin m // k ∈ A} × Equiv.Perm {k : Fin m // k ∉ A} →
      Equiv.Perm (Fin m) := fun q =>
    (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr (q.1.trans e1) (q.2.trans e2)).trans (Equiv.sumCompl (· ∈ B)))
  have hmkP_in : ∀ q (k : Fin m) (hk : k ∈ A), mkP q k = (e1 (q.1 ⟨k, hk⟩)).val := by
    intro q k hk
    dsimp [mkP]
    have h1 : (Equiv.sumCompl (· ∈ A)).symm k = Sum.inl ⟨k, hk⟩ := by
      apply (Equiv.sumCompl (· ∈ A)).injective
      simp [Equiv.sumCompl, hk]
    rw [h1]
    rfl
  have hmkP_out : ∀ q (k : Fin m) (hk : k ∉ A), mkP q k = (e2 (q.2 ⟨k, hk⟩)).val := by
    intro q k hk
    dsimp [mkP]
    have h1 : (Equiv.sumCompl (· ∈ A)).symm k = Sum.inr ⟨k, hk⟩ := by
      apply (Equiv.sumCompl (· ∈ A)).injective
      simp [Equiv.sumCompl, hk]
    rw [h1]
    rfl
  have hbij :
      (Finset.univ.filter (fun p : Equiv.Perm (Fin m) => ∀ k, p k ∈ B ↔ k ∈ A)).card =
      (Finset.univ : Finset (Equiv.Perm {k : Fin m // k ∈ A} ×
        Equiv.Perm {k : Fin m // k ∉ A})).card := by
    symm
    refine Finset.card_bij (fun q _ => mkP q) ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro k
      by_cases hk : k ∈ A
      · rw [hmkP_in q k hk]
        simp [hk, (e1 (q.1 ⟨k, hk⟩)).property]
      · rw [hmkP_out q k hk]
        simp [hk, (e2 (q.2 ⟨k, hk⟩)).property]
    · intro q1 _ q2 _ heq
      apply Prod.ext
      · apply Equiv.ext
        rintro ⟨k, hk⟩
        have h1 := congrFun (congrArg Equiv.toFun heq) k
        dsimp at h1
        rw [hmkP_in q1 k hk, hmkP_in q2 k hk] at h1
        exact e1.injective (Subtype.ext h1)
      · apply Equiv.ext
        rintro ⟨k, hk⟩
        have h1 := congrFun (congrArg Equiv.toFun heq) k
        dsimp at h1
        rw [hmkP_out q1 k hk, hmkP_out q2 k hk] at h1
        exact e2.injective (Subtype.ext h1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let f1 : {k : Fin m // k ∈ A} → {k : Fin m // k ∈ A} :=
        fun x => e1.symm ⟨p x.1, (hp x.1).mpr x.2⟩
      let f2 : {k : Fin m // k ∉ A} → {k : Fin m // k ∉ A} :=
        fun x => e2.symm ⟨p x.1, fun h => x.2 ((hp x.1).mp h)⟩
      have hf1 : Function.Injective f1 := by
        intro x1 x2 h
        have h1 := e1.symm.injective h
        have h2 : p x1.1 = p x2.1 := congrArg Subtype.val h1
        exact Subtype.ext (p.injective h2)
      have hf2 : Function.Injective f2 := by
        intro x1 x2 h
        have h1 := e2.symm.injective h
        have h2 : p x1.1 = p x2.1 := congrArg Subtype.val h1
        exact Subtype.ext (p.injective h2)
      let q1 : Equiv.Perm {k : Fin m // k ∈ A} :=
        Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1)
      let q2 : Equiv.Perm {k : Fin m // k ∉ A} :=
        Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2)
      refine ⟨(q1, q2), Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro k
      by_cases hk : k ∈ A
      · rw [hmkP_in (q1, q2) k hk]
        change (e1 (f1 ⟨k, hk⟩)).val = p k
        dsimp [f1]
        simp
      · rw [hmkP_out (q1, q2) k hk]
        change (e2 (f2 ⟨k, hk⟩)).val = p k
        dsimp [f2]
        simp
  rw [hbij]
  have hA' : (Finset.univ.filter (fun k : Fin m => k ∈ A)).card = A.card := by
    congr 1; ext k; simp
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_subtype,
    hAc_card, hA']

private def halfEquiv (q : Nat) : Fin (2 * q) ≃ Fin q ⊕ Fin q where
  toFun i :=
    if h : i.val < q then Sum.inl ⟨i.val, h⟩
    else Sum.inr ⟨i.val - q, by omega⟩
  invFun
    | Sum.inl k => ⟨k.val, by omega⟩
    | Sum.inr k => ⟨q + k.val, by omega⟩
  left_inv i := by
    by_cases h : i.val < q
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp; omega
  right_inv x := by
    rcases x with k | k
    · have hk : k.val < q := k.isLt
      simp only [hk, ↓reduceDIte]
    · have hk : ¬ q + k.val < q := by omega
      simp only [hk, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega

private noncomputable def boardQ (q : Nat) : Finset (Fin (2 * q) × Fin (2 * q)) :=
  Finset.univ.filter (fun e : Fin (2 * q) × Fin (2 * q) => (e.1.val < q ↔ e.2.val < q))

private abbrev SymQ (q : Nat) :=
  (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) × (Equiv.Perm (Fin q) × Equiv.Perm (Fin q))

private def parPerm (q : Nat) (p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (2 * q)) :=
  (halfEquiv q).trans ((Equiv.sumCongr p.1 p.2).trans (halfEquiv q).symm)

private lemma parPerm_inl (q : Nat) (p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) (k : Fin q) :
    parPerm q p ((halfEquiv q).symm (Sum.inl k)) = (halfEquiv q).symm (Sum.inl (p.1 k)) := by
  dsimp [parPerm]; simp

private lemma parPerm_inr (q : Nat) (p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) (k : Fin q) :
    parPerm q p ((halfEquiv q).symm (Sum.inr k)) = (halfEquiv q).symm (Sum.inr (p.2 k)) := by
  dsimp [parPerm]; simp

private lemma parPerm_lt (q : Nat) (p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q))
    (i : Fin (2 * q)) :
    (parPerm q p i).val < q ↔ i.val < q := by
  have hi : i = (halfEquiv q).symm (halfEquiv q i) := ((halfEquiv q).symm_apply_apply i).symm
  rw [hi]
  rcases halfEquiv q i with k | k
  · rw [parPerm_inl]; dsimp [halfEquiv]; simp [(p.1 k).isLt, k.isLt]
  · rw [parPerm_inr]; dsimp [halfEquiv]; omega

private lemma parPerm_inj (q : Nat) : Function.Injective (parPerm q) := by
  intro p1 p2 heq
  apply Prod.ext
  · apply Equiv.ext
    intro k
    have h1 := congrFun (congrArg Equiv.toFun heq) ((halfEquiv q).symm (Sum.inl k))
    dsimp at h1
    rw [parPerm_inl, parPerm_inl] at h1
    exact Sum.inl.inj ((halfEquiv q).symm.injective h1)
  · apply Equiv.ext
    intro k
    have h1 := congrFun (congrArg Equiv.toFun heq) ((halfEquiv q).symm (Sum.inr k))
    dsimp at h1
    rw [parPerm_inr, parPerm_inr] at h1
    exact Sum.inr.inj ((halfEquiv q).symm.injective h1)

private lemma parPerm_surj_of_lt (q : Nat) (π : Equiv.Perm (Fin (2 * q)))
    (hπ : ∀ i : Fin (2 * q), (π i).val < q ↔ i.val < q) :
    ∃ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q), parPerm q p = π := by
  let f0 : Fin q → Fin q := fun k =>
    ⟨(π ((halfEquiv q).symm (Sum.inl k))).val, (hπ _).mpr k.isLt⟩
  let f1 : Fin q → Fin q := fun k =>
    ⟨(π ((halfEquiv q).symm (Sum.inr k))).val - q, by
      have hge : ¬ (π ((halfEquiv q).symm (Sum.inr k))).val < q := by
        rw [hπ]; dsimp [halfEquiv]; omega
      have hlt := (π ((halfEquiv q).symm (Sum.inr k))).isLt
      omega⟩
  have hf0_eq : ∀ k : Fin q,
      (halfEquiv q).symm (Sum.inl (f0 k)) = π ((halfEquiv q).symm (Sum.inl k)) := by
    intro k; apply Fin.ext; rfl
  have hf1_eq : ∀ k : Fin q,
      (halfEquiv q).symm (Sum.inr (f1 k)) = π ((halfEquiv q).symm (Sum.inr k)) := by
    intro k
    have hge : ¬ (π ((halfEquiv q).symm (Sum.inr k))).val < q := by
      rw [hπ]; dsimp [halfEquiv]; omega
    apply Fin.ext
    change q + ((π ((halfEquiv q).symm (Sum.inr k))).val - q) = (π ((halfEquiv q).symm (Sum.inr k))).val
    omega
  have hf0_inj : Function.Injective f0 := by
    intro k1 k2 h
    have h1 : π ((halfEquiv q).symm (Sum.inl k1)) = π ((halfEquiv q).symm (Sum.inl k2)) := by
      rw [← hf0_eq, ← hf0_eq, h]
    exact Sum.inl.inj ((halfEquiv q).symm.injective (π.injective h1))
  have hf1_inj : Function.Injective f1 := by
    intro k1 k2 h
    have h1 : π ((halfEquiv q).symm (Sum.inr k1)) = π ((halfEquiv q).symm (Sum.inr k2)) := by
      rw [← hf1_eq, ← hf1_eq, h]
    exact Sum.inr.inj ((halfEquiv q).symm.injective (π.injective h1))
  let p0 : Equiv.Perm (Fin q) := Equiv.ofBijective f0 (Finite.injective_iff_bijective.mp hf0_inj)
  let p1 : Equiv.Perm (Fin q) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
  refine ⟨(p0, p1), ?_⟩
  apply Equiv.ext
  intro i
  have hi : i = (halfEquiv q).symm (halfEquiv q i) := ((halfEquiv q).symm_apply_apply i).symm
  rw [hi]
  rcases halfEquiv q i with k | k
  · rw [parPerm_inl]; exact hf0_eq k
  · rw [parPerm_inr]; exact hf1_eq k

private def actPerm (q : Nat) (g : SymQ q) (τ : Equiv.Perm (Fin (2 * q))) :
    Equiv.Perm (Fin (2 * q)) :=
  parPerm q g.2 * τ * (parPerm q g.1).symm

private def actCell (q : Nat) (g : SymQ q) : Equiv.Perm (Fin (2 * q) × Fin (2 * q)) :=
  Equiv.prodCongr (parPerm q g.1) (parPerm q g.2)

private lemma actCell_mem_boardQ (q : Nat) (g : SymQ q) (e : Fin (2 * q) × Fin (2 * q)) :
    actCell q g e ∈ boardQ q ↔ e ∈ boardQ q := by
  rcases e with ⟨i, j⟩
  simp only [boardQ, Finset.mem_filter, Finset.mem_univ, true_and, actCell,
    Equiv.prodCongr_apply, Prod.map_apply, parPerm_lt]

private lemma graphOf_actPerm (q : Nat) (g : SymQ q) (τ : Equiv.Perm (Fin (2 * q))) :
    graphOf (actPerm q g τ) = (graphOf τ).image (actCell q g) := by
  ext ⟨i, j⟩
  simp only [mem_graphOf, Finset.mem_image, actPerm, actCell, Equiv.Perm.mul_apply]
  constructor
  · intro h
    refine ⟨((parPerm q g.1).symm i, (parPerm q g.2).symm j), ?_, ?_⟩
    · rw [mem_graphOf]
      exact (parPerm q g.2).injective (by simpa using h)
    · simp
  · rintro ⟨⟨i', j'⟩, hm, heq⟩
    rw [mem_graphOf] at hm
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp [hm]

private noncomputable def actPiece (q : Nat) (g : SymQ q)
    (F : Finset (Finset (Fin (2 * q) × Fin (2 * q)))) :
    Finset (Finset (Fin (2 * q) × Fin (2 * q))) :=
  F.image (fun X => X.image (actCell q g))

private lemma isPiece_actPiece (q : Nat) (g : SymQ q)
    (F : Finset (Finset (Fin (2 * q) × Fin (2 * q)))) (hF : isPiece (boardQ q) F) :
    isPiece (boardQ q) (actPiece q g F) := by
  have himg_join : ∀ X Y : Finset (Fin (2 * q) × Fin (2 * q)),
      joinP (boardQ q) (X.image (actCell q g)) (Y.image (actCell q g)) =
      (joinP (boardQ q) X Y).image (actCell q g) := by
    intro X Y
    ext z
    have hz : z = actCell q g ((actCell q g).symm z) := ((actCell q g).apply_symm_apply z).symm
    rw [hz]
    have hmem : ∀ A : Finset (Fin (2 * q) × Fin (2 * q)),
        actCell q g ((actCell q g).symm z) ∈ A.image (actCell q g) ↔ (actCell q g).symm z ∈ A := by
      intro A
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩; exact (actCell q g).injective heq ▸ ha
      · intro h; exact Finset.mem_image.mpr ⟨_, h, rfl⟩
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hmem, actCell_mem_boardQ]
  have himg_meet : ∀ X Y : Finset (Fin (2 * q) × Fin (2 * q)),
      meetP (boardQ q) (X.image (actCell q g)) (Y.image (actCell q g)) =
      (meetP (boardQ q) X Y).image (actCell q g) := by
    intro X Y
    ext z
    have hz : z = actCell q g ((actCell q g).symm z) := ((actCell q g).apply_symm_apply z).symm
    rw [hz]
    have hmem : ∀ A : Finset (Fin (2 * q) × Fin (2 * q)),
        actCell q g ((actCell q g).symm z) ∈ A.image (actCell q g) ↔ (actCell q g).symm z ∈ A := by
      intro A
      constructor
      · intro h; rcases Finset.mem_image.mp h with ⟨a, ha, heq⟩; exact (actCell q g).injective heq ▸ ha
      · intro h; exact Finset.mem_image.mpr ⟨_, h, rfl⟩
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hmem, actCell_mem_boardQ]
  refine ⟨hF.1.image _, ?_, ?_⟩
  · intro Z hZ
    rcases Finset.mem_image.mp hZ with ⟨X, hX, rfl⟩
    rcases hF.2.1 X hX with ⟨τ, hτ⟩
    rw [eq_graphOf_of_legal hτ, ← graphOf_actPerm q g τ]
    exact graphOf_legal _
  · intro Z1 hZ1 Z2 hZ2
    rcases Finset.mem_image.mp hZ1 with ⟨X1, hX1, rfl⟩
    rcases Finset.mem_image.mp hZ2 with ⟨X2, hX2, rfl⟩
    rw [himg_join, himg_meet]
    exact ⟨Finset.mem_image.mpr ⟨_, (hF.2.2 X1 hX1 X2 hX2).1, rfl⟩,
           Finset.mem_image.mpr ⟨_, (hF.2.2 X1 hX1 X2 hX2).2, rfl⟩⟩

private def defect (q : Nat) (σ : Equiv.Perm (Fin (2 * q))) : Nat :=
  (Finset.univ.filter (fun k : Fin q => ¬ (σ ((halfEquiv q).symm (Sum.inl k))).val < q)).card

private lemma defect_le (q : Nat) (σ : Equiv.Perm (Fin (2 * q))) : defect q σ ≤ q := by
  calc defect q σ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_filter_le _ _
    _ = q := by simp

private lemma card_bot_top (q : Nat) (σ : Equiv.Perm (Fin (2 * q))) :
    (Finset.univ.filter (fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inr k))).val < q)).card =
      defect q σ := by
  have htot : (Finset.univ.filter (fun i : Fin (2 * q) => (σ i).val < q)).card = q := by
    have hbij : (Finset.univ.filter (fun i : Fin (2 * q) => (σ i).val < q)).card =
        (Finset.univ.filter (fun j : Fin (2 * q) => j.val < q)).card := by
      refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
      · intro i hi; simp at hi ⊢; exact hi
      · intro i1 _ i2 _ h; exact σ.injective h
      · intro j hj; simp at hj ⊢; exact ⟨σ.symm j, by simpa using hj, by simp⟩
    rw [hbij]
    have htop : Finset.univ.filter (fun j : Fin (2 * q) => j.val < q) =
        Finset.univ.image (fun k : Fin q => (halfEquiv q).symm (Sum.inl k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj; exact ⟨⟨j.val, hj⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.isLt
    rw [htop, Finset.card_image_of_injective]
    · simp
    · intro k1 k2 h; exact Sum.inl.inj ((halfEquiv q).symm.injective h)
  have hsplit : (Finset.univ.filter (fun i : Fin (2 * q) => (σ i).val < q)).card =
      (Finset.univ.filter (fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inl k))).val < q)).card +
      (Finset.univ.filter (fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inr k))).val < q)).card := by
    simp only [Finset.card_filter]
    rw [← Equiv.sum_comp (halfEquiv q).symm, Fintype.sum_sum_type]
  have hcomp :
      (Finset.univ.filter (fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inl k))).val < q)).card +
      defect q σ = q := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
      (p := fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inl k))).val < q)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  omega

private lemma card_actPerm_eq (q : Nat) (τ σ : Equiv.Perm (Fin (2 * q))) :
    (Finset.univ.filter (fun g : SymQ q => actPerm q g τ = σ)).card =
      if defect q τ = defect q σ then
        ((defect q σ).factorial * (q - defect q σ).factorial) ^ 2
      else 0 := by
  have hdef_eq_of : ∀ g : SymQ q, actPerm q g τ = σ → defect q τ = defect q σ := by
    intro g hg
    dsimp [defect]
    refine Finset.card_bij (fun k _ => g.1.1 k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have h1 : σ ((halfEquiv q).symm (Sum.inl (g.1.1 k))) =
          parPerm q g.2 (τ ((halfEquiv q).symm (Sum.inl k))) := by
        rw [← hg, ← parPerm_inl q g.1 k]; simp [actPerm]
      rw [h1, parPerm_lt]
      exact hk
    · intro k1 _ k2 _ h; exact g.1.1.injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      refine ⟨g.1.1.symm k, ?_, by simp⟩
      have h1 : σ ((halfEquiv q).symm (Sum.inl k)) =
          parPerm q g.2 (τ ((halfEquiv q).symm (Sum.inl (g.1.1.symm k)))) := by
        rw [← hg]
        have h2 : (halfEquiv q).symm (Sum.inl k) =
            parPerm q g.1 ((halfEquiv q).symm (Sum.inl (g.1.1.symm k))) := by
          rw [parPerm_inl]; simp
        rw [h2]; simp [actPerm]
      rw [h1, parPerm_lt] at hk
      exact hk
  by_cases hdef : defect q τ = defect q σ
  · simp only [hdef, ↓reduceIte]
    let Eτ := Finset.univ.filter (fun k : Fin q => ¬ (τ ((halfEquiv q).symm (Sum.inl k))).val < q)
    let Eσ := Finset.univ.filter (fun k : Fin q => ¬ (σ ((halfEquiv q).symm (Sum.inl k))).val < q)
    let Oτ := Finset.univ.filter (fun k : Fin q => (τ ((halfEquiv q).symm (Sum.inr k))).val < q)
    let Oσ := Finset.univ.filter (fun k : Fin q => (σ ((halfEquiv q).symm (Sum.inr k))).val < q)
    let R0 := Finset.univ.filter (fun r0 : Equiv.Perm (Fin q) => ∀ k, r0 k ∈ Eσ ↔ k ∈ Eτ)
    let R1 := Finset.univ.filter (fun r1 : Equiv.Perm (Fin q) => ∀ k, r1 k ∈ Oσ ↔ k ∈ Oτ)
    have hbij : (Finset.univ.filter (fun g : SymQ q => actPerm q g τ = σ)).card =
        (R0 ×ˢ R1).card := by
      refine Finset.card_bij (fun g _ => g.1) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [Finset.mem_product]
        simp only [R0, R1, Finset.mem_filter, Finset.mem_univ, true_and, Eσ, Eτ, Oσ, Oτ]
        constructor
        · intro k
          have h1 : σ ((halfEquiv q).symm (Sum.inl (g.1.1 k))) =
              parPerm q g.2 (τ ((halfEquiv q).symm (Sum.inl k))) := by
            rw [← hg, ← parPerm_inl q g.1 k]; simp [actPerm]
          rw [h1, parPerm_lt]
        · intro k
          have h1 : σ ((halfEquiv q).symm (Sum.inr (g.1.2 k))) =
              parPerm q g.2 (τ ((halfEquiv q).symm (Sum.inr k))) := by
            rw [← hg, ← parPerm_inr q g.1 k]; simp [actPerm]
          rw [h1, parPerm_lt]
      · intro g1 hg1 g2 hg2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
        apply Prod.ext heq
        apply parPerm_inj q
        have h1 : parPerm q g1.2 = σ * parPerm q g1.1 * τ⁻¹ := by
          rw [← hg1]; dsimp [actPerm]; rw [← Equiv.Perm.inv_def]; group
        have h2 : parPerm q g2.2 = σ * parPerm q g2.1 * τ⁻¹ := by
          rw [← hg2]; dsimp [actPerm]; rw [← Equiv.Perm.inv_def]; group
        rw [h1, h2, heq]
      · intro r hr
        rw [Finset.mem_product] at hr
        simp only [R0, R1, Finset.mem_filter, Finset.mem_univ, true_and, Eσ, Eτ, Oσ, Oτ] at hr
        let π : Equiv.Perm (Fin (2 * q)) := σ * parPerm q r * τ⁻¹
        have hπ_lt : ∀ i : Fin (2 * q), (π i).val < q ↔ i.val < q := by
          intro i
          let x := τ.symm i
          have hx : i = τ x := (τ.apply_symm_apply i).symm
          rw [hx]
          have hπx : π (τ x) = σ (parPerm q r x) := by simp [π]
          rw [hπx]
          have hx' : x = (halfEquiv q).symm (halfEquiv q x) := ((halfEquiv q).symm_apply_apply x).symm
          rw [hx']
          rcases halfEquiv q x with k | k
          · rw [parPerm_inl]
            have hk := hr.1 k
            tauto
          · rw [parPerm_inr]
            exact hr.2 k
        rcases parPerm_surj_of_lt q π hπ_lt with ⟨c2, hc2⟩
        refine ⟨(r, c2), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [actPerm]
        rw [hc2]
        dsimp [π]
        rw [← Equiv.Perm.inv_def]
        group
    rw [hbij, Finset.card_product]
    have hEcard : Eτ.card = Eσ.card := hdef
    have hOcard : Oτ.card = Oσ.card := by
      rw [card_bot_top q τ, card_bot_top q σ, hdef]
    rw [card_perm_pres_finset Eτ Eσ hEcard, card_perm_pres_finset Oτ Oσ hOcard]
    have hE : Eτ.card = defect q σ := hdef
    have hO : Oτ.card = defect q σ := by rw [card_bot_top q τ, hdef]
    rw [hE, hO]
    ring
  · simp only [hdef, ↓reduceIte]
    have hemp : Finset.univ.filter (fun g : SymQ q => actPerm q g τ = σ) = ∅ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hg
      exact hdef (hdef_eq_of g hg)
    rw [hemp]; simp

private def swapBy (q : Nat) (u : Fin q → Bool) : Equiv.Perm (Fin q ⊕ Fin q) where
  toFun
    | Sum.inl k => if u k then Sum.inr k else Sum.inl k
    | Sum.inr k => if u k then Sum.inl k else Sum.inr k
  invFun
    | Sum.inl k => if u k then Sum.inr k else Sum.inl k
    | Sum.inr k => if u k then Sum.inl k else Sum.inr k
  left_inv x := by rcases x with k | k <;> cases hu : u k <;> simp [hu]
  right_inv x := by rcases x with k | k <;> cases hu : u k <;> simp [hu]

private def permOf (q : Nat) (u : Fin q → Bool) : Equiv.Perm (Fin (2 * q)) :=
  (halfEquiv q).trans ((swapBy q u).trans (halfEquiv q).symm)

private lemma permOf_inl (q : Nat) (u : Fin q → Bool) (k : Fin q) :
    permOf q u ((halfEquiv q).symm (Sum.inl k)) =
      (halfEquiv q).symm (if u k then Sum.inr k else Sum.inl k) := by
  dsimp [permOf, swapBy]; simp

private lemma permOf_inr (q : Nat) (u : Fin q → Bool) (k : Fin q) :
    permOf q u ((halfEquiv q).symm (Sum.inr k)) =
      (halfEquiv q).symm (if u k then Sum.inl k else Sum.inr k) := by
  dsimp [permOf, swapBy]; simp

private lemma permOf_inj (q : Nat) : Function.Injective (permOf q) := by
  intro u1 u2 heq
  funext k
  have h1 := congrFun (congrArg Equiv.toFun heq) ((halfEquiv q).symm (Sum.inl k))
  dsimp at h1
  rw [permOf_inl, permOf_inl] at h1
  have h2 := (halfEquiv q).symm.injective h1
  cases hu1 : u1 k <;> cases hu2 : u2 k <;> simp [hu1, hu2] at h2 ⊢

private def weightQ (q : Nat) (u : Fin q → Bool) : Nat :=
  (Finset.univ.filter (fun k : Fin q => u k = true)).card

private lemma defect_permOf (q : Nat) (u : Fin q → Bool) :
    defect q (permOf q u) = weightQ q u := by
  dsimp [defect, weightQ]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, permOf_inl]
  cases u k <;> dsimp [halfEquiv] <;> simp [k.isLt]

private noncomputable def pieceOf (q : Nat) (S : Finset (Fin q → Bool)) :
    Finset (Finset (Fin (2 * q) × Fin (2 * q))) :=
  S.image (fun u => graphOf (permOf q u))

private lemma joinP_permOf (q : Nat) (u1 u2 : Fin q → Bool) :
    joinP (boardQ q) (graphOf (permOf q u1)) (graphOf (permOf q u2)) =
      graphOf (permOf q (fun k => u1 k && u2 k)) := by
  have hlt_inl : ∀ k : Fin q, ((halfEquiv q).symm (Sum.inl k)).val < q := fun k => k.isLt
  have hge_inr : ∀ k : Fin q, ¬ ((halfEquiv q).symm (Sum.inr k)).val < q := by
    intro k; dsimp [halfEquiv]; omega
  ext ⟨i, j⟩
  have hi : i = (halfEquiv q).symm (halfEquiv q i) := ((halfEquiv q).symm_apply_apply i).symm
  have hj : j = (halfEquiv q).symm (halfEquiv q j) := ((halfEquiv q).symm_apply_apply j).symm
  rw [hi, hj]
  rcases halfEquiv q i with k | k <;> rcases halfEquiv q j with l | l
  · have hP : ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inl l)) ∈ boardQ q := by
      simp [boardQ, hlt_inl]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inl l)) ∈ graphOf (permOf q u) ↔
        u k = false ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inl]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inr l)) ∉ boardQ q := by
      simp [boardQ, hlt_inl, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inr l)) ∈ graphOf (permOf q u) ↔
        u k = true ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inl]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inl l)) ∉ boardQ q := by
      simp [boardQ, hlt_inl, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inl l)) ∈ graphOf (permOf q u) ↔
        u k = true ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inr]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inr l)) ∈ boardQ q := by
      simp [boardQ, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inr l)) ∈ graphOf (permOf q u) ↔
        u k = false ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inr]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp

private lemma meetP_permOf (q : Nat) (u1 u2 : Fin q → Bool) :
    meetP (boardQ q) (graphOf (permOf q u1)) (graphOf (permOf q u2)) =
      graphOf (permOf q (fun k => u1 k || u2 k)) := by
  have hlt_inl : ∀ k : Fin q, ((halfEquiv q).symm (Sum.inl k)).val < q := fun k => k.isLt
  have hge_inr : ∀ k : Fin q, ¬ ((halfEquiv q).symm (Sum.inr k)).val < q := by
    intro k; dsimp [halfEquiv]; omega
  ext ⟨i, j⟩
  have hi : i = (halfEquiv q).symm (halfEquiv q i) := ((halfEquiv q).symm_apply_apply i).symm
  have hj : j = (halfEquiv q).symm (halfEquiv q j) := ((halfEquiv q).symm_apply_apply j).symm
  rw [hi, hj]
  rcases halfEquiv q i with k | k <;> rcases halfEquiv q j with l | l
  · have hP : ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inl l)) ∈ boardQ q := by
      simp [boardQ, hlt_inl]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inl l)) ∈ graphOf (permOf q u) ↔
        u k = false ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inl]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inr l)) ∉ boardQ q := by
      simp [boardQ, hlt_inl, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inl k), (halfEquiv q).symm (Sum.inr l)) ∈ graphOf (permOf q u) ↔
        u k = true ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inl]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inl l)) ∉ boardQ q := by
      simp [boardQ, hlt_inl, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inl l)) ∈ graphOf (permOf q u) ↔
        u k = true ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inr]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp
  · have hP : ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inr l)) ∈ boardQ q := by
      simp [boardQ, hge_inr]
    have hm : ∀ u : Fin q → Bool,
        ((halfEquiv q).symm (Sum.inr k), (halfEquiv q).symm (Sum.inr l)) ∈ graphOf (permOf q u) ↔
        u k = false ∧ k = l := by
      intro u; rw [mem_graphOf, permOf_inr]
      cases u k <;> simp [(halfEquiv q).symm.injective.eq_iff]
    simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, hP, hm]
    cases u1 k <;> cases u2 k <;> simp

private lemma isPiece_pieceOf (q : Nat) (S : Finset (Fin q → Bool)) (hS_ne : S.Nonempty)
    (hAnd : ∀ u1 ∈ S, ∀ u2 ∈ S, (fun k => u1 k && u2 k) ∈ S)
    (hOr : ∀ u1 ∈ S, ∀ u2 ∈ S, (fun k => u1 k || u2 k) ∈ S) :
    isPiece (boardQ q) (pieceOf q S) := by
  refine ⟨hS_ne.image _, ?_, ?_⟩
  · intro X hX
    rcases Finset.mem_image.mp hX with ⟨u, _, rfl⟩
    exact graphOf_legal _
  · intro X hX Y hY
    rcases Finset.mem_image.mp hX with ⟨u1, hu1, rfl⟩
    rcases Finset.mem_image.mp hY with ⟨u2, hu2, rfl⟩
    rw [joinP_permOf, meetP_permOf]
    exact ⟨Finset.mem_image.mpr ⟨_, hAnd u1 hu1 u2 hu2, rfl⟩,
           Finset.mem_image.mpr ⟨_, hOr u1 hu1 u2 hu2, rfl⟩⟩

private lemma orbit_hits_pieceOf (q : Nat) (S : Finset (Fin q → Bool))
    (σ : Equiv.Perm (Fin (2 * q))) :
    (Finset.univ.filter (fun g : SymQ q => graphOf σ ∈ actPiece q g (pieceOf q S))).card =
      (S.filter (fun u => weightQ q u = defect q σ)).card *
        ((defect q σ).factorial * (q - defect q σ).factorial) ^ 2 := by
  have hmem_iff : ∀ g : SymQ q,
      graphOf σ ∈ actPiece q g (pieceOf q S) ↔ ∃ u ∈ S, actPerm q g (permOf q u) = σ := by
    intro g
    simp only [actPiece, pieceOf, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, heq⟩
      rw [← graphOf_actPerm q g (permOf q u)] at heq
      exact ⟨u, hu, graphOf_inj heq⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨graphOf (permOf q u), ⟨u, hu, rfl⟩, (graphOf_actPerm q g (permOf q u)).symm⟩
  have hdisj : ∀ g : SymQ q,
      (if graphOf σ ∈ actPiece q g (pieceOf q S) then 1 else 0) =
        ∑ u ∈ S, if actPerm q g (permOf q u) = σ then 1 else 0 := by
    intro g
    by_cases hm : graphOf σ ∈ actPiece q g (pieceOf q S)
    · rcases (hmem_iff g).mp hm with ⟨u0, hu0, hact0⟩
      simp only [hm, ↓reduceIte]
      have huniq : ∀ u ∈ S, actPerm q g (permOf q u) = σ ↔ u = u0 := by
        intro u _
        constructor
        · intro h
          have h1 : actPerm q g (permOf q u) = actPerm q g (permOf q u0) := h.trans hact0.symm
          have h2 : permOf q u = permOf q u0 := by
            dsimp [actPerm] at h1
            have := congrArg (fun x => (parPerm q g.2)⁻¹ * x * parPerm q g.1) h1
            simpa [mul_assoc] using this
          exact permOf_inj q h2
        · rintro rfl; exact hact0
      have hsum : (∑ u ∈ S, if actPerm q g (permOf q u) = σ then 1 else 0) =
          ∑ u ∈ S, if u = u0 then 1 else 0 :=
        Finset.sum_congr rfl (fun u hu => by simp [huniq u hu])
      rw [hsum, Finset.sum_ite_eq' S u0]
      simp [hu0]
    · simp only [hm, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero ?_
      intro u hu
      have hne : actPerm q g (permOf q u) ≠ σ := fun h => hm ((hmem_iff g).mpr ⟨u, hu, h⟩)
      simp [hne]
  rw [Finset.card_filter, Finset.sum_congr rfl (fun g _ => hdisj g), Finset.sum_comm]
  have hinner : ∀ u ∈ S,
      (∑ g : SymQ q, if actPerm q g (permOf q u) = σ then 1 else 0) =
        if weightQ q u = defect q σ then
          ((defect q σ).factorial * (q - defect q σ).factorial) ^ 2
        else 0 := by
    intro u _
    rw [← Finset.card_filter, card_actPerm_eq, defect_permOf]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]

private noncomputable def cubeQ (q j : Nat) : Finset (Fin q → Bool) :=
  let s := q / 2 - j
  Finset.univ.filter (fun u : Fin q → Bool =>
    (∀ k : Fin q, k.val < s → u k = true) ∧
    (∀ k : Fin q, s ≤ k.val → k.val < 2 * s → u k = false))

private lemma isPiece_cubeQ (q j : Nat) : isPiece (boardQ q) (pieceOf q (cubeQ q j)) := by
  let s := q / 2 - j
  refine isPiece_pieceOf q (cubeQ q j) ⟨fun k => decide (k.val < s), ?_⟩ ?_ ?_
  · simp only [cubeQ, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro k hk; simp [s, hk]
    · intro k hk _; simp only [decide_eq_false_iff_not]; omega
  · intro u1 hu1 u2 hu2
    simp only [cubeQ, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2 ⊢
    constructor
    · intro k hk; simp [hu1.1 k hk, hu2.1 k hk]
    · intro k h1 h2; simp [hu1.2 k h1 h2, hu2.2 k h1 h2]
  · intro u1 hu1 u2 hu2
    simp only [cubeQ, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2 ⊢
    constructor
    · intro k hk; simp [hu1.1 k hk, hu2.1 k hk]
    · intro k h1 h2; simp [hu1.2 k h1 h2, hu2.2 k h1 h2]

private lemma profile_cubeQ (q j d : Nat) (heven : q % 2 = 0) (hj : j ≤ q / 2) :
    ((cubeQ q j).filter (fun u => weightQ q u = d)).card =
      if q / 2 - j ≤ d ∧ d ≤ q / 2 + j then (2 * j).choose (d - (q / 2 - j)) else 0 := by
  let s := q / 2 - j
  have h2s : 2 * s + 2 * j = q := by omega
  let Free : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => 2 * s ≤ k.val)
  have hFree_card : Free.card = 2 * j := by
    have hbij : Free.card = (Finset.univ : Finset (Fin (2 * j))).card := by
      symm
      refine Finset.card_bij (fun t _ => (⟨2 * s + t.val, by omega⟩ : Fin q)) ?_ ?_ ?_
      · intro t _; simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · intro t1 _ t2 _ h; apply Fin.ext; have := congrArg Fin.val h; dsimp at this; omega
      · intro k hk
        simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        refine ⟨⟨k.val - 2 * s, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext; dsimp; omega
    simpa using hbij
  have hweight_split : ∀ u ∈ cubeQ q j,
      weightQ q u = s + (Free.filter (fun k => u k = true)).card := by
    intro u hu
    simp only [cubeQ, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let Low : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => k.val < s)
    have hLow_card : Low.card = s := by
      have hbij : Low.card = (Finset.univ : Finset (Fin s)).card := by
        symm
        refine Finset.card_bij (fun t _ => (⟨t.val, by omega⟩ : Fin q)) ?_ ?_ ?_
        · intro t _; simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and]; exact t.isLt
        · intro t1 _ t2 _ h; apply Fin.ext; simpa using congrArg Fin.val h
        · intro k hk
          simp only [Low, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, rfl⟩
      simpa using hbij
    have hdisj : Disjoint Low (Free.filter (fun k => u k = true)) := by
      rw [Finset.disjoint_left]
      intro k hkL hkF
      simp only [Low, Free, Finset.mem_filter, Finset.mem_univ, true_and] at hkL hkF
      omega
    have hunion : Finset.univ.filter (fun k : Fin q => u k = true) =
        Low ∪ Free.filter (fun k => u k = true) := by
      ext k
      simp only [Low, Free, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huk
        by_cases h1 : k.val < s
        · left; exact h1
        · right
          by_cases h2 : k.val < 2 * s
          · have hf := hu.2 k (by omega) h2
            rw [huk] at hf; cases hf
          · exact ⟨by omega, huk⟩
      · rintro (h1 | ⟨_, huk⟩)
        · exact hu.1 k h1
        · exact huk
    dsimp [weightQ]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hLow_card]
  change _ = if s ≤ d ∧ d ≤ q / 2 + j then (2 * j).choose (d - s) else 0
  by_cases hrange : s ≤ d ∧ d ≤ q / 2 + j
  · simp only [hrange, and_self, ↓reduceIte]
    have hbij : ((cubeQ q j).filter (fun u => weightQ q u = d)).card =
        (Free.powersetCard (d - s)).card := by
      refine Finset.card_bij (fun u _ => Free.filter (fun k => u k = true)) ?_ ?_ ?_
      · intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.filter_subset _ _, ?_⟩
        have hw := hweight_split u hu.1
        omega
      · intro u1 hu1 u2 hu2 heq
        rw [Finset.mem_filter] at hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1.1).2
        have h2 := (Finset.mem_filter.mp hu2.1).2
        funext k
        by_cases hk1 : k.val < s
        · rw [h1.1 k hk1, h2.1 k hk1]
        · by_cases hk2 : k.val < 2 * s
          · rw [h1.2 k (by omega) hk2, h2.2 k (by omega) hk2]
          · have hkF : k ∈ Free := by simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and]; omega
            have hmem := congrArg (fun S => k ∈ S) heq
            simp only [Finset.mem_filter, hkF, true_and] at hmem
            cases hu1k : u1 k <;> cases hu2k : u2 k <;> simp [hu1k, hu2k] at hmem ⊢
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        let u : Fin q → Bool := fun k => if k.val < s then true else decide (k ∈ T)
        have hu_cube : u ∈ cubeQ q j := by
          simp only [cubeQ, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro k hk; simp [u, s, hk]
          · intro k h1 h2
            have hnk : ¬ k.val < s := by omega
            have hnT : k ∉ T := by
              intro hkT
              have hkF := hT.1 hkT
              simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hkF
              omega
            simp [u, s, hnk, hnT]
        have hu_filt : Free.filter (fun k => u k = true) = T := by
          ext k
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hkF, huk⟩
            simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hkF
            have hnk : ¬ k.val < s := by omega
            simpa [u, hnk] using huk
          · intro hkT
            have hkF := hT.1 hkT
            refine ⟨hkF, ?_⟩
            simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hkF
            have hnk : ¬ k.val < s := by omega
            simp [u, hnk, hkT]
        refine ⟨u, ?_, hu_filt⟩
        rw [Finset.mem_filter]
        refine ⟨hu_cube, ?_⟩
        rw [hweight_split u hu_cube, hu_filt, hT.2]
        omega
    rw [hbij, Finset.card_powersetCard, hFree_card]
  · simp only [hrange, ↓reduceIte]
    have hemp : (cubeQ q j).filter (fun u => weightQ q u = d) = ∅ := by
      ext u
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hu, hwd⟩
      have hw := hweight_split u hu
      have hle : (Free.filter (fun k => u k = true)).card ≤ 2 * j := by
        calc _ ≤ Free.card := Finset.card_filter_le _ _
          _ = 2 * j := hFree_card
      omega
    rw [hemp]; simp

private def uPrefix (q t : Nat) : Fin q → Bool := fun k => decide (k.val < t)

private lemma weightQ_uPrefix (q t : Nat) (ht : t ≤ q) : weightQ q (uPrefix q t) = t := by
  dsimp [weightQ, uPrefix]
  have hbij : (Finset.univ.filter (fun k : Fin q => decide (k.val < t) = true)).card =
      (Finset.univ : Finset (Fin t)).card := by
    symm
    refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i1 _ i2 _ h; apply Fin.ext; simpa using congrArg Fin.val h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hk
      exact ⟨⟨k.val, hk⟩, Finset.mem_univ _, rfl⟩
  simpa using hbij

private noncomputable def pairChain (q a b : Nat) : Finset (Fin q → Bool) :=
  {uPrefix q a, uPrefix q b}

private lemma isPiece_pairChain (q a b : Nat) (hab : a ≤ b) :
    isPiece (boardQ q) (pieceOf q (pairChain q a b)) := by
  refine isPiece_pieceOf q (pairChain q a b) ⟨uPrefix q a, by simp [pairChain]⟩ ?_ ?_
  · intro u1 hu1 u2 hu2
    simp only [pairChain, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 ⊢
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · left; funext k; simp [uPrefix]
    · left; funext k; dsimp [uPrefix]; by_cases h : k.val < a <;> (simp [h]; try omega)
    · left; funext k; dsimp [uPrefix]; by_cases h : k.val < a <;> (simp [h]; try omega)
    · right; funext k; simp [uPrefix]
  · intro u1 hu1 u2 hu2
    simp only [pairChain, Finset.mem_insert, Finset.mem_singleton] at hu1 hu2 ⊢
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · left; funext k; simp [uPrefix]
    · right; funext k; dsimp [uPrefix]; by_cases h : k.val < b <;> (simp [h]; try omega)
    · right; funext k; dsimp [uPrefix]; by_cases h : k.val < b <;> (simp [h]; try omega)
    · right; funext k; simp [uPrefix]

private lemma profile_pairChain (q a b d : Nat) (hab : a < b) (hb : b ≤ q) :
    ((pairChain q a b).filter (fun u => weightQ q u = d)).card =
      (if a = d then 1 else 0) + (if b = d then 1 else 0) := by
  have hne : uPrefix q a ≠ uPrefix q b := by
    intro h
    have h1 := congrFun h ⟨a, by omega⟩
    dsimp [uPrefix] at h1
    have hlt : a < b := hab
    simp [hlt] at h1
  rw [Finset.card_filter]
  dsimp [pairChain]
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_singleton,
    weightQ_uPrefix q a (by omega), weightQ_uPrefix q b hb]

private lemma sum_W_prof (q d : Nat) (heven : q % 2 = 0) (hd : d ≤ q) :
    (Finset.range (q / 2 + 1)).sum (fun j =>
      q.choose (2 * j) * (q - 2 * j).choose ((q - 2 * j) / 2) *
        (if q / 2 - j ≤ d ∧ d ≤ q / 2 + j then (2 * j).choose (d - (q / 2 - j)) else 0)) =
      (q.choose d) ^ 2 := by
  let h := q / 2
  have hq : q = 2 * h := by omega
  let Pairs : Finset (Finset (Fin q) × Finset (Fin q)) :=
    ((Finset.univ : Finset (Fin q)).powersetCard d) ×ˢ
    ((Finset.univ : Finset (Fin q)).powersetCard (q - d))
  have hPairs_card : Pairs.card = (q.choose d) ^ 2 := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.choose_symm hd, pow_two]
  have hsymm_eq : ∀ p ∈ Pairs,
      2 * (p.1 ∩ p.2).card + (symmDiff p.1 p.2).card = q ∧
      (symmDiff p.1 p.2).card = (p.1 \ p.2).card + (p.2 \ p.1).card := by
    rintro ⟨U, W⟩ hp
    dsimp only
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    have hU : (U ∩ W).card + (U \ W).card = d := by
      rw [Finset.card_inter_add_card_sdiff, hp.1.2]
    have hW : (U ∩ W).card + (W \ U).card = q - d := by
      have hc : (W ∩ U).card = (U ∩ W).card := by rw [Finset.inter_comm]
      rw [← hc, Finset.card_inter_add_card_sdiff, hp.2.2]
    have hsd : (symmDiff U W).card = (U \ W).card + (W \ U).card := by
      rw [Finset.symmDiff_def]
      refine Finset.card_union_of_disjoint ?_
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    exact ⟨by omega, hsd⟩
  have hmaps : ∀ p ∈ Pairs, (symmDiff p.1 p.2).card / 2 ∈ Finset.range (h + 1) := by
    intro p hp
    have h1 := (hsymm_eq p hp).1
    rw [Finset.mem_range]
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  rw [hPairs_card] at hfib
  rw [hfib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [Finset.mem_range] at hj
  have hj_le : j ≤ h := by omega
  have hdiv2 : (q - 2 * j) / 2 = h - j := by omega
  rw [hdiv2]
  change q.choose (2 * j) * (q - 2 * j).choose (h - j) *
      (if h - j ≤ d ∧ d ≤ h + j then (2 * j).choose (d - (h - j)) else 0) = _
  by_cases hrange : h - j ≤ d ∧ d ≤ h + j
  · simp only [hrange, and_self, ↓reduceIte]
    let Idx := Σ D : {D : Finset (Fin q) // D ∈ (Finset.univ : Finset (Fin q)).powersetCard (2 * j)},
      {I : Finset (Fin q) // I ∈ (Finset.univ \ D.1).powersetCard (h - j)} ×
      {L : Finset (Fin q) // L ∈ D.1.powersetCard (d - (h - j))}
    have hIdx_card : Fintype.card Idx =
        q.choose (2 * j) * (q - 2 * j).choose (h - j) * (2 * j).choose (d - (h - j)) := by
      dsimp only [Idx]
      rw [Fintype.card_sigma]
      have hterm : ∀ D : {D : Finset (Fin q) // D ∈ (Finset.univ : Finset (Fin q)).powersetCard (2 * j)},
          Fintype.card ({I : Finset (Fin q) // I ∈ (Finset.univ \ D.1).powersetCard (h - j)} ×
            {L : Finset (Fin q) // L ∈ D.1.powersetCard (d - (h - j))}) =
          (q - 2 * j).choose (h - j) * (2 * j).choose (d - (h - j)) := by
        intro D
        have hDcard : D.1.card = 2 * j := (Finset.mem_powersetCard.mp D.2).2
        have hDc_card : (Finset.univ \ D.1).card = q - 2 * j := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ D.1), Finset.card_univ, Fintype.card_fin, hDcard]
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          Finset.card_powersetCard, Finset.card_powersetCard, hDc_card, hDcard]
      rw [Finset.sum_congr rfl (fun D _ => hterm D), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [← hIdx_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ => (x.2.1.1 ∪ x.2.2.1, x.2.1.1 ∪ (x.1.1 \ x.2.2.1))) ?_ ?_ ?_
    · rintro ⟨⟨D, hD⟩, ⟨I, hI⟩, ⟨L, hL⟩⟩ _
      rw [Finset.mem_powersetCard] at hD hI hL
      have hdisj_IL : Disjoint I L := by
        rw [Finset.disjoint_left]
        intro a haI haL
        have haDc := hI.1 haI
        have haD := hL.1 haL
        exact (Finset.mem_sdiff.mp haDc).2 haD
      have hdisj_ID : Disjoint I (D \ L) := by
        rw [Finset.disjoint_left]
        intro a haI haDL
        have haDc := hI.1 haI
        exact (Finset.mem_sdiff.mp haDc).2 (Finset.mem_sdiff.mp haDL).1
      have hUcard : (I ∪ L).card = d := by
        rw [Finset.card_union_of_disjoint hdisj_IL, hI.2, hL.2]; omega
      have hWcard : (I ∪ (D \ L)).card = q - d := by
        rw [Finset.card_union_of_disjoint hdisj_ID, Finset.card_sdiff_of_subset hL.1, hI.2, hD.2, hL.2]
        omega
      have hsd_eq : symmDiff (I ∪ L) (I ∪ (D \ L)) = D := by
        ext a
        simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · rcases h1 with haI | haL
            · exact absurd (Or.inl haI) h2
            · exact hL.1 haL
          · rcases h1 with haI | ⟨haD, _⟩
            · exact absurd (Or.inl haI) h2
            · exact haD
        · intro haD
          have haNI : a ∉ I := fun haI => (Finset.mem_sdiff.mp (hI.1 haI)).2 haD
          by_cases haL : a ∈ L
          · left; exact ⟨Or.inr haL, by simp [haNI, haL]⟩
          · right; exact ⟨Or.inr ⟨haD, haL⟩, by simp [haNI, haL]⟩
      simp only [Finset.mem_filter, Pairs, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨⟨Finset.subset_univ _, hUcard⟩, ⟨Finset.subset_univ _, hWcard⟩⟩,
        by rw [hsd_eq, hD.2]; omega⟩
    · rintro ⟨⟨D1, hD1⟩, ⟨I1, hI1⟩, ⟨L1, hL1⟩⟩ _ ⟨⟨D2, hD2⟩, ⟨I2, hI2⟩, ⟨L2, hL2⟩⟩ _ heq
      rw [Finset.mem_powersetCard] at hD1 hI1 hL1 hD2 hI2 hL2
      rcases Prod.mk.inj heq with ⟨heqU, heqW⟩
      have hrec : ∀ (D I L : Finset (Fin q)), I ⊆ Finset.univ \ D → L ⊆ D →
          symmDiff (I ∪ L) (I ∪ (D \ L)) = D ∧
          (I ∪ L) ∩ (I ∪ (D \ L)) = I ∧
          (I ∪ L) \ (I ∪ (D \ L)) = L := by
        intro D I L hIs hLs
        refine ⟨?_, ?_, ?_⟩
        · ext a; simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro (⟨haI | haL, h2⟩ | ⟨haI | ⟨haD, _⟩, h2⟩)
            · exact absurd (Or.inl haI) h2
            · exact hLs haL
            · exact absurd (Or.inl haI) h2
            · exact haD
          · intro haD
            have haNI : a ∉ I := fun haI => (Finset.mem_sdiff.mp (hIs haI)).2 haD
            by_cases haL : a ∈ L
            · left; exact ⟨Or.inr haL, by simp [haNI, haL]⟩
            · right; exact ⟨Or.inr ⟨haD, haL⟩, by simp [haNI, haL]⟩
        · ext a; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ⟨haI | haL, haI' | ⟨_, haNL⟩⟩
            · exact haI
            · exact haI
            · exact haI'
            · exact absurd haL haNL
          · intro haI; exact ⟨Or.inl haI, Or.inl haI⟩
        · ext a; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨haI | haL, h2⟩
            · exact absurd (Or.inl haI) h2
            · exact haL
          · intro haL
            have haNI : a ∉ I := fun haI => (Finset.mem_sdiff.mp (hIs haI)).2 (hLs haL)
            exact ⟨Or.inr haL, by simp [haNI, haL]⟩
      have r1 := hrec D1 I1 L1 hI1.1 hL1.1
      have r2 := hrec D2 I2 L2 hI2.1 hL2.1
      have hDeq : D1 = D2 := by rw [← r1.1, ← r2.1, heqU, heqW]
      have hIeq : I1 = I2 := by rw [← r1.2.1, ← r2.2.1, heqU, heqW]
      have hLeq : L1 = L2 := by rw [← r1.2.2, ← r2.2.2, heqU, heqW]
      subst hDeq; subst hIeq; subst hLeq
      rfl
    · rintro ⟨U, W⟩ hp
      simp only [Finset.mem_filter] at hp
      rcases hp with ⟨hpP, hdiv⟩
      have hse := hsymm_eq (U, W) hpP
      dsimp only at hse
      have hD_card : (symmDiff U W).card = 2 * j := by omega
      have hI_card : (U ∩ W).card = h - j := by omega
      have hpP' := hpP
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpP'
      have hL_card : (U \ W).card = d - (h - j) := by
        have hU : (U ∩ W).card + (U \ W).card = d := by
          rw [Finset.card_inter_add_card_sdiff, hpP'.1.2]
        omega
      have hD_mem : symmDiff U W ∈ (Finset.univ : Finset (Fin q)).powersetCard (2 * j) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hD_card⟩
      have hI_mem : U ∩ W ∈ (Finset.univ \ symmDiff U W).powersetCard (h - j) := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hI_card⟩
        intro a ha
        rw [Finset.mem_inter] at ha
        simp [Finset.mem_symmDiff, ha.1, ha.2]
      have hL_mem : U \ W ∈ (symmDiff U W).powersetCard (d - (h - j)) := by
        rw [Finset.mem_powersetCard]
        refine ⟨?_, hL_card⟩
        intro a ha
        rw [Finset.mem_sdiff] at ha
        exact Finset.mem_symmDiff.mpr (Or.inl ha)
      refine ⟨⟨⟨symmDiff U W, hD_mem⟩, ⟨U ∩ W, hI_mem⟩, ⟨U \ W, hL_mem⟩⟩, Finset.mem_univ _, ?_⟩
      apply Prod.ext
      · ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      · ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]
        tauto
  · simp only [hrange, ↓reduceIte]
    have hemp : Pairs.filter (fun p => (symmDiff p.1 p.2).card / 2 = j) = ∅ := by
      ext ⟨U, W⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hpP, hdiv⟩
      have hse := hsymm_eq (U, W) hpP
      dsimp only at hse
      have hD_card : (symmDiff U W).card = 2 * j := by omega
      have hI_card : (U ∩ W).card = h - j := by omega
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hpP
      have hU : (U ∩ W).card + (U \ W).card = d := by
        rw [Finset.card_inter_add_card_sdiff, hpP.1.2]
      omega
    rw [hemp]; simp

private lemma exchange_profile_eq (q d : Nat) (hq6 : 6 ≤ q) (heven : q % 2 = 0) :
    let h := q / 2
    let pC := fun j => if h - j ≤ d ∧ d ≤ h + j then (2 * j).choose (d - (h - j)) else 0
    6 * pC 2 + ((if h - 3 = d then 1 else 0) + (if h = d then 1 else 0)) +
      ((if h = d then 1 else 0) + (if h + 3 = d then 1 else 0)) =
      pC 3 + 9 * pC 1 := by
  intro h pC
  have hh3 : 3 ≤ h := by omega
  by_cases hlow : d < h - 3
  · dsimp only [pC]
    have c1 : ¬ (h - 1 ≤ d ∧ d ≤ h + 1) := by omega
    have c2 : ¬ (h - 2 ≤ d ∧ d ≤ h + 2) := by omega
    have c3 : ¬ (h - 3 ≤ d ∧ d ≤ h + 3) := by omega
    have e1 : h - 3 ≠ d := by omega
    have e2 : h ≠ d := by omega
    have e3 : h + 3 ≠ d := by omega
    simp only [c1, c2, c3, e1, e2, e3, ↓reduceIte]
  · by_cases hhigh : h + 3 < d
    · dsimp only [pC]
      have c1 : ¬ (h - 1 ≤ d ∧ d ≤ h + 1) := by omega
      have c2 : ¬ (h - 2 ≤ d ∧ d ≤ h + 2) := by omega
      have c3 : ¬ (h - 3 ≤ d ∧ d ≤ h + 3) := by omega
      have e1 : h - 3 ≠ d := by omega
      have e2 : h ≠ d := by omega
      have e3 : h + 3 ≠ d := by omega
      simp only [c1, c2, c3, e1, e2, e3, ↓reduceIte]
    · have hmid : d = h - 3 ∨ d = h - 2 ∨ d = h - 1 ∨ d = h ∨ d = h + 1 ∨ d = h + 2 ∨ d = h + 3 := by
        omega
      rcases hmid with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [pC]
        have c1 : ¬ (h - 1 ≤ h - 3 ∧ h - 3 ≤ h + 1) := by omega
        have c2 : ¬ (h - 2 ≤ h - 3 ∧ h - 3 ≤ h + 2) := by omega
        have c3 : h - 3 ≤ h - 3 ∧ h - 3 ≤ h + 3 := by omega
        have e2 : h ≠ h - 3 := by omega
        have e3 : h + 3 ≠ h - 3 := by omega
        simp only [c1, c2, c3, e2, e3, Nat.sub_self, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : ¬ (h - 1 ≤ h - 2 ∧ h - 2 ≤ h + 1) := by omega
        have c2 : h - 2 ≤ h - 2 ∧ h - 2 ≤ h + 2 := by omega
        have c3 : h - 3 ≤ h - 2 ∧ h - 2 ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h - 2 := by omega
        have e2 : h ≠ h - 2 := by omega
        have e3 : h + 3 ≠ h - 2 := by omega
        have d3 : h - 2 - (h - 3) = 1 := by omega
        simp only [c1, c2, c3, e1, e2, e3, d3, Nat.sub_self, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : h - 1 ≤ h - 1 ∧ h - 1 ≤ h + 1 := by omega
        have c2 : h - 2 ≤ h - 1 ∧ h - 1 ≤ h + 2 := by omega
        have c3 : h - 3 ≤ h - 1 ∧ h - 1 ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h - 1 := by omega
        have e2 : h ≠ h - 1 := by omega
        have e3 : h + 3 ≠ h - 1 := by omega
        have d2 : h - 1 - (h - 2) = 1 := by omega
        have d3 : h - 1 - (h - 3) = 2 := by omega
        simp only [c1, c2, c3, e1, e2, e3, d2, d3, Nat.sub_self, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : h - 1 ≤ h ∧ h ≤ h + 1 := by omega
        have c2 : h - 2 ≤ h ∧ h ≤ h + 2 := by omega
        have c3 : h - 3 ≤ h ∧ h ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h := by omega
        have e3 : h + 3 ≠ h := by omega
        have d1 : h - (h - 1) = 1 := by omega
        have d2 : h - (h - 2) = 2 := by omega
        have d3 : h - (h - 3) = 3 := by omega
        simp only [c1, c2, c3, e1, e3, d1, d2, d3, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : h - 1 ≤ h + 1 ∧ h + 1 ≤ h + 1 := by omega
        have c2 : h - 2 ≤ h + 1 ∧ h + 1 ≤ h + 2 := by omega
        have c3 : h - 3 ≤ h + 1 ∧ h + 1 ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h + 1 := by omega
        have e2 : h ≠ h + 1 := by omega
        have e3 : h + 3 ≠ h + 1 := by omega
        have d1 : h + 1 - (h - 1) = 2 := by omega
        have d2 : h + 1 - (h - 2) = 3 := by omega
        have d3 : h + 1 - (h - 3) = 4 := by omega
        simp only [c1, c2, c3, e1, e2, e3, d1, d2, d3, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : ¬ (h - 1 ≤ h + 2 ∧ h + 2 ≤ h + 1) := by omega
        have c2 : h - 2 ≤ h + 2 ∧ h + 2 ≤ h + 2 := by omega
        have c3 : h - 3 ≤ h + 2 ∧ h + 2 ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h + 2 := by omega
        have e2 : h ≠ h + 2 := by omega
        have e3 : h + 3 ≠ h + 2 := by omega
        have d2 : h + 2 - (h - 2) = 4 := by omega
        have d3 : h + 2 - (h - 3) = 5 := by omega
        simp only [c1, c2, c3, e1, e2, e3, d2, d3, ↓reduceIte]
        norm_num [Nat.choose]
      · dsimp only [pC]
        have c1 : ¬ (h - 1 ≤ h + 3 ∧ h + 3 ≤ h + 1) := by omega
        have c2 : ¬ (h - 2 ≤ h + 3 ∧ h + 3 ≤ h + 2) := by omega
        have c3 : h - 3 ≤ h + 3 ∧ h + 3 ≤ h + 3 := by omega
        have e1 : h - 3 ≠ h + 3 := by omega
        have e2 : h ≠ h + 3 := by omega
        have d3 : h + 3 - (h - 3) = 6 := by omega
        simp only [c1, c2, c3, e1, e2, d3, ↓reduceIte]
        norm_num [Nat.choose]

private lemma exists_saved_cover (q : Nat) (hq6 : 6 ≤ q) (heven : q % 2 = 0) :
    let A := q.factorial ^ 2
    let K := A * (Finset.range (q / 2 + 1)).sum (fun j =>
      q.choose (2 * j) * (q - 2 * j).choose ((q - 2 * j) / 2))
    let m := q.factorial ^ 4
    ∃ (r : Nat) (F : Fin r → Finset (Finset (Fin (2 * q) × Fin (2 * q)))),
      r + 2 * m * A = m * K ∧
      (∀ i : Fin r, isPiece (boardQ q) (F i)) ∧
      (∀ X, legalOf (2 * q) X → (Finset.univ.filter (fun i : Fin r => X ∈ F i)).card = m) := by
  intro A K m
  let h := q / 2
  have hh3 : 3 ≤ h := by omega
  let W : Nat → Nat := fun j => q.choose (2 * j) * (q - 2 * j).choose ((q - 2 * j) / 2)
  have hW1 : 9 ≤ W 1 := by
    dsimp [W]
    have h1 : 15 ≤ q.choose 2 := by
      calc 15 = (6 : Nat).choose 2 := by norm_num [Nat.choose]
        _ ≤ q.choose 2 := Nat.choose_le_choose 2 hq6
    have h2 : 1 ≤ (q - 2).choose ((q - 2) / 2) :=
      Nat.choose_pos (Nat.div_le_self _ _)
    nlinarith
  have hW3 : 1 ≤ W 3 := by
    dsimp [W]
    have h1 : 1 ≤ q.choose 6 := Nat.choose_pos hq6
    have h2 : 1 ≤ (q - 6).choose ((q - 6) / 2) :=
      Nat.choose_pos (Nat.div_le_self _ _)
    nlinarith
  let W' : Nat → Nat := fun j =>
    if j = 1 then W 1 - 9
    else if j = 2 then W 2 + 6
    else if j = 3 then W 3 - 1
    else W j
  have hsum_W' : (Finset.range (h + 1)).sum W' + 4 = (Finset.range (h + 1)).sum W := by
    have h1 : ∀ j : Nat,
        W' j + (if j = 1 then 9 else 0) + (if j = 3 then 1 else 0) =
        W j + (if j = 2 then 6 else 0) := by
      intro j
      dsimp [W']
      by_cases hj1 : j = 1
      · subst hj1; simp; omega
      · by_cases hj2 : j = 2
        · subst hj2; simp
        · by_cases hj3 : j = 3
          · subst hj3; simp; omega
          · simp [hj1, hj2, hj3]
    have hsum := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (h + 1)) => h1 j)
    simp only [Finset.sum_add_distrib] at hsum
    have hi1 : (Finset.range (h + 1)).sum (fun j => if j = 1 then 9 else 0) = 9 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
    have hi2 : (Finset.range (h + 1)).sum (fun j => if j = 2 then 6 else 0) = 6 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
    have hi3 : (Finset.range (h + 1)).sum (fun j => if j = 3 then 1 else 0) = 1 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
    rw [hi1, hi2, hi3] at hsum
    change (Finset.range (h + 1)).sum (fun j => W' j) + 4 = (Finset.range (h + 1)).sum (fun j => W j)
    omega
  let S_orb : Nat := (Finset.range (h + 1)).sum W' + 2
  let Proto := (Σ j : Fin (h + 1), Fin (W' j.val)) ⊕ Bool
  have hProto_card : Fintype.card Proto = S_orb := by
    dsimp only [Proto, S_orb]
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_bool]
    simp only [Fintype.card_fin]
    congr 1
    rw [Fin.sum_univ_eq_sum_range W' (h + 1)]
  let baseS : Proto → Finset (Fin q → Bool)
    | Sum.inl ⟨j, _⟩ => cubeQ q j.val
    | Sum.inr false => pairChain q (h - 3) h
    | Sum.inr true => pairChain q h (h + 3)
  have hbase_piece : ∀ p : Proto, isPiece (boardQ q) (pieceOf q (baseS p)) := by
    rintro (⟨j, _⟩ | b)
    · exact isPiece_cubeQ q j.val
    · cases b
      · exact isPiece_pairChain q (h - 3) h (by omega)
      · exact isPiece_pairChain q h (h + 3) (by omega)
  let r := m * (A * S_orb)
  have hcard_idx : Fintype.card (SymQ q × Fin A × Proto) = r := by
    simp only [r, m, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, hProto_card]
    ring
  let eIdx : Fin r ≃ SymQ q × Fin A × Proto := (Fintype.equivFinOfCardEq hcard_idx).symm
  refine ⟨r, fun i => actPiece q (eIdx i).1 (pieceOf q (baseS (eIdx i).2.2)), ?_, ?_, ?_⟩
  · have hK : K = A * (S_orb + 2) := by
      dsimp only [K, S_orb]
      congr 1
      change (Finset.range (h + 1)).sum W = (Finset.range (h + 1)).sum W' + 2 + 2
      omega
    rw [hK]
    dsimp only [r]
    ring
  · intro i
    exact isPiece_actPiece q (eIdx i).1 _ (hbase_piece (eIdx i).2.2)
  · intro X hX
    rcases hX with ⟨σ, hσ⟩
    have hXeq : X = graphOf σ := eq_graphOf_of_legal hσ
    subst hXeq
    have hreidx :
        (Finset.univ.filter (fun i : Fin r =>
          graphOf σ ∈ actPiece q (eIdx i).1 (pieceOf q (baseS (eIdx i).2.2)))).card =
        A * ∑ p : Proto,
          (Finset.univ.filter (fun g : SymQ q =>
            graphOf σ ∈ actPiece q g (pieceOf q (baseS p)))).card := by
      rw [Finset.card_filter]
      have h1 : (∑ i : Fin r,
            if graphOf σ ∈ actPiece q (eIdx i).1 (pieceOf q (baseS (eIdx i).2.2)) then 1 else 0) =
          ∑ x : SymQ q × Fin A × Proto,
            if graphOf σ ∈ actPiece q x.1 (pieceOf q (baseS x.2.2)) then 1 else 0 :=
        Equiv.sum_comp eIdx
          (fun x : SymQ q × Fin A × Proto =>
            if graphOf σ ∈ actPiece q x.1 (pieceOf q (baseS x.2.2)) then 1 else 0)
      rw [h1, Fintype.sum_prod_type]
      have h2 : ∀ g : SymQ q,
          (∑ y : Fin A × Proto, if graphOf σ ∈ actPiece q g (pieceOf q (baseS y.2)) then 1 else 0) =
          A * ∑ p : Proto, if graphOf σ ∈ actPiece q g (pieceOf q (baseS p)) then 1 else 0 := by
        intro g
        rw [Fintype.sum_prod_type]
        change ∑ _a : Fin A, (∑ p : Proto, if graphOf σ ∈ actPiece q g (pieceOf q (baseS p)) then 1 else 0) = _
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun g _ => h2 g), ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.card_filter]
    rw [hreidx]
    let d := defect q σ
    have hd : d ≤ q := defect_le q σ
    let stab := (d.factorial * (q - d).factorial) ^ 2
    have horb : ∀ p : Proto,
        (Finset.univ.filter (fun g : SymQ q =>
          graphOf σ ∈ actPiece q g (pieceOf q (baseS p)))).card =
        ((baseS p).filter (fun u => weightQ q u = d)).card * stab :=
      fun p => orbit_hits_pieceOf q (baseS p) σ
    rw [Finset.sum_congr rfl (fun p _ => horb p), ← Finset.sum_mul]
    have hsum_proto :
        (∑ p : Proto, ((baseS p).filter (fun u => weightQ q u = d)).card) = (q.choose d) ^ 2 := by
      dsimp only [Proto]
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_bool]
      have hsig :
          (∑ j : Fin (h + 1), ∑ _t : Fin (W' j.val),
            ((baseS (Sum.inl ⟨j, _t⟩)).filter (fun u => weightQ q u = d)).card) =
          (Finset.range (h + 1)).sum (fun j =>
            W' j * (if h - j ≤ d ∧ d ≤ h + j then (2 * j).choose (d - (h - j)) else 0)) := by
        rw [← Fin.sum_univ_eq_sum_range _ (h + 1)]
        refine Finset.sum_congr rfl ?_
        intro j _
        dsimp only [baseS]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          profile_cubeQ q j.val d heven (by omega)]
      rw [hsig]
      dsimp only [baseS]
      rw [profile_pairChain q (h - 3) h d (by omega) (by omega),
          profile_pairChain q h (h + 3) d (by omega) (by omega)]
      let pC : Nat → Nat := fun j =>
        if h - j ≤ d ∧ d ≤ h + j then (2 * j).choose (d - (h - j)) else 0
      have hpoint : ∀ j : Nat,
          W' j * pC j + (if j = 1 then 9 * pC 1 else 0) + (if j = 3 then pC 3 else 0) =
          W j * pC j + (if j = 2 then 6 * pC 2 else 0) := by
        intro j
        dsimp [W']
        by_cases hj1 : j = 1
        · subst hj1; simp only [↓reduceIte, OfNat.one_ne_ofNat, add_zero]
          have : (W 1 - 9) * pC 1 + 9 * pC 1 = (W 1 - 9 + 9) * pC 1 := by ring
          rw [this, Nat.sub_add_cancel hW1]
        · by_cases hj2 : j = 2
          · subst hj2; simp only [hj1, ↓reduceIte, add_zero]
            have h23 : (2 : Nat) ≠ 3 := by decide
            simp only [h23, ↓reduceIte, add_zero]
            ring
          · by_cases hj3 : j = 3
            · subst hj3; simp only [hj1, hj2, ↓reduceIte, add_zero]
              have : (W 3 - 1) * pC 3 + pC 3 = (W 3 - 1 + 1) * pC 3 := by ring
              rw [this, Nat.sub_add_cancel hW3]
            · simp [hj1, hj2, hj3]
      have hsum_pt := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (h + 1)) => hpoint j)
      simp only [Finset.sum_add_distrib] at hsum_pt
      have hi1 : (Finset.range (h + 1)).sum (fun j => if j = 1 then 9 * pC 1 else 0) = 9 * pC 1 := by
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
      have hi2 : (Finset.range (h + 1)).sum (fun j => if j = 2 then 6 * pC 2 else 0) = 6 * pC 2 := by
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
      have hi3 : (Finset.range (h + 1)).sum (fun j => if j = 3 then pC 3 else 0) = pC 3 := by
        rw [Finset.sum_ite_eq']; simp only [Finset.mem_range]; split_ifs <;> omega
      rw [hi1, hi2, hi3] at hsum_pt
      have hexch : 6 * pC 2 + ((if h - 3 = d then 1 else 0) + (if h = d then 1 else 0)) +
          ((if h = d then 1 else 0) + (if h + 3 = d then 1 else 0)) =
          pC 3 + 9 * pC 1 := exchange_profile_eq q d hq6 heven
      have hWsum' : (Finset.range (h + 1)).sum (fun j => W j * pC j) = (q.choose d) ^ 2 :=
        sum_W_prof q d heven hd
      change (Finset.range (h + 1)).sum (fun j => W' j * pC j) +
        (((if h = d then 1 else 0) + (if h + 3 = d then 1 else 0)) +
         ((if h - 3 = d then 1 else 0) + (if h = d then 1 else 0))) = (q.choose d) ^ 2
      linarith
    rw [hsum_proto]
    have hch := Nat.choose_mul_factorial_mul_factorial hd
    have hsq : (q.choose d) ^ 2 * stab = q.factorial ^ 2 := by
      dsimp only [stab]
      calc (q.choose d) ^ 2 * (d.factorial * (q - d).factorial) ^ 2
          = (q.choose d * d.factorial * (q - d).factorial) ^ 2 := by ring
        _ = q.factorial ^ 2 := by rw [hch]
    dsimp only [A, m]
    calc q.factorial ^ 2 * ((q.choose d) ^ 2 * stab)
        = q.factorial ^ 2 * q.factorial ^ 2 := by rw [hsq]
      _ = q.factorial ^ 4 := by ring

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ q : Nat, 6 ≤ q → q % 2 = 0 →
      let V := Fin (2*q)
      let Cell := V × V
      let P := Finset.univ.filter (fun e : Cell => (e.1.val < q ↔ e.2.val < q))
      let legal := fun (X : Finset Cell) =>
        ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
      let piece := fun (F : Finset (Finset Cell)) =>
        F.Nonempty ∧ (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
          (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
          (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
      let A := q.factorial^2
      let K := A * (Finset.range (q/2+1)).sum (fun j =>
        q.choose (2*j) * (q-2*j).choose ((q-2*j)/2))
      let m := q.factorial^4
      ∃ (r : Nat) (F : Fin r → Finset (Finset Cell)),
        r + 2*m*A = m*K ∧ (∀ i, piece (F i)) ∧
        ∀ X, legal X → (Finset.univ.filter (fun i => X ∈ F i)).card = m := by
  intro q hq6 heven V Cell P legal piece A K m
  rcases exists_saved_cover q hq6 heven with ⟨r, F, hr, hFpiece, hFcnt⟩
  refine ⟨r, F, hr, ?_, ?_⟩
  · intro i
    rcases hFpiece i with ⟨hne, hleg, hcl⟩
    refine ⟨hne, hleg, fun X hX Y hY => ?_⟩
    rcases hcl X hX Y hY with ⟨hJ, hM⟩
    constructor
    · exact (iff_of_eq (congrArg (· ∈ F i) (by ext e; simp [joinP, boardQ, P]))).mpr hJ
    · exact (iff_of_eq (congrArg (· ∈ F i) (by ext e; simp [meetP, boardQ, P]))).mpr hM
  · intro X hX
    have hfilt : @Finset.filter (Fin r) (fun i => X ∈ F i) (fun _ => Classical.propDecidable _)
        Finset.univ = Finset.univ.filter (fun i : Fin r => X ∈ F i) := by
      ext i; simp
    simpa [hfilt] using hFcnt X hX

end PEqualNP.Outside.L_pcx_515_aux

theorem PEqualNP.Outside.L_pcx_515 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat, 6 ≤ q → q % 2 = 0 →
  let V := Fin (2*q)
  let Cell := V × V
  let P := Finset.univ.filter (fun e : Cell => (e.1.val < q ↔ e.2.val < q))
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  let piece := fun (F : Finset (Finset Cell)) =>
    F.Nonempty ∧ (∀ X ∈ F, legal X) ∧ ∀ X ∈ F, ∀ Y ∈ F,
      (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F ∧
      (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F
  let A := q.factorial^2
  let K := A * (Finset.range (q/2+1)).sum (fun j =>
    q.choose (2*j) * (q-2*j).choose ((q-2*j)/2))
  let m := q.factorial^4
  ∃ (r : Nat) (F : Fin r → Finset (Finset Cell)),
    r + 2*m*A = m*K ∧ (∀ i, piece (F i)) ∧
    ∀ X, legal X → (Finset.univ.filter (fun i => X ∈ F i)).card = m := by
  exact PEqualNP.Outside.L_pcx_515_aux.main
