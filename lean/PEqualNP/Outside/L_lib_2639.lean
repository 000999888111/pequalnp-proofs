import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2639

open Finset

variable {K : Type} [Field K] {h : Nat} [DecidableEq (Fin h)]

noncomputable def G (C : Matrix (Fin h) (Fin h) K) (A S : Finset (Fin h)) :
    Submodule K (Fin h → K) :=
  Submodule.span K ((fun i => C i) '' (A : Set (Fin h)) ∪
    (fun j => Pi.single j (1 : K)) '' (S : Set (Fin h)))

noncomputable def Ph (C : Matrix (Fin h) (Fin h) K) (A S : Finset (Fin h)) : Nat :=
  Module.finrank K (G C A S)

lemma G_mono (C : Matrix (Fin h) (Fin h) K) {A A' S S' : Finset (Fin h)}
    (hA : A ⊆ A') (hS : S ⊆ S') : G C A S ≤ G C A' S' :=
  Submodule.span_mono (Set.union_subset_union (Set.image_mono (Finset.coe_subset.mpr hA))
    (Set.image_mono (Finset.coe_subset.mpr hS)))

lemma Ph_mono (C : Matrix (Fin h) (Fin h) K) {A A' S S' : Finset (Fin h)}
    (hA : A ⊆ A') (hS : S ⊆ S') : Ph C A S ≤ Ph C A' S' :=
  Submodule.finrank_mono (G_mono C hA hS)

lemma G_union_le (C : Matrix (Fin h) (Fin h) K) (A A' S S' : Finset (Fin h)) :
    G C (A ∪ A') (S ∪ S') ≤ G C A S ⊔ G C A' S' := by
  unfold G
  rw [Submodule.span_le]
  rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with hi | hi
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inl ⟨i, Finset.mem_coe.mpr hi, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨i, Finset.mem_coe.mpr hi, rfl⟩))
  · rcases Finset.mem_union.mp (Finset.mem_coe.mp hj) with hj | hj
    · exact Submodule.mem_sup_left (Submodule.subset_span (Or.inr ⟨j, Finset.mem_coe.mpr hj, rfl⟩))
    · exact Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨j, Finset.mem_coe.mpr hj, rfl⟩))

lemma submod (C : Matrix (Fin h) (Fin h) K) (A A' S S' : Finset (Fin h)) :
    Ph C (A ∩ A') (S ∩ S') + Ph C (A ∪ A') (S ∪ S') ≤ Ph C A S + Ph C A' S' := by
  have e := Submodule.finrank_sup_add_finrank_inf_eq (G C A S) (G C A' S')
  have h1 : Ph C (A ∪ A') (S ∪ S') ≤ Module.finrank K ↥(G C A S ⊔ G C A' S') :=
    Submodule.finrank_mono (G_union_le C A A' S S')
  have h2 : Ph C (A ∩ A') (S ∩ S') ≤ Module.finrank K ↥(G C A S ⊓ G C A' S') :=
    Submodule.finrank_mono (le_inf (G_mono C Finset.inter_subset_left Finset.inter_subset_left)
      (G_mono C Finset.inter_subset_right Finset.inter_subset_right))
  unfold Ph at *
  omega

lemma G_small (C : Matrix (Fin h) (Fin h) K) (B B' : Finset (Fin h)) :
    Ph C B B' ≤ B.card + B'.card := by
  classical
  have e : ((fun i => C i) '' (B : Set (Fin h)) ∪
      (fun j => Pi.single j (1 : K)) '' (B' : Set (Fin h))) =
      ((B.image (fun i => C i) ∪ B'.image (fun j => Pi.single j (1 : K)) :
        Finset (Fin h → K)) : Set (Fin h → K)) := by
    simp
  unfold Ph G
  rw [e]
  refine (finrank_span_finset_le_card _).trans ?_
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

lemma add_rows (C : Matrix (Fin h) (Fin h) K) (A S B B' : Finset (Fin h)) :
    Ph C (A ∪ B) (S ∪ B') ≤ Ph C A S + B.card + B'.card := by
  have h1 : Ph C (A ∪ B) (S ∪ B') ≤ Module.finrank K ↥(G C A S ⊔ G C B B') :=
    Submodule.finrank_mono (G_union_le C A B S B')
  have h2 := Submodule.finrank_add_le_finrank_add_finrank (G C A S) (G C B B')
  have h3 := G_small C B B'
  unfold Ph at *
  omega

lemma gl {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V] [FiniteDimensional K V'] (f : V →ₗ[K] V') (W : Submodule K V) :
    Module.finrank K ↥(W ⊔ LinearMap.ker f) =
      Module.finrank K ↥(W.map f) + Module.finrank K ↥(LinearMap.ker f) := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (W ⊔ LinearMap.ker f))
  have r : LinearMap.range (f.domRestrict (W ⊔ LinearMap.ker f)) = W.map f := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact sup_le (Submodule.le_comap_map _ _) (LinearMap.ker_le_comap f)
    · exact Submodule.map_mono le_sup_left
  have kk : Module.finrank K ↥(LinearMap.ker (f.domRestrict (W ⊔ LinearMap.ker f))) =
      Module.finrank K ↥(LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe (le_sup_right : LinearMap.ker f ≤ W ⊔ LinearMap.ker f)).finrank_eq
  rw [r, kk] at e
  exact e.symm

lemma link (C : Matrix (Fin h) (Fin h) K) (I J : Finset (Fin h)) :
    (C.submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)).rank + Jᶜ.card = Ph C I Jᶜ := by
  let f : (Fin h → K) →ₗ[K] (↥J → K) := LinearMap.funLeft K K (fun j : ↥J => j.val)
  have hker : LinearMap.ker f =
      Submodule.span K ((fun j => Pi.single j (1 : K)) '' ((Jᶜ : Finset (Fin h)) : Set (Fin h))) := by
    apply le_antisymm
    · intro v hv
      have hv' : ∀ j ∈ J, v j = 0 := fun j hj => congrFun (LinearMap.mem_ker.mp hv) ⟨j, hj⟩
      have e : v = ∑ j, v j • (Pi.single j (1 : K) : Fin h → K) := by
        funext x
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      by_cases hj : j ∈ J
      · rw [hv' j hj, zero_smul]; exact zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, by simpa using hj, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hj' : j ∉ J := by simpa using hj
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext x
      have : (x : Fin h) ≠ j := fun e => hj' (e ▸ x.2)
      simp [f, LinearMap.funLeft_apply, this]
  have hsurj : Function.Surjective f :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have hk : Module.finrank K ↥(LinearMap.ker f) = Jᶜ.card := by
    have e := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin] at e
    have c := Finset.card_add_card_compl J
    rw [Fintype.card_fin] at c
    omega
  have hr : (C.submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)).rank =
      Module.finrank K ↥((Submodule.span K ((fun i => C i) '' (I : Set (Fin h)))).map f) := by
    have hs : Set.range (C.submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)).row =
        f '' ((fun i => C i) '' (I : Set (Fin h))) := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨C i.val, ⟨i.val, i.2, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
    rw [Matrix.rank_eq_finrank_span_row, Submodule.map_span, hs]
  have hG : G C I Jᶜ = Submodule.span K ((fun i => C i) '' (I : Set (Fin h))) ⊔ LinearMap.ker f := by
    unfold G
    rw [Submodule.span_union, hker]
  unfold Ph
  rw [hG, gl, hr, hk]

lemma main (C : Matrix (Fin h) (Fin h) K) (k : Nat) : ∀ n : Nat, ∀ R U : Finset (Fin h),
    R ⊆ U → (U \ R).card = n →
    (∀ X : Finset (Fin h), X ⊆ U \ R →
      R.card + h + X.card ≤ Ph C (R ∪ X) (Uᶜ ∪ X) + k + U.card) →
    ∃ T : Finset (Fin h), R ⊆ T ∧ T ⊆ U ∧ h ≤ Ph C T Tᶜ + k := by
  intro n
  induction n with
  | zero =>
    intro R U hRU hn hc
    have hUR : U ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hn)
    have hU : U = R := Finset.Subset.antisymm hUR hRU
    subst hU
    have := hc ∅ (Finset.empty_subset _)
    simp only [Finset.union_empty, Finset.card_empty] at this
    exact ⟨U, Finset.Subset.refl _, Finset.Subset.refl _, by omega⟩
  | succ n ih =>
    intro R U hRU hn hc
    obtain ⟨i, hi⟩ : (U \ R).Nonempty := Finset.card_pos.mp (by omega)
    have hiU : i ∈ U := (Finset.mem_sdiff.mp hi).1
    have hiR : i ∉ R := (Finset.mem_sdiff.mp hi).2
    have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨i, hiU⟩
    by_cases hA : ∀ X : Finset (Fin h), X ⊆ U \ insert i R →
        (insert i R).card + h + X.card ≤ Ph C (insert i R ∪ X) (Uᶜ ∪ X) + k + U.card
    · have hc1 : (U \ insert i R).card = n := by
        have : U \ insert i R = (U \ R).erase i := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem hi, hn]; rfl
      obtain ⟨T, h1, h2, h3⟩ := ih (insert i R) U (Finset.insert_subset hiU hRU) hc1 hA
      exact ⟨T, (Finset.subset_insert i R).trans h1, h2, h3⟩
    by_cases hB : ∀ X : Finset (Fin h), X ⊆ (U.erase i) \ R →
        R.card + h + X.card ≤ Ph C (R ∪ X) ((U.erase i)ᶜ ∪ X) + k + (U.erase i).card
    · have hc1 : ((U.erase i) \ R).card = n := by
        have : (U.erase i) \ R = (U \ R).erase i := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [this, Finset.card_erase_of_mem hi, hn]; rfl
      obtain ⟨T, h1, h2, h3⟩ := ih R (U.erase i)
        (Finset.subset_erase.mpr ⟨hRU, hiR⟩) hc1 hB
      exact ⟨T, h1, h2.trans (Finset.erase_subset _ _), h3⟩
    exfalso
    simp only [not_forall] at hA hB
    obtain ⟨X1, hX1, hf1⟩ := hA
    obtain ⟨X2, hX2, hf2⟩ := hB
    have a1 : ∀ x ∈ X1, x ∈ U ∧ x ≠ i ∧ x ∉ R := fun x hx => by
      have := hX1 hx
      simp only [Finset.mem_sdiff, Finset.mem_insert] at this; tauto
    have a2 : ∀ x ∈ X2, x ∈ U ∧ x ≠ i ∧ x ∉ R := fun x hx => by
      have := hX2 hx
      simp only [Finset.mem_sdiff, Finset.mem_erase] at this; tauto
    have s := submod C (insert i R ∪ X1) (R ∪ X2) (Uᶜ ∪ X1) ((U.erase i)ᶜ ∪ X2)
    have c1 := hc (X1 ∩ X2) (fun x hx => by
      have := a1 x (Finset.mem_inter.mp hx).1
      simp only [Finset.mem_sdiff]; tauto)
    have c2 := hc (insert i (X1 ∪ X2)) (fun x hx => by
      have := a1 x; have := a2 x
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      simp only [Finset.mem_sdiff]
      rcases hx with rfl | hx
      · exact ⟨hiU, hiR⟩
      · tauto)
    have m1 : Ph C (R ∪ X1 ∩ X2) (Uᶜ ∪ X1 ∩ X2) ≤
        Ph C ((insert i R ∪ X1) ∩ (R ∪ X2)) ((Uᶜ ∪ X1) ∩ ((U.erase i)ᶜ ∪ X2)) := by
      apply Ph_mono
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert] at hx ⊢; tauto
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, Finset.mem_erase] at hx ⊢
        tauto
    have m2 : Ph C (R ∪ insert i (X1 ∪ X2)) (Uᶜ ∪ insert i (X1 ∪ X2)) ≤
        Ph C ((insert i R ∪ X1) ∪ (R ∪ X2)) ((Uᶜ ∪ X1) ∪ ((U.erase i)ᶜ ∪ X2)) := by
      apply Ph_mono
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_compl, Finset.mem_erase] at hx ⊢
        tauto
    have k1 : (insert i R).card = R.card + 1 := Finset.card_insert_of_notMem hiR
    have k2 : (U.erase i).card = U.card - 1 := Finset.card_erase_of_mem hiU
    have k3 : (insert i (X1 ∪ X2)).card = (X1 ∪ X2).card + 1 :=
      Finset.card_insert_of_notMem (fun hx => by
        rcases Finset.mem_union.mp hx with hx | hx
        · exact (a1 i hx).2.1 rfl
        · exact (a2 i hx).2.1 rfl)
    have k4 := Finset.card_union_add_card_inter X1 X2
    omega

lemma full (C : Matrix (Fin h) (Fin h) K) (R U : Finset (Fin h)) (hRU : R ⊆ U) (k : Nat) :
    (∃ T : Finset (Fin h), R ⊆ T ∧ T ⊆ U ∧
      T.card ≤ (C.submatrix (fun i : ↥T => i.val) (fun j : ↥T => j.val)).rank + k) ↔
    ∀ X : Finset (Fin h), X ⊆ U \ R →
      R.card ≤ (C.submatrix (fun i : ↥(R ∪ X) => i.val) (fun j : ↥(U \ X) => j.val)).rank + k := by
  constructor
  · rintro ⟨T, hRT, hTU, hT⟩ X hX
    have aX : ∀ x ∈ X, x ∈ U ∧ x ∉ R := fun x hx => by
      have := hX hx
      simp only [Finset.mem_sdiff] at this; exact this
    have l1 := link C T T
    have l2 := link C (R ∪ X) (U \ X)
    have m : Ph C T Tᶜ ≤ Ph C ((R ∪ X) ∪ (T \ (R ∪ X))) ((U \ X)ᶜ ∪ ((U \ T) \ X)) := by
      apply Ph_mono
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      · intro x hx
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at hx ⊢; tauto
    have ar := add_rows C (R ∪ X) (U \ X)ᶜ (T \ (R ∪ X)) ((U \ T) \ X)
    have d1 : Disjoint R X := Finset.disjoint_left.mpr (fun x hx hx' => (aX x hx').2 hx)
    have d2 : Disjoint (R ∪ X) (T \ (R ∪ X)) := Finset.disjoint_sdiff
    have d3 : Disjoint ((R ∪ X) ∪ (T \ (R ∪ X))) ((U \ T) \ X) :=
      Finset.disjoint_left.mpr (fun x hx hx' => by
        simp only [Finset.mem_union, Finset.mem_sdiff] at hx hx'
        have := @hRT x
        tauto)
    have cc : ((R ∪ X) ∪ (T \ (R ∪ X)) ∪ ((U \ T) \ X)).card ≤ U.card :=
      Finset.card_le_card (fun x hx => by
        simp only [Finset.mem_union, Finset.mem_sdiff] at hx
        have := @hRT x; have := @hTU x; have := aX x
        tauto)
    rw [Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
      Finset.card_union_of_disjoint d1] at cc
    have e1 := Finset.card_add_card_compl T
    have e2 := Finset.card_add_card_compl (U \ X)
    have e3 := Finset.card_sdiff_add_card_eq_card (fun x hx => (aX x hx).1 : X ⊆ U)
    rw [Fintype.card_fin] at e1 e2
    omega
  · intro hc
    obtain ⟨T, h1, h2, h3⟩ := main C k _ R U hRU rfl (fun X hX => by
      have aX : ∀ x ∈ X, x ∈ U ∧ x ∉ R := fun x hx => by
        have := hX hx
        simp only [Finset.mem_sdiff] at this; exact this
      have l2 := link C (R ∪ X) (U \ X)
      have m : Ph C (R ∪ X) (U \ X)ᶜ ≤ Ph C (R ∪ X) (Uᶜ ∪ X) :=
        Ph_mono C (Finset.Subset.refl _) (fun x hx => by
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at hx ⊢; tauto)
      have e2 := Finset.card_add_card_compl (U \ X)
      have e3 := Finset.card_sdiff_add_card_eq_card (fun x hx => (aX x hx).1 : X ⊆ U)
      rw [Fintype.card_fin] at e2
      have := hc X hX
      omega)
    refine ⟨T, h1, h2, ?_⟩
    have l1 := link C T T
    have e1 := Finset.card_add_card_compl T
    rw [Fintype.card_fin] at e1
    omega

end PEqualNP.Outside.L_lib_2639

theorem PEqualNP.Outside.L_lib_2639 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (K : Type) [Field K] (h : Nat) (C : Matrix (Fin h) (Fin h) K),
  let rk := fun (I J : Finset (Fin h)) =>
    (C.submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)).rank
  ∀ (R U : Finset (Fin h)), R ⊆ U → ∀ k : Nat,
    (∃ T : Finset (Fin h), R ⊆ T ∧ T ⊆ U ∧ T.card ≤ rk T T + k) ↔
    ∀ X : Finset (Fin h), X ⊆ U \ R → R.card ≤ rk (R ∪ X) (U \ X) + k) := by
  intro K _ h C rk R U hRU k
  exact @PEqualNP.Outside.L_lib_2639.full K _ h (fun a b => Classical.propDecidable (a = b)) C R U hRU k
