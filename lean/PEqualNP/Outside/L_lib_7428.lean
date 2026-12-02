import Mathlib
import PEqualNP.Defs

-- Namespace C243 and the lemma clb243 are the merged L_clb_243 proof by Martin Dallinger (PR 142176),
-- copied unchanged up to names (credit to its author). The lemma clb245 is our merged L_clb_245 proof.

namespace PEqualNP.Outside.L_lib_7428

section S245


open Finset

variable {F : Type} [Field F]

/-- kernel of restriction to the coordinates in C -/
abbrev KC {β : Type} (C : Finset β) : Submodule F (β → F) :=
  LinearMap.ker (LinearMap.funLeft F F (fun v : C => v.val))

theorem mem_KC {β : Type} (C : Finset β) (w : β → F) :
    w ∈ (KC C : Submodule F (β → F)) ↔ ∀ c ∈ C, w c = 0 := by
  simp only [KC, LinearMap.mem_ker, funext_iff, LinearMap.funLeft_apply, Pi.zero_apply]
  constructor
  · intro h c hc; exact h ⟨c, hc⟩
  · intro h c; exact h c.1 c.2

theorem finrank_map_add {V W : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] (π : V →ₗ[F] W) (U : Submodule F V) :
    Module.finrank F (U.map π) + Module.finrank F (LinearMap.ker π)
      = Module.finrank F (U ⊔ LinearMap.ker π : Submodule F V) := by
  set P := U ⊔ LinearMap.ker π
  have h1 := LinearMap.finrank_range_add_finrank_ker (π.domRestrict P)
  rw [LinearMap.range_domRestrict] at h1
  have hm : P.map π = U.map π := by
    simp only [P, Submodule.map_sup]
    apply sup_eq_left.2
    refine Submodule.map_le_iff_le_comap.2 (fun x hx => ?_)
    rw [Submodule.mem_comap, LinearMap.mem_ker.1 hx]
    exact Submodule.zero_mem _
  rw [hm] at h1
  have hk : LinearMap.ker (π.domRestrict P) = (LinearMap.ker π).comap P.subtype := by
    ext x; simp
  rw [hk, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe le_sup_right)] at h1
  rw [h1]

theorem rank_sub_eq {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (R : Finset α) (C : Finset β) :
    (M.submatrix (fun u : R => u.val) (fun v : C => v.val)).rank + Module.finrank F (KC C : Submodule F (β → F))
      = Module.finrank F (Submodule.span F (M '' (R : Set α)) ⊔ KC C : Submodule F (β → F)) := by
  rw [← finrank_map_add, Matrix.rank_eq_finrank_span_row, Submodule.map_span]
  have hs : Set.range (M.submatrix (fun u : R => u.val) (fun v : C => v.val)).row
      = (LinearMap.funLeft F F (fun v : C => v.val)) '' (M '' (R : Set α)) := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨M u.1, ⟨u.1, u.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  rw [hs]

theorem KC_inter_le {β : Type} [DecidableEq β] (C1 C2 : Finset β) :
    (KC (C1 ∩ C2) : Submodule F (β → F)) ≤ KC C1 ⊔ KC C2 := by
  intro w hw
  rw [mem_KC] at hw
  have : w = (fun b => if b ∈ C1 then 0 else w b) + (fun b => if b ∈ C1 then w b else 0) := by
    funext b; by_cases h : b ∈ C1 <;> simp [h]
  rw [this]
  apply Submodule.add_mem_sup
  · rw [mem_KC]; intro c hc; simp [hc]
  · rw [mem_KC]; intro c hc
    by_cases h : c ∈ C1
    · simp [h, hw c (Finset.mem_inter.2 ⟨h, hc⟩)]
    · simp [h]

theorem KC_anti {β : Type} {C D : Finset β} (h : C ⊆ D) :
    (KC D : Submodule F (β → F)) ≤ KC C := by
  intro w hw; rw [mem_KC] at hw ⊢; exact fun c hc => hw c (h hc)

theorem KC_inf_le {β : Type} [DecidableEq β] (C1 C2 : Finset β) :
    (KC C1 ⊓ KC C2 : Submodule F (β → F)) ≤ KC (C1 ∪ C2) := by
  intro w hw
  rw [Submodule.mem_inf, mem_KC, mem_KC] at hw
  rw [mem_KC]; intro c hc
  rcases Finset.mem_union.1 hc with h | h
  · exact hw.1 c h
  · exact hw.2 c h

theorem cut_sub {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (R1 R2 : Finset α) (C1 C2 : Finset β) :
    (M.submatrix (fun u : ↥(R1 ∪ R2) => u.val) (fun v : ↥(C1 ∩ C2) => v.val)).rank
      + (M.submatrix (fun u : ↥(R1 ∩ R2) => u.val) (fun v : ↥(C1 ∪ C2) => v.val)).rank
      ≤ (M.submatrix (fun u : ↥R1 => u.val) (fun v : ↥C1 => v.val)).rank
      + (M.submatrix (fun u : ↥R2 => u.val) (fun v : ↥C2 => v.val)).rank := by
  set W : Finset α → Submodule F (β → F) := fun R => Submodule.span F (M '' (R : Set α)) with hW
  have Wmono : ∀ {R R' : Finset α}, R ⊆ R' → W R ≤ W R' := by
    intro R R' h
    exact Submodule.span_mono (Set.image_mono (by exact_mod_cast h))
  have Wun : W (R1 ∪ R2) ≤ W R1 ⊔ W R2 := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    rcases Finset.mem_union.1 ha with h | h
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨a, h, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, h, rfl⟩)
  set P1 := W R1 ⊔ KC C1
  set P2 := W R2 ⊔ KC C2
  have e1 : _ = Module.finrank F (W (R1 ∪ R2) ⊔ KC (C1 ∩ C2) : Submodule F (β → F)) :=
    rank_sub_eq M (R1 ∪ R2) (C1 ∩ C2)
  have e2 : _ = Module.finrank F (W (R1 ∩ R2) ⊔ KC (C1 ∪ C2) : Submodule F (β → F)) :=
    rank_sub_eq M (R1 ∩ R2) (C1 ∪ C2)
  have e3 : _ = Module.finrank F P1 := rank_sub_eq M R1 C1
  have e4 : _ = Module.finrank F P2 := rank_sub_eq M R2 C2
  have hm := Submodule.finrank_sup_add_finrank_inf_eq P1 P2
  have hk := Submodule.finrank_sup_add_finrank_inf_eq (KC C1 : Submodule F (β → F)) (KC C2)
  have l1 : Module.finrank F (W (R1 ∪ R2) ⊔ KC (C1 ∩ C2) : Submodule F (β → F))
      ≤ Module.finrank F (P1 ⊔ P2 : Submodule F (β → F)) := by
    apply Submodule.finrank_mono
    apply sup_le
    · exact Wun.trans (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
    · exact (KC_inter_le C1 C2).trans
        (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have l2 : Module.finrank F (W (R1 ∩ R2) ⊔ KC (C1 ∪ C2) : Submodule F (β → F))
      ≤ Module.finrank F (P1 ⊓ P2 : Submodule F (β → F)) := by
    apply Submodule.finrank_mono
    apply le_inf
    · exact sup_le ((Wmono Finset.inter_subset_left).trans le_sup_left)
        ((KC_anti Finset.subset_union_left).trans le_sup_right)
    · exact sup_le ((Wmono Finset.inter_subset_right).trans le_sup_left)
        ((KC_anti Finset.subset_union_right).trans le_sup_right)
  have l3 : Module.finrank F (KC C1 ⊔ KC C2 : Submodule F (β → F))
      ≤ Module.finrank F (KC (C1 ∩ C2) : Submodule F (β → F)) :=
    Submodule.finrank_mono (sup_le (KC_anti Finset.inter_subset_left)
      (KC_anti Finset.inter_subset_right))
  have l4 : Module.finrank F (KC C1 ⊓ KC C2 : Submodule F (β → F))
      ≤ Module.finrank F (KC (C1 ∪ C2) : Submodule F (β → F)) :=
    Submodule.finrank_mono (KC_inf_le C1 C2)
  omega


/-- cut rank of a pair of row and column sets -/
noncomputable def cr {α β : Type} (M : Matrix α β F) (R : Finset α) (C : Finset β) : ℕ :=
  (M.submatrix (fun u : ↥R => u.val) (fun v : ↥C => v.val)).rank

theorem cr_sub {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β F) (R1 R2 : Finset α) (C1 C2 : Finset β) :
    cr M (R1 ∪ R2) (C1 ∩ C2) + cr M (R1 ∩ R2) (C1 ∪ C2) ≤ cr M R1 C1 + cr M R2 C2 :=
  cut_sub M R1 R2 C1 C2

theorem shift_ok {α : Type} [DecidableEq α] (U V : Finset α) (hV : V ⊆ U) (f : Finset α → ℤ)
    (sub : ∀ A ⊆ U, ∀ B ⊆ U, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) (h0 : f ∅ = 0) :
    (∀ A ⊆ V, (fun T => f T + f (V \ T) - f V) (V \ A) = (fun T => f T + f (V \ T) - f V) A) ∧
    (∀ A ⊆ V, ∀ B ⊆ V,
      (fun T => f T + f (V \ T) - f V) (A ∩ B) + (fun T => f T + f (V \ T) - f V) (A ∪ B)
        ≤ (fun T => f T + f (V \ T) - f V) A + (fun T => f T + f (V \ T) - f V) B) ∧
    (fun T => f T + f (V \ T) - f V) ∅ = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    simp only
    rw [Finset.sdiff_sdiff_eq_self hA]
    ring
  · intro A hA B hB
    simp only
    have h1 := sub A (hA.trans hV) B (hB.trans hV)
    have h2 := sub (V \ A) (Finset.sdiff_subset.trans hV) (V \ B) (Finset.sdiff_subset.trans hV)
    have e1 : V \ A ∩ (V \ B) = V \ (A ∪ B) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    have e2 : V \ A ∪ (V \ B) = V \ (A ∩ B) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    rw [e1, e2] at h2
    linarith
  · simp [h0]

theorem abstract (n : ℕ) : ∀ {α : Type} [DecidableEq α] (U : Finset α) (c : Fin n → α → Bool),
    (∀ x ∈ U, ∀ y ∈ U, (∀ i, c i x = c i y) → x = y) →
    ∀ f : Finset α → ℤ, (∀ A ⊆ U, f (U \ A) = f A) →
    (∀ A ⊆ U, ∀ B ⊆ U, f (A ∩ B) + f (A ∪ B) ≤ f A + f B) → f ∅ = 0 →
    ∀ S ⊆ U, f S ≤ ∑ i, f (U.filter (fun x => c i x = true)) := by
  induction n with
  | zero =>
    intro α _ U c sep f sym sub h0 S hS
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_cases hE : S = ∅
    · rw [hE, h0]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hE
      have hSU : S = U := by
        apply Finset.Subset.antisymm hS
        intro y hy
        have := sep x (hS hx) y hy (fun i => Fin.elim0 i)
        rw [← this]; exact hx
      rw [hSU, ← sym U (Finset.Subset.refl U), Finset.sdiff_self, h0]
  | succ n ih =>
    intro α _ U c sep f sym sub h0 S hS
    set Y := U.filter (fun x => c (Fin.last n) x = true) with hY
    set Z := U \ Y with hZ
    have hYU : Y ⊆ U := Finset.filter_subset _ _
    have hZU : Z ⊆ U := Finset.sdiff_subset
    obtain ⟨sy1, sy2, sy3⟩ := shift_ok U Y hYU f sub h0
    obtain ⟨sz1, sz2, sz3⟩ := shift_ok U Z hZU f sub h0
    have sepY : ∀ x ∈ Y, ∀ y ∈ Y, (∀ i : Fin n, c i.castSucc x = c i.castSucc y) → x = y := by
      intro x hx y hy h
      rw [hY, Finset.mem_filter] at hx hy
      apply sep x hx.1 y hy.1
      intro j
      induction j using Fin.lastCases with
      | last => rw [hx.2, hy.2]
      | cast i => exact h i
    have sepZ : ∀ x ∈ Z, ∀ y ∈ Z, (∀ i : Fin n, c i.castSucc x = c i.castSucc y) → x = y := by
      intro x hx y hy h
      rw [hZ, hY, Finset.mem_sdiff, Finset.mem_filter] at hx hy
      apply sep x hx.1 y hy.1
      intro j
      induction j using Fin.lastCases with
      | last =>
        have a1 : c (Fin.last n) x = false := by simpa [hx.1] using hx.2
        have a2 : c (Fin.last n) y = false := by simpa [hy.1] using hy.2
        rw [a1, a2]
      | cast i => exact h i
    have iY := ih Y (fun i => c i.castSucc) sepY _ sy1 sy2 sy3 (S ∩ Y) Finset.inter_subset_right
    have iZ := ih Z (fun i => c i.castSucc) sepZ _ sz1 sz2 sz3 (S \ Y)
      (by intro x hx; rw [Finset.mem_sdiff] at hx; exact Finset.mem_sdiff.2 ⟨hS hx.1, hx.2⟩)
    beta_reduce at iY iZ
    have fZ : f Z = f Y := sym Y hYU
    -- part (a)
    have a1 := sub (S ∩ Y) (Finset.inter_subset_right.trans hYU) (S \ Y)
      (Finset.sdiff_subset.trans hS)
    have ea1 : S ∩ Y ∩ (S \ Y) = ∅ := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false]; tauto
    have ea2 : S ∩ Y ∪ (S \ Y) = S := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    rw [ea1, ea2, h0] at a1
    have a2 := sub (Y \ (S ∩ Y)) (Finset.sdiff_subset.trans hYU) (Z \ (S \ Y))
      (Finset.sdiff_subset.trans hZU)
    have ea3 : Y \ (S ∩ Y) ∩ (Z \ (S \ Y)) = ∅ := by
      ext x; simp only [hZ, Finset.mem_sdiff, Finset.mem_inter, Finset.notMem_empty, iff_false]
      tauto
    have ea4 : Y \ (S ∩ Y) ∪ (Z \ (S \ Y)) = U \ S := by
      ext x
      have := @hYU x
      simp only [hZ, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    rw [ea3, ea4, h0, sym S hS] at a2
    -- part (b)
    have hb : ∀ i : Fin n,
        (f (Y.filter (fun x => c i.castSucc x = true))
          + f (Y \ Y.filter (fun x => c i.castSucc x = true)) - f Y)
        + (f (Z.filter (fun x => c i.castSucc x = true))
          + f (Z \ Z.filter (fun x => c i.castSucc x = true)) - f Z)
        ≤ 2 * f (U.filter (fun x => c i.castSucc x = true)) := by
      intro i
      set W := U.filter (fun x => c i.castSucc x = true) with hW
      have hWU : W ⊆ U := Finset.filter_subset _ _
      have b1 := sub W hWU Y hYU
      have b2 := sub W hWU Z hZU
      have s1 := sym (W ∪ Y) (Finset.union_subset hWU hYU)
      have s2 := sym (W ∪ Z) (Finset.union_subset hWU hZU)
      have q1 : W ∩ Y = Y.filter (fun x => c i.castSucc x = true) := by
        ext x; simp only [hW, Finset.mem_filter, Finset.mem_inter]; tauto
      have q2 : W ∩ Z = Z.filter (fun x => c i.castSucc x = true) := by
        ext x; simp only [hW, hZ, Finset.mem_filter, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have q3 : U \ (W ∪ Y) = Z \ Z.filter (fun x => c i.castSucc x = true) := by
        ext x; simp only [hW, hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
      have q4 : U \ (W ∪ Z) = Y \ Y.filter (fun x => c i.castSucc x = true) := by
        ext x
        have := @hYU x
        simp only [hW, hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [q1] at b1
      rw [q2] at b2
      rw [q3] at s1
      rw [q4] at s2
      linarith
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    rw [Fin.sum_univ_castSucc]
    linarith


theorem clb245 : ∀ (F : Type) [Field F] (N : ℕ) (X : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (S : Finset (Fin N → Bool)), S ⊆ X → let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true); lam S + lam (X \ S) ≤ Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i)) := by
  intro F _ N X A S hS lam Xi
  have key : ∀ T ⊆ X, lam T = cr A T (X \ T) := fun T _ => rfl
  let f : Finset (Fin N → Bool) → ℤ := fun T => (lam T : ℤ) + lam (X \ T)
  have dd : ∀ T ⊆ X, X \ (X \ T) = T := fun T hT => Finset.sdiff_sdiff_eq_self hT
  have sym : ∀ T ⊆ X, f (X \ T) = f T := by
    intro T hT
    simp only [f]
    rw [dd T hT]
    ring
  have sub : ∀ P ⊆ X, ∀ Q ⊆ X, f (P ∩ Q) + f (P ∪ Q) ≤ f P + f Q := by
    intro P hP Q hQ
    have h1 := cr_sub A P Q (X \ P) (X \ Q)
    have e1 : X \ P ∩ (X \ Q) = X \ (P ∪ Q) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    have e2 : X \ P ∪ (X \ Q) = X \ (P ∩ Q) := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]; tauto
    rw [e1, e2] at h1
    have h2 := cr_sub A (X \ P) (X \ Q) P Q
    rw [e1, e2] at h2
    have k1 : lam (X \ (P ∩ Q)) = cr A (X \ (P ∩ Q)) (P ∩ Q) := by
      show cr A _ _ = _; rw [dd _ (Finset.inter_subset_left.trans hP)]
    have k2 : lam (X \ (P ∪ Q)) = cr A (X \ (P ∪ Q)) (P ∪ Q) := by
      show cr A _ _ = _; rw [dd _ (Finset.union_subset hP hQ)]
    have k3 : lam (X \ P) = cr A (X \ P) P := by
      show cr A _ _ = _; rw [dd _ hP]
    have k4 : lam (X \ Q) = cr A (X \ Q) Q := by
      show cr A _ _ = _; rw [dd _ hQ]
    have k5 : lam (P ∩ Q) = cr A (P ∩ Q) (X \ (P ∩ Q)) := rfl
    have k6 : lam (P ∪ Q) = cr A (P ∪ Q) (X \ (P ∪ Q)) := rfl
    have k7 : lam P = cr A P (X \ P) := rfl
    have k8 : lam Q = cr A Q (X \ Q) := rfl
    simp only [f]
    rw [k1, k2, k3, k4, k5, k6, k7, k8]
    omega
  have h0 : f ∅ = 0 := by
    have hz : lam ∅ = 0 := by
      show cr A _ _ = 0
      unfold cr
      apply Nat.eq_zero_of_le_zero
      apply (Matrix.rank_le_card_height _).trans
      simp
    have hx : lam X = 0 := by
      show cr A X (X \ X) = 0
      rw [Finset.sdiff_self]
      unfold cr
      apply Nat.eq_zero_of_le_zero
      apply (Matrix.rank_le_card_width _).trans
      simp
    simp only [f, Finset.sdiff_empty]
    rw [hz, hx]
    simp
  have sep : ∀ x ∈ X, ∀ y ∈ X, (∀ i, (fun (i : Fin N) (z : Fin N → Bool) => z i) i x
      = (fun (i : Fin N) (z : Fin N → Bool) => z i) i y) → x = y :=
    fun x _ y _ h => funext h
  have hm := abstract N X (fun (i : Fin N) (z : Fin N → Bool) => z i) sep f sym sub h0 S hS
  simp only [f] at hm
  exact_mod_cast hm

end S245

namespace C243


section Submodularity

variable {α : Type*} {F : Type*} [Field F]

noncomputable def subRank (A : Matrix α α F) (R C : Finset α) : ℕ :=
  Matrix.rank (A.submatrix (fun u : ↥R => u.val) (fun v : ↥C => v.val))

noncomputable def rowSpace (A : Matrix α α F) (R C : Finset α) : Submodule F (↥C → F) :=
  Submodule.span F (Set.range (fun u : ↥R => fun v : ↥C => A u.val v.val))

private lemma subRank_eq_finrank_rowSpace (A : Matrix α α F) (R C : Finset α) :
    subRank A R C = Module.finrank F (rowSpace A R C) := by
  unfold subRank rowSpace
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  have h : LinearMap.range (A.submatrix (fun u : ↥R => u.val) (fun v : ↥C => v.val)).transpose.mulVecLin =
      Submodule.span F (Set.range (fun u : ↥R => fun v : ↥C => A u.val v.val)) := by
    rw [Matrix.range_mulVecLin]
    rfl
  rw [h]

private lemma subRank_transpose (A : Matrix α α F) (R C : Finset α) :
    subRank A R C = subRank A.transpose C R := by
  unfold subRank
  rw [← Matrix.rank_transpose]
  rfl

private lemma rowSpace_mono_left (A : Matrix α α F) {R₁ R₂ : Finset α} (hR : R₁ ⊆ R₂) (C : Finset α) :
    rowSpace A R₁ C ≤ rowSpace A R₂ C := by
  unfold rowSpace
  apply Submodule.span_mono
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  exact ⟨⟨u, hR hu⟩, rfl⟩

private lemma rowSpace_map_restrict (A : Matrix α α F) (R : Finset α) {C₁ C₂ : Finset α} (hC : C₁ ⊆ C₂) :
    (rowSpace A R C₂).map
      (LinearMap.funLeft F F (fun v : ↥C₁ => (⟨v.val, hC v.property⟩ : ↥C₂))) =
      rowSpace A R C₁ := by
  unfold rowSpace
  rw [Submodule.map_span]
  congr 1
  ext f
  simp [Set.mem_image, Set.mem_range, LinearMap.funLeft, Function.comp_def]

private lemma subRank_block_ge (A : Matrix α α F) {R₁ R₂ C₁ C₂ : Finset α}
    (hR : R₁ ⊆ R₂) (hC : C₁ ⊆ C₂) :
    subRank A R₂ C₁ + subRank A R₁ C₂ ≤ subRank A R₂ C₂ + subRank A R₁ C₁ := by
  rw [subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace,
    subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace]
  let res : (↥C₂ → F) →ₗ[F] (↥C₁ → F) :=
    LinearMap.funLeft F F (fun v : ↥C₁ => (⟨v.val, hC v.property⟩ : ↥C₂))
  let W₁ := rowSpace A R₁ C₂
  let W₂ := rowSpace A R₂ C₂
  have hW : W₁ ≤ W₂ := rowSpace_mono_left A hR C₂
  have hmap₁ : W₁.map res = rowSpace A R₁ C₁ := rowSpace_map_restrict A R₁ hC
  have hmap₂ : W₂.map res = rowSpace A R₂ C₁ := rowSpace_map_restrict A R₂ hC
  have h1 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W₁)
  have h2 := LinearMap.finrank_range_add_finrank_ker (res.domRestrict W₂)
  have hr1 : Module.finrank F (LinearMap.range (res.domRestrict W₁)) =
      Module.finrank F (rowSpace A R₁ C₁) := by
    rw [LinearMap.range_domRestrict, hmap₁]
  have hr2 : Module.finrank F (LinearMap.range (res.domRestrict W₂)) =
      Module.finrank F (rowSpace A R₂ C₁) := by
    rw [LinearMap.range_domRestrict, hmap₂]
  have hker : Module.finrank F (LinearMap.ker (res.domRestrict W₁)) ≤
      Module.finrank F (LinearMap.ker (res.domRestrict W₂)) := by
    let inc : LinearMap.ker (res.domRestrict W₁) →ₗ[F] LinearMap.ker (res.domRestrict W₂) :=
      { toFun := fun x => ⟨⟨x.1.1, hW x.1.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective inc := by
      intro x y hxy
      exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  dsimp only [W₁, W₂] at h1 h2 hr1 hr2 hker
  rw [hr1] at h1
  rw [hr2] at h2
  omega

private lemma subRank_row_submod [DecidableEq α] (A : Matrix α α F) (R₁ R₂ C : Finset α) :
    subRank A (R₁ ∪ R₂) C + subRank A (R₁ ∩ R₂) C ≤ subRank A R₁ C + subRank A R₂ C := by
  rw [subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace,
    subRank_eq_finrank_rowSpace, subRank_eq_finrank_rowSpace]
  have hsup : rowSpace A (R₁ ∪ R₂) C = rowSpace A R₁ C ⊔ rowSpace A R₂ C := by
    unfold rowSpace
    rw [← Submodule.span_union]
    congr 1
    ext f
    simp only [Set.mem_range, Set.mem_union, Subtype.exists, Finset.mem_union]
    constructor
    · rintro ⟨u, hu | hu, rfl⟩
      · exact Or.inl ⟨u, hu, rfl⟩
      · exact Or.inr ⟨u, hu, rfl⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · exact ⟨u, Or.inr hu, rfl⟩
  have hinf : rowSpace A (R₁ ∩ R₂) C ≤ rowSpace A R₁ C ⊓ rowSpace A R₂ C :=
    le_inf (rowSpace_mono_left A Finset.inter_subset_left C)
      (rowSpace_mono_left A Finset.inter_subset_right C)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace A R₁ C) (rowSpace A R₂ C)
  have h2 := Submodule.finrank_mono hinf
  rw [hsup]
  omega

private lemma subRank_col_submod [DecidableEq α] (A : Matrix α α F) (R C₁ C₂ : Finset α) :
    subRank A R (C₁ ∪ C₂) + subRank A R (C₁ ∩ C₂) ≤ subRank A R C₁ + subRank A R C₂ := by
  rw [subRank_transpose A R (C₁ ∪ C₂), subRank_transpose A R (C₁ ∩ C₂),
    subRank_transpose A R C₁, subRank_transpose A R C₂]
  exact subRank_row_submod A.transpose C₁ C₂ R

private lemma cutRank_submod [DecidableEq α] (A : Matrix α α F) (X T U : Finset α) :
    subRank A (T ∪ U) (X \ (T ∪ U)) + subRank A (T ∩ U) (X \ (T ∩ U)) ≤
      subRank A T (X \ T) + subRank A U (X \ U) := by
  have h1 := subRank_block_ge A (R₁ := T ∩ U) (R₂ := T) (C₁ := X \ (T ∪ U)) (C₂ := X \ T)
    Finset.inter_subset_left (Finset.sdiff_subset_sdiff (Finset.Subset.refl X) Finset.subset_union_left)
  have h2 := subRank_block_ge A (R₁ := T ∩ U) (R₂ := U) (C₁ := X \ (T ∪ U)) (C₂ := X \ U)
    Finset.inter_subset_right (Finset.sdiff_subset_sdiff (Finset.Subset.refl X) Finset.subset_union_right)
  have h3 := subRank_row_submod A T U (X \ (T ∪ U))
  have h4 := subRank_col_submod A (T ∩ U) (X \ T) (X \ U)
  have hu : (X \ T) ∪ (X \ U) = X \ (T ∩ U) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hi : (X \ T) ∩ (X \ U) = X \ (T ∪ U) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union]
    tauto
  rw [hu, hi] at h4
  omega

private lemma subRank_empty_left (A : Matrix α α F) (C : Finset α) :
    subRank A ∅ C = 0 := by
  rw [subRank_eq_finrank_rowSpace]
  have h : rowSpace A ∅ C = ⊥ := by
    unfold rowSpace
    rw [Submodule.span_eq_bot]
    rintro _ ⟨⟨u, hu⟩, _⟩
    exact False.elim (Finset.notMem_empty u hu)
  rw [h, finrank_bot]

private lemma subRank_empty_right (A : Matrix α α F) (R : Finset α) :
    subRank A R ∅ = 0 := by
  rw [subRank_transpose, subRank_empty_left]

end Submodularity

section Sorting

variable {α : Type*} [DecidableEq α]

def insertSet (S : Finset α) : List (Finset α) → List (Finset α)
  | [] => [S]
  | C :: Cs => (S ∪ C) :: insertSet (S ∩ C) Cs

def sortSets : List (Finset α) → List (Finset α)
  | [] => []
  | S :: Ss => insertSet S (sortSets Ss)

private lemma insertSet_length (S : Finset α) (Cs : List (Finset α)) :
    (insertSet S Cs).length = Cs.length + 1 := by
  induction Cs generalizing S with
  | nil => rfl
  | cons C Cs ih => simp [insertSet, ih]

private lemma sortSets_length (L : List (Finset α)) :
    (sortSets L).length = L.length := by
  induction L with
  | nil => rfl
  | cons S Ss ih => simp [sortSets, insertSet_length, ih]

private lemma insertSet_sum_le (f : Finset α → ℕ)
    (hsub : ∀ T U, f (T ∪ U) + f (T ∩ U) ≤ f T + f U)
    (S : Finset α) (Cs : List (Finset α)) :
    ((insertSet S Cs).map f).sum ≤ f S + (Cs.map f).sum := by
  induction Cs generalizing S with
  | nil => simp [insertSet]
  | cons C Cs ih =>
    simp only [insertSet, List.map_cons, List.sum_cons]
    have h1 := ih (S ∩ C)
    have h2 := hsub S C
    omega

private lemma sortSets_sum_le (f : Finset α → ℕ)
    (hsub : ∀ T U, f (T ∪ U) + f (T ∩ U) ≤ f T + f U)
    (L : List (Finset α)) :
    ((sortSets L).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp [sortSets]
  | cons S Ss ih =>
    simp only [sortSets, List.map_cons, List.sum_cons]
    have h1 := insertSet_sum_le f hsub S (sortSets Ss)
    omega

private lemma insertSet_count (x : α) (S : Finset α) (Cs : List (Finset α)) :
    ((insertSet S Cs).filter (fun T => decide (x ∈ T))).length =
      (if x ∈ S then 1 else 0) + (Cs.filter (fun T => decide (x ∈ T))).length := by
  induction Cs generalizing S with
  | nil =>
    by_cases hx : x ∈ S <;> simp [insertSet, hx]
  | cons C Cs ih =>
    simp only [insertSet, List.filter_cons]
    have h := ih (S ∩ C)
    by_cases hxS : x ∈ S <;> by_cases hxC : x ∈ C <;> simp [hxS, hxC] at h ⊢ <;> omega

private lemma sortSets_count (x : α) (L : List (Finset α)) :
    ((sortSets L).filter (fun T => decide (x ∈ T))).length =
      (L.filter (fun T => decide (x ∈ T))).length := by
  induction L with
  | nil => rfl
  | cons S Ss ih =>
    simp only [sortSets, insertSet_count, ih, List.filter_cons]
    by_cases hx : x ∈ S
    · simp [hx]; omega
    · simp [hx]

private lemma insertSet_mem_subset (S : Finset α) (Cs : List (Finset α))
    (hCs : ∀ D ∈ Cs, D ⊆ C₀) (hS : S ⊆ C₀) :
    ∀ D ∈ insertSet S Cs, D ⊆ C₀ := by
  induction Cs generalizing S with
  | nil =>
    intro D hD
    simp only [insertSet, List.mem_singleton] at hD
    rwa [hD]
  | cons C Cs ih =>
    intro D hD
    simp only [insertSet, List.mem_cons] at hD
    rcases hD with rfl | hD
    · exact Finset.union_subset hS (hCs C (List.mem_cons_self ..))
    · exact ih (S ∩ C) (fun E hE => hCs E (List.mem_cons_of_mem C hE))
        (Finset.inter_subset_left.trans hS) D hD

private lemma insertSet_pairwise (S : Finset α) (Cs : List (Finset α))
    (hp : Cs.Pairwise (fun A B => B ⊆ A)) :
    (insertSet S Cs).Pairwise (fun A B => B ⊆ A) := by
  induction Cs generalizing S with
  | nil => simp [insertSet]
  | cons C Cs ih =>
    rw [List.pairwise_cons] at hp
    simp only [insertSet, List.pairwise_cons]
    refine ⟨?_, ih (S ∩ C) hp.2⟩
    intro D hD
    exact insertSet_mem_subset (S ∩ C) Cs (fun E hE => (hp.1 E hE).trans Finset.subset_union_right)
      (Finset.inter_subset_left.trans Finset.subset_union_left) D hD

private lemma sortSets_pairwise (L : List (Finset α)) :
    (sortSets L).Pairwise (fun A B => B ⊆ A) := by
  induction L with
  | nil => simp [sortSets]
  | cons S Ss ih => exact insertSet_pairwise S (sortSets Ss) ih

private lemma mem_getElem_iff_count_of_pairwise (x : α) (Ds : List (Finset α))
    (hp : Ds.Pairwise (fun A B => B ⊆ A)) (k : ℕ) (hk : k < Ds.length) :
    x ∈ Ds[k] ↔ k + 1 ≤ (Ds.filter (fun T => decide (x ∈ T))).length := by
  induction Ds generalizing k with
  | nil => simp at hk
  | cons D Ds ih =>
    rw [List.pairwise_cons] at hp
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.zero_add, List.filter_cons]
      by_cases hx : x ∈ D
      · simp [hx]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, false_iff, Nat.not_le]
        have hzero : (Ds.filter (fun T => decide (x ∈ T))).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro E hE
          simp only [decide_eq_true_eq]
          intro hxE
          exact hx (hp.1 E hE hxE)
        omega
    | succ k =>
      simp only [List.getElem_cons_succ, List.filter_cons]
      have hk' : k < Ds.length := by simpa using hk
      have hrec := ih hp.2 k hk'
      by_cases hx : x ∈ D
      · simp only [hx, decide_true, ↓reduceIte, List.length_cons]
        rw [hrec]
        omega
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hnot : x ∉ Ds[k] := fun h => hx (hp.1 Ds[k] (List.getElem_mem hk') h)
        have hlt : ¬ (k + 1 ≤ (Ds.filter (fun T => decide (x ∈ T))).length) := by
          rw [← hrec]; exact hnot
        constructor
        · intro h; exact absurd h hnot
        · intro h; omega

omit [DecidableEq α] in
private lemma elem_le_sum_map (f : Finset α → ℕ) (Ds : List (Finset α))
    (k : ℕ) (hk : k < Ds.length) :
    f Ds[k] ≤ (Ds.map f).sum := by
  induction Ds generalizing k with
  | nil => simp at hk
  | cons D Ds ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.getElem_cons_succ, List.map_cons, List.sum_cons]
      have h := ih k (by simpa using hk)
      omega

end Sorting


end C243

theorem clb243 : ∀ (F : Type) [Field F] (N r : ℕ) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (i : Fin N), let X : Finset (Fin N → Bool) := Finset.univ.filter (fun x : Fin N → Bool => (Finset.univ.filter (fun j : Fin N => x j = true)).card = r); let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun j => X.filter (fun x => x j = true); lam (X \ Xi i) ≤ (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) ∧ ∀ M : ℕ, (∀ j : Fin N, lam (Xi j) ≤ M) → lam (X \ Xi i) ≤ (N - 1) * M := by
  intro F _ N r A i X lam Xi
  have hmain : lam (X \ Xi i) ≤ (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) := by
    by_cases hr0 : r = 0
    · have hXi : Xi i = ∅ := by
        ext x
        simp only [Xi, X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hcard hxi
        have hmem : i ∈ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
        have hpos : 0 < (Finset.univ.filter (fun j : Fin N => x j = true)).card :=
          Finset.card_pos.mpr ⟨i, hmem⟩
        omega
      have hsdiff : X \ (X \ Xi i) = ∅ := by simp [hXi]
      have hlam0 : lam (X \ Xi i) = 0 := by
        change PEqualNP.Outside.L_lib_7428.C243.subRank A (X \ Xi i) (X \ (X \ Xi i)) = 0
        rw [hsdiff]
        exact PEqualNP.Outside.L_lib_7428.C243.subRank_empty_right A (X \ Xi i)
      omega
    · by_cases hrN : N ≤ r
      · have hempty : X \ Xi i = ∅ := by
          ext x
          simp only [Xi, X, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hcard hnot
          have hsub : Finset.univ.filter (fun j : Fin N => x j = true) ⊆ Finset.univ.erase i := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
            intro hji
            subst hji
            exact hnot hcard hj
          have hle := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hle
          have hNpos : 0 < N := Fin.pos i
          omega
        have hlam0 : lam (X \ Xi i) = 0 := by
          change PEqualNP.Outside.L_lib_7428.C243.subRank A (X \ Xi i) (X \ (X \ Xi i)) = 0
          rw [hempty]
          exact PEqualNP.Outside.L_lib_7428.C243.subRank_empty_left A _
        omega
      · let J := (Finset.univ.erase i).toList
        let L := J.map Xi
        let Ds := PEqualNP.Outside.L_lib_7428.C243.sortSets L
        have hJlen : J.length = N - 1 := by
          simp only [J, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_fin]
        have hDlen : Ds.length = N - 1 := by
          rw [PEqualNP.Outside.L_lib_7428.C243.sortSets_length, List.length_map, hJlen]
        have hk : r - 1 < Ds.length := by omega
        have hsub : ∀ T U, lam (T ∪ U) + lam (T ∩ U) ≤ lam T + lam U :=
          fun T U => PEqualNP.Outside.L_lib_7428.C243.cutRank_submod A X T U
        have hsum_le : (Ds.map lam).sum ≤ (L.map lam).sum :=
          PEqualNP.Outside.L_lib_7428.C243.sortSets_sum_le lam hsub L
        have hLsum : (L.map lam).sum = (Finset.univ.erase i).sum (fun j => lam (Xi j)) := by
          simp only [L, J, List.map_map]
          change (Multiset.ofList ((Finset.univ.erase i).toList.map (lam ∘ Xi))).sum = _
          rw [← Multiset.map_coe, Finset.coe_toList]
          rfl
        have hEq : X \ Xi i = Ds[r - 1] := by
          ext x
          rw [PEqualNP.Outside.L_lib_7428.C243.mem_getElem_iff_count_of_pairwise x Ds
            (PEqualNP.Outside.L_lib_7428.C243.sortSets_pairwise L) (r - 1) hk]
          rw [PEqualNP.Outside.L_lib_7428.C243.sortSets_count]
          have hcnt : (L.filter (fun T => decide (x ∈ T))).length =
              ((Finset.univ.erase i).filter (fun j => x ∈ Xi j)).card := by
            simp only [L, J, List.filter_map, List.length_map]
            have hnodup : (Finset.univ.erase i).toList.Nodup := Finset.nodup_toList _
            rw [← List.toFinset_card_of_nodup (hnodup.filter _)]
            congr 1
            ext j
            simp [Function.comp]
          rw [hcnt, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr0)]
          by_cases hxX : x ∈ X
          · have hcard : (Finset.univ.filter (fun j : Fin N => x j = true)).card = r := by
              simpa [X] using hxX
            have hfilt : (Finset.univ.erase i).filter (fun j => x ∈ Xi j) =
                (Finset.univ.filter (fun j : Fin N => x j = true)).erase i := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, Xi, hxX]
              tauto
            rw [hfilt]
            by_cases hxi : x i = true
            · have hmem : i ∈ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
              rw [Finset.card_erase_of_mem hmem, hcard]
              have hnotmem : x ∉ X \ Xi i := by simp [Xi, hxX, hxi]
              simp only [hnotmem, false_iff]
              omega
            · have hnotmem : i ∉ Finset.univ.filter (fun j : Fin N => x j = true) := by simp [hxi]
              rw [Finset.erase_eq_of_notMem hnotmem, hcard]
              have hmem : x ∈ X \ Xi i := by simp [Xi, hxX, hxi]
              simp [hmem]
          · have hnotmem : x ∉ X \ Xi i := fun h => hxX (Finset.mem_sdiff.mp h).1
            have hfilt : (Finset.univ.erase i).filter (fun j => x ∈ Xi j) = ∅ := by
              ext j
              simp [Xi, hxX]
            rw [hfilt, Finset.card_empty]
            simp only [hnotmem, false_iff]
            omega
        have helem := PEqualNP.Outside.L_lib_7428.C243.elem_le_sum_map lam Ds (r - 1) hk
        rw [← hEq] at helem
        omega
  refine ⟨hmain, fun M hM => ?_⟩
  have hle : (Finset.univ.erase i).sum (fun j : Fin N => lam (Xi j)) ≤
      (Finset.univ.erase i).sum (fun _ : Fin N => M) :=
    Finset.sum_le_sum (fun j _ => hM j)
  have hconst : (Finset.univ.erase i).sum (fun _ : Fin N => M) = (N - 1) * M := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul]
  omega

end PEqualNP.Outside.L_lib_7428

open PEqualNP.Outside.L_lib_7428 in
theorem PEqualNP.Outside.L_lib_7428 : ∀ (F : Type) [Field F] (N r M : ℕ) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (S : Finset (Fin N → Bool)), let X : Finset (Fin N → Bool) := Finset.univ.filter (fun x : Fin N → Bool => (Finset.univ.filter (fun j : Fin N => x j = true)).card = r); let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun j => X.filter (fun x => x j = true); S ⊆ X → (∀ j : Fin N, lam (Xi j) ≤ M) → lam S + lam (X \ S) ≤ N ^ 2 * M := by
  intro F _ N r M A S X lam Xi hS hM
  have h1 : lam S + lam (X \ S) ≤ Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i)) :=
    clb245 F N X A S hS
  have h2 : ∀ i : Fin N, lam (X \ Xi i) ≤ (N - 1) * M := fun i => (clb243 F N r A i).2 M hM
  have h3 : Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i))
      ≤ Finset.univ.sum (fun _ : Fin N => M + (N - 1) * M) :=
    Finset.sum_le_sum (fun i _ => add_le_add (hM i) (h2 i))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have h4 : N * (M + (N - 1) * M) = N ^ 2 * M := by
    cases N with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel]; ring
  exact h1.trans (h3.trans h4.le)
