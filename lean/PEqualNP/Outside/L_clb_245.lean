import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_clb_245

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

end PEqualNP.Outside.L_clb_245

open PEqualNP.Outside.L_clb_245 in
theorem PEqualNP.Outside.L_clb_245 : ∀ (F : Type) [Field F] (N : ℕ) (X : Finset (Fin N → Bool)) (A : Matrix (Fin N → Bool) (Fin N → Bool) F) (S : Finset (Fin N → Bool)), S ⊆ X → let lam : Finset (Fin N → Bool) → ℕ := fun T => Matrix.rank (A.submatrix (fun u : ↥T => u.val) (fun v : ↥(X \ T) => v.val)); let Xi : Fin N → Finset (Fin N → Bool) := fun i => X.filter (fun x => x i = true); lam S + lam (X \ S) ≤ Finset.univ.sum (fun i : Fin N => lam (Xi i) + lam (X \ Xi i)) := by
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
