import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3203

section Abs

open Module

variable {ι : Type*} [DecidableEq ι]

def IsRk (r : Finset ι → ℕ) : Prop :=
  r ∅ = 0 ∧ (∀ A B : Finset ι, A ⊆ B → r A ≤ r B) ∧
  (∀ A B : Finset ι, r (A ∪ B) + r (A ∩ B) ≤ r A + r B) ∧ (∀ a : ι, r {a} ≤ 1)

theorem rk_insert_le {r : Finset ι → ℕ} (h : IsRk r) (a : ι) (A : Finset ι) :
    r (insert a A) ≤ r {a} + r A := by
  have := h.2.2.1 {a} A
  rw [← Finset.insert_eq] at this
  omega

theorem rk_union_le {r : Finset ι → ℕ} (h : IsRk r) (A D : Finset ι) :
    r (A ∪ D) ≤ r A + D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert x D hx ih =>
    rw [Finset.union_insert, Finset.card_insert_of_notMem hx]
    have h1 := rk_insert_le h x (A ∪ D)
    have h2 := h.2.2.2 x
    omega

theorem rk_le_sum {r : Finset ι → ℕ} (h : IsRk r) (A : Finset ι) :
    r A ≤ ∑ e ∈ A, r {e} := by
  induction A using Finset.induction_on with
  | empty => simp [h.1]
  | insert x A hx ih =>
    rw [Finset.sum_insert hx]
    have h1 := rk_insert_le h x A
    omega

theorem weak {r1 r2 : Finset ι → ℕ} (h1 : IsRk r1) (h2 : IsRk r2) (S A E : Finset ι)
    (hS : S ⊆ E) (i1 : r1 S = S.card) (i2 : r2 S = S.card) :
    S.card ≤ r1 A + r2 (E \ A) := by
  have e1 : S ∩ A ∪ S \ A = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have e2 : S \ A ∪ S ∩ A = S := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have a1 := rk_union_le h1 (S ∩ A) (S \ A)
  have b1 := rk_union_le h2 (S \ A) (S ∩ A)
  rw [e1] at a1
  rw [e2] at b1
  have a2 := h1.2.1 (S ∩ A) A Finset.inter_subset_right
  have b2 := h2.2.1 (S \ A) (E \ A) (Finset.sdiff_subset_sdiff hS le_rfl)
  have c := Finset.card_inter_add_card_sdiff S A
  omega

theorem contr {r : Finset ι → ℕ} (h : IsRk r) (e : ι) (he : r {e} = 1) :
    IsRk (fun A => r (insert e A) - 1) := by
  have lb : ∀ A : Finset ι, 1 ≤ r (insert e A) := fun A => by
    have := h.2.1 {e} (insert e A) (by simp)
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [he]
  · intro A B hAB
    have := h.2.1 _ _ (Finset.insert_subset_insert e hAB)
    simp only
    omega
  · intro A B
    have := h.2.2.1 (insert e A) (insert e B)
    rw [← Finset.insert_union_distrib, ← Finset.insert_inter_distrib] at this
    have := lb A
    have := lb B
    have := lb (A ∪ B)
    have := lb (A ∩ B)
    simp only
    omega
  · intro a
    have h1 := rk_insert_le h e {a}
    have h2 := h.2.2.2 a
    simp only
    omega

theorem inter (n : ℕ) : ∀ (r1 r2 : Finset ι → ℕ), IsRk r1 → IsRk r2 → ∀ E : Finset ι,
    E.card = n → ∃ S ⊆ E, ∃ C ⊆ E, r1 S = S.card ∧ r2 S = S.card ∧
      r1 C + r2 (E \ C) = S.card := by
  induction n with
  | zero =>
    intro r1 r2 h1 h2 E hE
    rw [Finset.card_eq_zero] at hE
    subst hE
    exact ⟨∅, subset_refl _, ∅, subset_refl _, by simp [h1.1, h2.1]⟩
  | succ n ih =>
    intro r1 r2 h1 h2 E hE
    by_cases hx : ∃ e ∈ E, r1 {e} = 1 ∧ r2 {e} = 1
    · obtain ⟨e, heE, he1, he2⟩ := hx
      have hcard : (E.erase e).card = n := by rw [Finset.card_erase_of_mem heE]; omega
      obtain ⟨S1, hS1, A, hA, i1, j1, c1⟩ := ih r1 r2 h1 h2 _ hcard
      obtain ⟨S2, hS2, B, hB, i2, j2, c2⟩ :=
        ih _ _ (contr h1 e he1) (contr h2 e he2) _ hcard
      obtain ⟨C, hC, hmin⟩ := Finset.exists_min_image E.powerset
        (fun C => r1 C + r2 (E \ C)) ⟨∅, Finset.empty_mem_powerset E⟩
      rw [Finset.mem_powerset] at hC
      have heS2 : e ∉ S2 := fun h => by have := hS2 h; simp at this
      have heA : e ∉ A := fun h => by have := hA h; simp at this
      have heB : e ∉ B := fun h => by have := hB h; simp at this
      have lb1 := h1.2.1 {e} (insert e S2) (by simp)
      have lb2 := h2.2.1 {e} (insert e S2) (by simp)
      have hS1E : S1 ⊆ E := hS1.trans (Finset.erase_subset e E)
      have hS2E : insert e S2 ⊆ E :=
        Finset.insert_subset heE (hS2.trans (Finset.erase_subset e E))
      have k1 : r1 (insert e S2) = (insert e S2).card := by
        rw [Finset.card_insert_of_notMem heS2]; omega
      have k2 : r2 (insert e S2) = (insert e S2).card := by
        rw [Finset.card_insert_of_notMem heS2]; omega
      by_cases hp : r1 C + r2 (E \ C) ≤ S1.card
      · refine ⟨S1, hS1E, C, hC, i1, j1, ?_⟩
        have := weak h1 h2 S1 C E hS1E i1 j1
        omega
      by_cases hq : r1 C + r2 (E \ C) ≤ S2.card + 1
      · refine ⟨insert e S2, hS2E, C, hC, k1, k2, ?_⟩
        have := weak h1 h2 _ C E hS2E k1 k2
        rw [Finset.card_insert_of_notMem heS2] at this ⊢
        omega
      exfalso
      have hAE : A ⊆ E := hA.trans (Finset.erase_subset e E)
      have hBE : insert e B ⊆ E := Finset.insert_subset heE (hB.trans (Finset.erase_subset e E))
      have s1 := h1.2.2.1 A (insert e B)
      have s2 := h2.2.2.1 ((E.erase e) \ A) (E \ B)
      have m1 := hmin (A ∩ insert e B)
        (Finset.mem_powerset.2 (Finset.inter_subset_left.trans hAE))
      have m2 := hmin (A ∪ insert e B) (Finset.mem_powerset.2 (Finset.union_subset hAE hBE))
      have q1 : (E.erase e \ A) ∪ (E \ B) = E \ (A ∩ insert e B) := by
        ext x
        by_cases hxe : x = e
        · subst hxe; simp [heA, heB, heE]
        · simp [hxe]; tauto
      have q2 : (E.erase e \ A) ∩ (E \ B) = E \ (A ∪ insert e B) := by
        ext x
        by_cases hxe : x = e
        · subst hxe; simp [heA, heB, heE]
        · simp [hxe]; tauto
      have q3 : insert e (E.erase e \ B) = E \ B := by
        ext x
        by_cases hxe : x = e
        · subst hxe; simp [heB, heE]
        · simp [hxe]
      rw [q1, q2] at s2
      rw [q3] at c2
      have lb3 := h1.2.1 {e} (insert e B) (by simp)
      have lb4 := h2.2.1 {e} (E \ B) (by simp [heE, heB])
      omega
    · simp only [not_exists, not_and] at hx
      refine ⟨∅, Finset.empty_subset _, E.filter (fun e => r1 {e} = 0),
        Finset.filter_subset _ _, by simp [h1.1], by simp [h2.1], ?_⟩
      have a := rk_le_sum h1 (E.filter (fun e => r1 {e} = 0))
      have b := rk_le_sum h2 (E \ E.filter (fun e => r1 {e} = 0))
      rw [Finset.sum_eq_zero (fun i hi => (Finset.mem_filter.1 hi).2)] at a
      rw [Finset.sum_eq_zero] at b
      · simp only [Finset.card_empty]; omega
      · intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_filter, not_and] at hi
        have h3 := h1.2.2.2 i
        have h4 := h2.2.2.2 i
        have h5 := hx i hi.1
        have h6 := hi.2 hi.1
        omega

end Abs

section Lin

open Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {ι : Type*} [DecidableEq ι]

noncomputable def lrk (u : ι → V) (A : Finset ι) : ℕ :=
  finrank F (Submodule.span F (u '' (A : Set ι)))

theorem lrk_isRk [FiniteDimensional F V] (u : ι → V) : IsRk (lrk (F := F) u) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [lrk]
  · intro A B hAB
    exact Submodule.finrank_mono
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.2 hAB)))
  · intro A B
    have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (u '' (A : Set ι)))
      (Submodule.span F (u '' (B : Set ι)))
    have e : Submodule.span F (u '' ((A ∪ B : Finset ι) : Set ι)) =
        Submodule.span F (u '' (A : Set ι)) ⊔ Submodule.span F (u '' (B : Set ι)) := by
      rw [Finset.coe_union, Set.image_union, Submodule.span_union]
    have hle : Submodule.span F (u '' ((A ∩ B : Finset ι) : Set ι)) ≤
        Submodule.span F (u '' (A : Set ι)) ⊓ Submodule.span F (u '' (B : Set ι)) :=
      le_inf (Submodule.span_mono (Set.image_mono (by simp)))
        (Submodule.span_mono (Set.image_mono (by simp)))
    have := Submodule.finrank_mono hle
    unfold lrk
    rw [e]
    omega
  · intro a
    unfold lrk
    rw [Finset.coe_singleton, Set.image_singleton]
    by_cases hv : u a = 0
    · rw [hv, Submodule.span_singleton_eq_bot.2 rfl, finrank_bot]; omega
    · rw [finrank_span_singleton hv]

theorem li_iff (u : ι → V) (S : Finset ι) :
    LinearIndependent F (fun i : S => u i.val) ↔ lrk (F := F) u S = S.card := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_coe]
  have : Set.range (fun i : S => u i.val) = u '' (S : Set ι) := by
    ext x; simp
  unfold Set.finrank lrk
  rw [this]
  constructor <;> intro h <;> omega

end Lin

def pat {m : ℕ} (D : Finset (Fin m → Bool)) (H : Finset (Fin m)) : Finset (Fin m → Bool) :=
  D.image (fun x i => if i ∈ H then x i else false)

lemma pat_mono {m : ℕ} (D : Finset (Fin m → Bool)) {S T : Finset (Fin m)} (h : S ⊆ T) :
    (pat D S).card ≤ (pat D T).card := by
  have : pat D S = (pat D T).image (fun x i => if i ∈ S then x i else false) := by
    unfold pat
    rw [Finset.image_image]
    apply Finset.image_congr
    intro x _
    funext i
    by_cases hi : i ∈ S
    · simp [hi, h hi]
    · simp [hi]
  rw [this]
  exact Finset.card_image_le

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

lemma bit_inj : Function.Injective bit := by
  unfold Function.Injective bit; decide

lemma bit_xor (a b : Bool) : bit (Bool.xor a b) = bit a + bit b := by
  revert a b; unfold bit; decide

lemma closed_pat {m : ℕ} (D : Finset (Fin m → Bool)) (hne : D.Nonempty)
    (hc : ∀ x ∈ D, ∀ y ∈ D, (fun i => Bool.xor (x i) (y i)) ∈ D) :
    ∃ (V : Submodule (ZMod 2) (Fin m → ZMod 2)) (u : Fin m → Module.Dual (ZMod 2) V),
      ∀ S : Finset (Fin m), (pat D S).card = 2 ^ lrk (F := ZMod 2) u S := by
  classical
  let V : Submodule (ZMod 2) (Fin m → ZMod 2) :=
    { add_mem' := by
        rintro a b ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        refine ⟨_, hc x hx y hy, ?_⟩
        funext i
        exact bit_xor _ _
      carrier := {v | ∃ x ∈ D, (fun i => bit (x i)) = v}
      zero_mem' := by
        obtain ⟨x, hx⟩ := hne
        refine ⟨_, hc x hx x hx, ?_⟩
        funext i
        simp [bit]
      smul_mem' := by
        rintro c v ⟨x, hx, rfl⟩
        have : c = 0 ∨ c = 1 := by revert c; decide
        rcases this with rfl | rfl
        · refine ⟨_, hc x hx x hx, ?_⟩
          funext i
          simp [bit]
        · exact ⟨x, hx, by rw [one_smul]⟩ }
  let u : Fin m → Module.Dual (ZMod 2) V := fun i => (LinearMap.proj i).comp V.subtype
  refine ⟨V, u, fun S => ?_⟩
  let ρ : V →ₗ[ZMod 2] (S → ZMod 2) := LinearMap.pi (fun i : S => u i.1)
  have hrange : LinearMap.range ρ.dualMap = Submodule.span (ZMod 2) (u '' (S : Set (Fin m))) := by
    apply le_antisymm
    · rintro _ ⟨ψ, rfl⟩
      have : ρ.dualMap ψ = ∑ i : S, ψ (fun j => if i = j then 1 else 0) • u i.1 := by
        apply LinearMap.ext
        intro v
        rw [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ ψ (ρ v), LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        rfl
      rw [this]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨LinearMap.proj (⟨i, hi⟩ : S), ?_⟩
      apply LinearMap.ext
      intro v
      rfl
  have hr : lrk (F := ZMod 2) u S = Module.finrank (ZMod 2) (LinearMap.range ρ) := by
    unfold lrk
    rw [← hrange, LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hcard : (pat D S).card = Nat.card (LinearMap.range ρ) := by
    let h : (Fin m → Bool) → (S → ZMod 2) := fun p i => bit (p i.1)
    have himg : (((pat D S).image h : Finset (S → ZMod 2)) : Set (S → ZMod 2))
        = (LinearMap.range ρ : Set (S → ZMod 2)) := by
      ext w
      simp only [pat, Finset.coe_image, Set.image_image, Set.mem_image, Finset.mem_coe,
        LinearMap.coe_range, Set.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨fun i => bit (x i), x, hx, rfl⟩, ?_⟩
        funext i
        show bit (x i.1) = bit (if i.1 ∈ S then x i.1 else false)
        rw [if_pos i.2]
      · rintro ⟨⟨v, x, hx, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        funext i
        show bit (if i.1 ∈ S then x i.1 else false) = bit (x i.1)
        rw [if_pos i.2]
    have hinj : Set.InjOn h (pat D S : Set (Fin m → Bool)) := by
      intro p hp q hq hpq
      simp only [pat, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq
      obtain ⟨x, _, rfl⟩ := hp
      obtain ⟨y, _, rfl⟩ := hq
      funext i
      by_cases hi : i ∈ S
      · exact bit_inj (congrFun hpq ⟨i, hi⟩)
      · simp [hi]
    rw [← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset, himg, ← Nat.card_coe_set_eq]
    rfl
  rw [hcard, hr, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

lemma exact_iff {m : ℕ} (A B : Finset (Fin m → Bool)) (H : Finset (Fin m)) (c d : ℕ) :
    (∃ (L : (Fin m → Bool) → Fin (2^c)) (R : (Fin m → Bool) → Fin (2^d))
        (p : Fin m → (Fin m → Bool) → Fin (2^d) → Bool)
        (q : Fin m → (Fin m → Bool) → Fin (2^c) → Bool),
        ∀ i ∈ H, ∀ x ∈ A, ∀ y ∈ B, Bool.xor (p i x (R y)) (q i y (L x)) = (x i && y i)) ↔
      ∃ S ⊆ H, (pat A S).card ≤ 2^c ∧ (pat B (H \ S)).card ≤ 2^d := by
  classical
  constructor
  · rintro ⟨L, R, p, q, h⟩
    let S := H.filter (fun i => ∀ x ∈ A, ∀ x' ∈ A, L x = L x' → x i = x' i)
    have key : ∀ (D : Finset (Fin m → Bool)) (T : Finset (Fin m)) (n : ℕ)
        (M : (Fin m → Bool) → Fin (2^n)),
        (∀ i ∈ T, ∀ x ∈ D, ∀ x' ∈ D, M x = M x' → x i = x' i) → (pat D T).card ≤ 2^n := by
      intro D T n M hM
      let g : (Fin m → Bool) → (Fin m → Bool) := fun x i => if i ∈ T then x i else false
      let dec : Fin (2^n) → (Fin m → Bool) := fun l =>
        if hl : ∃ x ∈ D, M x = l then g hl.choose else fun _ => false
      have : pat D T ⊆ Finset.univ.image dec := by
        intro w hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
        refine Finset.mem_image.2 ⟨M x, Finset.mem_univ _, ?_⟩
        have hl : ∃ x' ∈ D, M x' = M x := ⟨x, hx, rfl⟩
        simp only [dec, dif_pos hl]
        funext i
        by_cases hi : i ∈ T
        · simp only [g, if_pos hi]
          exact hM i hi _ hl.choose_spec.1 x hx hl.choose_spec.2
        · simp only [g, if_neg hi]
      exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
    refine ⟨S, Finset.filter_subset _ _, key A S c L ?_, key B (H \ S) d R ?_⟩
    · intro i hi x hx x' hx' e
      exact (Finset.mem_filter.1 hi).2 x hx x' hx' e
    · intro i hi y hy y' hy' e
      obtain ⟨hiH, hiS⟩ := Finset.mem_sdiff.1 hi
      have : ¬ ∀ x ∈ A, ∀ x' ∈ A, L x = L x' → x i = x' i := fun hh =>
        hiS (Finset.mem_filter.2 ⟨hiH, hh⟩)
      push Not at this
      obtain ⟨x, hx, x', hx', hL, hne⟩ := this
      by_contra hy_ne
      have h1 := h i hiH x hx y hy
      have h2 := h i hiH x hx y' hy'
      have h3 := h i hiH x' hx' y hy
      have h4 := h i hiH x' hx' y' hy'
      rw [← e] at h2 h4
      rw [← hL] at h3 h4
      revert h1 h2 h3 h4 hne hy_ne
      generalize p i x (R y) = a
      generalize p i x' (R y) = a'
      generalize q i y (L x) = b
      generalize q i y' (L x) = b'
      generalize x i = s
      generalize x' i = s'
      generalize y i = t
      generalize y' i = t'
      revert a a' b b' s s' t t'
      decide
  · rintro ⟨S, hS, hA, hB⟩
    have enc : ∀ (D : Finset (Fin m → Bool)) (T : Finset (Fin m)) (n : ℕ),
        (pat D T).card ≤ 2^n → ∃ M : (Fin m → Bool) → Fin (2^n),
          ∀ i ∈ T, ∀ x ∈ D, (decide (∃ x' ∈ D, M x' = M x ∧ x' i = true)) = x i := by
      intro D T n hn
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
        (α := pat D T) (β := Fin (2^n)) (by simpa using hn)
      let g : (Fin m → Bool) → (Fin m → Bool) := fun x i => if i ∈ T then x i else false
      let M : (Fin m → Bool) → Fin (2^n) := fun x =>
        if hx : g x ∈ pat D T then e ⟨g x, hx⟩ else ⟨0, Nat.two_pow_pos n⟩
      refine ⟨M, fun i hi x hx => ?_⟩
      have hmem : ∀ z ∈ D, g z ∈ pat D T := fun z hz => Finset.mem_image.2 ⟨z, hz, rfl⟩
      have det : ∀ x' ∈ D, M x' = M x → x' i = x i := by
        intro x' hx' hM
        simp only [M, dif_pos (hmem x' hx'), dif_pos (hmem x hx)] at hM
        have := congrFun (congrArg Subtype.val (e.injective hM)) i
        simpa only [g, if_pos hi] using this
      cases hxi : x i
      · rw [decide_eq_false_iff_not]
        rintro ⟨x', hx', hM, ht⟩
        rw [det x' hx' hM, hxi] at ht
        exact Bool.false_ne_true ht
      · rw [decide_eq_true_iff]
        exact ⟨x, hx, rfl, hxi⟩
    obtain ⟨L, hL⟩ := enc A S c hA
    obtain ⟨R, hR⟩ := enc B (H \ S) d hB
    refine ⟨L, R,
      fun i x r => if i ∈ S then false else (x i && decide (∃ y' ∈ B, R y' = r ∧ y' i = true)),
      fun i y l => if i ∈ S then (decide (∃ x' ∈ A, L x' = l ∧ x' i = true) && y i) else false, ?_⟩
    intro i hi x hx y hy
    by_cases hiS : i ∈ S
    · simp only [if_pos hiS]
      rw [hL i hiS x hx, Bool.false_xor]
    · simp only [if_neg hiS]
      rw [hR i (Finset.mem_sdiff.2 ⟨hi, hiS⟩) y hy, Bool.xor_false]

end PEqualNP.Outside.L_lib_3203

theorem PEqualNP.Outside.L_lib_3203 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m : ℕ, let I := Fin m
  let W := I → Bool
  ∀ A B : Finset W, A.Nonempty → B.Nonempty →
    let patterns := fun (D : Finset W) (H : Finset I) =>
      (D.image (fun x (i : I) => if i ∈ H then x i else false)).card
    let exact := fun (H : Finset I) (c d : ℕ) =>
      ∃ (L : W → Fin (2^c)) (R : W → Fin (2^d))
        (p : I → W → Fin (2^d) → Bool) (q : I → W → Fin (2^c) → Bool),
        ∀ i ∈ H, ∀ x ∈ A, ∀ y ∈ B, Bool.xor (p i x (R y)) (q i y (L x)) = (x i && y i)
    let closed := fun (D : Finset W) => ∀ x ∈ D, ∀ y ∈ D, (fun i => Bool.xor (x i) (y i)) ∈ D
    (∀ H c d, exact H c d ↔ ∃ S ⊆ H, patterns A S ≤ 2^c ∧ patterns B (H \ S) ≤ 2^d) ∧
    (closed A → closed B → ∀ H : Finset I, ∃ J ⊆ H,
      patterns A J = 2^J.card ∧ patterns B J = 2^J.card ∧
      (∀ D ⊆ J, ∀ c d, exact D c d ↔ D.card ≤ c+d) ∧
      ∀ t : ℕ, (∃ c d, c+d ≤ t ∧ exact H c d) ↔ J.card ≤ t))      := by
  classical
  intro m I W A B hA hB patterns exact_ closed
  have part1 : ∀ H c d, exact_ H c d ↔ ∃ S ⊆ H, patterns A S ≤ 2^c ∧ patterns B (H \ S) ≤ 2^d := by
    intro H c d
    have hp : ∀ (D : Finset W) (T : Finset I), patterns D T = (PEqualNP.Outside.L_lib_3203.pat D T).card := by
      intro D T
      simp only [patterns, PEqualNP.Outside.L_lib_3203.pat]
      congr
      all_goals first
      | exact Subsingleton.elim _ _
      | (funext x i; split_ifs <;> rfl)
    simp only [hp]
    exact PEqualNP.Outside.L_lib_3203.exact_iff A B H c d
  refine ⟨fun H c d => by convert part1 H c d, ?_⟩
  intro cA cB H
  have hp : ∀ (D : Finset W) (T : Finset I), patterns D T = (PEqualNP.Outside.L_lib_3203.pat D T).card := by
    intro D T
    simp only [patterns, PEqualNP.Outside.L_lib_3203.pat]
    congr
    all_goals first
      | exact Subsingleton.elim _ _
      | (funext x i; split_ifs <;> rfl)
  obtain ⟨VA, u, hu⟩ := PEqualNP.Outside.L_lib_3203.closed_pat A hA (fun x hx y hy => cA x hx y hy)
  obtain ⟨VB, v, hv⟩ := PEqualNP.Outside.L_lib_3203.closed_pat B hB (fun x hx y hy => cB x hx y hy)
  obtain ⟨J, hJ, C, hC, rA, rB, hsum⟩ := PEqualNP.Outside.L_lib_3203.inter _ _ _
    (PEqualNP.Outside.L_lib_3203.lrk_isRk (F := ZMod 2) u)
    (PEqualNP.Outside.L_lib_3203.lrk_isRk (F := ZMod 2) v) H rfl
  have mono : ∀ (r : Finset (Fin m) → ℕ), PEqualNP.Outside.L_lib_3203.IsRk r →
      ∀ D ⊆ J, r J = J.card → r D = D.card := by
    intro r hr D hD hJr
    have le1 : ∀ T : Finset (Fin m), r T ≤ T.card := by
      intro T
      have := PEqualNP.Outside.L_lib_3203.rk_le_sum hr T
      refine this.trans ?_
      calc _ ≤ ∑ _a ∈ T, 1 := Finset.sum_le_sum (fun a _ => hr.2.2.2 a)
        _ = T.card := by simp
    have h1 := hr.2.2.1 D (J \ D)
    rw [Finset.union_sdiff_of_subset hD, hJr] at h1
    have h2 := le1 (J \ D)
    have h3 := le1 D
    have h4 := Finset.card_sdiff_add_card_eq_card hD
    omega
  have pA : ∀ D ⊆ J, patterns A D = 2^D.card := by
    intro D hD
    rw [hp, hu, mono _ (PEqualNP.Outside.L_lib_3203.lrk_isRk (F := ZMod 2) u) D hD rA]
  have pB : ∀ D ⊆ J, patterns B D = 2^D.card := by
    intro D hD
    rw [hp, hv, mono _ (PEqualNP.Outside.L_lib_3203.lrk_isRk (F := ZMod 2) v) D hD rB]
  have two : ∀ a b : ℕ, 2^a ≤ 2^b ↔ a ≤ b := fun a b => Nat.pow_le_pow_iff_right (by norm_num)
  refine ⟨J, hJ, pA J subset_rfl, pB J subset_rfl, ?_, ?_⟩
  · intro D hD c d
    rw [part1]
    constructor
    · rintro ⟨S, hS, h1, h2⟩
      rw [pA S (hS.trans hD), two] at h1
      rw [pB (D \ S) (Finset.sdiff_subset.trans hD), two] at h2
      have := Finset.card_sdiff_add_card_eq_card hS
      omega
    · intro h
      obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (min_le_right c D.card)
      refine ⟨S, hS, ?_, ?_⟩
      · rw [pA S (hS.trans hD), two]; omega
      · rw [pB (D \ S) (Finset.sdiff_subset.trans hD), two]
        have := Finset.card_sdiff_add_card_eq_card hS
        omega
  · intro t
    constructor
    · rintro ⟨c, d, hcd, hex⟩
      obtain ⟨S, hS, h1, h2⟩ := (part1 H c d).1 hex
      have a1 : patterns A (J ∩ S) ≤ 2^c := by
        refine le_trans ?_ h1
        rw [hp, hp]
        exact PEqualNP.Outside.L_lib_3203.pat_mono A Finset.inter_subset_right
      have a2 : patterns B (J \ S) ≤ 2^d := by
        refine le_trans ?_ h2
        rw [hp, hp]
        exact PEqualNP.Outside.L_lib_3203.pat_mono B (Finset.sdiff_subset_sdiff hJ subset_rfl)
      rw [pA _ Finset.inter_subset_left, two] at a1
      rw [pB _ Finset.sdiff_subset, two] at a2
      have := Finset.card_sdiff_add_card_inter J S
      omega
    · intro ht
      refine ⟨PEqualNP.Outside.L_lib_3203.lrk (F := ZMod 2) u C,
        PEqualNP.Outside.L_lib_3203.lrk (F := ZMod 2) v (H \ C), by omega, ?_⟩
      refine (part1 H _ _).2 ⟨C, hC, ?_, ?_⟩
      · rw [hp, hu]
      · rw [hp, hv]
