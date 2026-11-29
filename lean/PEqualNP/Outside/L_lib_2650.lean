import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2650

open Finset

private def legal {k l r : ℕ} (E : Finset (Fin l × (Fin k ⊕ Fin r)))
    (X : Finset (Fin k)) (A : Finset (Fin l)) (B : Finset (Fin r)) : Prop :=
  ∀ e ∈ E, e.1 ∈ A ∨ e.2.elim (fun i => i ∈ X) (fun h => h ∈ B)

private def cost {l r : ℕ} (u : Fin l → ℕ) (wr : Fin r → ℕ)
    (A : Finset (Fin l)) (B : Finset (Fin r)) : ℕ :=
  A.sum u + B.sum wr

private lemma legal_inter_union {k l r : ℕ} {E : Finset (Fin l × (Fin k ⊕ Fin r))}
    {X₁ X₂ : Finset (Fin k)} {A₁ A₂ : Finset (Fin l)} {B₁ B₂ : Finset (Fin r)}
    (h₁ : legal E X₁ A₁ B₁) (h₂ : legal E X₂ A₂ B₂) :
    legal E (X₁ ∪ X₂) (A₁ ∩ A₂) (B₁ ∪ B₂) := by
  intro e he
  rcases h₁ e he with ha₁ | hv₁
  · rcases h₂ e he with ha₂ | hv₂
    · exact Or.inl (mem_inter.mpr ⟨ha₁, ha₂⟩)
    · right
      cases hv : e.2 with
      | inl i =>
        rw [hv] at hv₂; simp only [Sum.elim_inl] at hv₂ ⊢
        exact mem_union_right _ hv₂
      | inr h =>
        rw [hv] at hv₂; simp only [Sum.elim_inr] at hv₂ ⊢
        exact mem_union_right _ hv₂
  · right
    cases hv : e.2 with
    | inl i =>
      rw [hv] at hv₁; simp only [Sum.elim_inl] at hv₁ ⊢
      exact mem_union_left _ hv₁
    | inr h =>
      rw [hv] at hv₁; simp only [Sum.elim_inr] at hv₁ ⊢
      exact mem_union_left _ hv₁

private lemma legal_union_inter {k l r : ℕ} {E : Finset (Fin l × (Fin k ⊕ Fin r))}
    {X₁ X₂ : Finset (Fin k)} {A₁ A₂ : Finset (Fin l)} {B₁ B₂ : Finset (Fin r)}
    (h₁ : legal E X₁ A₁ B₁) (h₂ : legal E X₂ A₂ B₂) :
    legal E (X₁ ∩ X₂) (A₁ ∪ A₂) (B₁ ∩ B₂) := by
  intro e he
  rcases h₁ e he with ha₁ | hv₁
  · exact Or.inl (mem_union_left _ ha₁)
  · rcases h₂ e he with ha₂ | hv₂
    · exact Or.inl (mem_union_right _ ha₂)
    · right
      cases hv : e.2 with
      | inl i =>
        rw [hv] at hv₁ hv₂; simp only [Sum.elim_inl] at hv₁ hv₂ ⊢
        exact mem_inter.mpr ⟨hv₁, hv₂⟩
      | inr h =>
        rw [hv] at hv₁ hv₂; simp only [Sum.elim_inr] at hv₁ hv₂ ⊢
        exact mem_inter.mpr ⟨hv₁, hv₂⟩

private lemma cost_modularity {l r : ℕ} (u : Fin l → ℕ) (wr : Fin r → ℕ)
    (A₁ A₂ : Finset (Fin l)) (B₁ B₂ : Finset (Fin r)) :
    cost u wr (A₁ ∩ A₂) (B₁ ∪ B₂) + cost u wr (A₁ ∪ A₂) (B₁ ∩ B₂) =
      cost u wr A₁ B₁ + cost u wr A₂ B₂ := by
  simp only [cost]
  have hA : (A₁ ∪ A₂).sum u + (A₁ ∩ A₂).sum u = A₁.sum u + A₂.sum u :=
    Finset.sum_union_inter (s₁ := A₁) (s₂ := A₂) (f := u)
  have hB : (B₁ ∪ B₂).sum wr + (B₁ ∩ B₂).sum wr = B₁.sum wr + B₂.sum wr :=
    Finset.sum_union_inter (s₁ := B₁) (s₂ := B₂) (f := wr)
  linarith

private lemma altSum_const {α : Type*} [DecidableEq α] {T : Finset α}
    (hT : T.Nonempty) (C : ℤ) :
    ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * C = 0 := by
  rcases hT with ⟨x, hx⟩
  have hT_eq : insert x (T.erase x) = T := insert_erase hx
  rw [← hT_eq, powerset_insert]
  have hdisj : Disjoint (T.erase x).powerset ((T.erase x).powerset.image (insert x)) := by
    rw [disjoint_left]
    intro Z hZ1 hZ2
    rw [mem_image] at hZ2
    rcases hZ2 with ⟨Z', _, rfl⟩
    rw [mem_powerset] at hZ1
    exact (notMem_erase x T) (hZ1 (mem_insert_self x Z'))
  rw [sum_union hdisj, sum_image]
  · rw [← sum_add_distrib]
    apply sum_eq_zero
    intro Z hZ
    rw [mem_powerset] at hZ
    have hxZ : x ∉ Z := fun h => (notMem_erase x T) (hZ h)
    rw [card_insert_of_notMem hxZ, pow_succ]
    ring
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [mem_coe, mem_powerset] at hZ₁ hZ₂
    have hx1 : x ∉ Z₁ := fun h => (notMem_erase x T) (hZ₁ h)
    have hx2 : x ∉ Z₂ := fun h => (notMem_erase x T) (hZ₂ h)
    have := congrArg (fun s => s.erase x) heq
    simpa [erase_insert hx1, erase_insert hx2] using this

private lemma altSum_mem {α : Type*} [DecidableEq α] {G T : Finset α}
    (hT : 2 ≤ T.card) (i : α) (C : ℤ) :
    ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (if i ∈ (G \ T) ∪ Z then C else 0) = 0 := by
  by_cases hi : i ∈ T
  · have hiGT : i ∉ G \ T := by simp [hi]
    have hsimp : ∀ Z ∈ T.powerset,
        (if i ∈ (G \ T) ∪ Z then C else 0) = (if i ∈ Z then C else 0) := by
      intro Z _
      simp [hiGT]
    rw [sum_congr rfl (fun Z hZ => by rw [hsimp Z hZ])]
    have hT_eq : insert i (T.erase i) = T := insert_erase hi
    rw [← hT_eq, powerset_insert]
    have hdisj : Disjoint (T.erase i).powerset ((T.erase i).powerset.image (insert i)) := by
      rw [disjoint_left]
      intro Z hZ1 hZ2
      rw [mem_image] at hZ2
      rcases hZ2 with ⟨Z', _, rfl⟩
      rw [mem_powerset] at hZ1
      exact (notMem_erase i T) (hZ1 (mem_insert_self i Z'))
    rw [sum_union hdisj, sum_image]
    · have h1 : ∑ Z ∈ (T.erase i).powerset, (-1 : ℤ) ^ Z.card * (if i ∈ Z then C else 0) = 0 := by
        apply sum_eq_zero
        intro Z hZ
        rw [mem_powerset] at hZ
        have hiZ : i ∉ Z := fun h => (notMem_erase i T) (hZ h)
        simp [hiZ]
      rw [h1, zero_add]
      have hne : (T.erase i).Nonempty := by
        rw [← card_pos, card_erase_of_mem hi]
        omega
      have h2 : ∑ Z ∈ (T.erase i).powerset,
          (-1 : ℤ) ^ (insert i Z).card * (if i ∈ insert i Z then C else 0) =
          ∑ Z ∈ (T.erase i).powerset, (-1 : ℤ) ^ Z.card * (-C) := by
        apply sum_congr rfl
        intro Z hZ
        rw [mem_powerset] at hZ
        have hiZ : i ∉ Z := fun h => (notMem_erase i T) (hZ h)
        rw [card_insert_of_notMem hiZ, pow_succ]
        simp only [mem_insert_self, ↓reduceIte]
        ring
      rw [h2]
      exact altSum_const hne (-C)
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [mem_coe, mem_powerset] at hZ₁ hZ₂
      have hx1 : i ∉ Z₁ := fun h => (notMem_erase i T) (hZ₁ h)
      have hx2 : i ∉ Z₂ := fun h => (notMem_erase i T) (hZ₂ h)
      have := congrArg (fun s => s.erase i) heq
      simpa [erase_insert hx1, erase_insert hx2] using this
  · have hconst : ∀ Z ∈ T.powerset,
        (if i ∈ (G \ T) ∪ Z then C else 0) = (if i ∈ G \ T then C else 0) := by
      intro Z hZ
      rw [mem_powerset] at hZ
      have hiZ : i ∉ Z := fun h => hi (hZ h)
      simp [hiZ]
    rw [sum_congr rfl (fun Z hZ => by rw [hconst Z hZ])]
    exact altSum_const (card_pos.mp (by omega)) _

private lemma altSum_inter_nonempty {α : Type*} [DecidableEq α] {G T S : Finset α}
    (hTG : T ⊆ G) (hSG : S ⊆ G) (hT : T.Nonempty) (C : ℤ) :
    ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (if (S ∩ ((G \ T) ∪ Z)).Nonempty then C else 0) =
      if S = T then -C else 0 := by
  have hrewrite : ∀ Z ∈ T.powerset,
      (-1 : ℤ) ^ Z.card * (if (S ∩ ((G \ T) ∪ Z)).Nonempty then C else 0) =
        (-1 : ℤ) ^ Z.card * C - (-1 : ℤ) ^ Z.card * (if Disjoint S ((G \ T) ∪ Z) then C else 0) := by
    intro Z _
    by_cases h : (S ∩ ((G \ T) ∪ Z)).Nonempty
    · have hd : ¬ Disjoint S ((G \ T) ∪ Z) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact h.ne_empty
      simp [h, hd]
    · have hd : Disjoint S ((G \ T) ∪ Z) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp h
      simp [h, hd]
  rw [sum_congr rfl hrewrite, sum_sub_distrib, altSum_const hT C, zero_sub]
  by_cases hST : S ⊆ T
  · have hfilt : ∀ Z ∈ T.powerset,
        Disjoint S ((G \ T) ∪ Z) ↔ Z ∈ (T \ S).powerset := by
      intro Z hZ
      rw [mem_powerset] at hZ ⊢
      rw [disjoint_union_right]
      constructor
      · intro ⟨_, hSZ⟩ x hx
        exact mem_sdiff.mpr ⟨hZ hx, fun hxS => disjoint_left.mp hSZ hxS hx⟩
      · intro hZTS
        refine ⟨?_, ?_⟩
        · rw [disjoint_left]
          intro x hxS hxGT
          exact (mem_sdiff.mp hxGT).2 (hST hxS)
        · rw [disjoint_left]
          intro x hxS hxZ
          exact (mem_sdiff.mp (hZTS hxZ)).2 hxS
    have hsum : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (if Disjoint S ((G \ T) ∪ Z) then C else 0) =
        ∑ Z ∈ (T \ S).powerset, (-1 : ℤ) ^ Z.card * C := by
      have hite : ∀ Z ∈ T.powerset,
          (-1 : ℤ) ^ Z.card * (if Disjoint S ((G \ T) ∪ Z) then C else 0) =
            if Disjoint S ((G \ T) ∪ Z) then (-1 : ℤ) ^ Z.card * C else 0 := by
        intro Z _; split_ifs <;> ring
      rw [sum_congr rfl hite, ← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext Z
      simp only [mem_filter]
      constructor
      · intro ⟨hZ, hD⟩
        exact (hfilt Z hZ).mp hD
      · intro hZ
        have hZT : Z ∈ T.powerset := mem_powerset.mpr ((mem_powerset.mp hZ).trans sdiff_subset)
        exact ⟨hZT, (hfilt Z hZT).mpr hZ⟩
    rw [hsum]
    by_cases heq : S = T
    · subst heq
      simp
    · have hne : (T \ S).Nonempty := sdiff_nonempty.mpr (fun h => heq (Subset.antisymm hST h))
      rw [altSum_const hne C]
      simp [heq]
  · have hzero : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (if Disjoint S ((G \ T) ∪ Z) then C else 0) = 0 := by
      apply sum_eq_zero
      intro Z _
      have hnd : ¬ Disjoint S ((G \ T) ∪ Z) := by
        rw [not_subset] at hST
        rcases hST with ⟨x, hxS, hxT⟩
        rw [not_disjoint_iff]
        exact ⟨x, hxS, mem_union_left _ (mem_sdiff.mpr ⟨hSG hxS, hxT⟩)⟩
      simp [hnd]
    rw [hzero]
    have hne : S ≠ T := fun h => hST (h ▸ Subset.refl T)
    simp [hne]

private lemma card_powerset_ge_two {α : Type*} [DecidableEq α] (G : Finset α) :
    (G.powerset.filter (fun T => 2 ≤ T.card)).card = 2 ^ G.card - G.card - 1 := by
  have h1 : (G.powerset.filter (fun T => T.card = 0)).card = 1 := by
    have : G.powerset.filter (fun T => T.card = 0) = {∅} := by
      ext T
      simp [card_eq_zero]
      rintro rfl
      exact empty_subset G
    rw [this, card_singleton]
  have h2 : (G.powerset.filter (fun T => T.card = 1)).card = G.card := by
    have : G.powerset.filter (fun T => T.card = 1) = G.image (fun x => {x}) := by
      ext T
      simp only [mem_filter, mem_powerset, mem_image, card_eq_one]
      constructor
      · rintro ⟨hTG, ⟨x, rfl⟩⟩
        exact ⟨x, hTG (mem_singleton_self x), rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨singleton_subset_iff.mpr hx, ⟨x, rfl⟩⟩
    rw [this, card_image_of_injective _ (fun a b h => singleton_injective h)]
  have hpart : G.powerset =
      (G.powerset.filter (fun T => T.card = 0)) ∪
      (G.powerset.filter (fun T => T.card = 1)) ∪
      (G.powerset.filter (fun T => 2 ≤ T.card)) := by
    ext T
    simp only [mem_union, mem_filter]
    constructor
    · intro hT
      have : T.card = 0 ∨ T.card = 1 ∨ 2 ≤ T.card := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hT, h⟩)
      · exact Or.inl (Or.inr ⟨hT, h⟩)
      · exact Or.inr ⟨hT, h⟩
    · rintro ((⟨hT, _⟩ | ⟨hT, _⟩) | ⟨hT, _⟩) <;> exact hT
  have hd01 : Disjoint (G.powerset.filter (fun T => T.card = 0))
      (G.powerset.filter (fun T => T.card = 1)) := by
    rw [disjoint_left]; intro T hA hB; simp only [mem_filter] at hA hB; omega
  have hd012 : Disjoint ((G.powerset.filter (fun T => T.card = 0)) ∪
      (G.powerset.filter (fun T => T.card = 1)))
      (G.powerset.filter (fun T => 2 ≤ T.card)) := by
    rw [disjoint_left]; intro T hA hB; simp only [mem_union, mem_filter] at hA hB; omega
  have hcard := congrArg Finset.card hpart
  rw [card_powerset, card_union_of_disjoint hd012, card_union_of_disjoint hd01, h1, h2] at hcard
  omega

end PEqualNP.Outside.L_lib_2650

theorem PEqualNP.Outside.L_lib_2650 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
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
  ∀ w : S → ℕ, (∀ T ∈ supports, 0 < w T) →
    let g := fun X : S => X.card + ∑ T ∈ supports, w T * ((T ∩ X).card - 1)
    ∀ t r : ℕ, host (k+t) r g → ∀ b : ℕ, t < b → b ≤ k →
      let d := k / b
      (b-t) * (2^d - d - 1) ≤ r) := by
  classical
  open Finset in
  open PEqualNP.Outside.L_lib_2650 in
  intro k S host supports w hw g t r hhost b htb hbk d
  rcases hhost with ⟨E, u, wr, c, hhost⟩
  have hg_eq : ∀ X : S, g X = X.card + ∑ T ∈ supports, w T * ((T ∩ X).card - 1) := by
    intro X; dsimp only [g]; congr 1; apply sum_congr rfl; intro T _
    apply congrArg (fun n => w T * (n - 1))
    apply congrArg Finset.card
    ext x; simp
  let optSet : S → Finset (Finset (Fin (k + t)) × Finset (Fin r)) := fun X =>
    Finset.univ.filter (fun p => legal E X p.1 p.2 ∧ cost u wr p.1 p.2 + g X = c)
  have optSet_nonempty : ∀ X : S, (optSet X).Nonempty := by
    intro X
    rcases (hhost X).1 with ⟨A, B, hleg, hcost⟩
    exact ⟨(A, B), mem_filter.mpr ⟨mem_univ _, hleg, hcost⟩⟩
  have opt_closed : ∀ {X₁ X₂ : S} {p₁ p₂}, X₁ ⊆ X₂ → p₁ ∈ optSet X₁ → p₂ ∈ optSet X₂ →
      (p₁.1 ∩ p₂.1, p₁.2 ∪ p₂.2) ∈ optSet X₂ := by
    intro X₁ X₂ p₁ p₂ hsub hp₁ hp₂
    simp only [optSet, mem_filter, mem_univ, true_and] at hp₁ hp₂ ⊢
    have hleg2 : legal E X₂ (p₁.1 ∩ p₂.1) (p₁.2 ∪ p₂.2) := by
      have := legal_inter_union hp₁.1 hp₂.1
      rwa [union_eq_right.mpr hsub] at this
    have hleg1 : legal E X₁ (p₁.1 ∪ p₂.1) (p₁.2 ∩ p₂.2) := by
      have := legal_union_inter hp₁.1 hp₂.1
      rwa [inter_eq_left.mpr hsub] at this
    have hge2 : c ≤ cost u wr (p₁.1 ∩ p₂.1) (p₁.2 ∪ p₂.2) + g X₂ := (hhost X₂).2 _ _ hleg2
    have hge1 : c ≤ cost u wr (p₁.1 ∪ p₂.1) (p₁.2 ∩ p₂.2) + g X₁ := (hhost X₁).2 _ _ hleg1
    have hmod := cost_modularity u wr p₁.1 p₂.1 p₁.2 p₂.2
    exact ⟨hleg2, by omega⟩
  let Astar : S → Finset (Fin (k + t)) := fun X => (optSet X).inf' (optSet_nonempty X) Prod.fst
  let Bstar : S → Finset (Fin r) := fun X => (optSet X).sup' (optSet_nonempty X) Prod.snd
  have star_mem : ∀ X : S, (Astar X, Bstar X) ∈ optSet X := by
    intro X
    have hgen : ∀ (s : Finset (Finset (Fin (k + t)) × Finset (Fin r))) (hs : s.Nonempty),
        s ⊆ optSet X → (s.inf' hs Prod.fst, s.sup' hs Prod.snd) ∈ optSet X := by
      intro s hs hsub
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
        simpa using hsub (mem_singleton_self a)
      | cons a s ha hs ih =>
        have ha_mem : a ∈ optSet X := hsub (mem_cons_self a s)
        have hs_mem := ih (Subset.trans (subset_cons ha) hsub)
        rw [Finset.inf'_cons]
        · rw [Finset.sup'_cons]
          · exact opt_closed (Subset.refl X) ha_mem hs_mem
          · exact hs
        · exact hs
    exact hgen (optSet X) (optSet_nonempty X) (Subset.refl _)
  have Astar_anti : ∀ {X₁ X₂ : S}, X₁ ⊆ X₂ → Astar X₂ ⊆ Astar X₁ := by
    intro X₁ X₂ hsub
    have hmem := opt_closed hsub (star_mem X₁) (star_mem X₂)
    have hle : Astar X₂ ≤ (Astar X₁ ∩ Astar X₂) := inf'_le Prod.fst hmem
    exact Subset.trans hle inter_subset_left
  have Bstar_mono : ∀ {X₁ X₂ : S}, X₁ ⊆ X₂ → Bstar X₁ ⊆ Bstar X₂ := by
    intro X₁ X₂ hsub
    have hmem := opt_closed hsub (star_mem X₁) (star_mem X₂)
    have hle : (Bstar X₁ ∪ Bstar X₂) ≤ Bstar X₂ := le_sup' Prod.snd hmem
    exact Subset.trans subset_union_left hle
  have g_lt_insert : ∀ (X : S) (i : Fin k), i ∉ X → g X < g (insert i X) := by
    intro X i hi
    rw [hg_eq X, hg_eq (insert i X)]
    have hcard : (insert i X).card = X.card + 1 := card_insert_of_notMem hi
    have hsum : ∑ T ∈ supports, w T * ((T ∩ X).card - 1) ≤
        ∑ T ∈ supports, w T * ((T ∩ insert i X).card - 1) := by
      apply sum_le_sum
      intro T _
      apply Nat.mul_le_mul_left
      exact Nat.sub_le_sub_right (card_le_card (inter_subset_inter_left (subset_insert i X))) 1
    exact Nat.add_lt_add_of_lt_of_le (by omega) hsum
  have Astar_card_drop_insert : ∀ (X : S) (i : Fin k), i ∉ X →
      (Astar (insert i X)).card + 1 ≤ (Astar X).card := by
    intro X i hi
    have hAsub : Astar (insert i X) ⊆ Astar X := Astar_anti (subset_insert i X)
    have hBsub : Bstar X ⊆ Bstar (insert i X) := Bstar_mono (subset_insert i X)
    have hopt1 := (mem_filter.mp (star_mem X)).2.2
    have hopt2 := (mem_filter.mp (star_mem (insert i X))).2.2
    dsimp only [cost] at hopt1 hopt2
    have hBsum : (Bstar X).sum wr ≤ (Bstar (insert i X)).sum wr :=
      sum_le_sum_of_subset hBsub
    have hglt := g_lt_insert X i hi
    have hAsum_lt : (Astar (insert i X)).sum u < (Astar X).sum u := by linarith
    have hne : Astar (insert i X) ≠ Astar X := by
      intro heq; rw [heq] at hAsum_lt; omega
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, hne⟩)
  have Astar_card_drop : ∀ {X Y : S}, X ⊆ Y → (Y \ X).card ≤ (Astar X \ Astar Y).card := by
    intro X Y hXY
    have hgen : ∀ (D : S), Disjoint X D → D.card ≤ (Astar X \ Astar (X ∪ D)).card := by
      intro D
      induction D using Finset.induction_on with
      | empty => simp
      | @insert i D hi ih =>
        intro hdisj
        have hdisjD : Disjoint X D := Disjoint.mono_right (subset_insert i D) hdisj
        have hiX : i ∉ X := fun h => disjoint_left.mp hdisj h (mem_insert_self i D)
        have hiXD : i ∉ X ∪ D := by
          rw [mem_union]; push_neg; exact ⟨hiX, hi⟩
        have h1 := ih hdisjD
        have h2 := Astar_card_drop_insert (X ∪ D) i hiXD
        have hsub1 : Astar (X ∪ D) ⊆ Astar X := Astar_anti subset_union_left
        have hsub2 : Astar (insert i (X ∪ D)) ⊆ Astar (X ∪ D) := Astar_anti (subset_insert i _)
        have hsub3 : Astar (insert i (X ∪ D)) ⊆ Astar X := Subset.trans hsub2 hsub1
        rw [union_insert, card_insert_of_notMem hi, card_sdiff_of_subset hsub3]
        rw [card_sdiff_of_subset hsub1] at h1
        have hc1 := card_le_card hsub1
        have hc2 := card_le_card hsub2
        omega
    have h := hgen (Y \ X) disjoint_sdiff_self_right
    rwa [union_sdiff_of_subset hXY] at h
  let P : ℕ → S := fun m => Finset.univ.filter (fun i : Fin k => i.val < m * d)
  let G : Fin b → S := fun j =>
    Finset.univ.filter (fun i : Fin k => j.val * d ≤ i.val ∧ i.val < (j.val + 1) * d)
  have hbd : b * d ≤ k := Nat.mul_div_le k b
  have hP_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → P m₁ ⊆ P m₂ := by
    intro m₁ m₂ hm i hi
    simp only [P, mem_filter, mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.mul_le_mul_right d hm)
  have hP0 : P 0 = ∅ := by
    exact Finset.filter_eq_empty_iff.mpr (fun i _ => by simp)
  have hP_succ : ∀ j : Fin b, P (j.val + 1) = P j.val ∪ G j := by
    intro j; ext i
    rw [mem_union]
    simp only [P, G, mem_filter, mem_univ, true_and]
    have hle : j.val * d ≤ (j.val + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ _)
    omega
  have hPG_disj : ∀ j : Fin b, Disjoint (P j.val) (G j) := by
    intro j
    rw [disjoint_left]
    intro i h1 h2
    simp only [P, G, mem_filter, mem_univ, true_and] at h1 h2
    omega
  have hG_card : ∀ j : Fin b, (G j).card = d := by
    intro j
    have hmul : (j.val + 1) * d ≤ k := le_trans (Nat.mul_le_mul_right d j.isLt) hbd
    have hsucc : (j.val + 1) * d = j.val * d + d := Nat.succ_mul j.val d
    let f : Fin d ↪ Fin k :=
      ⟨fun m => ⟨j.val * d + m.val, by omega⟩,
       fun m₁ m₂ h => Fin.ext (by simp [Fin.mk.injEq] at h; omega)⟩
    have himg : Finset.univ.map f = G j := by
      ext i
      simp only [mem_map, mem_univ, true_and, G, mem_filter]
      constructor
      · rintro ⟨m, rfl⟩
        change j.val * d ≤ j.val * d + m.val ∧ j.val * d + m.val < (j.val + 1) * d
        omega
      · rintro ⟨h1, h2⟩
        refine ⟨⟨i.val - j.val * d, by omega⟩, ?_⟩
        ext
        change j.val * d + (i.val - j.val * d) = i.val
        omega
    rw [← himg, card_map, card_univ, Fintype.card_fin]
  have hPb_card : (P b).card = b * d := by
    let f : Fin (b * d) ↪ Fin k :=
      ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hbd⟩,
       fun m₁ m₂ h => Fin.ext (by simpa [Fin.mk.injEq] using h)⟩
    have himg : Finset.univ.map f = P b := by
      ext i
      simp only [mem_map, mem_univ, true_and, P, mem_filter]
      constructor
      · rintro ⟨m, rfl⟩; exact m.isLt
      · intro hi; exact ⟨⟨i.val, hi⟩, by ext; rfl⟩
    rw [← himg, card_map, card_univ, Fintype.card_fin]
  let L : Fin b → Finset (Fin (k + t)) := fun j => Astar (P j.val) \ Astar (P (j.val + 1))
  let R : Fin b → Finset (Fin r) := fun j => Bstar (P (j.val + 1)) \ Bstar (P j.val)
  have hL_ge : ∀ j : Fin b, d ≤ (L j).card := by
    intro j
    have hsub : P j.val ⊆ P (j.val + 1) := hP_mono (Nat.le_succ _)
    have hdrop := Astar_card_drop hsub
    have hsdiff : P (j.val + 1) \ P j.val = G j := by
      rw [hP_succ j, union_sdiff_cancel_left (hPG_disj j)]
    rw [hsdiff, hG_card j] at hdrop
    exact hdrop
  have hL_sum : ∑ j : Fin b, (L j).card = (Astar (P 0)).card - (Astar (P b)).card := by
    have htele : ∀ m : ℕ, ∑ j ∈ Finset.range m, (Astar (P j) \ Astar (P (j + 1))).card =
        (Astar (P 0)).card - (Astar (P m)).card := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih]
        have h1 : Astar (P (m + 1)) ⊆ Astar (P m) := Astar_anti (hP_mono (Nat.le_succ m))
        have h2 : Astar (P m) ⊆ Astar (P 0) := Astar_anti (hP_mono (Nat.zero_le m))
        rw [card_sdiff_of_subset h1]
        have hc1 := card_le_card h1
        have hc2 := card_le_card h2
        omega
    exact (Fin.sum_univ_eq_sum_range (fun j => (Astar (P j) \ Astar (P (j + 1))).card) b).trans (htele b)
  have htail : k - b * d ≤ (Astar (P b)).card := by
    have hdrop := Astar_card_drop (subset_univ (P b))
    have h1 : (Finset.univ \ P b).card = k - b * d := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hPb_card]
    have h2 : (Astar (P b) \ Astar Finset.univ).card ≤ (Astar (P b)).card :=
      card_le_card sdiff_subset
    omega
  have hA0_le : (Astar (P 0)).card ≤ k + t := by
    simpa [Fintype.card_fin] using card_le_card (subset_univ (Astar (P 0)))
  let tight : Finset (Fin b) := Finset.univ.filter (fun j => (L j).card = d)
  have htight_card : b - t ≤ tight.card := by
    have hsum_excess : ∑ j : Fin b, ((L j).card - d) ≤ t := by
      have hsplit : ∑ j : Fin b, ((L j).card - d) + ∑ _j : Fin b, d = ∑ j : Fin b, (L j).card := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        exact Nat.sub_add_cancel (hL_ge j)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsplit
      omega
    have hnon : (Finset.univ \ tight).card ≤ ∑ j : Fin b, ((L j).card - d) := by
      calc (Finset.univ \ tight).card
          = ∑ _j ∈ Finset.univ \ tight, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ \ tight, ((L j).card - d) := by
            apply sum_le_sum
            intro j hj
            simp only [tight, mem_sdiff, mem_univ, true_and, mem_filter] at hj
            have := hL_ge j
            omega
        _ ≤ ∑ j : Fin b, ((L j).card - d) := sum_le_sum_of_subset (subset_univ _)
    have htc : (Finset.univ \ tight).card = b - tight.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hR_ge : ∀ j ∈ tight, 2 ^ d - d - 1 ≤ (R j).card := by
    intro j hj
    have hLj_card : (L j).card = d := (mem_filter.mp hj).2
    let P0 := P j.val
    let G0 := G j
    let P1 := P (j.val + 1)
    let L0 := L j
    let R0 := R j
    have hP1_eq : P1 = P0 ∪ G0 := hP_succ j
    have hdisjPG : Disjoint P0 G0 := hPG_disj j
    have hG0_card : G0.card = d := hG_card j
    have hA1_sub_A0 : Astar P1 ⊆ Astar P0 := Astar_anti (hP_mono (Nat.le_succ _))
    have hB0_sub_B1 : Bstar P0 ⊆ Bstar P1 := Bstar_mono (hP_mono (Nat.le_succ _))
    have hAY_card : ∀ {Y : S}, Y ⊆ G0 → (Astar (P0 ∪ Y) \ Astar P1).card = d - Y.card := by
      intro Y hYG
      have h1 : P0 ⊆ P0 ∪ Y := subset_union_left
      have h2 : P0 ∪ Y ⊆ P1 := by rw [hP1_eq]; exact union_subset_union_right hYG
      have hdrop1 := Astar_card_drop h1
      have hdrop2 := Astar_card_drop h2
      have hd1 : (P0 ∪ Y) \ P0 = Y := union_sdiff_cancel_left (Disjoint.mono_right hYG hdisjPG)
      have hd2 : P1 \ (P0 ∪ Y) = G0 \ Y := by
        rw [hP1_eq]
        ext x
        constructor
        · intro hx
          rw [mem_sdiff, mem_union, mem_union] at hx
          rcases hx with ⟨hx0 | hxG, hnot⟩
          · exact False.elim (hnot (Or.inl hx0))
          · exact mem_sdiff.mpr ⟨hxG, fun hxY => hnot (Or.inr hxY)⟩
        · intro hx
          rw [mem_sdiff] at hx ⊢
          rw [mem_union, mem_union]
          refine ⟨Or.inr hx.1, ?_⟩
          rintro (hx0 | hxY')
          · exact disjoint_left.mp hdisjPG hx0 hx.1
          · exact hx.2 hxY'
      rw [hd1] at hdrop1
      rw [hd2, card_sdiff_of_subset hYG, hG0_card] at hdrop2
      have hsubA1 : Astar P1 ⊆ Astar (P0 ∪ Y) := Astar_anti h2
      have hsubA2 : Astar (P0 ∪ Y) ⊆ Astar P0 := Astar_anti h1
      have hL0_eq : (Astar P0 \ Astar P1).card = d := hLj_card
      rw [card_sdiff_of_subset hA1_sub_A0] at hL0_eq
      rw [card_sdiff_of_subset hsubA2] at hdrop1
      rw [card_sdiff_of_subset hsubA1] at hdrop2 ⊢
      have hc1 := card_le_card hsubA1
      have hc2 := card_le_card hsubA2
      have hYc : Y.card ≤ d := by rw [← hG0_card]; exact card_le_card hYG
      omega
    have hex_a : ∀ i : Fin k, i ∈ G0 → ∃ a ∈ L0, Astar (P0 ∪ {i}) \ Astar P1 = L0.erase a := by
      intro i hi
      have hsub : Astar (P0 ∪ {i}) \ Astar P1 ⊆ L0 :=
        sdiff_subset_sdiff (Astar_anti subset_union_left) (Subset.refl _)
      have hcard_sdiff : (L0 \ (Astar (P0 ∪ {i}) \ Astar P1)).card = 1 := by
        rw [card_sdiff_of_subset hsub, hLj_card, hAY_card (singleton_subset_iff.mpr hi), card_singleton]
        have : 1 ≤ d := by
          rw [← hG0_card]
          exact card_pos.mpr ⟨i, hi⟩
        omega
      rcases card_eq_one.mp hcard_sdiff with ⟨a, ha⟩
      have haL0 : a ∈ L0 := (mem_sdiff.mp (ha ▸ mem_singleton_self a)).1
      refine ⟨a, haL0, ?_⟩
      ext x
      simp only [mem_erase]
      constructor
      · intro hx
        refine ⟨?_, hsub hx⟩
        intro hxa
        subst hxa
        have := mem_sdiff.mp (ha ▸ mem_singleton_self x)
        exact this.2 hx
      · rintro ⟨hxa, hxL0⟩
        by_contra hnot
        have hxmem : x ∈ L0 \ (Astar (P0 ∪ {i}) \ Astar P1) := mem_sdiff.mpr ⟨hxL0, hnot⟩
        rw [ha, mem_singleton] at hxmem
        exact hxa hxmem
    let a : Fin k → Fin (k + t) := fun i =>
      if h : i ∈ G0 then Classical.choose (hex_a i h) else ⟨0, by omega⟩
    have ha_mem : ∀ {i}, i ∈ G0 → a i ∈ L0 := by
      intro i hi
      dsimp only [a]
      rw [dif_pos hi]
      exact (Classical.choose_spec (hex_a i hi)).1
    have ha_eq : ∀ {i}, i ∈ G0 → Astar (P0 ∪ {i}) \ Astar P1 = L0.erase (a i) := by
      intro i hi
      dsimp only [a]
      rw [dif_pos hi]
      exact (Classical.choose_spec (hex_a i hi)).2
    have ha_Astar : ∀ {i}, i ∈ G0 → Astar (P0 ∪ {i}) = (Astar P0).erase (a i) := by
      intro i hi
      have hsub1 : Astar P1 ⊆ Astar (P0 ∪ {i}) :=
        Astar_anti (by rw [hP1_eq]; exact union_subset_union_right (singleton_subset_iff.mpr hi))
      have hsub2 : Astar (P0 ∪ {i}) ⊆ Astar P0 := Astar_anti subset_union_left
      have ha_not_A1 : a i ∉ Astar P1 := (mem_sdiff.mp (ha_mem hi)).2
      ext x
      constructor
      · intro hx
        by_cases hx1 : x ∈ Astar P1
        · exact mem_erase.mpr ⟨fun h => ha_not_A1 (h ▸ hx1), hsub2 hx⟩
        · have hxm : x ∈ Astar (P0 ∪ {i}) \ Astar P1 := mem_sdiff.mpr ⟨hx, hx1⟩
          rw [ha_eq hi, mem_erase] at hxm
          exact mem_erase.mpr ⟨hxm.1, hsub2 hx⟩
      · intro hx
        rw [mem_erase] at hx
        by_cases hx1 : x ∈ Astar P1
        · exact hsub1 hx1
        · have hxm : x ∈ L0.erase (a i) := mem_erase.mpr ⟨hx.1, mem_sdiff.mpr ⟨hx.2, hx1⟩⟩
          rw [← ha_eq hi, mem_sdiff] at hxm
          exact hxm.1
    have ha_inj : Set.InjOn a G0 := by
      intro i₁ hi₁ i₂ hi₂ heq
      by_contra hne
      have hAeq : Astar (P0 ∪ {i₁}) = Astar (P0 ∪ {i₂}) := by
        rw [ha_Astar hi₁, ha_Astar hi₂, heq]
      have hinter : (P0 ∪ {i₁}) ∩ (P0 ∪ {i₂}) = P0 := by
        ext x
        constructor
        · intro hx
          rw [mem_inter, mem_union, mem_union, mem_singleton, mem_singleton] at hx
          rcases hx with ⟨hx0 | rfl, hx0' | h12⟩
          · exact hx0
          · exact hx0
          · exact hx0'
          · exact False.elim (hne h12)
        · intro hx0
          exact mem_inter.mpr ⟨mem_union_left _ hx0, mem_union_left _ hx0⟩
      have hopt1 := (mem_filter.mp (star_mem (P0 ∪ {i₁}))).2
      have hopt2 := (mem_filter.mp (star_mem (P0 ∪ {i₂}))).2
      have hleg : legal E P0 (Astar (P0 ∪ {i₁})) (Bstar (P0 ∪ {i₁}) ∩ Bstar (P0 ∪ {i₂})) := by
        have := legal_union_inter hopt1.1 hopt2.1
        rwa [hinter, hAeq, union_idempotent, ← hAeq] at this
      have hge := (hhost P0).2 _ _ hleg
      have hBle : (Bstar (P0 ∪ {i₁}) ∩ Bstar (P0 ∪ {i₂})).sum wr ≤ (Bstar (P0 ∪ {i₁})).sum wr :=
        sum_le_sum_of_subset inter_subset_left
      have hi1_not_P0 : i₁ ∉ P0 := fun h => disjoint_left.mp hdisjPG h hi₁
      have hglt : g P0 < g (P0 ∪ {i₁}) := by
        have hEq : P0 ∪ {i₁} = insert i₁ P0 := by rw [union_comm, singleton_union]
        rw [hEq]
        exact g_lt_insert P0 i₁ hi1_not_P0
      dsimp only [cost] at hopt1 hge
      linarith
    have hAY_eq : ∀ {Y : S}, Y ⊆ G0 → Astar (P0 ∪ Y) \ Astar P1 = L0 \ Y.image a := by
      intro Y hYG
      have hsub : Astar (P0 ∪ Y) \ Astar P1 ⊆ L0 \ Y.image a := by
        intro x hx
        rw [mem_sdiff] at hx ⊢
        refine ⟨mem_sdiff.mpr ⟨Astar_anti subset_union_left hx.1, hx.2⟩, ?_⟩
        intro himg
        rw [mem_image] at himg
        rcases himg with ⟨i, hiY, rfl⟩
        have hiG : i ∈ G0 := hYG hiY
        have hsubi : P0 ∪ {i} ⊆ P0 ∪ Y :=
          union_subset_union_right (singleton_subset_iff.mpr hiY)
        have hxi : a i ∈ Astar (P0 ∪ {i}) := Astar_anti hsubi hx.1
        rw [ha_Astar hiG] at hxi
        exact (mem_erase.mp hxi).1 rfl
      have himg_sub : Y.image a ⊆ L0 := by
        intro x hx
        rw [mem_image] at hx
        rcases hx with ⟨i, hiY, rfl⟩
        exact ha_mem (hYG hiY)
      have hcard_eq : (Astar (P0 ∪ Y) \ Astar P1).card = (L0 \ Y.image a).card := by
        rw [hAY_card hYG, card_sdiff_of_subset himg_sub, hLj_card,
            card_image_of_injOn (ha_inj.mono (by exact_mod_cast hYG))]
      exact eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hA_sum : ∀ {Y : S}, Y ⊆ G0 →
        (((Astar (P0 ∪ Y)).sum u : ℕ) : ℤ) =
          (((Astar P0).sum u : ℕ) : ℤ) - ∑ i ∈ G0, if i ∈ Y then (u (a i) : ℤ) else 0 := by
      intro Y hYG
      have h1 : Astar P1 ⊆ Astar (P0 ∪ Y) :=
        Astar_anti (by rw [hP1_eq]; exact union_subset_union_right hYG)
      have hdisj1 : Disjoint (Astar P1) (Astar (P0 ∪ Y) \ Astar P1) := disjoint_sdiff_self_right
      have hdisj2 : Disjoint (Astar P1) L0 := disjoint_sdiff_self_right
      have hu1 : Astar (P0 ∪ Y) = Astar P1 ∪ (Astar (P0 ∪ Y) \ Astar P1) :=
        (union_sdiff_of_subset h1).symm
      have hu2 : Astar P0 = Astar P1 ∪ L0 := (union_sdiff_of_subset hA1_sub_A0).symm
      have himg_sub : Y.image a ⊆ L0 := by
        intro x hx; rw [mem_image] at hx; rcases hx with ⟨i, hiY, rfl⟩; exact ha_mem (hYG hiY)
      have hL_split : L0 = (L0 \ Y.image a) ∪ Y.image a := (sdiff_union_of_subset himg_sub).symm
      have hsum_img : (Y.image a).sum u = ∑ i ∈ Y, u (a i) :=
        sum_image (ha_inj.mono (by exact_mod_cast hYG))
      have hsum_A : (Astar (P0 ∪ Y)).sum u + ∑ i ∈ Y, u (a i) = (Astar P0).sum u := by
        rw [hu1, sum_union hdisj1, hAY_eq hYG, hu2, sum_union hdisj2, ← hsum_img]
        have hdisj3 : Disjoint (L0 \ Y.image a) (Y.image a) := sdiff_disjoint
        have hLsum : L0.sum u = (L0 \ Y.image a).sum u + (Y.image a).sum u := by
          conv_lhs => rw [hL_split]
          exact sum_union hdisj3
        linarith
      have hfilt : (∑ i ∈ G0, if i ∈ Y then (u (a i) : ℤ) else 0) = ∑ i ∈ Y, (u (a i) : ℤ) := by
        rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hYG]
      rw [hfilt]
      have hcast : (((Astar (P0 ∪ Y)).sum u : ℕ) : ℤ) + ∑ i ∈ Y, (u (a i) : ℤ) =
          (((Astar P0).sum u : ℕ) : ℤ) := by
        exact_mod_cast hsum_A
      linarith
    let Nh : Fin r → S := fun h => G0.filter (fun i => (a i, Sum.inr h) ∈ E)
    have hB_sum : ∀ {Y : S}, Y ⊆ G0 →
        (((Bstar (P0 ∪ Y)).sum wr : ℕ) : ℤ) =
          (((Bstar P0).sum wr : ℕ) : ℤ) + ∑ h ∈ R0, if (Nh h ∩ Y).Nonempty then (wr h : ℤ) else 0 := by
      intro Y hYG
      let Bcand : Finset (Fin r) := Bstar P0 ∪ R0.filter (fun h => (Nh h ∩ Y).Nonempty)
      have hleg_cand : legal E (P0 ∪ Y) (Astar (P0 ∪ Y)) Bcand := by
        intro e he
        by_cases hxA : e.1 ∈ Astar (P0 ∪ Y)
        · exact Or.inl hxA
        · by_cases hx0 : e.1 ∈ Astar P0
          · have hx1 : e.1 ∉ Astar P1 := fun h => hxA (Astar_anti (by rw [hP1_eq]; exact union_subset_union_right hYG) h)
            have hxL0 : e.1 ∈ L0 := mem_sdiff.mpr ⟨hx0, hx1⟩
            have hx_not : e.1 ∉ L0 \ Y.image a := by
              rw [← hAY_eq hYG, mem_sdiff]; intro h; exact hxA h.1
            have hx_img : e.1 ∈ Y.image a := by
              by_contra hni; exact hx_not (mem_sdiff.mpr ⟨hxL0, hni⟩)
            rw [mem_image] at hx_img
            rcases hx_img with ⟨i, hiY, he1⟩
            have hiG : i ∈ G0 := hYG hiY
            have hopti := (mem_filter.mp (star_mem (P0 ∪ {i}))).2.1
            have hnoti : e.1 ∉ Astar (P0 ∪ {i}) := by
              rw [← he1, ha_Astar hiG]; exact notMem_erase _ _
            have hcov := (hopti e he).resolve_left hnoti
            right
            cases hv : e.2 with
            | inl i' =>
              rw [hv] at hcov; simp only [Sum.elim_inl] at hcov ⊢
              exact (union_subset_union_right (singleton_subset_iff.mpr hiY)) hcov
            | inr h =>
              rw [hv] at hcov; simp only [Sum.elim_inr] at hcov ⊢
              by_cases hB0 : h ∈ Bstar P0
              · exact mem_union_left _ hB0
              · apply mem_union_right
                have hB1 : h ∈ Bstar P1 :=
                  Bstar_mono (by rw [hP1_eq]; exact union_subset_union_right (singleton_subset_iff.mpr hiG)) hcov
                refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hB1, hB0⟩, ⟨i, mem_inter.mpr ⟨?_, hiY⟩⟩⟩
                refine mem_filter.mpr ⟨hiG, ?_⟩
                have heq_e : e = (a i, Sum.inr h) := Prod.ext he1.symm hv
                rwa [← heq_e]
          · have hopt0 := (mem_filter.mp (star_mem P0)).2.1
            have hcov := (hopt0 e he).resolve_left hx0
            right
            cases hv : e.2 with
            | inl i' =>
              rw [hv] at hcov; simp only [Sum.elim_inl] at hcov ⊢
              exact mem_union_left _ hcov
            | inr h =>
              rw [hv] at hcov; simp only [Sum.elim_inr] at hcov ⊢
              exact mem_union_left _ hcov
      have hcand_sub : Bcand ⊆ Bstar (P0 ∪ Y) := by
        intro h hh
        rw [mem_union] at hh
        rcases hh with h0 | hR
        · exact Bstar_mono subset_union_left h0
        · rw [mem_filter] at hR
          rcases hR.2 with ⟨i, hi⟩
          rw [mem_inter] at hi
          have hiN := mem_filter.mp hi.1
          have hiY := hi.2
          have hnotA : a i ∉ Astar (P0 ∪ Y) := by
            have hsubi : P0 ∪ {i} ⊆ P0 ∪ Y :=
              union_subset_union_right (singleton_subset_iff.mpr hiY)
            intro hmem
            have := Astar_anti hsubi hmem
            rw [ha_Astar hiN.1] at this
            exact (mem_erase.mp this).1 rfl
          have hoptY := (mem_filter.mp (star_mem (P0 ∪ Y))).2.1
          have hcov := (hoptY (a i, Sum.inr h) hiN.2).resolve_left hnotA
          simpa using hcov
      have hoptY := (mem_filter.mp (star_mem (P0 ∪ Y))).2.2
      have hge := (hhost (P0 ∪ Y)).2 _ _ hleg_cand
      have hle : Bcand.sum wr ≤ (Bstar (P0 ∪ Y)).sum wr := sum_le_sum_of_subset hcand_sub
      dsimp only [cost] at hoptY hge
      have hBeq : (Bstar (P0 ∪ Y)).sum wr = Bcand.sum wr := by linarith
      have hdisjB : Disjoint (Bstar P0) (R0.filter (fun h => (Nh h ∩ Y).Nonempty)) :=
        Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right
      rw [hBeq, sum_union hdisjB]
      push_cast
      rw [← sum_filter]
    have hsurj : G0.powerset.filter (fun T => 2 ≤ T.card) ⊆ R0.image Nh := by
      intro T hT
      simp only [mem_filter, mem_powerset] at hT
      rcases hT with ⟨hTG0, hTcard⟩
      have hTne : T.Nonempty := card_pos.mp (by omega)
      let Yof : S → S := fun Z => (G0 \ T) ∪ Z
      have hYof_sub : ∀ Z ∈ T.powerset, Yof Z ⊆ G0 := by
        intro Z hZ
        exact union_subset sdiff_subset ((mem_powerset.mp hZ).trans hTG0)
      have htot0 : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
          ((((Astar (P0 ∪ Yof Z)).sum u : ℕ) : ℤ) + (((Bstar (P0 ∪ Yof Z)).sum wr : ℕ) : ℤ) +
            ((g (P0 ∪ Yof Z) : ℕ) : ℤ)) = 0 := by
        have hconst : ∀ Z ∈ T.powerset,
            (((Astar (P0 ∪ Yof Z)).sum u : ℕ) : ℤ) + (((Bstar (P0 ∪ Yof Z)).sum wr : ℕ) : ℤ) +
              ((g (P0 ∪ Yof Z) : ℕ) : ℤ) = (c : ℤ) := by
          intro Z _
          have hopt := (mem_filter.mp (star_mem (P0 ∪ Yof Z))).2.2
          dsimp only [cost] at hopt
          exact_mod_cast hopt
        rw [sum_congr rfl (fun Z hZ => by rw [hconst Z hZ])]
        exact altSum_const hTne (c : ℤ)
      have hA_alt : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (((Astar (P0 ∪ Yof Z)).sum u : ℕ) : ℤ) = 0 := by
        rw [sum_congr rfl (fun Z hZ => by rw [hA_sum (hYof_sub Z hZ), mul_sub])]
        rw [sum_sub_distrib, altSum_const hTne, zero_sub, neg_eq_zero]
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_eq_zero
        intro i _
        exact altSum_mem hTcard i (u (a i) : ℤ)
      have hB_alt : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (((Bstar (P0 ∪ Yof Z)).sum wr : ℕ) : ℤ) =
          -(∑ h ∈ R0, if Nh h = T then (wr h : ℤ) else 0) := by
        rw [sum_congr rfl (fun Z hZ => by rw [hB_sum (hYof_sub Z hZ), mul_add])]
        rw [sum_add_distrib, altSum_const hTne, zero_add]
        simp_rw [mul_sum]
        rw [sum_comm, ← sum_neg_distrib]
        apply sum_congr rfl
        intro h _
        have hNh_sub : Nh h ⊆ G0 := filter_subset _ _
        have := altSum_inter_nonempty hTG0 hNh_sub hTne (wr h : ℤ)
        simpa [Yof, apply_ite Neg.neg] using this
      have hg_alt : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * ((g (P0 ∪ Yof Z) : ℕ) : ℤ) =
          ∑ S0 ∈ supports, if Disjoint S0 P0 ∧ S0 ∩ G0 = T then (w S0 : ℤ) else 0 := by
        have hg_split : ∀ Z ∈ T.powerset,
            ((g (P0 ∪ Yof Z) : ℕ) : ℤ) =
              ((P0.card : ℤ) + ∑ i ∈ G0, if i ∈ Yof Z then (1 : ℤ) else 0) +
              ∑ S0 ∈ supports, (w S0 : ℤ) * (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ) := by
          intro Z hZ
          have hYG := hYof_sub Z hZ
          have hdisjPY : Disjoint P0 (Yof Z) := Disjoint.mono_right hYG hdisjPG
          have hcardY : ((Yof Z).card : ℤ) = ∑ i ∈ G0, if i ∈ Yof Z then (1 : ℤ) else 0 := by
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hYG]
            simp
          rw [hg_eq (P0 ∪ Yof Z), card_union_of_disjoint hdisjPY]
          push_cast
          rw [hcardY]
        rw [sum_congr rfl (fun Z hZ => by rw [hg_split Z hZ, mul_add])]
        rw [sum_add_distrib]
        have hlin0 : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
            ((P0.card : ℤ) + ∑ i ∈ G0, if i ∈ Yof Z then (1 : ℤ) else 0) = 0 := by
          simp_rw [mul_add]
          rw [sum_add_distrib, altSum_const hTne, zero_add]
          simp_rw [mul_sum]
          rw [sum_comm]
          apply sum_eq_zero
          intro i _
          exact altSum_mem hTcard i 1
        rw [hlin0, zero_add]
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro S0 _
        by_cases hDP : Disjoint S0 P0
        · have hinter : ∀ Z ∈ T.powerset,
              (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ) =
                (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (1 : ℤ) else 0) -
                  (if ((S0 ∩ G0) ∩ Yof Z).Nonempty then (1 : ℤ) else 0) := by
            intro Z hZ
            have hYG := hYof_sub Z hZ
            have heq_inter : S0 ∩ (P0 ∪ Yof Z) = (S0 ∩ G0) ∩ Yof Z := by
              rw [inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hDP, empty_union,
                  inter_assoc, inter_eq_right.mpr hYG]
            rw [heq_inter]
            have hsum_c : (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (1 : ℤ) else 0) =
                (((S0 ∩ G0) ∩ Yof Z).card : ℤ) := by
              rw [← sum_filter, filter_mem_eq_inter]
              simp
            rw [hsum_c]
            by_cases hne : ((S0 ∩ G0) ∩ Yof Z).Nonempty
            · have hpos : 1 ≤ ((S0 ∩ G0) ∩ Yof Z).card := card_pos.mpr hne
              simp only [hne, ↓reduceIte]
              omega
            · have h0 : ((S0 ∩ G0) ∩ Yof Z).card = 0 :=
                card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hne)
              simp only [hne, ↓reduceIte, h0, Nat.zero_sub, Nat.cast_zero, sub_zero]
          have hS_step : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
              ((w S0 : ℤ) * (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ)) =
              ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
                (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (w S0 : ℤ) else 0) -
              ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
                (if ((S0 ∩ G0) ∩ Yof Z).Nonempty then (w S0 : ℤ) else 0) := by
            rw [← sum_sub_distrib]
            apply sum_congr rfl
            intro Z hZ
            rw [hinter Z hZ, mul_sub, mul_sum]
            have h1 : ∑ x ∈ S0 ∩ G0, (w S0 : ℤ) * (if x ∈ Yof Z then (1 : ℤ) else 0) =
                ∑ x ∈ S0 ∩ G0, if x ∈ Yof Z then (w S0 : ℤ) else 0 := by
              apply sum_congr rfl; intro x _; split_ifs <;> ring
            have h2 : (w S0 : ℤ) * (if ((S0 ∩ G0) ∩ Yof Z).Nonempty then (1 : ℤ) else 0) =
                if ((S0 ∩ G0) ∩ Yof Z).Nonempty then (w S0 : ℤ) else 0 := by
              split_ifs <;> ring
            rw [h1, h2, mul_sub]
          rw [hS_step]
          have hlinS : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
              (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (w S0 : ℤ) else 0) = 0 := by
            simp_rw [mul_sum]
            rw [sum_comm]
            apply sum_eq_zero
            intro i _
            exact altSum_mem hTcard i (w S0 : ℤ)
          rw [hlinS, zero_sub, altSum_inter_nonempty hTG0 inter_subset_right hTne (w S0 : ℤ)]
          simp [hDP, apply_ite Neg.neg]
        · have hneP : (S0 ∩ P0).Nonempty := by
            rw [nonempty_iff_ne_empty]
            intro hemp
            exact hDP (disjoint_iff_inter_eq_empty.mpr hemp)
          have hposP : 1 ≤ (S0 ∩ P0).card := card_pos.mpr hneP
          have hlin_case : ∀ Z ∈ T.powerset,
              (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ) =
                (((S0 ∩ P0).card - 1 : ℕ) : ℤ) +
                  ∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (1 : ℤ) else 0 := by
            intro Z hZ
            have hYG := hYof_sub Z hZ
            have hdisj_int : Disjoint (S0 ∩ P0) (S0 ∩ Yof Z) :=
              Disjoint.mono inter_subset_right inter_subset_right (Disjoint.mono_right hYG hdisjPG)
            have hc_union : (S0 ∩ (P0 ∪ Yof Z)).card = (S0 ∩ P0).card + (S0 ∩ Yof Z).card := by
              rw [inter_union_distrib_left, card_union_of_disjoint hdisj_int]
            have hsum_c : (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (1 : ℤ) else 0) = ((S0 ∩ Yof Z).card : ℤ) := by
              rw [← sum_filter, filter_mem_eq_inter, inter_assoc, inter_eq_right.mpr hYG]
              simp
            rw [hc_union, hsum_c]
            omega
          have hzero_case : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
              ((w S0 : ℤ) * (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ)) = 0 := by
            have hrew : ∀ Z ∈ T.powerset,
                (-1 : ℤ) ^ Z.card * ((w S0 : ℤ) * (((S0 ∩ (P0 ∪ Yof Z)).card - 1 : ℕ) : ℤ)) =
                  (-1 : ℤ) ^ Z.card * ((w S0 : ℤ) * (((S0 ∩ P0).card - 1 : ℕ) : ℤ)) +
                  (-1 : ℤ) ^ Z.card * (∑ i ∈ S0 ∩ G0, if i ∈ Yof Z then (w S0 : ℤ) else 0) := by
              intro Z hZ
              rw [hlin_case Z hZ, mul_add, mul_sum]
              have h1 : ∑ x ∈ S0 ∩ G0, (w S0 : ℤ) * (if x ∈ Yof Z then (1 : ℤ) else 0) =
                  ∑ x ∈ S0 ∩ G0, if x ∈ Yof Z then (w S0 : ℤ) else 0 := by
                apply sum_congr rfl; intro x _; split_ifs <;> ring
              rw [h1, mul_add]
            rw [sum_congr rfl hrew, sum_add_distrib, altSum_const hTne, zero_add]
            simp_rw [mul_sum]
            rw [sum_comm]
            apply sum_eq_zero
            intro i _
            exact altSum_mem hTcard i (w S0 : ℤ)
          rw [hzero_case]
          simp [hDP]
      have hcomb : ∑ h ∈ R0, (if Nh h = T then (wr h : ℤ) else 0) =
          ∑ S0 ∈ supports, if Disjoint S0 P0 ∧ S0 ∩ G0 = T then (w S0 : ℤ) else 0 := by
        have hsum_eq : ∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card *
            ((((Astar (P0 ∪ Yof Z)).sum u : ℕ) : ℤ) + (((Bstar (P0 ∪ Yof Z)).sum wr : ℕ) : ℤ) +
              ((g (P0 ∪ Yof Z) : ℕ) : ℤ)) =
            (∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (((Astar (P0 ∪ Yof Z)).sum u : ℕ) : ℤ)) +
            (∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * (((Bstar (P0 ∪ Yof Z)).sum wr : ℕ) : ℤ)) +
            (∑ Z ∈ T.powerset, (-1 : ℤ) ^ Z.card * ((g (P0 ∪ Yof Z) : ℕ) : ℤ)) := by
          simp_rw [mul_add, sum_add_distrib]
        rw [hsum_eq, hA_alt, hB_alt, hg_alt] at htot0
        omega
      have hT_supp : T ∈ supports := by
        simp only [supports, mem_filter, mem_powerset]
        exact ⟨subset_univ T, hTcard⟩
      have hT_cond : Disjoint T P0 ∧ T ∩ G0 = T :=
        ⟨(Disjoint.mono_right hTG0 hdisjPG).symm, inter_eq_left.mpr hTG0⟩
      have hRHS_pos : (0 : ℤ) < ∑ S0 ∈ supports,
          if Disjoint S0 P0 ∧ S0 ∩ G0 = T then (w S0 : ℤ) else 0 := by
        have hle : (if Disjoint T P0 ∧ T ∩ G0 = T then (w T : ℤ) else 0) ≤
            ∑ S0 ∈ supports, if Disjoint S0 P0 ∧ S0 ∩ G0 = T then (w S0 : ℤ) else 0 :=
          single_le_sum (f := fun S0 => if Disjoint S0 P0 ∧ S0 ∩ G0 = T then (w S0 : ℤ) else 0)
            (fun S0 _ => by split_ifs <;> positivity) hT_supp
        rw [if_pos hT_cond] at hle
        have hwT : 0 < w T := hw T hT_supp
        omega
      rw [← hcomb] at hRHS_pos
      have hex_h : ∃ h ∈ R0, Nh h = T := by
        by_contra hnone
        push_neg at hnone
        have h0 : ∑ h ∈ R0, (if Nh h = T then (wr h : ℤ) else 0) = 0 := by
          apply sum_eq_zero
          intro h hh
          simp [hnone h hh]
        omega
      rcases hex_h with ⟨h, hh, hNh⟩
      exact mem_image.mpr ⟨h, hh, hNh⟩
    calc 2 ^ d - d - 1
        = (G0.powerset.filter (fun T => 2 ≤ T.card)).card := by
            rw [card_powerset_ge_two, hG0_card]
      _ ≤ (R0.image Nh).card := card_le_card hsurj
      _ ≤ R0.card := card_image_le
  have hR_disj : Set.PairwiseDisjoint (tight : Set (Fin b)) R := by
    intro j₁ _ j₂ _ hne
    change Disjoint (R j₁) (R j₂)
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [R, mem_sdiff] at h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsub : Bstar (P (j₁.val + 1)) ⊆ Bstar (P j₂.val) :=
        Bstar_mono (hP_mono (Nat.succ_le_of_lt hlt))
      exact h2.2 (hsub h1.1)
    · have hsub : Bstar (P (j₂.val + 1)) ⊆ Bstar (P j₁.val) :=
        Bstar_mono (hP_mono (Nat.succ_le_of_lt hgt))
      exact h1.2 (hsub h2.1)
  calc (b - t) * (2 ^ d - d - 1)
      ≤ tight.card * (2 ^ d - d - 1) := Nat.mul_le_mul_right _ htight_card
    _ = ∑ _j ∈ tight, (2 ^ d - d - 1) := by simp
    _ ≤ ∑ j ∈ tight, (R j).card := sum_le_sum hR_ge
    _ = (tight.biUnion R).card := (card_biUnion hR_disj).symm
    _ ≤ (Finset.univ : Finset (Fin r)).card := card_le_card (subset_univ _)
    _ = r := by simp
