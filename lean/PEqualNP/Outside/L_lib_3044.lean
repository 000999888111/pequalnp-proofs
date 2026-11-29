import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3044_aux

open scoped BigOperators
open Finset PEqualNP.MetaComplexity

noncomputable section

open Classical

abbrev V (m : ℕ) := Fin (2 * m + 2)
abbrev E (m : ℕ) := V m × V m
abbrev PIdx (m : ℕ) := Fin 2 × Fin (2 * m + 2)

lemma fin2_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

def IsBipartitePaths {m : ℕ} (s l t r : V m) (f : PIdx m ≃ (V m ⊕ V m)) : Prop :=
  f (0, 0) = Sum.inl s ∧
  f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)),
    ∃ u v : V m,
      (f (j, i.castSucc) = Sum.inl u ∧ f (j, i.succ) = Sum.inr v) ∨
      (f (j, i.castSucc) = Sum.inr v ∧ f (j, i.succ) = Sum.inl u)

def IsPathEquiv {m : ℕ} (s l t r : V m) (f : PIdx m ≃ (V m ⊕ V m)) (D : Finset (E m)) : Prop :=
  D.card = 2 * (2 * m + 1) ∧
  f (0, 0) = Sum.inl s ∧
  f (1, 0) = Sum.inl l ∧
  ((f (0, Fin.last (2 * m + 1)) = Sum.inr t ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr r) ∨
   (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t)) ∧
  ∀ (j : Fin 2) (i : Fin (2 * m + 1)), ∃ e ∈ D,
    (f (j, i.castSucc) = Sum.inl e.1 ∧ f (j, i.succ) = Sum.inr e.2) ∨
    (f (j, i.castSucc) = Sum.inr e.2 ∧ f (j, i.succ) = Sum.inl e.1)

lemma IsPathEquiv.toBipartite {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (h : IsPathEquiv s l t r f D) : IsBipartitePaths s l t r f :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, fun j i =>
    let ⟨e, _, he⟩ := h.2.2.2.2 j i
    ⟨e.1, e.2, he⟩⟩

lemma parity_of_bipartite {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) (j : Fin 2) (k : Fin (2 * m + 2)) :
    (k.val % 2 = 0 → ∃ u, f (j, k) = Sum.inl u) ∧
    (k.val % 2 = 1 → ∃ v, f (j, k) = Sum.inr v) := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero =>
    constructor
    · intro _
      rcases fin2_cases j with rfl | rfl
      · exact ⟨s, hf.1⟩
      · exact ⟨l, hf.2.1⟩
    · intro h
      dsimp only at h
      omega
  | succ k ih =>
    have hk' : k < 2 * m + 2 := by omega
    have hik : k < 2 * m + 1 := by omega
    obtain ⟨ih0, ih1⟩ := ih hk'
    obtain ⟨u, v, huv⟩ := hf.2.2.2 j ⟨k, hik⟩
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro hmod
        dsimp only at hmod
        have hk1 : k % 2 = 1 := by omega
        obtain ⟨v', hv'⟩ := ih1 hk1
        change f (j, ⟨k, hk'⟩) = Sum.inl u at h1
        rw [hv'] at h1
        exact absurd h1 (by simp)
      · intro _
        exact ⟨v, h2⟩
    · constructor
      · intro _
        exact ⟨u, h2⟩
      · intro hmod
        dsimp only at hmod
        have hk0 : k % 2 = 0 := by omega
        obtain ⟨u', hu'⟩ := ih0 hk0
        change f (j, ⟨k, hk'⟩) = Sum.inr v at h1
        rw [hu'] at h1
        exact absurd h1 (by simp)

def pairToEdge {m : ℕ} (x y : V m ⊕ V m) : E m :=
  match x, y with
  | Sum.inl u, Sum.inr v => (u, v)
  | Sum.inr v, Sum.inl u => (u, v)
  | _, _ => (0, 0)

lemma pairToEdge_symm {m : ℕ} (x y : V m ⊕ V m) : pairToEdge x y = pairToEdge y x := by
  cases x <;> cases y <;> rfl

def stepEdge {m : ℕ} (f : PIdx m ≃ (V m ⊕ V m)) (j : Fin 2) (i : Fin (2 * m + 1)) : E m :=
  pairToEdge (f (j, i.castSucc)) (f (j, i.succ))

lemma stepEdge_spec {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) (j : Fin 2) (i : Fin (2 * m + 1)) :
    (i.val % 2 = 0 →
      f (j, i.castSucc) = Sum.inl (stepEdge f j i).1 ∧
      f (j, i.succ) = Sum.inr (stepEdge f j i).2) ∧
    (i.val % 2 = 1 →
      f (j, i.castSucc) = Sum.inr (stepEdge f j i).2 ∧
      f (j, i.succ) = Sum.inl (stepEdge f j i).1) := by
  have hc := parity_of_bipartite hf j i.castSucc
  have hs := parity_of_bipartite hf j i.succ
  constructor
  · intro hi
    obtain ⟨u, hu⟩ := hc.1 hi
    obtain ⟨v, hv⟩ := hs.2 (by simp [Fin.val_succ]; omega)
    have hse : stepEdge f j i = (u, v) := by simp [stepEdge, pairToEdge, hu, hv]
    rw [hse]
    exact ⟨hu, hv⟩
  · intro hi
    obtain ⟨v, hv⟩ := hc.2 hi
    obtain ⟨u, hu⟩ := hs.1 (by simp [Fin.val_succ]; omega)
    have hse : stepEdge f j i = (u, v) := by simp [stepEdge, pairToEdge, hu, hv]
    rw [hse]
    exact ⟨hv, hu⟩

lemma stepEdge_mem_of_equiv {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (h : IsPathEquiv s l t r f D) (j : Fin 2) (i : Fin (2 * m + 1)) :
    stepEdge f j i ∈ D := by
  obtain ⟨e, heD, he⟩ := h.2.2.2.2 j i
  rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : stepEdge f j i = e := by
      ext <;> simp [stepEdge, pairToEdge, h1, h2]
    rwa [this]
  · have : stepEdge f j i = e := by
      ext <;> simp [stepEdge, pairToEdge, h1, h2]
    rwa [this]

lemma stepEdge_inj {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) :
    Function.Injective (fun p : Fin 2 × Fin (2 * m + 1) => stepEdge f p.1 p.2) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ heq
  dsimp only at heq
  have h1 := stepEdge_spec hf j₁ i₁
  have h2 := stepEdge_spec hf j₂ i₂
  by_cases hi1 : i₁.val % 2 = 0 <;> by_cases hi2 : i₂.val % 2 = 0
  · obtain ⟨ha, _⟩ := h1.1 hi1
    obtain ⟨hb, _⟩ := h2.1 hi2
    rw [heq] at ha
    have hinj := f.injective (ha.trans hb.symm)
    have hj : j₁ = j₂ := congrArg Prod.fst hinj
    have hi : i₁ = i₂ := Fin.ext (congrArg (fun p : PIdx m => p.2.val) hinj)
    subst hj; subst hi; rfl
  · have hi2' : i₂.val % 2 = 1 := by omega
    obtain ⟨ha1, ha2⟩ := h1.1 hi1
    obtain ⟨hb1, hb2⟩ := h2.2 hi2'
    rw [heq] at ha1 ha2
    have hinj1 := f.injective (ha1.trans hb2.symm)
    have hinj2 := f.injective (ha2.trans hb1.symm)
    have hv1 : i₁.val = i₂.val + 1 := by
      simpa [Fin.val_castSucc, Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hinj1
    have hv2 : i₁.val + 1 = i₂.val := by
      simpa [Fin.val_castSucc, Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hinj2
    omega
  · have hi1' : i₁.val % 2 = 1 := by omega
    obtain ⟨ha1, ha2⟩ := h1.2 hi1'
    obtain ⟨hb1, hb2⟩ := h2.1 hi2
    rw [heq] at ha1 ha2
    have hinj1 := f.injective (ha2.trans hb1.symm)
    have hinj2 := f.injective (ha1.trans hb2.symm)
    have hv1 : i₁.val + 1 = i₂.val := by
      simpa [Fin.val_castSucc, Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hinj1
    have hv2 : i₁.val = i₂.val + 1 := by
      simpa [Fin.val_castSucc, Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hinj2
    omega
  · have hi1' : i₁.val % 2 = 1 := by omega
    have hi2' : i₂.val % 2 = 1 := by omega
    obtain ⟨_, ha⟩ := h1.2 hi1'
    obtain ⟨_, hb⟩ := h2.2 hi2'
    rw [heq] at ha
    have hinj := f.injective (ha.trans hb.symm)
    have hj : j₁ = j₂ := congrArg Prod.fst hinj
    have hv : i₁.val + 1 = i₂.val + 1 := by
      simpa [Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hinj
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hj; subst hi; rfl

def edgesOf {m : ℕ} (f : PIdx m ≃ (V m ⊕ V m)) : Finset (E m) :=
  Finset.univ.image (fun p : Fin 2 × Fin (2 * m + 1) => stepEdge f p.1 p.2)

lemma edgesOf_isPathEquiv {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) : IsPathEquiv s l t r f (edgesOf f) := by
  refine ⟨?_, hf.1, hf.2.1, hf.2.2.1, ?_⟩
  · unfold edgesOf
    rw [Finset.card_image_of_injective _ (stepEdge_inj hf)]
    simp [Fintype.card_prod, Fintype.card_fin]
  · intro j i
    refine ⟨stepEdge f j i, Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)), ?_⟩
    have hs := stepEdge_spec hf j i
    by_cases hi : i.val % 2 = 0
    · exact Or.inl (hs.1 hi)
    · exact Or.inr (hs.2 (by omega))

lemma eq_edgesOf_of_isPathEquiv {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (h : IsPathEquiv s l t r f D) : D = edgesOf f := by
  apply Finset.eq_of_subset_of_card_le
  · intro e he
    by_contra hnot
    have hsub : edgesOf f ⊆ D.erase e := by
      intro x hx
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · intro hxe; exact hnot (hxe ▸ hx)
      · rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
        exact stepEdge_mem_of_equiv h p.1 p.2
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he] at hcard
    have hec := (edgesOf_isPathEquiv h.toBipartite).1
    have hDc := h.1
    omega
  · unfold edgesOf
    rw [Finset.card_image_of_injective _ (stepEdge_inj h.toBipartite)]
    simp [h.1, Fintype.card_prod, Fintype.card_fin]

lemma isPathEquiv_unique {m : ℕ} {s l t r : V m} {f₁ f₂ : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (h₁ : IsPathEquiv s l t r f₁ D) (h₂ : IsPathEquiv s l t r f₂ D) :
    f₁ = f₂ := by
  have hD2 : D = edgesOf f₂ := eq_edgesOf_of_isPathEquiv h₂
  have key : ∀ k (hk : k < 2 * m + 2) (j : Fin 2), f₁ (j, ⟨k, hk⟩) = f₂ (j, ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · intro hk j
        rcases fin2_cases j with rfl | rfl
        · exact h₁.2.1.trans h₂.2.1.symm
        · exact h₁.2.2.1.trans h₂.2.2.1.symm
      · intro hk j
        have hk0 : k < 2 * m + 2 := by omega
        have hik : k < 2 * m + 1 := by omega
        have he1 : stepEdge f₁ j ⟨k, hik⟩ ∈ D := stepEdge_mem_of_equiv h₁ j ⟨k, hik⟩
        rw [hD2] at he1
        rcases Finset.mem_image.mp he1 with ⟨⟨j', i'⟩, _, heq⟩
        dsimp only at heq
        have hs1 := stepEdge_spec h₁.toBipartite j ⟨k, hik⟩
        have hs2 := stepEdge_spec h₂.toBipartite j' i'
        have hcur : f₁ (j, ⟨k, hk0⟩) = f₂ (j, ⟨k, hk0⟩) := ih k (Nat.lt_succ_self k) hk0 j
        by_cases hmod : k % 2 = 0
        · have hs1' := hs1.1 hmod
          by_cases hi'even : i'.val % 2 = 0
          · have hs2' := hs2.1 hi'even
            have h1' : f₁ (j, ⟨k, hk0⟩) = Sum.inl (stepEdge f₁ j ⟨k, hik⟩).1 := hs1'.1
            have hinj : f₂ (j, ⟨k, hk0⟩) = f₂ (j', i'.castSucc) := by
              rw [← hcur, h1', ← heq, ← hs2'.1]
            have hp := f₂.injective hinj
            have hj' : j = j' := congrArg Prod.fst hp
            have hi'v : k = i'.val := by
              simpa [Fin.val_castSucc] using congrArg (fun p : PIdx m => p.2.val) hp
            have hi'eq : i' = ⟨k, hik⟩ := Fin.ext hi'v.symm
            subst hj'; subst hi'eq
            calc f₁ (j, ⟨k + 1, hk⟩)
                = Sum.inr (stepEdge f₁ j ⟨k, hik⟩).2 := hs1'.2
              _ = Sum.inr (stepEdge f₂ j ⟨k, hik⟩).2 := by rw [← heq]
              _ = f₂ (j, ⟨k + 1, hk⟩) := hs2'.2.symm
          · have hs2' := hs2.2 (by omega)
            have h1' : f₁ (j, ⟨k, hk0⟩) = Sum.inl (stepEdge f₁ j ⟨k, hik⟩).1 := hs1'.1
            have hinj : f₂ (j, ⟨k, hk0⟩) = f₂ (j', i'.succ) := by
              rw [← hcur, h1', ← heq, ← hs2'.2]
            have hp := f₂.injective hinj
            have hj' : j = j' := congrArg Prod.fst hp
            have hkv : k = i'.val + 1 := by
              simpa [Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hp
            have hkpos : 1 ≤ k := by omega
            have hc_eq : (j', i'.castSucc) = (j, ⟨k - 1, by omega⟩) := by
              ext <;> simp [hj', Fin.val_castSucc] <;> omega
            have hprev : f₂ (j', i'.castSucc) = f₁ (j, ⟨k - 1, by omega⟩) := by
              rw [hc_eq]
              exact (ih (k - 1) (by omega) (by omega) j).symm
            have hnext : f₁ (j, ⟨k + 1, hk⟩) = f₁ (j, ⟨k - 1, by omega⟩) := by
              calc f₁ (j, ⟨k + 1, hk⟩)
                  = Sum.inr (stepEdge f₁ j ⟨k, hik⟩).2 := hs1'.2
                _ = Sum.inr (stepEdge f₂ j' i').2 := by rw [← heq]
                _ = f₂ (j', i'.castSucc) := hs2'.1.symm
                _ = f₁ (j, ⟨k - 1, by omega⟩) := hprev
            have hcontra := congrArg (fun p : PIdx m => p.2.val) (f₁.injective hnext)
            dsimp only at hcontra
            omega
        · have hmod1 : k % 2 = 1 := by omega
          have hs1' := hs1.2 hmod1
          by_cases hi'odd : i'.val % 2 = 1
          · have hs2' := hs2.2 hi'odd
            have h1' : f₁ (j, ⟨k, hk0⟩) = Sum.inr (stepEdge f₁ j ⟨k, hik⟩).2 := hs1'.1
            have hinj : f₂ (j, ⟨k, hk0⟩) = f₂ (j', i'.castSucc) := by
              rw [← hcur, h1', ← heq, ← hs2'.1]
            have hp := f₂.injective hinj
            have hj' : j = j' := congrArg Prod.fst hp
            have hi'v : k = i'.val := by
              simpa [Fin.val_castSucc] using congrArg (fun p : PIdx m => p.2.val) hp
            have hi'eq : i' = ⟨k, hik⟩ := Fin.ext hi'v.symm
            subst hj'; subst hi'eq
            calc f₁ (j, ⟨k + 1, hk⟩)
                = Sum.inl (stepEdge f₁ j ⟨k, hik⟩).1 := hs1'.2
              _ = Sum.inl (stepEdge f₂ j ⟨k, hik⟩).1 := by rw [← heq]
              _ = f₂ (j, ⟨k + 1, hk⟩) := hs2'.2.symm
          · have hs2' := hs2.1 (by omega)
            have h1' : f₁ (j, ⟨k, hk0⟩) = Sum.inr (stepEdge f₁ j ⟨k, hik⟩).2 := hs1'.1
            have hinj : f₂ (j, ⟨k, hk0⟩) = f₂ (j', i'.succ) := by
              rw [← hcur, h1', ← heq, ← hs2'.2]
            have hp := f₂.injective hinj
            have hj' : j = j' := congrArg Prod.fst hp
            have hkv : k = i'.val + 1 := by
              simpa [Fin.val_succ] using congrArg (fun p : PIdx m => p.2.val) hp
            have hkpos : 1 ≤ k := by omega
            have hc_eq : (j', i'.castSucc) = (j, ⟨k - 1, by omega⟩) := by
              ext <;> simp [hj', Fin.val_castSucc] <;> omega
            have hprev : f₂ (j', i'.castSucc) = f₁ (j, ⟨k - 1, by omega⟩) := by
              rw [hc_eq]
              exact (ih (k - 1) (by omega) (by omega) j).symm
            have hnext : f₁ (j, ⟨k + 1, hk⟩) = f₁ (j, ⟨k - 1, by omega⟩) := by
              calc f₁ (j, ⟨k + 1, hk⟩)
                  = Sum.inl (stepEdge f₁ j ⟨k, hik⟩).1 := hs1'.2
                _ = Sum.inl (stepEdge f₂ j' i').1 := by rw [← heq]
                _ = f₂ (j', i'.castSucc) := hs2'.1.symm
                _ = f₁ (j, ⟨k - 1, by omega⟩) := hprev
            have hcontra := congrArg (fun p : PIdx m => p.2.val) (f₁.injective hnext)
            dsimp only at hcontra
            omega
  ext ⟨j, ⟨k, hk⟩⟩
  exact key k hk j

def FSet (m : ℕ) (s l t r : V m) : Finset (Finset (E m)) :=
  Finset.univ.filter (fun D : Finset (E m) => ∃ f : PIdx m ≃ (V m ⊕ V m), IsPathEquiv s l t r f D)

def goodPred (m : ℕ) (s t : V m) (D : Finset (E m)) : Prop :=
  ∃ (c p : Fin 3) (left right : V m → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
    (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2

def yesSet (m : ℕ) (s l t r : V m) : Finset (Finset (E m)) :=
  (FSet m s l t r).filter (goodPred m s t)

def noSet (m : ℕ) (s l t r : V m) : Finset (Finset (E m)) :=
  (FSet m s l t r).filter (fun D => ¬ goodPred m s t D)

lemma fin3_flip {c p x y : Fin 3} (hcp : c ≠ p) (hxc : x ≠ c) (hyc : y ≠ c) (hxy : x ≠ y) :
    y = p ↔ x ≠ p := by
  fin_cases c <;> fin_cases p <;> fin_cases x <;> fin_cases y <;> simp_all

lemma goodPred_iff_of_isPathEquiv {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (h : IsPathEquiv s l t r f D) :
    goodPred m s t D ↔
      (f (0, Fin.last (2 * m + 1)) = Sum.inr r ∧ f (1, Fin.last (2 * m + 1)) = Sum.inr t) := by
  constructor
  · rintro ⟨c, p, left, right, hcp, hls, hrt, hnc, hD⟩
    have hstep : ∀ k (hk : k < 2 * m + 2),
        (Sum.elim left right (f (0, ⟨k, hk⟩)) = p ↔ k % 2 = 1) := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [show (⟨0, hk⟩ : Fin (2 * m + 2)) = 0 from rfl, h.2.1]
        simp [hls]
      | succ k ih =>
        intro hk
        have hk0 : k < 2 * m + 2 := by omega
        have hik : k < 2 * m + 1 := by omega
        have heD : stepEdge f 0 ⟨k, hik⟩ ∈ D := stepEdge_mem_of_equiv h 0 ⟨k, hik⟩
        have hne := hD _ heD
        have hs := stepEdge_spec h.toBipartite 0 ⟨k, hik⟩
        have hdiff : Sum.elim left right (f (0, ⟨k, hk0⟩)) ≠
            Sum.elim left right (f (0, ⟨k + 1, hk⟩)) := by
          by_cases hmod : k % 2 = 0
          · obtain ⟨ha, hb⟩ := hs.1 (by simp [hmod])
            change f (0, ⟨k, hk0⟩) = Sum.inl (stepEdge f 0 ⟨k, hik⟩).1 at ha
            change f (0, ⟨k + 1, hk⟩) = Sum.inr (stepEdge f 0 ⟨k, hik⟩).2 at hb
            rw [ha, hb]
            simpa using hne
          · obtain ⟨ha, hb⟩ := hs.2 (by simp; omega)
            change f (0, ⟨k, hk0⟩) = Sum.inr (stepEdge f 0 ⟨k, hik⟩).2 at ha
            change f (0, ⟨k + 1, hk⟩) = Sum.inl (stepEdge f 0 ⟨k, hik⟩).1 at hb
            rw [ha, hb]
            simpa [ne_comm] using hne
        have hc1 : Sum.elim left right (f (0, ⟨k, hk0⟩)) ≠ c := by
          cases f (0, ⟨k, hk0⟩) with
          | inl u => exact (hnc u).1
          | inr v => exact (hnc v).2
        have hc2 : Sum.elim left right (f (0, ⟨k + 1, hk⟩)) ≠ c := by
          cases f (0, ⟨k + 1, hk⟩) with
          | inl u => exact (hnc u).1
          | inr v => exact (hnc v).2
        have hflip := fin3_flip hcp hc1 hc2 hdiff
        rw [hflip]
        simp only [ne_eq, ih hk0]
        omega
    have hlast := hstep (2 * m + 1) (by omega)
    have hlast_eq : (⟨2 * m + 1, by omega⟩ : Fin (2 * m + 2)) = Fin.last (2 * m + 1) := rfl
    rw [hlast_eq] at hlast
    have hp : Sum.elim left right (f (0, Fin.last (2 * m + 1))) = p := hlast.mpr (by omega)
    rcases h.2.2.2.1 with ⟨ht0, _⟩ | hrt_pair
    · rw [ht0] at hp
      exact absurd hp hrt
    · exact hrt_pair
  · rintro ⟨hr0, ht1⟩
    let col : PIdx m → Fin 3 := fun p => if (p.1.val + p.2.val) % 2 = 0 then 2 else 1
    let left : V m → Fin 3 := fun u => col (f.symm (Sum.inl u))
    let right : V m → Fin 3 := fun v => col (f.symm (Sum.inr v))
    refine ⟨0, 1, left, right, by decide, ?_, ?_, ?_, ?_⟩
    · have h0 : f.symm (Sum.inl s) = (0, 0) := by
        rw [Equiv.symm_apply_eq]; exact h.2.1.symm
      simp [left, h0, col]
    · have h1 : f.symm (Sum.inr t) = (1, Fin.last (2 * m + 1)) := by
        rw [Equiv.symm_apply_eq]; exact ht1.symm
      simp [right, h1, col, Fin.last]
      omega
    · intro i
      constructor <;> dsimp [left, right, col] <;> split_ifs <;> decide
    · intro e he
      rw [eq_edgesOf_of_isPathEquiv h] at he
      rcases Finset.mem_image.mp he with ⟨⟨j, i⟩, _, rfl⟩
      have hs := stepEdge_spec h.toBipartite j i
      by_cases hi : i.val % 2 = 0
      · obtain ⟨ha, hb⟩ := hs.1 hi
        have ha' : f.symm (Sum.inl (stepEdge f j i).1) = (j, i.castSucc) := by
          rw [Equiv.symm_apply_eq]; exact ha.symm
        have hb' : f.symm (Sum.inr (stepEdge f j i).2) = (j, i.succ) := by
          rw [Equiv.symm_apply_eq]; exact hb.symm
        dsimp only [left, right]
        rw [ha', hb']
        dsimp only [col]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | decide | omega
      · obtain ⟨ha, hb⟩ := hs.2 (by omega)
        have ha' : f.symm (Sum.inr (stepEdge f j i).2) = (j, i.castSucc) := by
          rw [Equiv.symm_apply_eq]; exact ha.symm
        have hb' : f.symm (Sum.inl (stepEdge f j i).1) = (j, i.succ) := by
          rw [Equiv.symm_apply_eq]; exact hb.symm
        dsimp only [left, right]
        rw [hb', ha']
        dsimp only [col]
        simp only [Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> first | decide | omega

noncomputable def witness {m : ℕ} {s l t r : V m} {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) : PIdx m ≃ (V m ⊕ V m) :=
  Classical.choose (Finset.mem_filter.mp hD).2

lemma witness_spec {m : ℕ} {s l t r : V m} {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) : IsPathEquiv s l t r (witness hD) D :=
  Classical.choose_spec (Finset.mem_filter.mp hD).2

lemma witness_eq_of {m : ℕ} {s l t r : V m} {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsPathEquiv s l t r f D) : witness hD = f :=
  isPathEquiv_unique (witness_spec hD) hf

lemma mem_FSet_of_isPathEquiv {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    {D : Finset (E m)} (hf : IsPathEquiv s l t r f D) : D ∈ FSet m s l t r :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf⟩

lemma mem_yesSet_iff {m : ℕ} {s l t r : V m} {D : Finset (E m)} :
    D ∈ yesSet m s l t r ↔ ∃ hD : D ∈ FSet m s l t r,
      (witness hD) (0, Fin.last (2 * m + 1)) = Sum.inr r ∧
      (witness hD) (1, Fin.last (2 * m + 1)) = Sum.inr t := by
  constructor
  · intro h
    obtain ⟨hD, hg⟩ := Finset.mem_filter.mp h
    exact ⟨hD, (goodPred_iff_of_isPathEquiv (witness_spec hD)).mp hg⟩
  · rintro ⟨hD, hr⟩
    exact Finset.mem_filter.mpr ⟨hD, (goodPred_iff_of_isPathEquiv (witness_spec hD)).mpr hr⟩

lemma mem_noSet_iff {m : ℕ} {s l t r : V m} (htr : t ≠ r) {D : Finset (E m)} :
    D ∈ noSet m s l t r ↔ ∃ hD : D ∈ FSet m s l t r,
      (witness hD) (0, Fin.last (2 * m + 1)) = Sum.inr t ∧
      (witness hD) (1, Fin.last (2 * m + 1)) = Sum.inr r := by
  constructor
  · intro h
    obtain ⟨hD, hg⟩ := Finset.mem_filter.mp h
    have hw := witness_spec hD
    have hnot := (goodPred_iff_of_isPathEquiv hw).not.mp hg
    rcases hw.2.2.2.1 with ht0 | hr0
    · exact ⟨hD, ht0⟩
    · exact absurd hr0 hnot
  · rintro ⟨hD, ht0⟩
    refine Finset.mem_filter.mpr ⟨hD, ?_⟩
    rw [goodPred_iff_of_isPathEquiv (witness_spec hD)]
    intro hr0
    exact htr (Sum.inr.inj (ht0.1.symm.trans hr0.1))

lemma yesSet_card_eq_noSet_card (m : ℕ) (s l t r : V m) (htr : t ≠ r) :
    (yesSet m s l t r).card = (noSet m s l t r).card := by
  let τ : V m ≃ V m := Equiv.swap t r
  let σE : E m ≃ E m := Equiv.prodCongr (Equiv.refl (V m)) τ
  let σV : (V m ⊕ V m) ≃ (V m ⊕ V m) := Equiv.sumCongr (Equiv.refl (V m)) τ
  let mapD : Finset (E m) → Finset (E m) := fun D => D.map σE.toEmbedding
  have mapD_invol : ∀ D, mapD (mapD D) = D := by
    intro D
    ext e
    simp only [mapD, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨e1, ⟨e0, he0, rfl⟩, rfl⟩
      have heq : σE (σE e0) = e0 := by ext <;> simp [σE, τ]
      rwa [heq]
    · intro he
      refine ⟨σE e, ⟨e, he, rfl⟩, ?_⟩
      ext <;> simp [σE, τ]
  have mapD_F : ∀ {D}, D ∈ FSet m s l t r → mapD D ∈ FSet m s l t r := by
    intro D hD
    have hw := witness_spec hD
    let f' := (witness hD).trans σV
    refine mem_FSet_of_isPathEquiv (f := f') ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [mapD, Finset.card_map] using hw.1
    · simp [f', σV, hw.2.1]
    · simp [f', σV, hw.2.2.1]
    · rcases hw.2.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; simp [f', σV, τ, h1, h2]
      · left; simp [f', σV, τ, h1, h2]
    · intro j i
      obtain ⟨e, heD, he⟩ := hw.2.2.2.2 j i
      refine ⟨σE e, Finset.mem_map_of_mem _ heD, ?_⟩
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; simp [f', σV, σE, h1, h2]
      · right; simp [f', σV, σE, h1, h2]
  have mapD_yes_to_no : ∀ D ∈ yesSet m s l t r, mapD D ∈ noSet m s l t r := by
    intro D hD
    obtain ⟨hF, hr0, ht1⟩ := mem_yesSet_iff.mp hD
    have hF' := mapD_F hF
    let f' := (witness hF).trans σV
    have hf' : IsPathEquiv s l t r f' (mapD D) := by
      have hw := witness_spec hF
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [mapD, Finset.card_map] using hw.1
      · simp [f', σV, hw.2.1]
      · simp [f', σV, hw.2.2.1]
      · left; simp [f', σV, τ, hr0, ht1]
      · intro j i
        obtain ⟨e, heD, he⟩ := hw.2.2.2.2 j i
        refine ⟨σE e, Finset.mem_map_of_mem _ heD, ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [f', σV, σE, h1, h2]
        · right; simp [f', σV, σE, h1, h2]
    rw [mem_noSet_iff htr]
    refine ⟨hF', ?_⟩
    rw [witness_eq_of hF' hf']
    simp [f', σV, τ, hr0, ht1]
  have mapD_no_to_yes : ∀ D ∈ noSet m s l t r, mapD D ∈ yesSet m s l t r := by
    intro D hD
    obtain ⟨hF, ht0, hr1⟩ := (mem_noSet_iff htr).mp hD
    have hF' := mapD_F hF
    let f' := (witness hF).trans σV
    have hf' : IsPathEquiv s l t r f' (mapD D) := by
      have hw := witness_spec hF
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa [mapD, Finset.card_map] using hw.1
      · simp [f', σV, hw.2.1]
      · simp [f', σV, hw.2.2.1]
      · right; simp [f', σV, τ, ht0, hr1]
      · intro j i
        obtain ⟨e, heD, he⟩ := hw.2.2.2.2 j i
        refine ⟨σE e, Finset.mem_map_of_mem _ heD, ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; simp [f', σV, σE, h1, h2]
        · right; simp [f', σV, σE, h1, h2]
    rw [mem_yesSet_iff]
    refine ⟨hF', ?_⟩
    rw [witness_eq_of hF' hf']
    simp [f', σV, τ, ht0, hr1]
  refine Finset.card_bij (fun D _ => mapD D) mapD_yes_to_no ?_ ?_
  · intro D₁ _ D₂ _ heq
    calc D₁ = mapD (mapD D₁) := (mapD_invol D₁).symm
      _ = mapD (mapD D₂) := by rw [heq]
      _ = D₂ := mapD_invol D₂
  · intro D hD
    exact ⟨mapD D, mapD_no_to_yes D hD, mapD_invol D⟩

lemma yesSet_nonempty (m : ℕ) (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r) :
    0 < (yesSet m s l t r).card := by
  have hcast : 2 * (m + 1) = 2 * m + 2 := by omega
  let e0 : Fin 2 × Fin (m + 1) ≃ V m :=
    finProdFinEquiv.trans (Equiv.cast (congrArg Fin hcast))
  let eL1 := e0.trans (Equiv.swap (e0 (0, 0)) s)
  have heL1_0 : eL1 (0, 0) = s := by simp [eL1]
  have heL1_1 : eL1 (1, 0) ≠ s := by
    rw [← heL1_0]
    intro h
    exact absurd (congrArg Prod.fst (eL1.injective h)) (by decide : (1 : Fin 2) ≠ 0)
  let eL := eL1.trans (Equiv.swap (eL1 (1, 0)) l)
  have heL0 : eL (0, 0) = s := by
    simp [eL, heL1_0]
    exact Equiv.swap_apply_of_ne_of_ne heL1_1.symm hsl
  have heL1 : eL (1, 0) = l := by simp [eL]
  let eR1 := e0.trans (Equiv.swap (e0 (0, Fin.last m)) r)
  have heR1_0 : eR1 (0, Fin.last m) = r := by simp [eR1]
  have heR1_1 : eR1 (1, Fin.last m) ≠ r := by
    rw [← heR1_0]
    intro h
    exact absurd (congrArg Prod.fst (eR1.injective h)) (by decide : (1 : Fin 2) ≠ 0)
  let eR := eR1.trans (Equiv.swap (eR1 (1, Fin.last m)) t)
  have heR0 : eR (0, Fin.last m) = r := by
    simp [eR, heR1_0]
    exact Equiv.swap_apply_of_ne_of_ne heR1_1.symm htr.symm
  have heR1 : eR (1, Fin.last m) = t := by simp [eR]
  let f0 : PIdx m ≃ (V m ⊕ V m) :=
    { toFun := fun p =>
        if p.2.val % 2 = 0 then Sum.inl (eL (p.1, ⟨p.2.val / 2, by omega⟩))
        else Sum.inr (eR (p.1, ⟨p.2.val / 2, by omega⟩))
      invFun := Sum.elim
        (fun u => let p := eL.symm u; (p.1, ⟨2 * p.2.val, by omega⟩))
        (fun v => let p := eR.symm v; (p.1, ⟨2 * p.2.val + 1, by omega⟩))
      left_inv := by
        rintro ⟨j, ⟨k, hk⟩⟩
        dsimp only
        split_ifs with hmod
        · simp only [Sum.elim_inl, Equiv.symm_apply_apply]
          ext <;> simp <;> omega
        · simp only [Sum.elim_inr, Equiv.symm_apply_apply]
          ext <;> simp <;> omega
      right_inv := by
        rintro (u | v)
        · simp only [Sum.elim_inl]
          have hmod : 2 * (eL.symm u).2.val % 2 = 0 := by omega
          have heq : ((eL.symm u).1, ⟨(2 * (eL.symm u).2.val) / 2, by omega⟩) = eL.symm u := by
            ext <;> simp <;> omega
          simp [hmod, heq, eL.apply_symm_apply]
        · simp only [Sum.elim_inr]
          have hmod : ¬ (2 * (eR.symm v).2.val + 1) % 2 = 0 := by omega
          have heq : ((eR.symm v).1, ⟨(2 * (eR.symm v).2.val + 1) / 2, by omega⟩) = eR.symm v := by
            ext <;> simp <;> omega
          simp [hmod, heq, eR.apply_symm_apply] }
  have hlast : (⟨(2 * m + 1) / 2, by omega⟩ : Fin (m + 1)) = Fin.last m := by
    ext; simp [Fin.last]; omega
  have h0r : f0 (0, Fin.last (2 * m + 1)) = Sum.inr r := by
    change (if (Fin.last (2 * m + 1)).val % 2 = 0 then _ else _) = _
    simp [Fin.last]
    rw [hlast, heR0]
  have h1t : f0 (1, Fin.last (2 * m + 1)) = Sum.inr t := by
    change (if (Fin.last (2 * m + 1)).val % 2 = 0 then _ else _) = _
    simp [Fin.last]
    rw [hlast, heR1]
  have hf0_bip : IsBipartitePaths s l t r f0 := by
    refine ⟨?_, ?_, Or.inr ⟨h0r, h1t⟩, ?_⟩
    · simp [f0, heL0]
    · simp [f0, heL1]
    · intro j i
      let k1 : Fin (m + 1) := ⟨i.castSucc.val / 2, by have := i.isLt; simp [Fin.val_castSucc]; omega⟩
      let k2 : Fin (m + 1) := ⟨i.succ.val / 2, by have := i.isLt; simp [Fin.val_succ]; omega⟩
      by_cases hi : i.val % 2 = 0
      · have his : ¬ (i.val + 1) % 2 = 0 := by omega
        refine ⟨eL (j, k1), eR (j, k2), Or.inl ⟨?_, ?_⟩⟩
        · change (if i.castSucc.val % 2 = 0 then _ else _) = _; simp [Fin.val_castSucc, hi, k1]
        · change (if i.succ.val % 2 = 0 then _ else _) = _; simp [Fin.val_succ, his, k2]
      · have his : (i.val + 1) % 2 = 0 := by omega
        refine ⟨eL (j, k2), eR (j, k1), Or.inr ⟨?_, ?_⟩⟩
        · change (if i.castSucc.val % 2 = 0 then _ else _) = _; simp [Fin.val_castSucc, hi, k1]
        · change (if i.succ.val % 2 = 0 then _ else _) = _; simp [Fin.val_succ, his, k2]
  have hmemF : edgesOf f0 ∈ FSet m s l t r := mem_FSet_of_isPathEquiv (edgesOf_isPathEquiv hf0_bip)
  have hmemY : edgesOf f0 ∈ yesSet m s l t r := by
    rw [mem_yesSet_iff]
    refine ⟨hmemF, ?_⟩
    rw [witness_eq_of hmemF (edgesOf_isPathEquiv hf0_bip)]
    exact ⟨h0r, h1t⟩
  exact Finset.card_pos.mpr ⟨edgesOf f0, hmemY⟩

abbrev T (m : ℕ) := Fin (m / 2) × Fin (m / 2) × Fin (m / 2)

def permStep {m : ℕ} (hm : 2 ≤ m) (x : T m) (p : PIdx m) : PIdx m :=
  if _ : p.1 = 0 then
    if h1 : p.2.val ≤ 2 * x.1.val + 1 then p
    else if h2 : p.2.val ≤ 2 * (m / 2 + 1 + x.2.2.val) then
      (0, ⟨2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 2 - p.2.val, by
        have := x.1.isLt; have := x.2.2.isLt; have := p.2.isLt; omega⟩)
    else (1, p.2)
  else
    if h1 : p.2.val ≤ 2 * x.2.1.val + 1 then p
    else if h2 : p.2.val ≤ 2 * (m / 2 + 1 + x.2.2.val) then
      (1, ⟨2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 2 - p.2.val, by
        have := x.2.1.isLt; have := x.2.2.isLt; have := p.2.isLt; omega⟩)
    else (0, p.2)

lemma permStep_invol {m : ℕ} (hm : 2 ≤ m) (x : T m) (p : PIdx m) :
    permStep hm x (permStep hm x p) = p := by
  have ha := x.1.isLt
  have hc := x.2.1.isLt
  have hb := x.2.2.isLt
  rcases p with ⟨j, ⟨k, hk⟩⟩
  rcases fin2_cases j with rfl | rfl
  · dsimp only [permStep]
    split_ifs <;> simp [Fin.ext_iff] at * <;> omega
  · dsimp only [permStep]
    split_ifs <;> simp [Fin.ext_iff] at * <;> omega

lemma permStep_parity {m : ℕ} (hm : 2 ≤ m) (x : T m) (p : PIdx m) :
    (permStep hm x p).2.val % 2 = p.2.val % 2 := by
  have ha := x.1.isLt
  have hc := x.2.1.isLt
  have hb := x.2.2.isLt
  rcases p with ⟨j, ⟨k, hk⟩⟩
  rcases fin2_cases j with rfl | rfl <;> dsimp only [permStep] <;> split_ifs <;>
    dsimp only at * <;> omega

def permEquiv {m : ℕ} (hm : 2 ≤ m) (x : T m) : PIdx m ≃ PIdx m :=
  ⟨permStep hm x, permStep hm x, permStep_invol hm x, permStep_invol hm x⟩

noncomputable def sw {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (x : T m) (D : Finset (E m)) :
    Finset (E m) :=
  if hD : D ∈ FSet m s l t r then edgesOf ((permEquiv hm x).trans (witness hD)) else ∅

lemma sw_isBipartite {m : ℕ} (hm : 2 ≤ m) {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) (x : T m) :
    IsBipartitePaths s l t r ((permEquiv hm x).trans f) := by
  have ha := x.1.isLt
  have hc := x.2.1.isLt
  have hb := x.2.2.isLt
  have h00 : permStep hm x (0, 0) = (0, 0) := by simp [permStep]
  have h10 : permStep hm x (1, 0) = (1, 0) := by simp [permStep]
  have h0L : permStep hm x (0, Fin.last (2 * m + 1)) = (1, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  have h1L : permStep hm x (1, Fin.last (2 * m + 1)) = (0, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change f (permStep hm x (0, 0)) = Sum.inl s; rw [h00]; exact hf.1
  · change f (permStep hm x (1, 0)) = Sum.inl l; rw [h10]; exact hf.2.1
  · change (f (permStep hm x (0, Fin.last (2 * m + 1))) = Sum.inr t ∧
        f (permStep hm x (1, Fin.last (2 * m + 1))) = Sum.inr r) ∨
      (f (permStep hm x (0, Fin.last (2 * m + 1))) = Sum.inr r ∧
        f (permStep hm x (1, Fin.last (2 * m + 1))) = Sum.inr t)
    rw [h0L, h1L]
    rcases hf.2.2.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩
  · intro j i
    change ∃ u v, (f (permStep hm x (j, i.castSucc)) = Sum.inl u ∧
        f (permStep hm x (j, i.succ)) = Sum.inr v) ∨
      (f (permStep hm x (j, i.castSucc)) = Sum.inr v ∧
        f (permStep hm x (j, i.succ)) = Sum.inl u)
    have hp1 := parity_of_bipartite hf (permStep hm x (j, i.castSucc)).1 (permStep hm x (j, i.castSucc)).2
    have hp2 := parity_of_bipartite hf (permStep hm x (j, i.succ)).1 (permStep hm x (j, i.succ)).2
    rw [permStep_parity] at hp1 hp2
    simp only [Fin.val_castSucc, Fin.val_succ] at hp1 hp2
    by_cases hi : i.val % 2 = 0
    · obtain ⟨u, hu⟩ := hp1.1 hi
      obtain ⟨v, hv⟩ := hp2.2 (by omega)
      exact ⟨u, v, Or.inl ⟨hu, hv⟩⟩
    · obtain ⟨v, hv⟩ := hp1.2 (by omega)
      obtain ⟨u, hu⟩ := hp2.1 (by omega)
      exact ⟨u, v, Or.inr ⟨hv, hu⟩⟩

lemma sw_mem_FSet {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (x : T m) : sw hm s l t r x D ∈ FSet m s l t r := by
  have hsw : sw hm s l t r x D = edgesOf ((permEquiv hm x).trans (witness hD)) := by
    simp [sw, hD]
  rw [hsw]
  exact mem_FSet_of_isPathEquiv (edgesOf_isPathEquiv (sw_isBipartite hm (witness_spec hD).toBipartite x))

lemma sw_witness {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (x : T m) :
    witness (sw_mem_FSet hm s l t r hD x) = (permEquiv hm x).trans (witness hD) := by
  have hspec := edgesOf_isPathEquiv (sw_isBipartite hm (witness_spec hD).toBipartite x)
  have heq : sw hm s l t r x D = edgesOf ((permEquiv hm x).trans (witness hD)) := by
    simp [sw, hD]
  exact witness_eq_of (sw_mem_FSet hm s l t r hD x) (heq ▸ hspec)

lemma sw_yes_to_no {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (htr : t ≠ r) {D : Finset (E m)}
    (hD : D ∈ yesSet m s l t r) (x : T m) : sw hm s l t r x D ∈ noSet m s l t r := by
  obtain ⟨hF, hr0, ht1⟩ := mem_yesSet_iff.mp hD
  have hF' := sw_mem_FSet hm s l t r hF x
  rw [mem_noSet_iff htr]
  refine ⟨hF', ?_⟩
  rw [sw_witness hm s l t r hF x]
  have ha := x.1.isLt; have hb := x.2.2.isLt
  have h0L : permStep hm x (0, Fin.last (2 * m + 1)) = (1, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  have h1L : permStep hm x (1, Fin.last (2 * m + 1)) = (0, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  change (witness hF) (permStep hm x (0, Fin.last (2 * m + 1))) = Sum.inr t ∧
    (witness hF) (permStep hm x (1, Fin.last (2 * m + 1))) = Sum.inr r
  rw [h0L, h1L]
  exact ⟨ht1, hr0⟩

lemma sw_no_to_yes {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (htr : t ≠ r) {D : Finset (E m)}
    (hD : D ∈ noSet m s l t r) (x : T m) : sw hm s l t r x D ∈ yesSet m s l t r := by
  obtain ⟨hF, ht0, hr1⟩ := (mem_noSet_iff htr).mp hD
  have hF' := sw_mem_FSet hm s l t r hF x
  rw [mem_yesSet_iff]
  refine ⟨hF', ?_⟩
  rw [sw_witness hm s l t r hF x]
  have ha := x.1.isLt; have hb := x.2.2.isLt
  have h0L : permStep hm x (0, Fin.last (2 * m + 1)) = (1, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  have h1L : permStep hm x (1, Fin.last (2 * m + 1)) = (0, Fin.last (2 * m + 1)) := by
    dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.last] <;> omega
  change (witness hF) (permStep hm x (0, Fin.last (2 * m + 1))) = Sum.inr r ∧
    (witness hF) (permStep hm x (1, Fin.last (2 * m + 1))) = Sum.inr t
  rw [h0L, h1L]
  exact ⟨hr1, ht0⟩

lemma sw_invol {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (x : T m) : sw hm s l t r x (sw hm s l t r x D) = D := by
  have hF' := sw_mem_FSet hm s l t r hD x
  have hs1 : sw hm s l t r x (sw hm s l t r x D) =
      edgesOf ((permEquiv hm x).trans (witness hF')) := by
    change (if h : sw hm s l t r x D ∈ FSet m s l t r then
      edgesOf ((permEquiv hm x).trans (witness h)) else ∅) = _
    split_ifs; rfl
  rw [hs1, sw_witness hm s l t r hD x]
  have heq : (permEquiv hm x).trans ((permEquiv hm x).trans (witness hD)) = witness hD := by
    ext p
    exact congrArg (witness hD) (permStep_invol hm x p)
  rw [heq]
  exact (eq_edgesOf_of_isPathEquiv (witness_spec hD)).symm

lemma stepEdge_perm_0 {m : ℕ} (hm : 2 ≤ m) (f : PIdx m ≃ (V m ⊕ V m))
    (x : T m) (i : Fin (2 * m + 1)) :
    let a := x.1.val
    let b := m / 2 + 1 + x.2.2.val
    let f' := (permEquiv hm x).trans f
    (i.val ≤ 2 * a → stepEdge f' 0 i = stepEdge f 0 i) ∧
    (i.val = 2 * a + 1 → stepEdge f' 0 i =
      pairToEdge (f (0, ⟨2 * a + 1, by have := x.1.isLt; omega⟩))
                 (f (0, ⟨2 * b, by have := x.2.2.isLt; omega⟩))) ∧
    (∀ (_ : 2 * a + 2 ≤ i.val ∧ i.val ≤ 2 * b - 1),
      stepEdge f' 0 i = stepEdge f 0 ⟨2 * a + 2 * b + 1 - i.val, by
        have := x.1.isLt; have := x.2.2.isLt; omega⟩) ∧
    (i.val = 2 * b → stepEdge f' 0 i =
      pairToEdge (f (0, ⟨2 * a + 2, by have := x.1.isLt; omega⟩))
                 (f (1, ⟨2 * b + 1, by have := x.2.2.isLt; omega⟩))) ∧
    (2 * b + 1 ≤ i.val → stepEdge f' 0 i = stepEdge f 1 i) := by
  have ha := x.1.isLt
  have hb := x.2.2.isLt
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (0, i.castSucc))) (f (permStep hm x (0, i.succ))) = _
    have h1 : permStep hm x (0, i.castSucc) = (0, i.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (0, i.succ) = (0, i.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (0, i.castSucc))) (f (permStep hm x (0, i.succ))) = _
    have h1 : permStep hm x (0, i.castSucc) = (0, ⟨2 * x.1.val + 1, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (0, i.succ) = (0, ⟨2 * (m / 2 + 1 + x.2.2.val), by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · rintro ⟨hlo, hhi⟩
    unfold stepEdge
    change pairToEdge (f (permStep hm x (0, i.castSucc))) (f (permStep hm x (0, i.succ))) = _
    let i' : Fin (2 * m + 1) := ⟨2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩
    have h1 : permStep hm x (0, i.castSucc) = (0, i'.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ, i'] <;> omega
    have h2 : permStep hm x (0, i.succ) = (0, i'.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ, i'] <;> omega
    rw [h1, h2, pairToEdge_symm]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (0, i.castSucc))) (f (permStep hm x (0, i.succ))) = _
    have h1 : permStep hm x (0, i.castSucc) = (0, ⟨2 * x.1.val + 2, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (0, i.succ) = (1, ⟨2 * (m / 2 + 1 + x.2.2.val) + 1, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (0, i.castSucc))) (f (permStep hm x (0, i.succ))) = _
    have h1 : permStep hm x (0, i.castSucc) = (1, i.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (0, i.succ) = (1, i.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]

lemma stepEdge_perm_1 {m : ℕ} (hm : 2 ≤ m) (f : PIdx m ≃ (V m ⊕ V m))
    (x : T m) (i : Fin (2 * m + 1)) :
    let c := x.2.1.val
    let b := m / 2 + 1 + x.2.2.val
    let f' := (permEquiv hm x).trans f
    (i.val ≤ 2 * c → stepEdge f' 1 i = stepEdge f 1 i) ∧
    (i.val = 2 * c + 1 → stepEdge f' 1 i =
      pairToEdge (f (1, ⟨2 * c + 1, by have := x.2.1.isLt; omega⟩))
                 (f (1, ⟨2 * b, by have := x.2.2.isLt; omega⟩))) ∧
    (∀ (_ : 2 * c + 2 ≤ i.val ∧ i.val ≤ 2 * b - 1),
      stepEdge f' 1 i = stepEdge f 1 ⟨2 * c + 2 * b + 1 - i.val, by
        have := x.2.1.isLt; have := x.2.2.isLt; omega⟩) ∧
    (i.val = 2 * b → stepEdge f' 1 i =
      pairToEdge (f (1, ⟨2 * c + 2, by have := x.2.1.isLt; omega⟩))
                 (f (0, ⟨2 * b + 1, by have := x.2.2.isLt; omega⟩))) ∧
    (2 * b + 1 ≤ i.val → stepEdge f' 1 i = stepEdge f 0 i) := by
  have hc := x.2.1.isLt
  have hb := x.2.2.isLt
  have hi := i.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (1, i.castSucc))) (f (permStep hm x (1, i.succ))) = _
    have h1 : permStep hm x (1, i.castSucc) = (1, i.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (1, i.succ) = (1, i.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (1, i.castSucc))) (f (permStep hm x (1, i.succ))) = _
    have h1 : permStep hm x (1, i.castSucc) = (1, ⟨2 * x.2.1.val + 1, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (1, i.succ) = (1, ⟨2 * (m / 2 + 1 + x.2.2.val), by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · rintro ⟨hlo, hhi⟩
    unfold stepEdge
    change pairToEdge (f (permStep hm x (1, i.castSucc))) (f (permStep hm x (1, i.succ))) = _
    let i' : Fin (2 * m + 1) := ⟨2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩
    have h1 : permStep hm x (1, i.castSucc) = (1, i'.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ, i'] <;> omega
    have h2 : permStep hm x (1, i.succ) = (1, i'.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ, i'] <;> omega
    rw [h1, h2, pairToEdge_symm]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (1, i.castSucc))) (f (permStep hm x (1, i.succ))) = _
    have h1 : permStep hm x (1, i.castSucc) = (1, ⟨2 * x.2.1.val + 2, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (1, i.succ) = (0, ⟨2 * (m / 2 + 1 + x.2.2.val) + 1, by omega⟩) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]
  · intro h
    unfold stepEdge
    change pairToEdge (f (permStep hm x (1, i.castSucc))) (f (permStep hm x (1, i.succ))) = _
    have h1 : permStep hm x (1, i.castSucc) = (0, i.castSucc) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
    have h2 : permStep hm x (1, i.succ) = (0, i.succ) := by
      dsimp [permStep]; split_ifs <;> simp_all [Fin.ext_iff, Fin.val_succ] <;> omega
    rw [h1, h2]

lemma pairToEdge_eq_stepEdge {m : ℕ} {s l t r : V m} {f : PIdx m ≃ (V m ⊕ V m)}
    (hf : IsBipartitePaths s l t r f) {p₁ p₂ : PIdx m}
    (hp1 : p₁.2.val % 2 = 0) (hp2 : p₂.2.val % 2 = 1) {j : Fin 2} {i : Fin (2 * m + 1)}
    (heq : pairToEdge (f p₁) (f p₂) = stepEdge f j i) :
    (p₁ = (j, i.castSucc) ∧ p₂ = (j, i.succ)) ∨ (p₁ = (j, i.succ) ∧ p₂ = (j, i.castSucc)) := by
  obtain ⟨u, hu⟩ := (parity_of_bipartite hf p₁.1 p₁.2).1 hp1
  obtain ⟨v, hv⟩ := (parity_of_bipartite hf p₂.1 p₂.2).2 hp2
  have huv : pairToEdge (f p₁) (f p₂) = (u, v) := by
    change pairToEdge (f (p₁.1, p₁.2)) (f (p₂.1, p₂.2)) = (u, v)
    simp [pairToEdge, hu, hv]
  rw [huv] at heq
  have hs := stepEdge_spec hf j i
  by_cases hi : i.val % 2 = 0
  · obtain ⟨ha, hb⟩ := hs.1 hi
    rw [← heq] at ha hb
    change f p₁ = Sum.inl u at hu
    change f p₂ = Sum.inr v at hv
    left
    exact ⟨f.injective (hu.trans ha.symm), f.injective (hv.trans hb.symm)⟩
  · obtain ⟨ha, hb⟩ := hs.2 (by omega)
    rw [← heq] at ha hb
    change f p₁ = Sum.inl u at hu
    change f p₂ = Sum.inr v at hv
    right
    exact ⟨f.injective (hu.trans hb.symm), f.injective (hv.trans ha.symm)⟩

lemma not_mem_sw_of_cut {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (x : T m) :
    let a := x.1.val
    let c := x.2.1.val
    let b := m / 2 + 1 + x.2.2.val
    let f := witness hD
    stepEdge f 0 ⟨2 * a + 1, by have := x.1.isLt; omega⟩ ∉ sw hm s l t r x D ∧
    stepEdge f 0 ⟨2 * b, by have := x.2.2.isLt; omega⟩ ∉ sw hm s l t r x D ∧
    stepEdge f 1 ⟨2 * c + 1, by have := x.2.1.isLt; omega⟩ ∉ sw hm s l t r x D ∧
    stepEdge f 1 ⟨2 * b, by have := x.2.2.isLt; omega⟩ ∉ sw hm s l t r x D := by
  have ha := x.1.isLt
  have hc := x.2.1.isLt
  have hb := x.2.2.isLt
  let f := witness hD
  have hf := (witness_spec hD).toBipartite
  have hsw : sw hm s l t r x D = edgesOf ((permEquiv hm x).trans f) := by simp [sw, hD, f]
  have aux : ∀ (j₀ : Fin 2) (i₀ : Fin (2 * m + 1)),
      (j₀ = 0 ∧ (i₀.val = 2 * x.1.val + 1 ∨ i₀.val = 2 * (m / 2 + 1 + x.2.2.val))) ∨
      (j₀ = 1 ∧ (i₀.val = 2 * x.2.1.val + 1 ∨ i₀.val = 2 * (m / 2 + 1 + x.2.2.val))) →
      stepEdge f j₀ i₀ ∉ sw hm s l t r x D := by
    intro j₀ i₀ hcase hmem
    rw [hsw] at hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨j, i⟩, _, heq⟩
    dsimp only at heq
    have hp0 := stepEdge_perm_0 hm f x i
    have hp1 := stepEdge_perm_1 hm f x i
    have hnot : ∀ (p₁ p₂ : PIdx m), p₁.2.val % 2 = 0 → p₂.2.val % 2 = 1 →
        pairToEdge (f p₁) (f p₂) = stepEdge f j₀ i₀ →
        (p₁.1 = p₂.1 ∧ (p₁.2.val + 1 = p₂.2.val ∨ p₂.2.val + 1 = p₁.2.val)) := by
      intro p₁ p₂ hp1m hp2m hpe
      rcases pairToEdge_eq_stepEdge hf hp1m hp2m hpe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, Or.inl (by simp [Fin.val_castSucc, Fin.val_succ])⟩
      · exact ⟨rfl, Or.inr (by simp [Fin.val_castSucc, Fin.val_succ])⟩
    rcases fin2_cases j with rfl | rfl
    · by_cases c1 : i.val ≤ 2 * x.1.val
      · rw [hp0.1 c1] at heq
        have hinj : ((0 : Fin 2), i) = (j₀, i₀) := stepEdge_inj hf heq
        have hj : (0 : Fin 2) = j₀ := congrArg Prod.fst hinj
        have hi : i.val = i₀.val := congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
        rcases hcase with ⟨_, h1 | h2⟩ | ⟨h1, _⟩
        · omega
        · omega
        · rw [← hj] at h1; exact absurd h1 (by decide)
      · by_cases c2 : i.val = 2 * x.1.val + 1
        · rw [hp0.2.1 c2, pairToEdge_symm] at heq
          have hbad := hnot _ _ (by simp) (by simp) heq
          simp at hbad; omega
        · by_cases c3 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
          · rw [hp0.2.2.1 ⟨by omega, c3⟩] at heq
            have hinj : ((0 : Fin 2), ⟨2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩) =
              (j₀, i₀) := stepEdge_inj hf heq
            have hj : (0 : Fin 2) = j₀ := congrArg Prod.fst hinj
            have hi : 2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val = i₀.val :=
              congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
            rcases hcase with ⟨_, h1 | h2⟩ | ⟨h1, _⟩
            · omega
            · omega
            · rw [← hj] at h1; exact absurd h1 (by decide)
          · by_cases c4 : i.val = 2 * (m / 2 + 1 + x.2.2.val)
            · rw [hp0.2.2.2.1 c4] at heq
              have hbad := hnot _ _ (by simp) (by simp) heq
              dsimp only at hbad; exact absurd hbad.1 (by decide)
            · have c5 : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by omega
              rw [hp0.2.2.2.2 c5] at heq
              have hinj : ((1 : Fin 2), i) = (j₀, i₀) := stepEdge_inj hf heq
              have hj : (1 : Fin 2) = j₀ := congrArg Prod.fst hinj
              have hi : i.val = i₀.val := congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
              rcases hcase with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
              · rw [← hj] at h0; exact absurd h0 (by decide)
              · omega
              · omega
    · by_cases c1 : i.val ≤ 2 * x.2.1.val
      · rw [hp1.1 c1] at heq
        have hinj : ((1 : Fin 2), i) = (j₀, i₀) := stepEdge_inj hf heq
        have hj : (1 : Fin 2) = j₀ := congrArg Prod.fst hinj
        have hi : i.val = i₀.val := congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
        rcases hcase with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
        · rw [← hj] at h0; exact absurd h0 (by decide)
        · omega
        · omega
      · by_cases c2 : i.val = 2 * x.2.1.val + 1
        · rw [hp1.2.1 c2, pairToEdge_symm] at heq
          have hbad := hnot _ _ (by simp) (by simp) heq
          simp at hbad; omega
        · by_cases c3 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
          · rw [hp1.2.2.1 ⟨by omega, c3⟩] at heq
            have hinj : ((1 : Fin 2), ⟨2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩) =
              (j₀, i₀) := stepEdge_inj hf heq
            have hj : (1 : Fin 2) = j₀ := congrArg Prod.fst hinj
            have hi : 2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val = i₀.val :=
              congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
            rcases hcase with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
            · rw [← hj] at h0; exact absurd h0 (by decide)
            · omega
            · omega
          · by_cases c4 : i.val = 2 * (m / 2 + 1 + x.2.2.val)
            · rw [hp1.2.2.2.1 c4] at heq
              have hbad := hnot _ _ (by simp) (by simp) heq
              dsimp only at hbad; exact absurd hbad.1 (by decide)
            · have c5 : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by omega
              rw [hp1.2.2.2.2 c5] at heq
              have hinj : ((0 : Fin 2), i) = (j₀, i₀) := stepEdge_inj hf heq
              have hj : (0 : Fin 2) = j₀ := congrArg Prod.fst hinj
              have hi : i.val = i₀.val := congrArg (fun p : Fin 2 × Fin (2 * m + 1) => p.2.val) hinj
              rcases hcase with ⟨_, h1 | h2⟩ | ⟨h1, _⟩
              · omega
              · omega
              · rw [← hj] at h1; exact absurd h1 (by decide)
  exact ⟨aux 0 _ (Or.inl ⟨rfl, Or.inl rfl⟩), aux 0 _ (Or.inl ⟨rfl, Or.inr rfl⟩),
         aux 1 _ (Or.inr ⟨rfl, Or.inl rfl⟩), aux 1 _ (Or.inr ⟨rfl, Or.inr rfl⟩)⟩

lemma mem_sw_of_not_cut {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (x : T m) (j : Fin 2) (i : Fin (2 * m + 1))
    (hnot : ¬((j = 0 ∧ (i.val = 2 * x.1.val + 1 ∨ i.val = 2 * (m / 2 + 1 + x.2.2.val))) ∨
              (j = 1 ∧ (i.val = 2 * x.2.1.val + 1 ∨ i.val = 2 * (m / 2 + 1 + x.2.2.val))))) :
    stepEdge (witness hD) j i ∈ sw hm s l t r x D := by
  have ha := x.1.isLt; have hc := x.2.1.isLt; have hb := x.2.2.isLt; have hi := i.isLt
  let f := witness hD
  have hsw : sw hm s l t r x D = edgesOf ((permEquiv hm x).trans f) := by simp [sw, hD, f]
  rw [hsw]
  let f' := (permEquiv hm x).trans f
  have hmem : ∀ (j' : Fin 2) (i' : Fin (2 * m + 1)), stepEdge f' j' i' ∈ edgesOf f' :=
    fun j' i' => Finset.mem_image_of_mem _ (Finset.mem_univ (j', i'))
  rcases fin2_cases j with rfl | rfl
  · by_cases c1 : i.val ≤ 2 * x.1.val
    · rw [← (stepEdge_perm_0 hm f x i).1 c1]; exact hmem 0 i
    · by_cases c2 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
      · have hlo : 2 * x.1.val + 2 ≤ i.val := by
          have : i.val ≠ 2 * x.1.val + 1 := fun he => hnot (Or.inl ⟨rfl, Or.inl he⟩)
          omega
        let i' : Fin (2 * m + 1) := ⟨2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩
        have heq : i = ⟨2 * x.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i'.val, by
            dsimp [i']; omega⟩ := by
          ext; dsimp [i']; omega
        have hperm := (stepEdge_perm_0 hm f x i').2.2.1 ⟨by dsimp [i']; omega, by dsimp [i']; omega⟩
        rw [← heq] at hperm
        rw [← hperm]
        exact hmem 0 i'
      · have hlo : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by
          have : i.val ≠ 2 * (m / 2 + 1 + x.2.2.val) := fun he => hnot (Or.inl ⟨rfl, Or.inr he⟩)
          omega
        rw [← (stepEdge_perm_1 hm f x i).2.2.2.2 hlo]
        exact hmem 1 i
  · by_cases c1 : i.val ≤ 2 * x.2.1.val
    · rw [← (stepEdge_perm_1 hm f x i).1 c1]; exact hmem 1 i
    · by_cases c2 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
      · have hlo : 2 * x.2.1.val + 2 ≤ i.val := by
          have : i.val ≠ 2 * x.2.1.val + 1 := fun he => hnot (Or.inr ⟨rfl, Or.inl he⟩)
          omega
        let i' : Fin (2 * m + 1) := ⟨2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i.val, by omega⟩
        have heq : i = ⟨2 * x.2.1.val + 2 * (m / 2 + 1 + x.2.2.val) + 1 - i'.val, by
            dsimp [i']; omega⟩ := by
          ext; dsimp [i']; omega
        have hperm := (stepEdge_perm_1 hm f x i').2.2.1 ⟨by dsimp [i']; omega, by dsimp [i']; omega⟩
        rw [← heq] at hperm
        rw [← hperm]
        exact hmem 1 i'
      · have hlo : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by
          have : i.val ≠ 2 * (m / 2 + 1 + x.2.2.val) := fun he => hnot (Or.inr ⟨rfl, Or.inr he⟩)
          omega
        rw [← (stepEdge_perm_0 hm f x i).2.2.2.2 hlo]
        exact hmem 0 i

lemma sw_inj {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) : Function.Injective (fun x : T m => sw hm s l t r x D) := by
  intro x₁ x₂ heq
  dsimp only at heq
  have ha1 := x₁.1.isLt; have hc1 := x₁.2.1.isLt; have hb1 := x₁.2.2.isLt
  have ha2 := x₂.1.isLt; have hc2 := x₂.2.1.isLt; have hb2 := x₂.2.2.isLt
  have hcut1 := not_mem_sw_of_cut hm s l t r hD x₁
  rw [heq] at hcut1
  have h1 : x₁.1 = x₂.1 := by
    by_contra hne
    have hmem := mem_sw_of_not_cut hm s l t r hD x₂ 0 ⟨2 * x₁.1.val + 1, by omega⟩ (by
      rintro (⟨_, h | h⟩ | ⟨h, _⟩)
      · exact hne (Fin.ext (by simp at h; omega))
      · simp at h; omega
      · exact absurd h (by decide))
    exact hcut1.1 hmem
  have h2 : x₁.2.1 = x₂.2.1 := by
    by_contra hne
    have hmem := mem_sw_of_not_cut hm s l t r hD x₂ 1 ⟨2 * x₁.2.1.val + 1, by omega⟩ (by
      rintro (⟨h, _⟩ | ⟨_, h | h⟩)
      · exact absurd h (by decide)
      · exact hne (Fin.ext (by simp at h; omega))
      · simp at h; omega)
    exact hcut1.2.2.1 hmem
  have h3 : x₁.2.2 = x₂.2.2 := by
    by_contra hne
    have hmem := mem_sw_of_not_cut hm s l t r hD x₂ 0 ⟨2 * (m / 2 + 1 + x₁.2.2.val), by omega⟩ (by
      rintro (⟨_, h | h⟩ | ⟨h, _⟩)
      · simp at h; omega
      · exact hne (Fin.ext (by simp at h; omega))
      · exact absurd h (by decide))
    exact hcut1.2.1 hmem
  ext <;> simp [h1, h2, h3]

lemma card_filter_eq_fst {q : ℕ} (v : Fin q) :
    (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v)).card ≤ q ^ 2 := by
  have hsub : Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v) ⊆
      (Finset.univ : Finset (Fin q × Fin q)).image (fun p => (v, p)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, by ext <;> simp [hx.2]⟩
  calc (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v)).card
      ≤ ((Finset.univ : Finset (Fin q × Fin q)).image (fun p => (v, p))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_image_le
    _ = q ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]

lemma card_filter_eq_snd1 {q : ℕ} (v : Fin q) :
    (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v)).card ≤ q ^ 2 := by
  have hsub : Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v) ⊆
      (Finset.univ : Finset (Fin q × Fin q)).image (fun p => (p.1, v, p.2)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨(x.1, x.2.2), Finset.mem_univ _, by ext <;> simp [hx.2]⟩
  calc (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v)).card
      ≤ ((Finset.univ : Finset (Fin q × Fin q)).image (fun p => (p.1, v, p.2))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_image_le
    _ = q ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]

lemma card_filter_eq_snd2 {q : ℕ} (v : Fin q) :
    (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.2 = v)).card ≤ q ^ 2 := by
  have hsub : Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.2 = v) ⊆
      (Finset.univ : Finset (Fin q × Fin q)).image (fun p => (p.1, p.2, v)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨(x.1, x.2.1), Finset.mem_univ _, by ext <;> simp [hx.2]⟩
  calc (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.2 = v)).card
      ≤ ((Finset.univ : Finset (Fin q × Fin q)).image (fun p => (p.1, p.2, v))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q × Fin q)).card := Finset.card_image_le
    _ = q ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]

lemma card_filter_fix12 {q : ℕ} (v₁ v₂ : Fin q) :
    (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v₁ ∧ x.2.2 = v₂)).card ≤ q := by
  have hsub : Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v₁ ∧ x.2.2 = v₂) ⊆
      (Finset.univ : Finset (Fin q)).image (fun c => (v₁, c, v₂)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨x.2.1, Finset.mem_univ _, by ext <;> simp [hx.2.1, hx.2.2]⟩
  calc (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.1 = v₁ ∧ x.2.2 = v₂)).card
      ≤ ((Finset.univ : Finset (Fin q)).image (fun c => (v₁, c, v₂))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
    _ = q := Fintype.card_fin q

lemma card_filter_fix23 {q : ℕ} (v₁ v₂ : Fin q) :
    (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v₁ ∧ x.2.2 = v₂)).card ≤ q := by
  have hsub : Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v₁ ∧ x.2.2 = v₂) ⊆
      (Finset.univ : Finset (Fin q)).image (fun a => (a, v₁, v₂)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, by ext <;> simp [hx.2.1, hx.2.2]⟩
  calc (Finset.univ.filter (fun x : Fin q × Fin q × Fin q => x.2.1 = v₁ ∧ x.2.2 = v₂)).card
      ≤ ((Finset.univ : Finset (Fin q)).image (fun a => (a, v₁, v₂))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin q)).card := Finset.card_image_le
    _ = q := Fintype.card_fin q

lemma card_sw_remove_le {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (e : E m) (he : e ∈ D) :
    (Finset.univ.filter (fun x : T m => e ∉ sw hm s l t r x D)).card ≤ (m / 2) ^ 2 := by
  have hDeq := eq_edgesOf_of_isPathEquiv (witness_spec hD)
  rw [hDeq] at he
  rcases Finset.mem_image.mp he with ⟨⟨j, i⟩, _, rfl⟩
  dsimp only
  rcases fin2_cases j with rfl | rfl
  · by_cases hodd : i.val % 2 = 1
    · by_cases hlt : i.val / 2 < m / 2
      · let v : Fin (m / 2) := ⟨i.val / 2, hlt⟩
        have hsub : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 0 i ∉ sw hm s l t r x D) ⊆
            Finset.univ.filter (fun x : T m => x.1 = v) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne
          apply hx.2
          apply mem_sw_of_not_cut hm s l t r hD x 0 i
          rintro (⟨_, h | h⟩ | ⟨h, _⟩)
          · exact hne (Fin.ext (by simp [v]; omega))
          · omega
          · exact absurd h (by decide)
        exact (Finset.card_le_card hsub).trans (card_filter_eq_fst v)
      · have hem : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 0 i ∉ sw hm s l t r x D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hnot
          apply hnot
          apply mem_sw_of_not_cut hm s l t r hD x 0 i
          have := x.1.isLt
          rintro (⟨_, h | h⟩ | ⟨h, _⟩) <;> [omega; omega; exact absurd h (by decide)]
        rw [hem, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hrg : m / 2 + 1 ≤ i.val / 2 ∧ i.val / 2 < m / 2 + m / 2 + 1
      · let v : Fin (m / 2) := ⟨i.val / 2 - (m / 2 + 1), by omega⟩
        have hsub : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 0 i ∉ sw hm s l t r x D) ⊆
            Finset.univ.filter (fun x : T m => x.2.2 = v) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne
          apply hx.2
          apply mem_sw_of_not_cut hm s l t r hD x 0 i
          rintro (⟨_, h | h⟩ | ⟨h, _⟩)
          · omega
          · exact hne (Fin.ext (by simp [v]; omega))
          · exact absurd h (by decide)
        exact (Finset.card_le_card hsub).trans (card_filter_eq_snd2 v)
      · have hem : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 0 i ∉ sw hm s l t r x D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hnot
          apply hnot
          apply mem_sw_of_not_cut hm s l t r hD x 0 i
          have := x.2.2.isLt
          rintro (⟨_, h | h⟩ | ⟨h, _⟩) <;> [omega; omega; exact absurd h (by decide)]
        rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hodd : i.val % 2 = 1
    · by_cases hlt : i.val / 2 < m / 2
      · let v : Fin (m / 2) := ⟨i.val / 2, hlt⟩
        have hsub : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 1 i ∉ sw hm s l t r x D) ⊆
            Finset.univ.filter (fun x : T m => x.2.1 = v) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne
          apply hx.2
          apply mem_sw_of_not_cut hm s l t r hD x 1 i
          rintro (⟨h, _⟩ | ⟨_, h | h⟩)
          · exact absurd h (by decide)
          · exact hne (Fin.ext (by simp [v]; omega))
          · omega
        exact (Finset.card_le_card hsub).trans (card_filter_eq_snd1 v)
      · have hem : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 1 i ∉ sw hm s l t r x D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hnot
          apply hnot
          apply mem_sw_of_not_cut hm s l t r hD x 1 i
          have := x.2.1.isLt
          rintro (⟨h, _⟩ | ⟨_, h | h⟩) <;> [exact absurd h (by decide); omega; omega]
        rw [hem, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hrg : m / 2 + 1 ≤ i.val / 2 ∧ i.val / 2 < m / 2 + m / 2 + 1
      · let v : Fin (m / 2) := ⟨i.val / 2 - (m / 2 + 1), by omega⟩
        have hsub : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 1 i ∉ sw hm s l t r x D) ⊆
            Finset.univ.filter (fun x : T m => x.2.2 = v) := by
          intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          by_contra hne
          apply hx.2
          apply mem_sw_of_not_cut hm s l t r hD x 1 i
          rintro (⟨h, _⟩ | ⟨_, h | h⟩)
          · exact absurd h (by decide)
          · omega
          · exact hne (Fin.ext (by simp [v]; omega))
        exact (Finset.card_le_card hsub).trans (card_filter_eq_snd2 v)
      · have hem : Finset.univ.filter (fun x : T m => stepEdge (witness hD) 1 i ∉ sw hm s l t r x D) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hnot
          apply hnot
          apply mem_sw_of_not_cut hm s l t r hD x 1 i
          have := x.2.2.isLt
          rintro (⟨h, _⟩ | ⟨_, h | h⟩) <;> [exact absurd h (by decide); omega; omega]
        rw [hem, Finset.card_empty]; exact Nat.zero_le _

lemma card_sw_add_le {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) {D : Finset (E m)}
    (hD : D ∈ FSet m s l t r) (e : E m) (he : e ∉ D) :
    (Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D)).card ≤ m / 2 := by
  let f := witness hD
  have hf := (witness_spec hD).toBipartite
  have hDeq := eq_edgesOf_of_isPathEquiv (witness_spec hD)
  let pu := f.symm (Sum.inl e.1)
  let pv := f.symm (Sum.inr e.2)
  have hpu : f pu = Sum.inl e.1 := f.apply_symm_apply _
  have hpv : f pv = Sum.inr e.2 := f.apply_symm_apply _
  have hmem_case : ∀ x : T m, e ∈ sw hm s l t r x D →
      (pu = (0, ⟨2 * (m / 2 + 1 + x.2.2.val), by have := x.2.2.isLt; omega⟩) ∧
       pv = (0, ⟨2 * x.1.val + 1, by have := x.1.isLt; omega⟩)) ∨
      (pu = (0, ⟨2 * x.1.val + 2, by have := x.1.isLt; omega⟩) ∧
       pv = (1, ⟨2 * (m / 2 + 1 + x.2.2.val) + 1, by have := x.2.2.isLt; omega⟩)) ∨
      (pu = (1, ⟨2 * (m / 2 + 1 + x.2.2.val), by have := x.2.2.isLt; omega⟩) ∧
       pv = (1, ⟨2 * x.2.1.val + 1, by have := x.2.1.isLt; omega⟩)) ∨
      (pu = (1, ⟨2 * x.2.1.val + 2, by have := x.2.1.isLt; omega⟩) ∧
       pv = (0, ⟨2 * (m / 2 + 1 + x.2.2.val) + 1, by have := x.2.2.isLt; omega⟩)) := by
    intro x hmem
    have hsw : sw hm s l t r x D = edgesOf ((permEquiv hm x).trans f) := by simp [sw, hD, f]
    rw [hsw] at hmem
    rcases Finset.mem_image.mp hmem with ⟨⟨j, i⟩, _, heq⟩
    dsimp only at heq
    have hnot_old : ∀ j' i', stepEdge f j' i' ≠ e := by
      intro j' i' h
      apply he
      rw [hDeq, ← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ (j', i'))
    have match_pair : ∀ (p₁ p₂ : PIdx m), p₁.2.val % 2 = 0 → p₂.2.val % 2 = 1 →
        pairToEdge (f p₁) (f p₂) = e → pu = p₁ ∧ pv = p₂ := by
      intro p₁ p₂ hp1m hp2m hpe
      obtain ⟨u, hu⟩ := (parity_of_bipartite hf p₁.1 p₁.2).1 hp1m
      obtain ⟨v, hv⟩ := (parity_of_bipartite hf p₂.1 p₂.2).2 hp2m
      change f p₁ = Sum.inl u at hu
      change f p₂ = Sum.inr v at hv
      have huv : pairToEdge (f p₁) (f p₂) = (u, v) := by simp [pairToEdge, hu, hv]
      rw [huv] at hpe
      have hu1 : u = e.1 := congrArg Prod.fst hpe
      have hv1 : v = e.2 := congrArg Prod.snd hpe
      have hu' : f p₁ = f pu := hu.trans (by rw [hu1, ← hpu])
      have hv' : f p₂ = f pv := hv.trans (by rw [hv1, ← hpv])
      exact ⟨(f.injective hu').symm, (f.injective hv').symm⟩
    have hp0 := stepEdge_perm_0 hm f x i
    have hp1 := stepEdge_perm_1 hm f x i
    have ha := x.1.isLt; have hc := x.2.1.isLt; have hb := x.2.2.isLt
    rcases fin2_cases j with rfl | rfl
    · by_cases c1 : i.val ≤ 2 * x.1.val
      · rw [hp0.1 c1] at heq; exact absurd heq (hnot_old _ _)
      · by_cases c2 : i.val = 2 * x.1.val + 1
        · rw [hp0.2.1 c2, pairToEdge_symm] at heq
          exact Or.inl (match_pair _ _ (by simp) (by simp) heq)
        · by_cases c3 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
          · rw [hp0.2.2.1 ⟨by omega, c3⟩] at heq; exact absurd heq (hnot_old _ _)
          · by_cases c4 : i.val = 2 * (m / 2 + 1 + x.2.2.val)
            · rw [hp0.2.2.2.1 c4] at heq
              exact Or.inr (Or.inl (match_pair _ _ (by simp) (by simp) heq))
            · have c5 : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by omega
              rw [hp0.2.2.2.2 c5] at heq; exact absurd heq (hnot_old _ _)
    · by_cases c1 : i.val ≤ 2 * x.2.1.val
      · rw [hp1.1 c1] at heq; exact absurd heq (hnot_old _ _)
      · by_cases c2 : i.val = 2 * x.2.1.val + 1
        · rw [hp1.2.1 c2, pairToEdge_symm] at heq
          exact Or.inr (Or.inr (Or.inl (match_pair _ _ (by simp) (by simp) heq)))
        · by_cases c3 : i.val ≤ 2 * (m / 2 + 1 + x.2.2.val) - 1
          · rw [hp1.2.2.1 ⟨by omega, c3⟩] at heq; exact absurd heq (hnot_old _ _)
          · by_cases c4 : i.val = 2 * (m / 2 + 1 + x.2.2.val)
            · rw [hp1.2.2.2.1 c4] at heq
              exact Or.inr (Or.inr (Or.inr (match_pair _ _ (by simp) (by simp) heq)))
            · have c5 : 2 * (m / 2 + 1 + x.2.2.val) + 1 ≤ i.val := by omega
              rw [hp1.2.2.2.2 c5] at heq; exact absurd heq (hnot_old _ _)
  rcases fin2_cases pu.1 with hpu1 | hpu1 <;> rcases fin2_cases pv.1 with hpv1 | hpv1
  · by_cases hrange : pv.2.val / 2 < m / 2 ∧ m / 2 + 1 ≤ pu.2.val / 2 ∧ pu.2.val / 2 < m / 2 + m / 2 + 1
    · let v₁ : Fin (m / 2) := ⟨pv.2.val / 2, hrange.1⟩
      let v₂ : Fin (m / 2) := ⟨pu.2.val / 2 - (m / 2 + 1), by omega⟩
      have hsub : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) ⊆
          Finset.univ.filter (fun x : T m => x.1 = v₁ ∧ x.2.2 = v₂) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hmem_case x hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu2 : pu.2.val = 2 * (m / 2 + 1 + x.2.2.val) := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * x.1.val + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          exact ⟨Fin.ext (by simp [v₁]; omega), Fin.ext (by simp [v₂]; omega)⟩
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
      exact (Finset.card_le_card hsub).trans (card_filter_fix12 v₁ v₂)
    · have hem : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rcases hmem_case x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu2 : pu.2.val = 2 * (m / 2 + 1 + x.2.2.val) := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * x.1.val + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          have := x.1.isLt; have := x.2.2.isLt; omega
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hrange : 1 ≤ pu.2.val / 2 ∧ pu.2.val / 2 < m / 2 + 1 ∧ m / 2 + 1 ≤ pv.2.val / 2 ∧ pv.2.val / 2 < m / 2 + m / 2 + 1
    · let v₁ : Fin (m / 2) := ⟨pu.2.val / 2 - 1, by omega⟩
      let v₂ : Fin (m / 2) := ⟨pv.2.val / 2 - (m / 2 + 1), by omega⟩
      have hsub : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) ⊆
          Finset.univ.filter (fun x : T m => x.1 = v₁ ∧ x.2.2 = v₂) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hmem_case x hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * x.1.val + 2 := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * (m / 2 + 1 + x.2.2.val) + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          exact ⟨Fin.ext (by simp [v₁]; omega), Fin.ext (by simp [v₂]; omega)⟩
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
      exact (Finset.card_le_card hsub).trans (card_filter_fix12 v₁ v₂)
    · have hem : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rcases hmem_case x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * x.1.val + 2 := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * (m / 2 + 1 + x.2.2.val) + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          have := x.1.isLt; have := x.2.2.isLt; omega
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hrange : 1 ≤ pu.2.val / 2 ∧ pu.2.val / 2 < m / 2 + 1 ∧ m / 2 + 1 ≤ pv.2.val / 2 ∧ pv.2.val / 2 < m / 2 + m / 2 + 1
    · let v₁ : Fin (m / 2) := ⟨pu.2.val / 2 - 1, by omega⟩
      let v₂ : Fin (m / 2) := ⟨pv.2.val / 2 - (m / 2 + 1), by omega⟩
      have hsub : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) ⊆
          Finset.univ.filter (fun x : T m => x.2.1 = v₁ ∧ x.2.2 = v₂) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hmem_case x hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * x.2.1.val + 2 := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * (m / 2 + 1 + x.2.2.val) + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          exact ⟨Fin.ext (by simp [v₁]; omega), Fin.ext (by simp [v₂]; omega)⟩
      exact (Finset.card_le_card hsub).trans (card_filter_fix23 v₁ v₂)
    · have hem : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rcases hmem_case x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * x.2.1.val + 2 := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * (m / 2 + 1 + x.2.2.val) + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          have := x.2.1.isLt; have := x.2.2.isLt; omega
      rw [hem, Finset.card_empty]; exact Nat.zero_le _
  · by_cases hrange : pv.2.val / 2 < m / 2 ∧ m / 2 + 1 ≤ pu.2.val / 2 ∧ pu.2.val / 2 < m / 2 + m / 2 + 1
    · let v₁ : Fin (m / 2) := ⟨pv.2.val / 2, hrange.1⟩
      let v₂ : Fin (m / 2) := ⟨pu.2.val / 2 - (m / 2 + 1), by omega⟩
      have hsub : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) ⊆
          Finset.univ.filter (fun x : T m => x.2.1 = v₁ ∧ x.2.2 = v₂) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hmem_case x hx.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * (m / 2 + 1 + x.2.2.val) := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * x.2.1.val + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          exact ⟨Fin.ext (by simp [v₁]; omega), Fin.ext (by simp [v₂]; omega)⟩
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
      exact (Finset.card_le_card hsub).trans (card_filter_fix23 v₁ v₂)
    · have hem : Finset.univ.filter (fun x : T m => e ∈ sw hm s l t r x D) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hx
        rcases hmem_case x hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have := congrArg Prod.fst h1; rw [hpu1] at this; dsimp only at this; exact absurd this (by decide)
        · have hu2 : pu.2.val = 2 * (m / 2 + 1 + x.2.2.val) := congrArg (fun p : PIdx m => p.2.val) h1
          have hv2 : pv.2.val = 2 * x.2.1.val + 1 := congrArg (fun p : PIdx m => p.2.val) h2
          have := x.2.1.isLt; have := x.2.2.isLt; omega
        · have := congrArg Prod.fst h2; rw [hpv1] at this; dsimp only at this; exact absurd this (by decide)
      rw [hem, Finset.card_empty]; exact Nat.zero_le _

def rectSum {α : Type} (K : α → α → ℝ) (A B : Finset α) : ℝ :=
  ∑ a ∈ A, ∑ b ∈ B, K a b

lemma rectSum_transpose {α : Type} (K : α → α → ℝ) (A B : Finset α) :
    rectSum (fun b a => K a b) B A = rectSum K A B := by
  unfold rectSum
  exact Finset.sum_comm

lemma rect_sqrt_pair (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt (a * c) + Real.sqrt (b * d) ≤ Real.sqrt ((a + b) * (c + d)) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, Real.sqrt_mul (add_nonneg ha hb)]
  simpa [Fintype.univ_bool] using
    (Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset Bool)
      (f := fun i => if i then a else b) (g := fun i => if i then c else d)
      (by intro i; cases i <;> simp [ha, hb])
      (by intro i; cases i <;> simp [hc, hd]))

lemma rect_filter_row_split {α : Type} (K : α → α → ℝ) (A B : Finset α)
    (p : α → Prop) [DecidablePred p] (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h₁ : |rectSum K (A.filter p) B| ≤ Real.sqrt (l * (A.filter p).card * B.card))
    (h₂ : |rectSum K (A.filter (fun a => ¬p a)) B| ≤
      Real.sqrt (r * (A.filter (fun a => ¬p a)).card * B.card)) :
    |rectSum K A B| ≤ Real.sqrt ((l + r) * A.card * B.card) := by
  have hsum : rectSum K (A.filter p) B + rectSum K (A.filter (fun a => ¬p a)) B =
      rectSum K A B :=
    Finset.sum_filter_add_sum_filter_not A p (fun a => ∑ b ∈ B, K a b)
  have hcard : ((A.filter p).card : ℝ) + (A.filter (fun a => ¬p a)).card = A.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A) p)
  have hcs := rect_sqrt_pair l r ((A.filter p).card * (B.card : ℝ))
    ((A.filter (fun a => ¬p a)).card * (B.card : ℝ)) hl hr (by positivity) (by positivity)
  calc
    |rectSum K A B| = |rectSum K (A.filter p) B + rectSum K (A.filter (fun a => ¬p a)) B| :=
      congrArg abs hsum.symm
    _ ≤ |rectSum K (A.filter p) B| + |rectSum K (A.filter (fun a => ¬p a)) B| := abs_add_le _ _
    _ ≤ Real.sqrt (l * (A.filter p).card * B.card) +
        Real.sqrt (r * (A.filter (fun a => ¬p a)).card * B.card) := add_le_add h₁ h₂
    _ ≤ Real.sqrt ((l + r) * A.card * B.card) := by
      simpa only [← add_mul, hcard, ← mul_assoc] using hcs

lemma rect_filter_col_split {α : Type} (K : α → α → ℝ) (A B : Finset α)
    (p : α → Prop) [DecidablePred p] (l r : ℝ) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (h₁ : |rectSum K A (B.filter p)| ≤ Real.sqrt (l * A.card * (B.filter p).card))
    (h₂ : |rectSum K A (B.filter (fun b => ¬p b))| ≤
      Real.sqrt (r * A.card * (B.filter (fun b => ¬p b)).card)) :
    |rectSum K A B| ≤ Real.sqrt ((l + r) * A.card * B.card) := by
  rw [← rectSum_transpose K A B, mul_right_comm]
  apply rect_filter_row_split (fun b a => K a b) B A p l r hl hr
  · rwa [rectSum_transpose, mul_right_comm]
  · rwa [rectSum_transpose, mul_right_comm]

lemma rect_homogeneous {N : ℕ} {α : Type} [DecidableEq α]
    (u v : α → Fin N → Bool) (K : α → α → ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hK : ∀ (i : Fin N) (A B : Finset α), (∀ a ∈ A, ∀ b ∈ B, u a i ≠ v b i) →
      |rectSum K A B| ≤ Real.sqrt (w * A.card * B.card))
    (F : DMFormula N) (A B : Finset α)
    (hA : ∀ a ∈ A, F.eval (u a) = true) (hB : ∀ b ∈ B, F.eval (v b) = false) :
    |rectSum K A B| ≤ Real.sqrt ((w * F.leaves) * A.card * B.card) := by
  induction F generalizing A B with
  | lit i sign =>
    simp only [DMFormula.leaves, Nat.cast_one, mul_one]
    apply hK i A B
    intro a ha b hb hab
    have he : (DMFormula.lit i sign).eval (u a) = (DMFormula.lit i sign).eval (v b) := by
      simp only [DMFormula.eval, hab]
    exact (by decide : true ≠ false) ((hA a ha).symm.trans (he.trans (hB b hb)))
  | and P Q ihP ihQ =>
    have ha : ∀ a ∈ A, P.eval (u a) = true ∧ Q.eval (u a) = true := by
      intro a h
      simpa only [DMFormula.eval, Bool.and_eq_true_eq_eq_true_and_eq_true] using hA a h
    have hb : ∀ b ∈ B, P.eval (v b) = false ∨ Q.eval (v b) = false := by
      intro b h
      simpa only [DMFormula.eval, Bool.and_eq_false_eq_eq_false_or_eq_false] using hB b h
    simp only [DMFormula.leaves, Nat.cast_add, mul_add]
    refine rect_filter_col_split K A B (fun b => P.eval (v b) = false)
      (w * P.leaves) (w * Q.leaves) (by positivity) (by positivity) ?_ ?_
    · exact ihP A _ (fun a h => (ha a h).1) (fun b h => (Finset.mem_filter.mp h).2)
    · refine ihQ A _ (fun a h => (ha a h).2) ?_
      intro b h
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp h
      exact (hb b hmem).resolve_left hp
  | or P Q ihP ihQ =>
    have ha : ∀ a ∈ A, P.eval (u a) = true ∨ Q.eval (u a) = true := by
      intro a h
      simpa only [DMFormula.eval, Bool.or_eq_true_eq_eq_true_or_eq_true] using hA a h
    have hb : ∀ b ∈ B, P.eval (v b) = false ∧ Q.eval (v b) = false := by
      intro b h
      simpa only [DMFormula.eval, Bool.or_eq_false_eq_eq_false_and_eq_false] using hB b h
    simp only [DMFormula.leaves, Nat.cast_add, mul_add]
    refine rect_filter_row_split K A B (fun a => P.eval (u a) = true)
      (w * P.leaves) (w * Q.leaves) (by positivity) (by positivity) ?_ ?_
    · exact ihP _ B (fun a h => (Finset.mem_filter.mp h).2) (fun b h => (hb b h).1)
    · refine ihQ _ B ?_ (fun b h => (hb b h).2)
      intro a h
      obtain ⟨hmem, hp⟩ := Finset.mem_filter.mp h
      exact (ha a hmem).resolve_left hp

def SwitchRel {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (x z : Finset (E m)) : Prop :=
  x ∈ yesSet m s l t r ∧ z ∈ noSet m s l t r ∧ ∃ a : T m, z = sw hm s l t r a x

def switchK {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (x z : Finset (E m)) : ℝ :=
  if SwitchRel hm s l t r x z then 1 else 0

lemma switchK_nonneg {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (x z : Finset (E m)) :
    0 ≤ switchK hm s l t r x z := by
  unfold switchK; split_ifs <;> norm_num

lemma rectSum_switchK_nonneg {m : ℕ} (hm : 2 ≤ m) (s l t r : V m)
    (A B : Finset (Finset (E m))) : 0 ≤ rectSum (switchK hm s l t r) A B := by
  unfold rectSum
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => switchK_nonneg hm s l t r _ _

lemma sum_switchK_eq_card {m : ℕ} (hm : 2 ≤ m) (s l t r : V m)
    (S : Finset (Finset (E m))) (P : Finset (E m) → Prop) (f : Finset (E m) → Prop)
    (hf : ∀ z, f z ↔ P z) :
    ∑ z ∈ S, (if P z then (1 : ℝ) else 0) = ((S.filter f).card : ℝ) := by
  have heq : ∑ z ∈ S, (if P z then (1 : ℝ) else 0) = ∑ z ∈ S.filter f, (1 : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : P z
    · simp [h, (hf z).mpr h]
    · have hn : ¬ f z := fun hfz => h ((hf z).mp hfz)
      simp [h, hn]
  rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma switchK_row_sum_yes {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (htr : t ≠ r) {x : Finset (E m)}
    (hx : x ∈ yesSet m s l t r) :
    ∑ z ∈ noSet m s l t r, switchK hm s l t r x z = ((m / 2 : ℕ) : ℝ) ^ 3 := by
  have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hx).1
  have heq : (noSet m s l t r).filter (fun z => SwitchRel hm s l t r x z) =
      (Finset.univ : Finset (T m)).image (fun a => sw hm s l t r a x) := by
    ext z
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨_, hx', hz', a, rfl⟩; exact ⟨a, Finset.mem_univ _, rfl⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨sw_yes_to_no hm s l t r htr hx a, hx, sw_yes_to_no hm s l t r htr hx a, a, rfl⟩
  have hsum : ∑ z ∈ noSet m s l t r, switchK hm s l t r x z =
      (((noSet m s l t r).filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) := by
    unfold switchK
    exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
  rw [hsum, heq, Finset.card_image_of_injective _ (sw_inj hm s l t r hxF)]
  simp [Fintype.card_prod, Fintype.card_fin, pow_three]

lemma switchK_row_sum_le {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (x : Finset (E m))
    (B : Finset (Finset (E m))) :
    ∑ z ∈ B, switchK hm s l t r x z ≤ ((m / 2 : ℕ) : ℝ) ^ 3 := by
  by_cases hx : x ∈ yesSet m s l t r
  · have hsum : ∑ z ∈ B, switchK hm s l t r x z =
        ((B.filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) := by
      unfold switchK
      exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
    have hsub : B.filter (fun z => SwitchRel hm s l t r x z) ⊆
        (Finset.univ : Finset (T m)).image (fun a => sw hm s l t r a x) := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rcases hz.2 with ⟨_, _, a, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    rw [hsum]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ] at hcard; dsimp only [T] at hcard
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hcast : ((B.filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) ≤
        ((m / 2 * (m / 2 * (m / 2)) : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa [pow_three] using hcast
  · have hzero : ∑ z ∈ B, switchK hm s l t r x z = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      simp [switchK, SwitchRel, hx]
    rw [hzero]
    positivity

lemma switchK_col_sum_le {m : ℕ} (hm : 2 ≤ m) (s l t r : V m) (A : Finset (Finset (E m)))
    (z : Finset (E m)) :
    ∑ x ∈ A, switchK hm s l t r x z ≤ ((m / 2 : ℕ) : ℝ) ^ 3 := by
  by_cases hz : z ∈ noSet m s l t r
  · have hsum : ∑ x ∈ A, switchK hm s l t r x z =
        ((A.filter (fun x => SwitchRel hm s l t r x z)).card : ℝ) := by
      unfold switchK
      exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
    have hsub : A.filter (fun x => SwitchRel hm s l t r x z) ⊆
        (Finset.univ : Finset (T m)).image (fun a => sw hm s l t r a z) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx.2 with ⟨hxY, _, a, rfl⟩
      have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hxY).1
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, sw_invol hm s l t r hxF a⟩
    rw [hsum]
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_univ] at hcard; dsimp only [T] at hcard
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    have hcast : ((A.filter (fun x => SwitchRel hm s l t r x z)).card : ℝ) ≤
        ((m / 2 * (m / 2 * (m / 2)) : ℕ) : ℝ) := by exact_mod_cast hcard
    simpa [pow_three] using hcast
  · have hzero : ∑ x ∈ A, switchK hm s l t r x z = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [switchK, SwitchRel, hz]
    rw [hzero]
    positivity

lemma switchK_leaf_bound {m : ℕ} (hm : 2 ≤ m) (s l t r : V m)
    (enc : E m ≃ Fin ((2 * m + 2) * (2 * m + 2)))
    (k : Fin ((2 * m + 2) * (2 * m + 2)))
    (A B : Finset (Finset (E m)))
    (hdis : ∀ x ∈ A, ∀ z ∈ B,
      decide (enc.symm k ∈ x) ≠ decide (enc.symm k ∈ z)) :
    |rectSum (switchK hm s l t r) A B| ≤
      Real.sqrt (((m / 2 : ℕ) : ℝ) ^ 3 * A.card * B.card) := by
  let e := enc.symm k
  let K := switchK hm s l t r
  let A' := A.filter (fun x => x ∈ yesSet m s l t r)
  let B' := B.filter (fun z => z ∈ noSet m s l t r)
  have hrect_eq : rectSum K A B = rectSum K A' B' := by
    unfold rectSum K
    have hA : ∑ x ∈ A, ∑ z ∈ B, switchK hm s l t r x z =
        ∑ x ∈ A', ∑ z ∈ B, switchK hm s l t r x z := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun x => x ∈ yesSet m s l t r)]
      have h0 : ∑ x ∈ A.filter (fun x => x ∉ yesSet m s l t r), ∑ z ∈ B, switchK hm s l t r x z = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finset.mem_filter] at hx
        apply Finset.sum_eq_zero
        intro z _
        simp [switchK, SwitchRel, hx.2]
      rw [h0, add_zero]
    rw [hA]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter_add_sum_filter_not B (fun z => z ∈ noSet m s l t r)]
    have h0 : ∑ z ∈ B.filter (fun z => z ∉ noSet m s l t r), switchK hm s l t r x z = 0 := by
      apply Finset.sum_eq_zero
      intro z hz
      rw [Finset.mem_filter] at hz
      simp [switchK, SwitchRel, hz.2]
    rw [h0, add_zero]
  have hnn : 0 ≤ rectSum K A B := rectSum_switchK_nonneg hm s l t r A B
  rw [abs_of_nonneg hnn]
  by_cases hAB : A'.Nonempty ∧ B'.Nonempty
  · obtain ⟨⟨x0, hx0⟩, ⟨z0, hz0⟩⟩ := hAB
    have hx0' := Finset.mem_filter.mp hx0
    have hz0' := Finset.mem_filter.mp hz0
    have hne0 := hdis x0 hx0'.1 z0 hz0'.1
    by_cases he0 : e ∈ x0
    · have hAx : ∀ x ∈ A', e ∈ x := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxz := hdis x hx'.1 z0 hz0'.1
        have hz0_not : e ∉ z0 := by
          intro h; simp [e, he0, h] at hne0
        by_contra hxn
        simp [e, hxn, hz0_not] at hxz
      have hBz : ∀ z ∈ B', e ∉ z := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        have hxz := hdis x0 hx0'.1 z hz'.1
        intro h
        simp [e, he0, h] at hxz
      have hrow : rectSum K A' B' ≤ ((m / 2 : ℕ) : ℝ) ^ 2 * A'.card := by
        unfold rectSum
        calc ∑ x ∈ A', ∑ z ∈ B', K x z
            ≤ ∑ x ∈ A', ((m / 2 : ℕ) : ℝ) ^ 2 := by
              apply Finset.sum_le_sum
              intro x hx
              have hxY : x ∈ yesSet m s l t r := (Finset.mem_filter.mp hx).2
              have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hxY).1
              have hsum : ∑ z ∈ B', K x z = ((B'.filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) := by
                unfold K switchK
                exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
              have hsub : B'.filter (fun z => SwitchRel hm s l t r x z) ⊆
                  (Finset.univ.filter (fun a : T m => e ∉ sw hm s l t r a x)).image (fun a => sw hm s l t r a x) := by
                intro z hz
                rw [Finset.mem_filter] at hz
                rcases hz.2 with ⟨_, _, a, rfl⟩
                exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBz _ hz.1⟩, rfl⟩
              rw [hsum]
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              have hle2 := hle.trans (card_sw_remove_le hm s l t r hxF e (hAx x hx))
              have hcast : ((B'.filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) ≤ (((m / 2) ^ 2 : ℕ) : ℝ) := by
                exact_mod_cast hle2
              simpa using hcast
          _ = ((m / 2 : ℕ) : ℝ) ^ 2 * A'.card := by simp [mul_comm]
      have hcol : rectSum K A' B' ≤ ((m / 2 : ℕ) : ℝ) * B'.card := by
        rw [← rectSum_transpose]
        unfold rectSum
        calc ∑ z ∈ B', ∑ x ∈ A', K x z
            ≤ ∑ z ∈ B', ((m / 2 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro z hz
              have hzN : z ∈ noSet m s l t r := (Finset.mem_filter.mp hz).2
              have hzF : z ∈ FSet m s l t r := (Finset.mem_filter.mp hzN).1
              have hsum : ∑ x ∈ A', K x z = ((A'.filter (fun x => SwitchRel hm s l t r x z)).card : ℝ) := by
                unfold K switchK
                exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
              have hsub : A'.filter (fun x => SwitchRel hm s l t r x z) ⊆
                  (Finset.univ.filter (fun a : T m => e ∈ sw hm s l t r a z)).image (fun a => sw hm s l t r a z) := by
                intro x hx
                rw [Finset.mem_filter] at hx
                rcases hx.2 with ⟨hxY, _, a, rfl⟩
                have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hxY).1
                have hinv := sw_invol hm s l t r hxF a
                exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact hAx x hx.1⟩, hinv⟩
              rw [hsum]
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              have hle2 := hle.trans (card_sw_add_le hm s l t r hzF e (hBz z hz))
              exact_mod_cast hle2
          _ = ((m / 2 : ℕ) : ℝ) * B'.card := by simp [mul_comm]
      have hA_le : (A'.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hB_le : (B'.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hsq : (rectSum K A B) ^ 2 ≤ ((m / 2 : ℕ) : ℝ) ^ 3 * A.card * B.card := by
        rw [hrect_eq]
        have hrnn : 0 ≤ rectSum K A' B' := rectSum_switchK_nonneg hm s l t r A' B'
        calc (rectSum K A' B') ^ 2
            = rectSum K A' B' * rectSum K A' B' := sq _
          _ ≤ (((m / 2 : ℕ) : ℝ) ^ 2 * A'.card) * (((m / 2 : ℕ) : ℝ) * B'.card) :=
              mul_le_mul hrow hcol hrnn (by positivity)
          _ = ((m / 2 : ℕ) : ℝ) ^ 3 * A'.card * B'.card := by ring
          _ ≤ ((m / 2 : ℕ) : ℝ) ^ 3 * A.card * B.card := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by positivity)) hB_le (by positivity) (by positivity)
      exact Real.le_sqrt_of_sq_le hsq
    · have hAx : ∀ x ∈ A', e ∉ x := by
        intro x hx
        have hx' := Finset.mem_filter.mp hx
        have hxz := hdis x hx'.1 z0 hz0'.1
        have hz0_mem : e ∈ z0 := by
          by_contra h; simp [e, he0, h] at hne0
        intro hxm
        simp [e, hxm, hz0_mem] at hxz
      have hBz : ∀ z ∈ B', e ∈ z := by
        intro z hz
        have hz' := Finset.mem_filter.mp hz
        have hxz := hdis x0 hx0'.1 z hz'.1
        by_contra h
        simp [e, he0, h] at hxz
      have hrow : rectSum K A' B' ≤ ((m / 2 : ℕ) : ℝ) * A'.card := by
        unfold rectSum
        calc ∑ x ∈ A', ∑ z ∈ B', K x z
            ≤ ∑ x ∈ A', ((m / 2 : ℕ) : ℝ) := by
              apply Finset.sum_le_sum
              intro x hx
              have hxY : x ∈ yesSet m s l t r := (Finset.mem_filter.mp hx).2
              have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hxY).1
              have hsum : ∑ z ∈ B', K x z = ((B'.filter (fun z => SwitchRel hm s l t r x z)).card : ℝ) := by
                unfold K switchK
                exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
              have hsub : B'.filter (fun z => SwitchRel hm s l t r x z) ⊆
                  (Finset.univ.filter (fun a : T m => e ∈ sw hm s l t r a x)).image (fun a => sw hm s l t r a x) := by
                intro z hz
                rw [Finset.mem_filter] at hz
                rcases hz.2 with ⟨_, _, a, rfl⟩
                exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBz _ hz.1⟩, rfl⟩
              rw [hsum]
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              have hle2 := hle.trans (card_sw_add_le hm s l t r hxF e (hAx x hx))
              exact_mod_cast hle2
          _ = ((m / 2 : ℕ) : ℝ) * A'.card := by simp [mul_comm]
      have hcol : rectSum K A' B' ≤ ((m / 2 : ℕ) : ℝ) ^ 2 * B'.card := by
        rw [← rectSum_transpose]
        unfold rectSum
        calc ∑ z ∈ B', ∑ x ∈ A', K x z
            ≤ ∑ z ∈ B', ((m / 2 : ℕ) : ℝ) ^ 2 := by
              apply Finset.sum_le_sum
              intro z hz
              have hzN : z ∈ noSet m s l t r := (Finset.mem_filter.mp hz).2
              have hzF : z ∈ FSet m s l t r := (Finset.mem_filter.mp hzN).1
              have hsum : ∑ x ∈ A', K x z = ((A'.filter (fun x => SwitchRel hm s l t r x z)).card : ℝ) := by
                unfold K switchK
                exact sum_switchK_eq_card hm s l t r _ _ _ (fun _ => Iff.rfl)
              have hsub : A'.filter (fun x => SwitchRel hm s l t r x z) ⊆
                  (Finset.univ.filter (fun a : T m => e ∉ sw hm s l t r a z)).image (fun a => sw hm s l t r a z) := by
                intro x hx
                rw [Finset.mem_filter] at hx
                rcases hx.2 with ⟨hxY, _, a, rfl⟩
                have hxF : x ∈ FSet m s l t r := (Finset.mem_filter.mp hxY).1
                have hinv := sw_invol hm s l t r hxF a
                exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; exact hAx x hx.1⟩, hinv⟩
              rw [hsum]
              have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
              have hle2 := hle.trans (card_sw_remove_le hm s l t r hzF e (hBz z hz))
              have hcast : ((A'.filter (fun x => SwitchRel hm s l t r x z)).card : ℝ) ≤ (((m / 2) ^ 2 : ℕ) : ℝ) := by
                exact_mod_cast hle2
              simpa using hcast
          _ = ((m / 2 : ℕ) : ℝ) ^ 2 * B'.card := by simp [mul_comm]
      have hA_le : (A'.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hB_le : (B'.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hsq : (rectSum K A B) ^ 2 ≤ ((m / 2 : ℕ) : ℝ) ^ 3 * A.card * B.card := by
        rw [hrect_eq]
        have hrnn : 0 ≤ rectSum K A' B' := rectSum_switchK_nonneg hm s l t r A' B'
        calc (rectSum K A' B') ^ 2
            = rectSum K A' B' * rectSum K A' B' := sq _
          _ ≤ (((m / 2 : ℕ) : ℝ) * A'.card) * (((m / 2 : ℕ) : ℝ) ^ 2 * B'.card) :=
              mul_le_mul hrow hcol hrnn (by positivity)
          _ = ((m / 2 : ℕ) : ℝ) ^ 3 * A'.card * B'.card := by ring
          _ ≤ ((m / 2 : ℕ) : ℝ) ^ 3 * A.card * B.card := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hA_le (by positivity)) hB_le (by positivity) (by positivity)
      exact Real.le_sqrt_of_sq_le hsq
  · have hzero : rectSum K A' B' = 0 := by
      rw [not_and_or] at hAB
      rcases hAB with hA | hB
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]; simp [rectSum]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB]; simp [rectSum]
    rw [hrect_eq, hzero]
    exact Real.sqrt_nonneg _

def negFormula {N : ℕ} : DMFormula N → DMFormula N
  | DMFormula.lit i b => DMFormula.lit i (!b)
  | DMFormula.and a b => DMFormula.or (negFormula a) (negFormula b)
  | DMFormula.or a b => DMFormula.and (negFormula a) (negFormula b)

lemma negFormula_eval {N : ℕ} (f : DMFormula N) (x : Fin N → Bool) :
    (negFormula f).eval x = !(f.eval x) := by
  induction f with
  | lit i b => cases b <;> cases x i <;> simp [negFormula, DMFormula.eval]
  | and a b iha ihb => simp [negFormula, DMFormula.eval, iha, ihb, Bool.not_and]
  | or a b iha ihb => simp [negFormula, DMFormula.eval, iha, ihb, Bool.not_or]

lemma negFormula_leaves {N : ℕ} (f : DMFormula N) : (negFormula f).leaves = f.leaves := by
  induction f with
  | lit _ _ => rfl
  | and a b iha ihb => simp [negFormula, DMFormula.leaves, iha, ihb]
  | or a b iha ihb => simp [negFormula, DMFormula.leaves, iha, ihb]

lemma solve_part1 (m : ℕ) (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r)
    (enc : E m ≃ Fin ((2 * m + 2) * (2 * m + 2))) (f : DMFormula ((2 * m + 2) * (2 * m + 2))) :
    let val := fun (g : DMFormula ((2 * m + 2) * (2 * m + 2))) (D : Finset (E m)) =>
      g.eval (fun k => decide (enc.symm k ∈ D))
    let yes := yesSet m s l t r
    let no := noSet m s l t r
    let posR := (((yes.filter (fun D => val f D = true)).card : ℝ) / yes.card)
    let negR := (((no.filter (fun D => val f D = false)).card : ℝ) / no.card)
    ((m / 2 : ℕ) : ℝ) ^ 3 * (max 0 (posR + negR - 1)) ^ 2 ≤ (f.leaves : ℝ) * posR * negR := by
  intro val yes no posR negR
  by_cases hm : 2 ≤ m
  · let A := yes.filter (fun D => val f D = true)
    let B := no.filter (fun D => val f D = false)
    let A' := yes.filter (fun D => ¬ (val f D = true))
    let B' := no.filter (fun D => ¬ (val f D = false))
    let q : ℝ := ((m / 2 : ℕ) : ℝ)
    have hq_pos : 0 < q := by
      have : 0 < m / 2 := by omega
      dsimp only [q]
      exact_mod_cast this
    have hy_pos : (0 : ℝ) < yes.card := by
      exact_mod_cast yesSet_nonempty m s l t r hsl htr
    have hyn : yes.card = no.card := yesSet_card_eq_noSet_card m s l t r htr
    by_cases hcorr : posR + negR - 1 ≤ 0
    · rw [max_eq_left hcorr]
      have hpos : 0 ≤ posR := by positivity
      have hneg : 0 ≤ negR := by positivity
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · push Not at hcorr
      rw [max_eq_right (le_of_lt hcorr)]
      let K := switchK hm s l t r
      have htotal : rectSum K yes no = (yes.card : ℝ) * q ^ 3 := by
        unfold rectSum K
        dsimp only [yes, no, q]
        rw [Finset.sum_congr rfl (fun x hx => switchK_row_sum_yes hm s l t r htr hx)]
        simp [mul_comm]
      have hyes_split : rectSum K yes no = rectSum K A no + rectSum K A' no := by
        unfold rectSum
        exact (Finset.sum_filter_add_sum_filter_not yes (fun D => val f D = true) _).symm
      have hno_split : rectSum K A no = rectSum K A B + rectSum K A B' := by
        unfold rectSum
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ =>
          (Finset.sum_filter_add_sum_filter_not no (fun D => val f D = false) _).symm
      have hA'_le : rectSum K A' no ≤ (A'.card : ℝ) * q ^ 3 := by
        unfold rectSum
        calc ∑ x ∈ A', ∑ z ∈ no, K x z
            ≤ ∑ _ ∈ A', q ^ 3 := Finset.sum_le_sum fun x _ => switchK_row_sum_le hm s l t r x no
          _ = (A'.card : ℝ) * q ^ 3 := by simp [mul_comm]
      have hB'_le : rectSum K A B' ≤ (B'.card : ℝ) * q ^ 3 := by
        rw [← rectSum_transpose]
        unfold rectSum
        calc ∑ z ∈ B', ∑ x ∈ A, K x z
            ≤ ∑ _ ∈ B', q ^ 3 := Finset.sum_le_sum fun z _ => switchK_col_sum_le hm s l t r A z
          _ = (B'.card : ℝ) * q ^ 3 := by simp [mul_comm]
      have hcardA : (A.card : ℝ) + A'.card = yes.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := yes) (fun D => val f D = true)
      have hcardB : (B.card : ℝ) + B'.card = no.card := by
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := no) (fun D => val f D = false)
      have hyn' : (yes.card : ℝ) = no.card := by exact_mod_cast hyn
      have hsub : (A.card : ℝ) + B.card - yes.card = yes.card - A'.card - B'.card := by linarith
      have hlower : ((A.card : ℝ) + B.card - yes.card) * q ^ 3 ≤ rectSum K A B := by
        rw [hsub, sub_mul, sub_mul]
        linarith
      have hupper_abs := rect_homogeneous (fun D k => decide (enc.symm k ∈ D))
        (fun D k => decide (enc.symm k ∈ D)) K (q ^ 3) (by positivity)
        (switchK_leaf_bound hm s l t r enc) f A B
        (fun D hD => (Finset.mem_filter.mp hD).2)
        (fun D hD => (Finset.mem_filter.mp hD).2)
      have hupper : rectSum K A B ≤ Real.sqrt (q ^ 3 * f.leaves * A.card * B.card) := by
        have := le_trans (le_abs_self _) hupper_abs
        simpa [mul_assoc] using this
      have hpos_diff : 0 < (A.card : ℝ) + B.card - yes.card := by
        have h1 : posR + negR - 1 = ((A.card : ℝ) + B.card - yes.card) / yes.card := by
          simp only [posR, negR, A, B, ← hyn']
          field_simp [ne_of_gt hy_pos]
        rw [h1] at hcorr
        exact (div_pos_iff_of_pos_right hy_pos).mp hcorr
      have hsq : (((A.card : ℝ) + B.card - yes.card) * q ^ 3) ^ 2 ≤
          q ^ 3 * f.leaves * A.card * B.card := by
        have hle := le_trans hlower hupper
        have hsq1 := (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hle
        rwa [Real.sq_sqrt (by positivity)] at hsq1
      have hfin : q ^ 3 * ((A.card : ℝ) + B.card - yes.card) ^ 2 ≤
          f.leaves * A.card * B.card := by
        have hq3 : 0 < q ^ 3 := pow_pos hq_pos 3
        nlinarith
      have hr : posR + negR - 1 = ((A.card : ℝ) + B.card - yes.card) / yes.card := by
        simp only [posR, negR, A, B, ← hyn']
        field_simp [ne_of_gt hy_pos]
      rw [hr]
      have hgoal_eq : (f.leaves : ℝ) * posR * negR =
          ((f.leaves : ℝ) * A.card * B.card) / (yes.card : ℝ) ^ 2 := by
        simp only [posR, negR, A, B, ← hyn']
        ring
      rw [hgoal_eq, div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hy_pos 2)]
      exact hfin
  · have hq0 : ((m / 2 : ℕ) : ℝ) = 0 := by
      have : m / 2 = 0 := by omega
      simp [this]
    rw [hq0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity

lemma solve_part1_unclipped (m : ℕ) (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r)
    (enc : E m ≃ Fin ((2 * m + 2) * (2 * m + 2))) (f : DMFormula ((2 * m + 2) * (2 * m + 2))) :
    let val := fun (g : DMFormula ((2 * m + 2) * (2 * m + 2))) (D : Finset (E m)) =>
      g.eval (fun k => decide (enc.symm k ∈ D))
    let yes := yesSet m s l t r
    let no := noSet m s l t r
    let posR := (((yes.filter (fun D => val f D = true)).card : ℝ) / yes.card)
    let negR := (((no.filter (fun D => val f D = false)).card : ℝ) / no.card)
    ((m / 2 : ℕ) : ℝ) ^ 3 * (posR + negR - 1) ^ 2 ≤ (f.leaves : ℝ) := by
  intro val yes no posR negR
  have hy_pos : (0 : ℝ) < yes.card := by exact_mod_cast yesSet_nonempty m s l t r hsl htr
  have hyn : (yes.card : ℝ) = no.card := by exact_mod_cast yesSet_card_eq_noSet_card m s l t r htr
  have hn_pos : (0 : ℝ) < no.card := hyn ▸ hy_pos
  have rate_bounds : ∀ g : DMFormula ((2 * m + 2) * (2 * m + 2)),
      0 ≤ (((yes.filter (fun D => val g D = true)).card : ℝ) / yes.card) ∧
      (((yes.filter (fun D => val g D = true)).card : ℝ) / yes.card) ≤ 1 ∧
      0 ≤ (((no.filter (fun D => val g D = false)).card : ℝ) / no.card) ∧
      (((no.filter (fun D => val g D = false)).card : ℝ) / no.card) ≤ 1 := by
    intro g
    refine ⟨by positivity, ?_, by positivity, ?_⟩
    · rw [div_le_one hy_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    · rw [div_le_one hn_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  by_cases hsign : 0 ≤ posR + negR - 1
  · have h1 := solve_part1 m s l t r hsl htr enc f
    dsimp only at h1
    change ((m / 2 : ℕ) : ℝ) ^ 3 * (max 0 (posR + negR - 1)) ^ 2 ≤ (f.leaves : ℝ) * posR * negR at h1
    rw [max_eq_right hsign] at h1
    obtain ⟨hp0, hp1, hn0, hn1⟩ := rate_bounds f
    have hprod : posR * negR ≤ 1 := by nlinarith
    have hle : (f.leaves : ℝ) * posR * negR ≤ f.leaves := by
      have hfl : (0 : ℝ) ≤ f.leaves := by positivity
      calc (f.leaves : ℝ) * posR * negR = (f.leaves : ℝ) * (posR * negR) := by ring
        _ ≤ (f.leaves : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod hfl
        _ = f.leaves := mul_one _
    exact le_trans h1 hle
  · push Not at hsign
    let g := negFormula f
    have hpos_neg : (((yes.filter (fun D => val g D = true)).card : ℝ) / yes.card) = 1 - posR := by
      have heq : yes.filter (fun D => val g D = true) = yes.filter (fun D => ¬ (val f D = true)) := by
        ext D
        simp only [Finset.mem_filter, val, g, negFormula_eval]
        cases f.eval (fun k => decide (enc.symm k ∈ D)) <;> simp
      have hsum : ((yes.filter (fun D => val g D = true)).card : ℝ) +
          (yes.filter (fun D => val f D = true)).card = yes.card := by
        rw [heq, add_comm]
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := yes) (fun D => val f D = true)
      have hdiv : ((yes.filter (fun D => val g D = true)).card : ℝ) = yes.card - (yes.filter (fun D => val f D = true)).card := by
        linarith
      rw [hdiv, sub_div, div_self (ne_of_gt hy_pos)]
    have hneg_neg : (((no.filter (fun D => val g D = false)).card : ℝ) / no.card) = 1 - negR := by
      have heq : no.filter (fun D => val g D = false) = no.filter (fun D => ¬ (val f D = false)) := by
        ext D
        simp only [Finset.mem_filter, val, g, negFormula_eval]
        cases f.eval (fun k => decide (enc.symm k ∈ D)) <;> simp
      have hsum : ((no.filter (fun D => val g D = false)).card : ℝ) +
          (no.filter (fun D => val f D = false)).card = no.card := by
        rw [heq, add_comm]
        exact_mod_cast Finset.card_filter_add_card_filter_not (s := no) (fun D => val f D = false)
      have hdiv : ((no.filter (fun D => val g D = false)).card : ℝ) = no.card - (no.filter (fun D => val f D = false)).card := by
        linarith
      rw [hdiv, sub_div, div_self (ne_of_gt hn_pos)]
    have h1 := solve_part1 m s l t r hsl htr enc g
    dsimp only at h1
    rw [hpos_neg, hneg_neg, negFormula_leaves] at h1
    have hopp : 0 ≤ (1 - posR) + (1 - negR) - 1 := by linarith
    rw [max_eq_right hopp] at h1
    have hsq : ((1 - posR) + (1 - negR) - 1) ^ 2 = (posR + negR - 1) ^ 2 := by ring
    rw [hsq] at h1
    obtain ⟨hp0, hp1, hn0, hn1⟩ := rate_bounds g
    rw [hpos_neg] at hp0 hp1
    rw [hneg_neg] at hn0 hn1
    have hprod : (1 - posR) * (1 - negR) ≤ 1 := by nlinarith
    have hle : (f.leaves : ℝ) * (1 - posR) * (1 - negR) ≤ f.leaves := by
      have hfl : (0 : ℝ) ≤ f.leaves := by positivity
      calc (f.leaves : ℝ) * (1 - posR) * (1 - negR) = (f.leaves : ℝ) * ((1 - posR) * (1 - negR)) := by ring
        _ ≤ (f.leaves : ℝ) * 1 := mul_le_mul_of_nonneg_left hprod hfl
        _ = f.leaves := mul_one _
    exact le_trans h1 hle

lemma solve_part2 (m : ℕ) (s l t r : V m) (hsl : s ≠ l) (htr : t ≠ r)
    (enc : E m ≃ Fin ((2 * m + 2) * (2 * m + 2)))
    (seeds : ℕ) (hseeds : 0 < seeds) (fs : Fin seeds → DMFormula ((2 * m + 2) * (2 * m + 2))) :
    let val := fun (g : DMFormula ((2 * m + 2) * (2 * m + 2))) (D : Finset (E m)) =>
      g.eval (fun k => decide (enc.symm k ∈ D))
    let F := FSet m s l t r
    let good := goodPred m s t
    let hits := ∑ u : Fin seeds, (F.filter (fun D => val (fs u) D = true ↔ good D)).card
    let p : ℝ := (hits : ℝ) / (seeds * F.card : ℕ)
    ((m / 2 : ℕ) : ℝ) ^ 3 * (2 * p - 1) ^ 2 ≤ (∑ u : Fin seeds, ((fs u).leaves : ℝ)) / seeds := by
  intro val F good hits p
  let yes := yesSet m s l t r
  let no := noSet m s l t r
  have hy_pos_nat : 0 < yes.card := yesSet_nonempty m s l t r hsl htr
  have hy_pos : (0 : ℝ) < yes.card := by exact_mod_cast hy_pos_nat
  have hyn : yes.card = no.card := yesSet_card_eq_noSet_card m s l t r htr
  have hF_card : F.card = 2 * yes.card := by
    have hsum := Finset.card_filter_add_card_filter_not (s := F) good
    change yes.card + no.card = F.card at hsum
    omega
  have hF_pos : (0 : ℝ) < F.card := by
    exact_mod_cast (by rw [hF_card]; omega : 0 < F.card)
  have hs_pos : (0 : ℝ) < seeds := by exact_mod_cast hseeds
  let d : Fin seeds → ℝ := fun u =>
    (((yes.filter (fun D => val (fs u) D = true)).card : ℝ) / yes.card) +
    (((no.filter (fun D => val (fs u) D = false)).card : ℝ) / no.card) - 1
  have hhit_eq : ∀ u : Fin seeds,
      ((F.filter (fun D => val (fs u) D = true ↔ good D)).card : ℝ) =
      (d u + 1) * yes.card := by
    intro u
    let H := F.filter (fun D => val (fs u) D = true ↔ good D)
    have hsplit := Finset.card_filter_add_card_filter_not (s := H) good
    have h1 : H.filter good = yes.filter (fun D => val (fs u) D = true) := by
      ext D
      simp only [H, yes, yesSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hDF, hiff⟩, hgood⟩
        exact ⟨⟨hDF, hgood⟩, hiff.mpr hgood⟩
      · rintro ⟨⟨hDF, hgood⟩, hval⟩
        exact ⟨⟨hDF, ⟨fun _ => hgood, fun _ => hval⟩⟩, hgood⟩
    have h2 : H.filter (fun D => ¬ good D) = no.filter (fun D => val (fs u) D = false) := by
      ext D
      simp only [H, no, noSet, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hDF, hiff⟩, hbad⟩
        refine ⟨⟨hDF, hbad⟩, ?_⟩
        cases h : val (fs u) D
        · rfl
        · exact absurd (hiff.mp h) hbad
      · rintro ⟨⟨hDF, hbad⟩, hval⟩
        refine ⟨⟨hDF, ?_⟩, hbad⟩
        exact ⟨fun ht => absurd (ht.symm.trans hval) (by decide), fun hg => absurd hg hbad⟩
    rw [h1, h2] at hsplit
    have hcast : ((H.card : ℝ)) =
        (yes.filter (fun D => val (fs u) D = true)).card +
        (no.filter (fun D => val (fs u) D = false)).card := by
      exact_mod_cast hsplit.symm
    rw [hcast]
    have hyn' : (yes.card : ℝ) = no.card := by exact_mod_cast hyn
    dsimp [d]
    rw [← hyn']
    field_simp [ne_of_gt hy_pos]
    ring
  have hp_eq : 2 * p - 1 = (∑ u : Fin seeds, d u) / seeds := by
    have hhits_eq : (hits : ℝ) = ((∑ u : Fin seeds, d u) + seeds) * yes.card := by
      simp only [hits, Nat.cast_sum]
      rw [Finset.sum_congr rfl (fun u _ => hhit_eq u)]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
      simp [add_mul]
    have hF_r : (F.card : ℝ) = 2 * yes.card := by exact_mod_cast hF_card
    dsimp [p]
    rw [Nat.cast_mul, hhits_eq, hF_r]
    field_simp [ne_of_gt hs_pos, ne_of_gt hy_pos]
    ring
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin seeds))) (f := d)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hbound : ∀ u : Fin seeds, ((m / 2 : ℕ) : ℝ) ^ 3 * (d u) ^ 2 ≤ ((fs u).leaves : ℝ) :=
    fun u => solve_part1_unclipped m s l t r hsl htr enc (fs u)
  have hqnn : (0 : ℝ) ≤ ((m / 2 : ℕ) : ℝ) ^ 3 := by positivity
  rw [hp_eq, div_pow, mul_div_assoc']
  have hdiv_rhs : (∑ u : Fin seeds, ((fs u).leaves : ℝ)) / seeds =
      ((∑ u : Fin seeds, ((fs u).leaves : ℝ)) * seeds) / (seeds : ℝ) ^ 2 := by
    field_simp [ne_of_gt hs_pos]
  rw [hdiv_rhs, div_le_div_iff_of_pos_right (pow_pos hs_pos 2)]
  calc ((m / 2 : ℕ) : ℝ) ^ 3 * (∑ u : Fin seeds, d u) ^ 2
      ≤ ((m / 2 : ℕ) : ℝ) ^ 3 * ((seeds : ℝ) * ∑ u : Fin seeds, (d u) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs hqnn
    _ = (seeds : ℝ) * ∑ u : Fin seeds, ((m / 2 : ℕ) : ℝ) ^ 3 * (d u) ^ 2 := by
        rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by ring
    _ ≤ (seeds : ℝ) * ∑ u : Fin seeds, ((fs u).leaves : ℝ) := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => hbound u) (le_of_lt hs_pos)
    _ = (∑ u : Fin seeds, ((fs u).leaves : ℝ)) * seeds := mul_comm _ _

lemma filter_univ_eq_of_iff {α : Type*} [Fintype α] {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ a, p a ↔ q a) :
    @Finset.filter α p dp Finset.univ = @Finset.filter α q dq Finset.univ := by
  ext a
  rw [@Finset.mem_filter _ _ dp, @Finset.mem_filter _ _ dq]
  simp [Finset.mem_univ, h a]

lemma filter_eq_of_eq_iff {α : Type*} {s t : Finset α} (hst : s = t)
    {p q : α → Prop} {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ a, p a ↔ q a) :
    @Finset.filter α p dp s = @Finset.filter α q dq t := by
  subst hst
  ext a
  rw [@Finset.mem_filter _ _ dp, @Finset.mem_filter _ _ dq]
  simp [h a]

end

end PEqualNP.Outside.L_lib_3044_aux

open PEqualNP.Outside.L_lib_3044_aux in
theorem PEqualNP.Outside.L_lib_3044 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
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
  let q : ℝ := ((m/2 : ℕ) : ℝ)
  let yes := F.filter good
  let no := F.filter (fun D => ¬ good D)
  ∀ enc : E ≃ Fin (n*n),
    let val := fun (f : PEqualNP.MetaComplexity.DMFormula (n*n)) (D : Finset E) =>
      f.eval (fun k => decide (enc.symm k ∈ D))
    let positiveRate := fun f => (((yes.filter (fun D => val f D = true)).card : ℝ) / yes.card)
    let negativeRate := fun f => (((no.filter (fun D => val f D = false)).card : ℝ) / no.card)
    (∀ f, q^3 * (max 0 (positiveRate f + negativeRate f - 1))^2 ≤ (f.leaves : ℝ) * positiveRate f * negativeRate f) ∧
    ∀ seeds : ℕ, 0 < seeds → ∀ fs : Fin seeds → PEqualNP.MetaComplexity.DMFormula (n*n),
      let hits := ∑ u : Fin seeds, (F.filter (fun D => val (fs u) D = true ↔ good D)).card
      let p : ℝ := (hits : ℝ) / (seeds * F.card : ℕ)
      q^3 * (2*p-1)^2 ≤ (∑ u : Fin seeds, ((fs u).leaves : ℝ)) / seeds) := by
  classical
  intro m len n V E s l t r hsl htr F good q yes no enc val positiveRate negativeRate
  have hF_eq : F = FSet m s l t r := by
    dsimp only [F, FSet]
    refine filter_univ_eq_of_iff fun D => ?_
    simp only [IsPathEquiv]
    exact ⟨fun ⟨hc, f, hf⟩ => ⟨f, hc, hf⟩, fun ⟨f, hc, hf⟩ => ⟨hc, f, hf⟩⟩
  have hyes_eq : yes = yesSet m s l t r := by
    dsimp only [yes, yesSet]
    exact filter_eq_of_eq_iff hF_eq (fun _ => by rfl)
  have hno_eq : no = noSet m s l t r := by
    dsimp only [no, noSet]
    exact filter_eq_of_eq_iff hF_eq (fun _ => by rfl)
  have hval : ∀ (g : PEqualNP.MetaComplexity.DMFormula (n * n)) (D : Finset E),
      val g D = g.eval (fun k => decide (enc.symm k ∈ D)) := by
    intro g D
    dsimp only [val]
    congr 1
    funext k
    exact congrArg (@decide (enc.symm k ∈ D)) (Subsingleton.elim _ _)
  have hgood : ∀ D : Finset E, good D ↔ goodPred m s t D := fun _ => Iff.rfl
  constructor
  · intro f
    have h1 := solve_part1 m s l t r hsl htr enc f
    dsimp only at h1
    have hpos_eq : positiveRate f =
        (((yesSet m s l t r).filter (fun D => (f.eval fun k => decide (enc.symm k ∈ D)) = true)).card : ℝ) /
          (yesSet m s l t r).card := by
      dsimp only [positiveRate]
      rw [hyes_eq]
      exact congrArg (fun x : ℕ => (x : ℝ) / ((yesSet m s l t r).card : ℝ))
        (congrArg Finset.card (filter_eq_of_eq_iff rfl (fun D => by rw [hval])))
    have hneg_eq : negativeRate f =
        (((noSet m s l t r).filter (fun D => (f.eval fun k => decide (enc.symm k ∈ D)) = false)).card : ℝ) /
          (noSet m s l t r).card := by
      dsimp only [negativeRate]
      rw [hno_eq]
      exact congrArg (fun x : ℕ => (x : ℝ) / ((noSet m s l t r).card : ℝ))
        (congrArg Finset.card (filter_eq_of_eq_iff rfl (fun D => by rw [hval])))
    dsimp only [q]
    rw [hpos_eq, hneg_eq]
    exact h1
  · intro seeds hseeds fs hits p
    have h2 := solve_part2 m s l t r hsl htr enc seeds hseeds fs
    dsimp only at h2
    have hhits_eq : hits = ∑ u : Fin seeds,
        ((FSet m s l t r).filter (fun D =>
          (fs u).eval (fun k => decide (enc.symm k ∈ D)) = true ↔ goodPred m s t D)).card := by
      dsimp only [hits]
      refine Finset.sum_congr rfl fun u _ => ?_
      exact congrArg Finset.card (filter_eq_of_eq_iff hF_eq (fun D => by rw [hval, hgood]))
    have hp_eq : p =
        ((∑ u : Fin seeds, ((FSet m s l t r).filter (fun D =>
          (fs u).eval (fun k => decide (enc.symm k ∈ D)) = true ↔ goodPred m s t D)).card : ℕ) : ℝ) /
          (seeds * (FSet m s l t r).card : ℕ) := by
      dsimp only [p]
      rw [hhits_eq, hF_eq]
    dsimp only [q]
    rw [hp_eq]
    exact h2
