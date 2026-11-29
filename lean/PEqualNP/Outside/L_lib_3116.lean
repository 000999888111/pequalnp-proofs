import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3116_aux

open Finset

theorem two_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

theorem struct {a r : ℕ} (c : Fin a → Fin r → Fin (a-1+r)) (ha : 1 ≤ a)
    (h : ¬ ∃ g : Fin a → Fin (a-1+r), Function.Injective g ∧ ∀ i j, g i ≠ c i j) :
    (∀ i i' j, ∃ j', c i' j' = c i j) ∧ (∀ i, Function.Injective (c i)) := by
  classical
  let C : Fin a → Finset (Fin (a-1+r)) := fun i => (univ.image (c i))ᶜ
  have hC : ∀ i, a - 1 ≤ (C i).card := by
    intro i
    simp only [C]
    rw [card_compl, Fintype.card_fin]
    have := card_image_le (s := (univ : Finset (Fin r))) (f := c i)
    simp at this; omega
  obtain ⟨K, hK⟩ : ∃ K : Finset (Fin a), (K.biUnion C).card < K.card := by
    by_contra hn
    push Not at hn
    obtain ⟨g, hg, hg2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective C).1 hn
    refine h ⟨g, hg, fun i j e => ?_⟩
    have := hg2 i
    simp only [C, mem_compl, mem_image, mem_univ, true_and, not_exists] at this
    exact this j e.symm
  have hKa : K.card ≤ a := by simpa using card_le_univ K
  obtain ⟨i0, hi0⟩ : K.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hK
  have h1 := card_le_card (subset_biUnion_of_mem C hi0)
  have h2 := hC i0
  have hKu : K = univ := eq_univ_of_card K (by simp; omega)
  have hCeq : ∀ i, C i = K.biUnion C := fun i =>
    eq_of_subset_of_card_le (subset_biUnion_of_mem C (by simp [hKu])) (by have := hC i; omega)
  have hcard : ∀ i, (C i).card = a - 1 := fun i => by
    have := hC i; rw [hCeq i] at this ⊢; omega
  refine ⟨fun i i' j => ?_, fun i => ?_⟩
  · have hm : c i j ∉ C i := by simp [C]
    rw [hCeq i, ← hCeq i'] at hm
    simpa [C] using hm
  · have := hcard i
    simp only [C] at this
    rw [card_compl, Fintype.card_fin] at this
    have hle := card_image_le (s := (univ : Finset (Fin r))) (f := c i)
    have heq : (univ.image (c i)).card = (univ : Finset (Fin r)).card := by
      simp at hle ⊢; omega
    rw [card_image_iff] at heq
    intro j j' e
    exact heq (by simp) (by simp) e

abbrev V (a r s t : ℕ) := ((Fin a × Fin r) × Fin s) ⊕ Fin t

def xt {a r s t : ℕ} (x : Fin a × Fin r → Fin s) (p : Fin a × Fin r) : V a r s t :=
  Sum.inl (p, x p)

theorem xt_inj {a r s t : ℕ} (x : Fin a × Fin r → Fin s) :
    Function.Injective (xt (t := t) x) := by
  intro p p' h; simp only [xt, Sum.inl.injEq, Prod.mk.injEq] at h; exact h.1

def Proper {a r s t : ℕ} (H : SimpleGraph (V a r s t)) (c : V a r s t → Fin (a-1+r)) : Prop :=
  ∀ v w, H.Adj v w → c v ≠ c w

def Blocks {a r s t : ℕ} (x : Fin a × Fin r → Fin s) (c : V a r s t → Fin (a-1+r)) : Prop :=
  ∃ g : Fin a → Fin (a-1+r), Function.Injective g ∧ ∀ i j, g i ≠ c (xt x (i, j))

theorem lower {a r s t : ℕ} (ha : 3 ≤ a) (hr : 1 ≤ r) (x : Fin a × Fin r → Fin s)
    (H : SimpleGraph (V a r s t)) [Fintype H.edgeSet]
    (h0 : ∃ c, Proper H c) (hrej : ∀ c, Proper H c → ¬ Blocks x c) :
    a*r*(a-1) + a*Nat.choose r 2 + Nat.choose (a-1) 2 ≤ H.edgeFinset.card := by
  classical
  obtain ⟨c, hc⟩ := h0
  have hS : ∀ c, Proper H c → (∀ i i' j, ∃ j', c (xt x (i', j')) = c (xt x (i, j))) ∧
      ∀ i, Function.Injective (fun j => c (xt x (i, j))) :=
    fun c hc => struct (fun i j => c (xt x (i, j))) (by omega) (hrej c hc)
  have other : ∀ i : Fin a, ∃ i' : Fin a, i' ≠ i := by
    intro i
    by_cases h : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
  have nbr : ∀ c, Proper H c → ∀ p κ, κ ≠ c (xt x p) → ∃ w, H.Adj (xt x p) w ∧ c w = κ := by
    intro c hc p κ hκ
    obtain ⟨i0, j0⟩ := p
    by_contra hn
    push Not at hn
    let c' : V a r s t → Fin (a-1+r) := fun v => if v = xt x (i0, j0) then κ else c v
    have hc'p : Proper H c' := by
      intro v w hvw
      simp only [c']
      split_ifs with h1 h2 h2
      · subst h1; subst h2; exact absurd hvw (H.loopless.irrefl _)
      · subst h1; exact fun e => hn w hvw e.symm
      · subst h2; exact fun e => hn v hvw.symm e
      · exact hc v w hvw
    obtain ⟨S1, S2⟩ := hS c' hc'p
    have hval : ∀ q, q ≠ (i0, j0) → c' (xt x q) = c (xt x q) := fun q hq => by
      simp only [c']; rw [if_neg ((xt_inj x).ne hq)]
    have hvp : c' (xt x (i0, j0)) = κ := by simp [c']
    obtain ⟨i', hi'⟩ := other i0
    have hrow : ∃ j'', c (xt x (i0, j'')) = κ := by
      by_contra hno
      push Not at hno
      obtain ⟨j', hj'⟩ := S1 i0 i' j0
      rw [hval _ (by intro e; apply hi'; exact (Prod.mk.inj e).1), hvp] at hj'
      obtain ⟨j'', hj''⟩ := (hS c hc).1 i' i0 j'
      exact hno j'' (hj''.trans hj')
    obtain ⟨j'', hj''⟩ := hrow
    have hne : j'' ≠ j0 := fun e => hκ (by rw [← hj'', e])
    apply hne
    apply S2 i0
    show c' (xt x (i0, j'')) = c' (xt x (i0, j0))
    rw [hval _ (by intro e; exact hne (Prod.mk.inj e).2), hvp, hj'']
  have z : Fin a := ⟨0, by omega⟩
  have z' : Fin r := ⟨0, by omega⟩
  let U : Finset (Fin (a-1+r)) := (univ.image (fun j => c (xt x (z, j))))ᶜ
  have xnotU : ∀ p, c (xt x p) ∉ U := by
    intro p hp
    obtain ⟨j', hj'⟩ := (hS c hc).1 p.1 z p.2
    simp only [U, mem_compl, mem_image, mem_univ, true_and, not_exists] at hp
    exact hp j' hj'
  have hUcard : U.card = a - 1 := by
    simp only [U]
    rw [card_compl, Fintype.card_fin, card_image_of_injective _ ((hS c hc).2 z)]
    simp
  have pair : ∀ α, α ∈ U → ∀ β, β ∈ U → α ≠ β → ∃ v w, H.Adj v w ∧ c v = α ∧ c w = β := by
    intro α hα β hβ hab
    by_contra hn; push Not at hn
    let c' : V a r s t → Fin (a-1+r) := fun v => if c v = β then α else c v
    have hc' : Proper H c' := by
      intro v w hvw; simp only [c']
      have := hc v w hvw
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) this
      · intro e; exact hn w v hvw.symm e.symm h1
      · intro e; exact hn v w hvw e h2
      · exact this
    have hxc : c' (xt x (z, z')) = c (xt x (z, z')) :=
      if_neg (fun e => xnotU _ (e ▸ hβ))
    obtain ⟨w, -, hw⟩ := nbr c' hc' (z, z') β (by
      rw [hxc]; intro e; exact xnotU _ (e ▸ hβ))
    simp only [c'] at hw
    split_ifs at hw with h
    · exact hab hw
    · exact h hw
  haveI : Nonempty (V a r s t) := ⟨xt x (z, z')⟩
  choose! w hw1 hw2 using nbr c hc
  choose! pv pw hp1 hp2 hp3 using pair
  -- counting ordered adjacent pairs
  let D : Finset (V a r s t × V a r s t) := univ.filter (fun e => H.Adj e.1 e.2)
  have hD : D.card = 2 * H.edgeFinset.card := by
    have e1 := H.dart_card_eq_twice_card_edges
    have e2 : Fintype.card H.Dart = D.card := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun d => ⟨d.toProd, d.adj⟩
          invFun := fun e => ⟨e.1, e.2⟩
          left_inv := fun d => rfl
          right_inv := fun e => rfl }
    rw [← e2, e1]
    congr 2
    first | rfl | exact Subsingleton.elim _ _ | (ext; simp) | (simp only [SimpleGraph.edgeFinset_card]; exact Fintype.card_congr' rfl)
  let P1 : Finset (Σ _ : Fin a × Fin r, Fin (a-1+r)) := univ.sigma (fun p => univ.erase (c (xt x p)))
  let P2 : Finset ((Fin a × Fin r) × Fin (a-1+r)) := univ ×ˢ U
  let P3 : Finset (Fin (a-1+r) × Fin (a-1+r)) := U.offDiag
  let f1 : (Σ _ : Fin a × Fin r, Fin (a-1+r)) → V a r s t × V a r s t :=
    fun e => (xt x e.1, w e.1 e.2)
  let f2 : (Fin a × Fin r) × Fin (a-1+r) → V a r s t × V a r s t :=
    fun e => (w e.1 e.2, xt x e.1)
  let f3 : Fin (a-1+r) × Fin (a-1+r) → V a r s t × V a r s t :=
    fun e => (pv e.1 e.2, pw e.1 e.2)
  have hP1 : ∀ e ∈ P1, e.2 ≠ c (xt x e.1) := by
    intro e he; simp only [P1, mem_sigma, mem_erase] at he; exact he.2.1
  have hP2 : ∀ e ∈ P2, e.2 ∈ U := by
    intro e he; simp only [P2, mem_product] at he; exact he.2
  have hP3 : ∀ e ∈ P3, e.1 ∈ U ∧ e.2 ∈ U ∧ e.1 ≠ e.2 := by
    intro e he; simpa [P3] using he
  have hU2 : ∀ e ∈ P2, e.2 ≠ c (xt x e.1) := fun e he h => xnotU e.1 (h ▸ hP2 e he)
  have c1 : (P1.image f1).card = a * r * (a - 1 + r - 1) := by
    rw [card_image_of_injOn]
    · simp [P1, card_sigma, card_erase_of_mem, sum_const]
    · rintro ⟨p, κ⟩ hp ⟨p', κ'⟩ hp' he
      simp only [f1, Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have := xt_inj x e1; subst this
      have k1 := hw2 p κ (hP1 _ hp)
      have k2 := hw2 p κ' (hP1 _ hp')
      rw [e2] at k1; rw [k1] at k2; subst k2; rfl
  have c2 : (P2.image f2).card = a * r * (a - 1) := by
    rw [card_image_of_injOn]
    · simp [P2, card_product, hUcard]
    · rintro ⟨p, κ⟩ hp ⟨p', κ'⟩ hp' he
      simp only [f2, Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      have := xt_inj x e2; subst this
      have k1 := hw2 p κ (hU2 _ hp)
      have k2 := hw2 p κ' (hU2 _ hp')
      rw [e1] at k1; rw [k1] at k2; subst k2; rfl
  have c3 : (P3.image f3).card = (a - 1) * (a - 1) - (a - 1) := by
    rw [card_image_of_injOn]
    · simp [P3, offDiag_card, hUcard]
    · rintro ⟨α, β⟩ hp ⟨α', β'⟩ hp' he
      simp only [f3, Prod.mk.injEq] at he
      obtain ⟨e1, e2⟩ := he
      obtain ⟨a1, b1, n1⟩ := hP3 _ hp
      obtain ⟨a2, b2, n2⟩ := hP3 _ hp'
      have k1 := hp2 α a1 β b1 n1
      have k2 := hp2 α' a2 β' b2 n2
      have l1 := hp3 α a1 β b1 n1
      have l2 := hp3 α' a2 β' b2 n2
      rw [e1] at k1; rw [e2] at l1
      rw [k1] at k2; rw [l1] at l2
      rw [k2, l2]
  have s1 : P1.image f1 ⊆ D := by
    intro e he; simp only [mem_image] at he; obtain ⟨⟨p, κ⟩, hp, rfl⟩ := he
    simp only [D, mem_filter, mem_univ, true_and, f1]; exact hw1 p κ (hP1 _ hp)
  have s2 : P2.image f2 ⊆ D := by
    intro e he; simp only [mem_image] at he; obtain ⟨⟨p, κ⟩, hp, rfl⟩ := he
    simp only [D, mem_filter, mem_univ, true_and, f2]; exact (hw1 p κ (hU2 _ hp)).symm
  have s3 : P3.image f3 ⊆ D := by
    intro e he; simp only [mem_image] at he; obtain ⟨⟨α, β⟩, hp, rfl⟩ := he
    obtain ⟨a1, b1, n1⟩ := hP3 _ hp
    simp only [D, mem_filter, mem_univ, true_and, f3]; exact hp1 α a1 β b1 n1
  have d12 : Disjoint (P1.image f1) (P2.image f2) := by
    rw [disjoint_left]; intro e h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨⟨p, κ⟩, hp, rfl⟩ := h1
    obtain ⟨⟨p', κ'⟩, hp', he⟩ := h2
    simp only [f1, f2, Prod.mk.injEq] at he
    have := hw2 p' κ' (hU2 _ hp')
    rw [he.1] at this
    exact xnotU p (this ▸ hP2 _ hp')
  have d13 : Disjoint (P1.image f1 ∪ P2.image f2) (P3.image f3) := by
    rw [disjoint_left]; intro e h1 h3
    simp only [mem_union, mem_image] at h1 h3
    obtain ⟨⟨α, β⟩, hp, rfl⟩ := h3
    obtain ⟨a1, b1, n1⟩ := hP3 _ hp
    rcases h1 with ⟨⟨p, κ⟩, _, he⟩ | ⟨⟨p, κ⟩, _, he⟩
    · simp only [f1, f3, Prod.mk.injEq] at he
      have := hp2 α a1 β b1 n1
      rw [← he.1] at this
      exact xnotU p (this ▸ a1)
    · simp only [f2, f3, Prod.mk.injEq] at he
      have := hp3 α a1 β b1 n1
      rw [← he.2] at this
      exact xnotU p (this ▸ b1)
  have hsub : (P1.image f1 ∪ P2.image f2) ∪ P3.image f3 ⊆ D :=
    union_subset (union_subset s1 s2) s3
  have hle := card_le_card hsub
  rw [card_union_of_disjoint d13, card_union_of_disjoint d12, c1, c2, c3, hD] at hle
  have t1 := two_choose r
  have t2 := two_choose (a - 1)
  have e3 : (a - 1) * (a - 1) - (a - 1) = (a - 1) * (a - 1 - 1) := by
    obtain ⟨n, hn⟩ : ∃ n, a - 1 = n + 1 := ⟨a - 2, by omega⟩
    rw [hn, Nat.add_sub_cancel, show (n + 1) * (n + 1) = (n + 1) * n + (n + 1) by ring]
    omega
  have e4 : a * r * (a - 1 + r - 1) = a * r * (a - 1) + a * (r * (r - 1)) := by
    have : a - 1 + r - 1 = (a - 1) + (r - 1) := by omega
    rw [this]; ring
  rw [e3, e4, ← t1, ← t2] at hle
  nlinarith

def cN {a r s : ℕ} (x : Fin a × Fin r → Fin s) : V a r s (a-1) → ℕ
  | Sum.inr k => k.val
  | Sum.inl (p, v) => if v = x p then a-1+p.2.val else if p.1.val = 0 then 0 else 1

theorem cN_lt {a r s : ℕ} (ha : 3 ≤ a) (x : Fin a × Fin r → Fin s) (v : V a r s (a-1)) :
    cN x v < a-1+r := by
  rcases v with ⟨p, v⟩ | k
  · have := p.2.isLt
    simp only [cN]; split_ifs <;> omega
  · have := k.isLt
    simp only [cN]; omega

def WAdj {a r s t : ℕ} (x : Fin a × Fin r → Fin s) : V a r s t → V a r s t → Prop
  | Sum.inr k, Sum.inr k' => k ≠ k'
  | Sum.inr _, Sum.inl (p, v) => v = x p
  | Sum.inl (p, v), Sum.inr _ => v = x p
  | Sum.inl (p, v), Sum.inl (p', v') => v = x p ∧ v' = x p' ∧ p.1 = p'.1 ∧ p.2 ≠ p'.2

def WG {a r s t : ℕ} (x : Fin a × Fin r → Fin s) : SimpleGraph (V a r s t) where
  Adj := WAdj x
  symm := ⟨by
    rintro (⟨p, v⟩ | k) (⟨p', v'⟩ | k') h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact ⟨h2, h1, h3.symm, fun e => h4 e.symm⟩
    · exact h
    · exact h
    · exact fun e => h e.symm⟩
  loopless := ⟨by
    rintro (⟨p, v⟩ | k) h
    · obtain ⟨h1, h2, h3, h4⟩ := h
      exact h4 rfl
    · exact h rfl⟩

theorem upper {a r s t : ℕ} (x : Fin a × Fin r → Fin s) [Fintype (WG (t := t) x).edgeSet] :
    2 * (WG (t := t) x).edgeFinset.card ≤ (t*t - t) + 2*(t*(a*r)) + a*(r*r - r) := by
  classical
  let H := WG (t := t) x
  let D : Finset (V a r s t × V a r s t) := univ.filter (fun e => H.Adj e.1 e.2)
  have hD : D.card = 2 * H.edgeFinset.card := by
    have e1 := H.dart_card_eq_twice_card_edges
    have e2 : Fintype.card H.Dart = D.card := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun d => ⟨d.toProd, d.adj⟩
          invFun := fun e => ⟨e.1, e.2⟩
          left_inv := fun d => rfl
          right_inv := fun e => rfl }
    rw [← e2, e1]
    congr 2
    first | rfl | exact Subsingleton.elim _ _ | (ext; simp) | (simp only [SimpleGraph.edgeFinset_card]; exact Fintype.card_congr' rfl)
  let A1 : Finset (V a r s t × V a r s t) :=
    ((univ : Finset (Fin t)).offDiag).image (fun e => (Sum.inr e.1, Sum.inr e.2))
  let A2 : Finset (V a r s t × V a r s t) :=
    (univ : Finset (Fin t × (Fin a × Fin r))).image (fun e => (Sum.inr e.1, xt x e.2))
  let A3 : Finset (V a r s t × V a r s t) :=
    (univ : Finset (Fin t × (Fin a × Fin r))).image (fun e => (xt x e.2, Sum.inr e.1))
  let A4 : Finset (V a r s t × V a r s t) :=
    ((univ : Finset (Fin a)) ×ˢ (univ : Finset (Fin r)).offDiag).image
      (fun e => (xt x (e.1, e.2.1), xt x (e.1, e.2.2)))
  have hsub : D ⊆ A1 ∪ A2 ∪ A3 ∪ A4 := by
    rintro ⟨v, w⟩ h
    simp only [D, mem_filter, mem_univ, true_and] at h
    have h : WAdj x v w := h
    rcases v with ⟨p, v⟩ | k <;> rcases w with ⟨p', v'⟩ | k'
    · obtain ⟨h1, h2, h3, h4⟩ := h
      obtain ⟨i, j⟩ := p
      obtain ⟨i', j'⟩ := p'
      have h3 : i = i' := h3
      have h4 : j ≠ j' := h4
      subst h1 h2 h3
      exact mem_union_right _ (mem_image.2 ⟨(i, (j, j')), by simp [h4], rfl⟩)
    · have h : v = x p := h
      subst h
      exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨(k', p), mem_univ _, rfl⟩))
    · have h : v' = x p' := h
      subst h
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(k, p'), mem_univ _, rfl⟩)))
    · have h : k ≠ k' := h
      exact mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(k, k'), by simp [h], rfl⟩)))
  have k1 : A1.card ≤ t*t - t := card_image_le.trans (le_of_eq (by simp [offDiag_card]))
  have k2 : A2.card ≤ t*(a*r) := card_image_le.trans (le_of_eq (by simp))
  have k3 : A3.card ≤ t*(a*r) := card_image_le.trans (le_of_eq (by simp))
  have k4 : A4.card ≤ a*(r*r - r) :=
    card_image_le.trans (le_of_eq (by simp [card_product, offDiag_card]))
  have hle := card_le_card hsub
  have u1 := card_union_le (A1 ∪ A2 ∪ A3) A4
  have u2 := card_union_le (A1 ∪ A2) A3
  have u3 := card_union_le A1 A2
  rw [hD] at hle
  show 2 * H.edgeFinset.card ≤ _
  omega

theorem reject {a r s : ℕ} (ha : 3 ≤ a) (x : Fin a × Fin r → Fin s)
    (c : V a r s (a-1) → Fin (a-1+r)) (hc : Proper (WG x) c) : ¬ Blocks x c := by
  classical
  rintro ⟨g, hg, hg2⟩
  let Aux : Finset (Fin (a-1+r)) := univ.image (fun k : Fin (a-1) => c (Sum.inr k))
  have hinj : Function.Injective (fun k : Fin (a-1) => c (Sum.inr k)) := by
    intro k k' e
    by_contra hne
    exact hc _ _ (show (WG x).Adj (Sum.inr k) (Sum.inr k') from hne) e
  have hAux : Aux.card = a-1 := by
    simp only [Aux]
    rw [card_image_of_injective _ hinj]; simp
  have hmem : ∀ i, g i ∈ Aux := by
    intro i
    let R : Finset (Fin (a-1+r)) := univ.image (fun j : Fin r => c (xt x (i, j)))
    have hinj2 : Function.Injective (fun j : Fin r => c (xt x (i, j))) := by
      intro j j' e
      by_contra hne
      exact hc _ _ (show (WG x).Adj (xt x (i, j)) (xt x (i, j')) from ⟨rfl, rfl, rfl, hne⟩) e
    have hR : R.card = r := by
      simp only [R]
      rw [card_image_of_injective _ hinj2]; simp
    have hdis : Disjoint Aux R := by
      rw [disjoint_left]; intro κ h1 h2
      simp only [Aux, R, mem_image, mem_univ, true_and] at h1 h2
      obtain ⟨k, rfl⟩ := h1
      obtain ⟨j, e⟩ := h2
      exact hc _ _ (show (WG x).Adj (xt x (i, j)) (Sum.inr k) from rfl) e
    have hun : Aux ∪ R = univ :=
      eq_univ_of_card _ (by rw [card_union_of_disjoint hdis, hAux, hR]; simp)
    have hm := mem_univ (g i)
    rw [← hun, mem_union] at hm
    rcases hm with h | h
    · exact h
    · simp only [R, mem_image, mem_univ, true_and] at h
      obtain ⟨j, e⟩ := h
      exact absurd e.symm (hg2 i j)
  have hle : (univ.image g).card ≤ Aux.card := card_le_card (by
    intro κ h
    simp only [mem_image, mem_univ, true_and] at h
    obtain ⟨i, rfl⟩ := h
    exact hmem i)
  rw [card_image_of_injective _ hg, hAux] at hle
  simp at hle
  omega

theorem proper0 {a r s : ℕ} (ha : 3 ≤ a) (x : Fin a × Fin r → Fin s)
    (c : V a r s (a-1) → Fin (a-1+r)) (hc : ∀ v, (c v).val = cN x v) : Proper (WG x) c := by
  rintro (⟨p, v⟩ | k) (⟨p', v'⟩ | k') h e
  · have e := congrArg Fin.val e
    simp only [hc, cN] at e
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)] at e
    exact h4 (Fin.ext (by omega))
  · have e := congrArg Fin.val e
    simp only [hc, cN] at e
    have h : v = x p := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at e
    have := k'.isLt
    omega
  · have e := congrArg Fin.val e
    simp only [hc, cN] at e
    have h : v' = x p' := h
    rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at e
    have := k.isLt
    omega
  · have e := congrArg Fin.val e
    simp only [hc, cN] at e
    exact h (Fin.ext e)

theorem accept {a r s : ℕ} (ha : 3 ≤ a) (x y : Fin a × Fin r → Fin s) (hne : y ≠ x)
    (c : V a r s (a-1) → Fin (a-1+r)) (hc : ∀ v, (c v).val = cN x v) :
    ∃ g : Fin a → Fin (a-1+r), Function.Injective g ∧
      ∀ i j, g i ≠ c (Sum.inl ((i, j), y (i, j))) := by
  by_contra h
  obtain ⟨S1, S2⟩ := struct (fun i j => c (Sum.inl ((i, j), y (i, j)))) (by omega) h
  obtain ⟨p0, hp0⟩ : ∃ p, y p ≠ x p := by
    by_contra hn; push Not at hn; exact hne (funext hn)
  obtain ⟨i0, j0⟩ := p0
  by_cases hA : ∃ i1, ∀ j, y (i1, j) = x (i1, j)
  · obtain ⟨i1, h1⟩ := hA
    obtain ⟨j', hj'⟩ := S1 i1 i0 j0
    have e := congrArg Fin.val hj'
    simp only [hc, cN] at e
    rw [ite_eq_left_of_eq_true _ _ (eq_true (h1 j0))] at e
    have := j'.isLt
    have := j0.isLt
    split_ifs at e with h2 h3
    · have hjj : j' = j0 := Fin.ext (by omega)
      subst hjj; exact hp0 h2
    · omega
    · omega
  · push Not at hA
    obtain ⟨z0, hz0⟩ : ∃ z : Fin a, z.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
    obtain ⟨z1, hz1⟩ : ∃ z : Fin a, z.val = 1 := ⟨⟨1, by omega⟩, rfl⟩
    obtain ⟨j, hj⟩ := hA z0
    obtain ⟨j', hj'⟩ := S1 z0 z1 j
    have e := congrArg Fin.val hj'
    simp only [hc, cN] at e
    rw [ite_eq_right_of_eq_false _ _ (eq_false hj)] at e
    split_ifs at e <;> omega

theorem exact_card {a r s : ℕ} (ha : 3 ≤ a) (hr : 1 ≤ r) (x : Fin a × Fin r → Fin s)
    [Fintype (WG (t := a-1) x).edgeSet] :
    (WG (t := a-1) x).edgeFinset.card = a*r*(a-1) + a*Nat.choose r 2 + Nat.choose (a-1) 2 := by
  have lo := lower ha hr x (WG (t := a-1) x)
    ⟨fun v => ⟨cN x v, cN_lt ha x v⟩, proper0 ha x _ (fun v => rfl)⟩
    (fun c hc => reject ha x c hc)
  have up := upper (t := a-1) x
  have e0 : ∀ n : ℕ, n*n - n = 2 * n.choose 2 := fun n => by
    rw [two_choose, Nat.mul_sub_one]
  have e3 : (a-1)*(a*r) = a*r*(a-1) := by ring
  have e4 : a*(2 * r.choose 2) = 2*(a * r.choose 2) := by ring
  rw [e0 r, e0 (a-1), e3, e4] at up
  omega

theorem exact_card' {a r s : ℕ} (ha : 3 ≤ a) (hr : 1 ≤ r) (x : Fin a × Fin r → Fin s)
    (inst : Fintype (WG (t := a-1) x).edgeSet) :
    (@SimpleGraph.edgeFinset _ (WG (t := a-1) x) inst).card
      = a*r*(a-1) + a*Nat.choose r 2 + Nat.choose (a-1) 2 :=
  exact_card ha hr x

end PEqualNP.Outside.L_lib_3116_aux

theorem PEqualNP.Outside.L_lib_3116 :
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ a r s : Nat, 3 ≤ a → 1 ≤ r → 1 ≤ s →
  let q := a-1+r
  let I := Fin a × Fin r
  let A := I → Fin s
  let T := I × Fin s
  let accepts := fun (t : Nat) (H : SimpleGraph (T ⊕ Fin t)) (F : Finset A) =>
    ∃ c : (T ⊕ Fin t) → Fin q,
      (∀ v w, H.Adj v w → c v ≠ c w) ∧
      ∀ y ∈ F, ∃ g : Fin a → Fin q, Function.Injective g ∧
        ∀ i : Fin a, ∀ j : Fin r, g i ≠ c (Sum.inl ((i,j), y (i,j)))
  ∀ x : A, IsLeast
    {b : Nat | ∃ t : Nat, ∃ H : SimpleGraph (T ⊕ Fin t),
      H.edgeFinset.card = b ∧ ∀ F : Finset A, accepts t H F ↔ x ∉ F}
    (a*r*(a-1) + a*Nat.choose r 2 + Nat.choose (a-1) 2) := by
  intro a r s ha hr hs q I A T accepts x
  refine ⟨?_, ?_⟩
  · refine ⟨a-1, PEqualNP.Outside.L_lib_3116_aux.WG x, ?_, ?_⟩
    · exact PEqualNP.Outside.L_lib_3116_aux.exact_card' ha hr x _
    · intro F
      constructor
      · rintro ⟨c, hc, hF⟩ hx
        exact PEqualNP.Outside.L_lib_3116_aux.reject ha x c hc (hF x hx)
      · intro hx
        refine ⟨fun v => ⟨PEqualNP.Outside.L_lib_3116_aux.cN x v,
            PEqualNP.Outside.L_lib_3116_aux.cN_lt ha x v⟩,
          PEqualNP.Outside.L_lib_3116_aux.proper0 ha x _ (fun v => rfl), fun y hy => ?_⟩
        exact PEqualNP.Outside.L_lib_3116_aux.accept ha x y (by rintro rfl; exact hx hy)
          (fun v => ⟨PEqualNP.Outside.L_lib_3116_aux.cN x v,
            PEqualNP.Outside.L_lib_3116_aux.cN_lt ha x v⟩)
          (fun v => rfl)
  · rintro b ⟨t, H, rfl, hH⟩
    classical
    have h0 : ∃ c, PEqualNP.Outside.L_lib_3116_aux.Proper H c := by
      obtain ⟨c, hc, -⟩ := (hH ∅).2 (by simp)
      exact ⟨c, hc⟩
    have hrej : ∀ c, PEqualNP.Outside.L_lib_3116_aux.Proper H c →
        ¬ PEqualNP.Outside.L_lib_3116_aux.Blocks x c := by
      rintro c hc ⟨g, hg, hg2⟩
      exact (hH {x}).1 ⟨c, hc, fun y hy => by
        rw [Finset.mem_singleton] at hy; subst hy; exact ⟨g, hg, hg2⟩⟩ (Finset.mem_singleton_self x)
    have key := PEqualNP.Outside.L_lib_3116_aux.lower ha hr x H h0 hrej
    convert key using 2
