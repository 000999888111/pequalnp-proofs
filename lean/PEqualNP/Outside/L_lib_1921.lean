import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1921

open scoped BigOperators
open Classical

def succ2m {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(x.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩

lemma succ2m_ne_self {m : Nat} (hm : 0 < m) (x : Fin (2 * m)) : succ2m hm x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [succ2m] at hv
  have hx := x.isLt
  by_cases hlast : x.val + 1 = 2 * m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma pair_eq_iff_of_two_le {m : Nat} (hm : 2 ≤ m) {x y : Fin (2 * m)} :
    ({x, succ2m (by omega) x} : Finset (Fin (2 * m))) = {y, succ2m (by omega) y} ↔ x = y := by
  constructor
  · intro h
    have hx : x ∈ ({y, succ2m (by omega) y} : Finset (Fin (2 * m))) := by
      rw [← h]; simp
    have hsx : succ2m (by omega) x ∈ ({y, succ2m (by omega) y} : Finset (Fin (2 * m))) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hsx
    rcases hx with rfl | hxy
    · rfl
    · exfalso
      have hv1 := congrArg Fin.val hxy
      dsimp [succ2m] at hv1
      have hxlt := x.isLt
      have hylt := y.isLt
      rcases hsx with hs1 | hs2
      · have hv2 := congrArg Fin.val hs1
        dsimp [succ2m] at hv2
        by_cases h1 : y.val + 1 = 2 * m <;> by_cases h2 : x.val + 1 = 2 * m
        · rw [h1, Nat.mod_self] at hv1; omega
        · rw [h1, Nat.mod_self] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [h2, Nat.mod_self] at hv2; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hv1; rw [Nat.mod_eq_of_lt (by omega)] at hv2; omega
      · exact succ2m_ne_self (by omega) x (hs2.trans hxy.symm)
  · rintro rfl; rfl

noncomputable def site0 {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) : Fin (2 * m) :=
  (Finset.univ.filter (fun x => word x = a)).min' (Finset.card_pos.mp (by rw [hword a]; omega))

noncomputable def site1 {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) : Fin (2 * m) :=
  (Finset.univ.filter (fun x => word x = a)).max' (Finset.card_pos.mp (by rw [hword a]; omega))

lemma site0_word {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) :
    word (site0 word hword a) = a := by
  have h := Finset.min'_mem (Finset.univ.filter (fun x => word x = a))
    (Finset.card_pos.mp (by rw [hword a]; omega))
  exact (Finset.mem_filter.mp h).2

lemma site1_word {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) :
    word (site1 word hword a) = a := by
  have h := Finset.max'_mem (Finset.univ.filter (fun x => word x = a))
    (Finset.card_pos.mp (by rw [hword a]; omega))
  exact (Finset.mem_filter.mp h).2

lemma site0_ne_site1 {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) :
    site0 word hword a ≠ site1 word hword a := by
  intro heq
  set S := Finset.univ.filter (fun x => word x = a)
  have hsub : S ⊆ {site0 word hword a} := by
    intro x hx
    rw [Finset.mem_singleton]
    have h1 : site0 word hword a ≤ x := Finset.min'_le S x hx
    have h2 : x ≤ site1 word hword a := Finset.le_max' S x hx
    rw [← heq] at h2
    exact le_antisymm h2 h1
  have hle := Finset.card_le_card hsub
  rw [hword a, Finset.card_singleton] at hle
  omega

lemma filter_word_eq_pair {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (a : Fin m) :
    Finset.univ.filter (fun x => word x = a) = {site0 word hword a, site1 word hword a} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    by_contra hnot
    have hsub : ({site0 word hword a, site1 word hword a} : Finset (Fin (2 * m))) ⊆
        Finset.univ.filter (fun y => word y = a) := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, site0_word word hword a⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, site1_word word hword a⟩
    have hlt : ({site0 word hword a, site1 word hword a} : Finset (Fin (2 * m))).card <
        (Finset.univ.filter (fun y => word y = a)).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hx)⟩)
    rw [Finset.card_pair (site0_ne_site1 word hword a), hword a] at hlt
    omega
  · rw [Finset.card_pair (site0_ne_site1 word hword a), hword a]

lemma word_eq_iff_site {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (x : Fin (2 * m)) (a : Fin m) :
    word x = a ↔ x = site0 word hword a ∨ x = site1 word hword a := by
  have h := filter_word_eq_pair word hword a
  have hmem : x ∈ Finset.univ.filter (fun y => word y = a) ↔
      x ∈ ({site0 word hword a, site1 word hword a} : Finset (Fin (2 * m))) := by rw [h]
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton] using hmem

noncomputable def pickSite {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (a : Fin m) (b : Fin 2) : Fin (2 * m) :=
  if b.val = 0 then site0 word hword a else site1 word hword a

lemma pickSite_word {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (a : Fin m) (b : Fin 2) :
    word (pickSite word hword a b) = a := by
  dsimp [pickSite]
  split_ifs
  · exact site0_word word hword a
  · exact site1_word word hword a

lemma pickSite_inj {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (a : Fin m) {b1 b2 : Fin 2}
    (h : pickSite word hword a b1 = pickSite word hword a b2) : b1 = b2 := by
  dsimp [pickSite] at h
  have h1 := b1.isLt
  have h2 := b2.isLt
  have hne := site0_ne_site1 word hword a
  split_ifs at h with hb1 hb2
  · exact Fin.ext (by omega)
  · exact False.elim (hne h)
  · exact False.elim (hne h.symm)
  · exact Fin.ext (by omega)

lemma exists_pickSite {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (x : Fin (2 * m)) :
    ∃ b : Fin 2, pickSite word hword (word x) b = x := by
  have h := (word_eq_iff_site word hword x (word x)).mp rfl
  rcases h with h0 | h1
  · refine ⟨⟨0, by omega⟩, ?_⟩
    change (if (0 : Nat) = 0 then site0 word hword (word x) else site1 word hword (word x)) = x
    simp only [↓reduceIte]
    exact h0.symm
  · refine ⟨⟨1, by omega⟩, ?_⟩
    change (if (1 : Nat) = 0 then site0 word hword (word x) else site1 word hword (word x)) = x
    simp only [one_ne_zero, ↓reduceIte]
    exact h1.symm

noncomputable def otherSite {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (x : Fin (2 * m)) : Fin (2 * m) :=
  if x = site0 word hword (word x) then site1 word hword (word x) else site0 word hword (word x)

lemma otherSite_word {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (x : Fin (2 * m)) :
    word (otherSite word hword x) = word x := by
  dsimp [otherSite]
  split_ifs
  · exact site1_word word hword (word x)
  · exact site0_word word hword (word x)

lemma otherSite_invol {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) (x : Fin (2 * m)) :
    otherSite word hword (otherSite word hword x) = x := by
  have hx := (word_eq_iff_site word hword x (word x)).mp rfl
  have hne := site0_ne_site1 word hword (word x)
  dsimp [otherSite]
  split_ifs with h1 h2 h3
  · rw [site1_word word hword] at h2; exact False.elim (hne h2.symm)
  · rw [site1_word word hword]; exact h1.symm
  · rw [site0_word word hword]; rcases hx with hx0 | hx1
    · exact False.elim (h1 hx0)
    · exact hx1.symm
  · rw [site0_word word hword] at h3; exact False.elim (h3 rfl)

noncomputable def swapT {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (T : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x := if word x ∈ T then otherSite word hword x else x
  invFun x := if word x ∈ T then otherSite word hword x else x
  left_inv x := by
    by_cases hx : word x ∈ T
    · simp only [hx, ↓reduceIte, otherSite_word, otherSite_invol]
    · simp only [hx, ↓reduceIte]
  right_inv x := by
    by_cases hx : word x ∈ T
    · simp only [hx, ↓reduceIte, otherSite_word, otherSite_invol]
    · simp only [hx, ↓reduceIte]

lemma swapT_good {m : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (T : Finset (Fin m)) (x : Fin (2 * m)) :
    word (swapT word hword T x) = word x := by
  dsimp [swapT]
  split_ifs
  · exact otherSite_word word hword x
  · rfl

lemma cut_cond_iff {m h : Nat} (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (P : Fin h → Finset (Fin (2 * m))) :
    (∀ (U : Finset (Fin (2 * m))) (π ρ : Equiv.Perm (Fin (2 * m))),
      (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
      U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
      2 ≤ (Finset.univ.filter (fun j =>
        (U.image (fun i => π i) ∩ P j).card % 2 ≠
        (U.image (fun i => ρ i) ∩ P j).card % 2)).card) ↔
    (∀ T : Finset (Fin m), T.Nonempty →
      2 ≤ (Finset.univ.filter (fun j =>
        ((P j).filter (fun x => word x ∈ T)).card % 2 = 1)).card) := by
  constructor
  · intro hcut T hTne
    let U : Finset (Fin (2 * m)) :=
      Finset.univ.filter (fun x => word x ∈ T ∧ x = site0 word hword (word x))
    let A := U.image (fun i => (Equiv.refl (Fin (2 * m))) i)
    let B := U.image (fun i => swapT word hword T i)
    have hA : A = U := by simp [A]
    have hB : B = Finset.univ.filter (fun x => word x ∈ T ∧ x = site1 word hword (word x)) := by
      ext x
      simp only [B, U, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨y, ⟨hyT, hy0⟩, rfl⟩
        have hsw : swapT word hword T y = site1 word hword (word y) := by
          change (if word y ∈ T then otherSite word hword y else y) = site1 word hword (word y)
          simp only [hyT, ↓reduceIte]
          dsimp [otherSite]
          exact ite_eq_left_iff.mpr (fun h => False.elim (h hy0))
        rw [hsw, site1_word word hword]
        exact ⟨hyT, rfl⟩
      · rintro ⟨hxT, hx1⟩
        refine ⟨site0 word hword (word x), ⟨by rw [site0_word word hword]; exact hxT, by rw [site0_word word hword]⟩, ?_⟩
        change (if word (site0 word hword (word x)) ∈ T then otherSite word hword (site0 word hword (word x)) else site0 word hword (word x)) = x
        simp only [site0_word word hword, hxT, ↓reduceIte, otherSite]
        exact hx1.symm
    have hABne : A ≠ B := by
      obtain ⟨a, ha⟩ := hTne
      intro heq
      have h0A : site0 word hword a ∈ A := by
        rw [hA]
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, site0_word word hword]
        exact ⟨ha, trivial⟩
      rw [heq, hB] at h0A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, site0_word word hword] at h0A
      exact site0_ne_site1 word hword a h0A.2
    have h1 := hcut U (Equiv.refl _) (swapT word hword T) (fun _ => rfl) (swapT_good word hword T) hABne
    have hfilt : Finset.univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        Finset.univ.filter (fun j => ((P j).filter (fun x => word x ∈ T)).card % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hdisj : Disjoint (A ∩ P j) (B ∩ P j) := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rw [hA] at hxA
        rw [hB] at hxB
        simp only [U, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
        exact site0_ne_site1 word hword (word x) (hxA.1.2.symm.trans hxB.1.2)
      have hunion : (A ∩ P j) ∪ (B ∩ P j) = (P j).filter (fun x => word x ∈ T) := by
        ext x
        rw [hA, hB]
        simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        have hx := (word_eq_iff_site word hword x (word x)).mp rfl
        tauto
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion] at hsum
      omega
    rw [← hfilt]
    exact h1
  · intro hT U π ρ hπ hρ hne
    set A := U.image (fun i => π i)
    set B := U.image (fun i => ρ i)
    let T : Finset (Fin m) := Finset.univ.filter (fun a =>
      A ∩ {site0 word hword a, site1 word hword a} ≠
      B ∩ {site0 word hword a, site1 word hword a})
    have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      ext x
      have hnotT : word x ∉ T := by rw [hemp]; exact Finset.notMem_empty _
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnotT
      have hxpair : x ∈ ({site0 word hword (word x), site1 word hword (word x)} : Finset (Fin (2 * m))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (word_eq_iff_site word hword x (word x)).mp rfl
      have hiff : x ∈ A ∩ {site0 word hword (word x), site1 word hword (word x)} ↔
          x ∈ B ∩ {site0 word hword (word x), site1 word hword (word x)} := by rw [hnotT]
      simpa only [Finset.mem_inter, hxpair, and_true] using hiff
    have hT_xor : ∀ x : Fin (2 * m), word x ∈ T → (x ∈ A ↔ x ∉ B) := by
      intro x hxT
      set a := word x
      set S := ({site0 word hword a, site1 word hword a} : Finset (Fin (2 * m)))
      have hS_eq : S = Finset.univ.filter (fun y => word y = a) :=
        (filter_word_eq_pair word hword a).symm
      have hcardA : (A ∩ S).card = (U ∩ S).card := by
        have himg : A ∩ S = (U ∩ S).image (fun i => π i) := by
          ext y
          simp only [A, Finset.mem_inter, Finset.mem_image, hS_eq, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hza⟩
            exact ⟨z, ⟨hz, by rwa [hπ z] at hza⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
            exact ⟨⟨z, hz, rfl⟩, by rw [hπ z]; exact hza⟩
        rw [himg, Finset.card_image_of_injective _ π.injective]
      have hcardB : (B ∩ S).card = (U ∩ S).card := by
        have himg : B ∩ S = (U ∩ S).image (fun i => ρ i) := by
          ext y
          simp only [B, Finset.mem_inter, Finset.mem_image, hS_eq, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hza⟩
            exact ⟨z, ⟨hz, by rwa [hρ z] at hza⟩, rfl⟩
          · rintro ⟨z, ⟨hz, hza⟩, rfl⟩
            exact ⟨⟨z, hz, rfl⟩, by rw [hρ z]; exact hza⟩
        rw [himg, Finset.card_image_of_injective _ ρ.injective]
      have hScard : S.card = 2 := Finset.card_pair (site0_ne_site1 word hword a)
      have hneAB : A ∩ S ≠ B ∩ S := (Finset.mem_filter.mp hxT).2
      have hcard_le : (U ∩ S).card ≤ 2 :=
        le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hScard)
      have hcard1 : (U ∩ S).card = 1 := by
        by_contra hne1
        have hcases : (U ∩ S).card = 0 ∨ (U ∩ S).card = 2 := by omega
        rcases hcases with h0 | h2
        · apply hneAB
          have hA0 : A ∩ S = ∅ := Finset.card_eq_zero.mp (hcardA.trans h0)
          have hB0 : B ∩ S = ∅ := Finset.card_eq_zero.mp (hcardB.trans h0)
          rw [hA0, hB0]
        · apply hneAB
          have hAS : A ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          have hBS : B ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          rw [hAS, hBS]
      have hA1 : (A ∩ S).card = 1 := hcardA.trans hcard1
      have hB1 : (B ∩ S).card = 1 := hcardB.trans hcard1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hA1
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hB1
      have huv : u ≠ v := fun h => hneAB (by rw [hu, hv, h])
      have huS : u ∈ S := (Finset.mem_inter.mp (by rw [hu]; simp)).2
      have hvS : v ∈ S := (Finset.mem_inter.mp (by rw [hv]; simp)).2
      have hS_uv : S = {u, v} := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          by_contra hny
          have hsub : ({u, v} : Finset (Fin (2 * m))) ⊆ S := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hny (h ▸ hy)⟩)
          rw [Finset.card_pair huv, hScard] at hlt
          omega
        · rw [Finset.card_pair huv, hScard]
      have hxS : x ∈ S := by
        rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [hS_uv] at hxS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
      have hmemA : ∀ y ∈ S, y ∈ A ↔ y = u := by
        intro y hy
        have h1 : y ∈ A ∩ S ↔ y ∈ ({u} : Finset (Fin (2 * m))) := by rw [hu]
        simpa only [Finset.mem_inter, hy, and_true, Finset.mem_singleton] using h1
      have hmemB : ∀ y ∈ S, y ∈ B ↔ y = v := by
        intro y hy
        have h1 : y ∈ B ∩ S ↔ y ∈ ({v} : Finset (Fin (2 * m))) := by rw [hv]
        simpa only [Finset.mem_inter, hy, and_true, Finset.mem_singleton] using h1
      rcases hxS with hxu | hxv
      · rw [hxu, hmemA u huS, hmemB u huS]; exact ⟨fun _ => huv, fun _ => rfl⟩
      · rw [hxv, hmemA v hvS, hmemB v hvS]; exact ⟨fun h => False.elim (huv h.symm), fun h => False.elim (h rfl)⟩
    have hnotT_eq : ∀ x : Fin (2 * m), word x ∉ T → (x ∈ A ↔ x ∈ B) := by
      intro x hnxT
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnxT
      have hxpair : x ∈ ({site0 word hword (word x), site1 word hword (word x)} : Finset (Fin (2 * m))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (word_eq_iff_site word hword x (word x)).mp rfl
      have hiff : x ∈ A ∩ {site0 word hword (word x), site1 word hword (word x)} ↔
          x ∈ B ∩ {site0 word hword (word x), site1 word hword (word x)} := by rw [hnxT]
      simpa only [Finset.mem_inter, hxpair, and_true] using hiff
    have hfilt : Finset.univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        Finset.univ.filter (fun j => ((P j).filter (fun x => word x ∈ T)).card % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsum : (A ∩ P j).card + (B ∩ P j).card =
          ((P j).filter (fun x => word x ∈ T)).card +
          2 * ((P j).filter (fun x => word x ∉ T ∧ x ∈ A)).card := by
        have hpt : ∀ x ∈ P j,
            (if x ∈ A then 1 else 0) + (if x ∈ B then 1 else 0) =
            (if word x ∈ T then 1 else 0) + 2 * (if word x ∉ T ∧ x ∈ A then 1 else 0) := by
          intro x _
          by_cases hxT : word x ∈ T
          · have hxor := hT_xor x hxT
            by_cases hxA : x ∈ A
            · have hxB : x ∉ B := hxor.mp hxA
              simp [hxT, hxA, hxB]
            · have hxB : x ∈ B := by by_contra h; exact hxA (hxor.mpr h)
              simp [hxT, hxA, hxB]
          · have heq := hnotT_eq x hxT
            by_cases hxA : x ∈ A
            · have hxB : x ∈ B := heq.mp hxA
              simp [hxT, hxA, hxB]
            · have hxB : x ∉ B := fun h => hxA (heq.mpr h)
              simp [hxT, hxA, hxB]
        have h1 : (A ∩ P j).card = ∑ x ∈ P j, if x ∈ A then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
        have h2 : (B ∩ P j).card = ∑ x ∈ P j, if x ∈ B then 1 else 0 := by
          rw [← Finset.card_filter]; congr 1; ext x; simp [Finset.mem_inter, Finset.mem_filter, and_comm]
        have h3 : ((P j).filter (fun x => word x ∈ T)).card = ∑ x ∈ P j, if word x ∈ T then 1 else 0 := by
          rw [Finset.card_filter]
        have h4 : ((P j).filter (fun x => word x ∉ T ∧ x ∈ A)).card =
            ∑ x ∈ P j, if word x ∉ T ∧ x ∈ A then 1 else 0 := by
          rw [Finset.card_filter]
        rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hpt
      omega
    rw [hfilt]
    exact hT T hTne

def coversP {m h p : Nat} (hm : 0 < m) (word : Fin (2 * m) → Fin m)
    (P : Fin h → Finset (Fin (2 * m))) : Prop :=
  (∀ j, (P j).card ≤ 1 ∨ ∃ x : Fin (2 * m), P j = {x, succ2m hm x}) ∧
  (∑ j, (P j).card) = 2 * m ∧
  (Finset.univ.filter (fun j => (P j).card = 1)).card = 2 * p ∧
  ∀ T : Finset (Fin m), T.Nonempty →
    2 ≤ (Finset.univ.filter (fun j =>
      ((P j).filter (fun x => word x ∈ T)).card % 2 = 1)).card

def inc {m h : Nat} (word : Fin (2 * m) → Fin m) (P : Fin h → Finset (Fin (2 * m)))
    (a : Fin m) (j : Fin h) : Prop :=
  ((P j).filter (fun x => word x = a)).card % 2 = 1

def S1 {m h : Nat} (P : Fin h → Finset (Fin (2 * m))) : Finset (Fin h) :=
  Finset.univ.filter (fun j => (P j).card = 1)

def S2 {m h : Nat} (P : Fin h → Finset (Fin (2 * m))) : Finset (Fin h) :=
  Finset.univ.filter (fun j => (P j).card = 2)

lemma coversP_structure {m h p : Nat} (hm : 0 < m)
    (word : Fin (2 * m) → Fin m) (P : Fin h → Finset (Fin (2 * m)))
    (hcov : coversP (p := p) hm word P) :
    (S2 P).card = m - p ∧
    (∀ j, (P j).card = 0 ∨ (P j).card = 1 ∨ (P j).card = 2) ∧
    (∀ a : Fin m, (Finset.univ.filter (fun j => inc word P a j)).card = 2) ∧
    (∀ j ∈ S1 P, (Finset.univ.filter (fun a => inc word P a j)).card = 1) ∧
    (∀ j ∈ S2 P, (Finset.univ.filter (fun a => inc word P a j)).card = 2) ∧
    (∀ j, (P j).card = 0 → ∀ a, ¬ inc word P a j) := by
  obtain ⟨hshape, hsum, hS1, hcut⟩ := hcov
  have hcards : ∀ j, (P j).card = 0 ∨ (P j).card = 1 ∨ (P j).card = 2 := by
    intro j
    rcases hshape j with h1 | ⟨x, hx⟩
    · omega
    · right; right; rw [hx, Finset.card_pair (succ2m_ne_self hm x).symm]
  have hS2card : (S2 P).card = m - p := by
    have hpart : ∑ j : Fin h, (P j).card = (S1 P).card + 2 * (S2 P).card := by
      have h1 : (S1 P).card = ∑ j : Fin h, if (P j).card = 1 then 1 else 0 := by
        dsimp [S1]; rw [Finset.card_filter]
      have h2 : (S2 P).card = ∑ j : Fin h, if (P j).card = 2 then 1 else 0 := by
        dsimp [S2]; rw [Finset.card_filter]
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rcases hcards j with hc | hc | hc <;> simp [hc]
    have hS1' : (S1 P).card = 2 * p := hS1
    omega
  have hinc0 : ∀ j, (P j).card = 0 → ∀ a, ¬ inc word P a j := by
    intro j hc0 a
    have hemp : P j = ∅ := Finset.card_eq_zero.mp hc0
    simp [inc, hemp]
  have hinc1 : ∀ j ∈ S1 P, (Finset.univ.filter (fun a => inc word P a j)).card = 1 := by
    intro j hj
    have hc1 : (P j).card = 1 := (Finset.mem_filter.mp hj).2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    have hfilt : Finset.univ.filter (fun a => inc word P a j) = {word x} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, inc, hx]
      by_cases hax : word x = a
      · rw [Finset.filter_singleton]; simp only [hax, ↓reduceIte, Finset.card_singleton]
      · rw [Finset.filter_singleton]; simp only [hax, ↓reduceIte, Finset.card_empty]; simp [Ne.symm hax]
    rw [hfilt, Finset.card_singleton]
  have hinc2_le : ∀ j ∈ S2 P, (Finset.univ.filter (fun a => inc word P a j)).card ≤ 2 := by
    intro j hj
    have hc2 : (P j).card = 2 := (Finset.mem_filter.mp hj).2
    rcases hshape j with h1 | ⟨x, hx⟩
    · omega
    · have hsub : Finset.univ.filter (fun a => inc word P a j) ⊆ {word x, word (succ2m hm x)} := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, inc, hx,
          Finset.mem_insert, Finset.mem_singleton] at ha ⊢
        by_contra hnot
        push Not at hnot
        have hemp : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z = a) = ∅ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hza⟩
          · exact hnot.1 hza.symm
          · exact hnot.2 hza.symm
        rw [hemp, Finset.card_empty] at ha
        omega
      exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
  have hdeg_ge : ∀ a : Fin m, 2 ≤ (Finset.univ.filter (fun j => inc word P a j)).card := by
    intro a
    have h1 := hcut {a} (Finset.singleton_nonempty a)
    have hfilt : Finset.univ.filter (fun j =>
        ((P j).filter (fun x => word x ∈ ({a} : Finset (Fin m)))).card % 2 = 1) =
        Finset.univ.filter (fun j => inc word P a j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rfl
    rwa [hfilt] at h1
  have hswap : ∑ a : Fin m, (Finset.univ.filter (fun j => inc word P a j)).card =
      ∑ j : Fin h, (Finset.univ.filter (fun a => inc word P a j)).card := by
    have h1 : ∀ a, (Finset.univ.filter (fun j => inc word P a j)).card =
        ∑ j : Fin h, if inc word P a j then 1 else 0 := fun a => Finset.card_filter _ _
    have h2 : ∀ j, (Finset.univ.filter (fun a => inc word P a j)).card =
        ∑ a : Fin m, if inc word P a j then 1 else 0 := fun j => Finset.card_filter _ _
    simp_rw [h1, h2]
    exact Finset.sum_comm
  have hlow : 2 * m ≤ ∑ a : Fin m, (Finset.univ.filter (fun j => inc word P a j)).card := by
    calc 2 * m = ∑ _a : Fin m, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ a : Fin m, (Finset.univ.filter (fun j => inc word P a j)).card :=
          Finset.sum_le_sum (fun a _ => hdeg_ge a)
  have hup_pt : ∀ j : Fin h, (Finset.univ.filter (fun a => inc word P a j)).card ≤ (P j).card := by
    intro j
    rcases hcards j with hc0 | hc1 | hc2
    · have hemp : Finset.univ.filter (fun a => inc word P a j) = ∅ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; exact hinc0 j hc0 a
      rw [hemp, Finset.card_empty, hc0]
    · rw [hinc1 j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩), hc1]
    · rw [hc2]; exact hinc2_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩)
  have hup : ∑ j : Fin h, (Finset.univ.filter (fun a => inc word P a j)).card ≤ 2 * m := by
    calc ∑ j : Fin h, (Finset.univ.filter (fun a => inc word P a j)).card
        ≤ ∑ j : Fin h, (P j).card := Finset.sum_le_sum (fun j _ => hup_pt j)
      _ = 2 * m := hsum
  have hdeg_eq : ∀ a : Fin m, (Finset.univ.filter (fun j => inc word P a j)).card = 2 := by
    intro a
    by_contra hne
    have hge := hdeg_ge a
    have hgt : 2 < (Finset.univ.filter (fun j => inc word P a j)).card := by omega
    have hlt : 2 * m < ∑ b : Fin m, (Finset.univ.filter (fun j => inc word P b j)).card := by
      have h1 : ∑ b ∈ Finset.univ.erase a, 2 ≤
          ∑ b ∈ Finset.univ.erase a, (Finset.univ.filter (fun j => inc word P b j)).card :=
        Finset.sum_le_sum (fun b _ => hdeg_ge b)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun b => (Finset.univ.filter (fun j => inc word P b j)).card) (Finset.mem_univ a)
      have h3 := Finset.add_sum_erase Finset.univ (fun _ : Fin m => 2) (Finset.mem_univ a)
      have h4 : ∑ _b : Fin m, 2 = 2 * m := by simp [Nat.mul_comm]
      omega
    omega
  have hinc2_eq : ∀ j ∈ S2 P, (Finset.univ.filter (fun a => inc word P a j)).card = 2 := by
    intro j hj
    have hc2 : (P j).card = 2 := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hle := hup_pt j
    have hlt : (Finset.univ.filter (fun a => inc word P a j)).card < (P j).card := by omega
    have hsum_lt : ∑ i : Fin h, (Finset.univ.filter (fun a => inc word P a i)).card <
        ∑ i : Fin h, (P i).card := by
      have h1 : ∑ i ∈ Finset.univ.erase j, (Finset.univ.filter (fun a => inc word P a i)).card ≤
          ∑ i ∈ Finset.univ.erase j, (P i).card :=
        Finset.sum_le_sum (fun i _ => hup_pt i)
      have h2 := Finset.add_sum_erase Finset.univ
        (fun i => (Finset.univ.filter (fun a => inc word P a i)).card) (Finset.mem_univ j)
      have h3 := Finset.add_sum_erase Finset.univ (fun i => (P i).card) (Finset.mem_univ j)
      omega
    omega
  exact ⟨hS2card, hcards, hdeg_eq, hinc1, hinc2_eq, hinc0⟩

lemma card_goodStarts {α : Type*} [Fintype α] [DecidableEq α] (mate : α → α) :
    ∀ (p : Nat) (S : Finset α),
      S.card = 2 * p →
      (∀ x ∈ S, mate x ∈ S) →
      (∀ x ∈ S, mate x ≠ x) →
      (∀ x ∈ S, mate (mate x) = x) →
      (Finset.univ.filter (fun f : Fin p → α =>
        (∀ i, f i ∈ S) ∧ (∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ mate (f j)))).card =
        p.factorial * 2 ^ p := by
  intro p
  induction p with
  | zero =>
    intro S _ _ _ _
    have huniv : Finset.univ.filter (fun f : Fin 0 → α =>
        (∀ i, f i ∈ S) ∧ (∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ mate (f j))) = Finset.univ := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ p ih =>
    intro S hScard hcl hne hinv
    let G := Finset.univ.filter (fun f : Fin (p + 1) → α =>
      (∀ i, f i ∈ S) ∧ (∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ mate (f j)))
    have hfib : G.card = ∑ x ∈ S, (G.filter (fun f => f 0 = x)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hf
          exact ⟨f 0, (Finset.mem_filter.mp hf).2.1 0, hf, rfl⟩
        · rintro ⟨_, _, hf, _⟩
          exact hf
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf1 hf2
        simp only [Finset.mem_filter] at hf1 hf2
        exact hxy (hf1.2.symm.trans hf2.2)
    have hper : ∀ x ∈ S, (G.filter (fun f => f 0 = x)).card = p.factorial * 2 ^ p := by
      intro x hx
      let S' := (S.erase x).erase (mate x)
      have hmx_er : mate x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne x hx, hcl x hx⟩
      have hS'card : S'.card = 2 * p := by
        dsimp [S']
        rw [Finset.card_erase_of_mem hmx_er, Finset.card_erase_of_mem hx, hScard]
        omega
      have hS'cl : ∀ y ∈ S', mate y ∈ S' := by
        intro y hy
        simp only [S', Finset.mem_erase] at hy ⊢
        refine ⟨fun h => hy.2.1 (by rw [← hinv y hy.2.2, h, hinv x hx]),
                fun h => hy.1 (by rw [← hinv y hy.2.2, h]), hcl y hy.2.2⟩
      have hS'ne : ∀ y ∈ S', mate y ≠ y := fun y hy =>
        hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have hS'inv : ∀ y ∈ S', mate (mate y) = y := fun y hy =>
        hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      let G' := Finset.univ.filter (fun g : Fin p → α =>
        (∀ i, g i ∈ S') ∧ (∀ i j, i ≠ j → g i ≠ g j ∧ g i ≠ mate (g j)))
      have hG'card : G'.card = p.factorial * 2 ^ p := ih S' hS'card hS'cl hS'ne hS'inv
      let extF : (Fin p → α) → (Fin (p + 1) → α) := fun g => Fin.cons x g
      have hext_inj : Function.Injective extF := by
        intro g1 g2 hg
        funext i
        have := congrFun hg i.succ
        simpa [extF] using this
      have himg : G.filter (fun f => f 0 = x) = G'.image extF := by
        ext f
        simp only [G, G', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hfS, hfpair⟩, hf0⟩
          refine ⟨fun i => f i.succ, ⟨?_, ?_⟩, ?_⟩
          · intro i
            have h0i : (0 : Fin (p + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
            have h1 := hfpair i.succ 0 (Fin.succ_ne_zero i)
            rw [hf0] at h1
            exact Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, hfS i.succ⟩⟩
          · intro i j hij
            exact hfpair i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
          · funext k
            refine Fin.cases ?_ ?_ k
            · simp [extF, hf0]
            · intro i; simp [extF]
        · rintro ⟨g, ⟨hgS', hgpair⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, by simp [extF]⟩
          · intro k
            refine Fin.cases hx (fun i => ?_) k
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hgS' i))
          · intro i j hij
            revert hij
            refine Fin.cases ?_ ?_ i
            · refine Fin.cases (fun h => False.elim (h rfl)) (fun j' _ => ?_) j
              have hj' := hgS' j'
              simp only [S', Finset.mem_erase] at hj'
              simp only [extF, Fin.cons_zero, Fin.cons_succ]
              refine ⟨hj'.2.1.symm, ?_⟩
              intro hxm
              apply hj'.1
              rw [hxm, hinv (g j') hj'.2.2]
            · intro i'
              refine Fin.cases (fun _ => ?_) (fun j' hij' => ?_) j
              · have hi' := hgS' i'
                simp only [S', Finset.mem_erase] at hi'
                simp only [extF, Fin.cons_zero, Fin.cons_succ]
                exact ⟨hi'.2.1, hi'.1⟩
              · simp only [extF, Fin.cons_succ]
                exact hgpair i' j' (fun h => hij' (congrArg Fin.succ h))
      rw [himg, Finset.card_image_of_injective _ hext_inj, hG'card]
    rw [hfib, Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, hScard,
      Nat.factorial_succ, pow_succ]
    ring

section WalkAnalysis

variable {m h p : Nat} (hm : 0 < m)
variable (word : Fin (2 * m) → Fin m) (P : Fin h → Finset (Fin (2 * m)))

noncomputable def uniqueOther {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    (Q : Finset α) (x : α) : α :=
  if hne : (Q.erase x).Nonempty then (Q.erase x).min' hne else x

lemma uniqueOther_spec {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {Q : Finset α} (hQ : Q.card = 2) {x : α} (hx : x ∈ Q) :
    uniqueOther Q x ∈ Q ∧ uniqueOther Q x ≠ x ∧
    ∀ y ∈ Q, y ≠ x → y = uniqueOther Q x := by
  have her : (Q.erase x).card = 1 := by rw [Finset.card_erase_of_mem hx, hQ]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp her
  have hne : (Q.erase x).Nonempty := ⟨z, by rw [hz]; simp⟩
  have hu : uniqueOther Q x = z := by
    dsimp [uniqueOther]
    simp only [hne, ↓reduceDIte]
    have hm' : (Q.erase x).min' hne ∈ ({z} : Finset α) := hz ▸ Finset.min'_mem (Q.erase x) hne
    exact Finset.mem_singleton.mp hm'
  rw [hu]
  have hz_er : z ∈ Q.erase x := by rw [hz]; simp
  refine ⟨Finset.mem_of_mem_erase hz_er, Finset.ne_of_mem_erase hz_er, ?_⟩
  intro y hy hyx
  have : y ∈ Q.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
  rw [hz, Finset.mem_singleton] at this
  exact this

lemma uniqueOther_invol {α : Type*} [Fintype α] [DecidableEq α] [LinearOrder α]
    {Q : Finset α} (hQ : Q.card = 2) {x : α} (hx : x ∈ Q) :
    uniqueOther Q (uniqueOther Q x) = x := by
  have h1 := uniqueOther_spec hQ hx
  have h2 := uniqueOther_spec hQ h1.1
  exact (h2.2.2 x hx h1.2.1.symm).symm

noncomputable def labelOf1 (j : Fin h) : Fin m :=
  if hne : (Finset.univ.filter (fun a => inc word P a j)).Nonempty
  then (Finset.univ.filter (fun a => inc word P a j)).min' hne
  else ⟨0, hm⟩

lemma labelOf1_spec (hcov : coversP (p := p) hm word P) {j : Fin h} (hj : j ∈ S1 P) :
    inc word P (labelOf1 hm word P j) j ∧
    ∀ a, inc word P a j → a = labelOf1 hm word P j := by
  have hst := coversP_structure hm word P hcov
  have h1 := hst.2.2.2.1 j hj
  obtain ⟨a0, ha0⟩ := Finset.card_eq_one.mp h1
  have hne : (Finset.univ.filter (fun a => inc word P a j)).Nonempty := ⟨a0, by rw [ha0]; simp⟩
  have hEq : labelOf1 hm word P j = a0 := by
    dsimp [labelOf1]
    simp only [hne, ↓reduceDIte]
    have hm' : (Finset.univ.filter (fun a => inc word P a j)).min' hne ∈ ({a0} : Finset (Fin m)) :=
      ha0 ▸ Finset.min'_mem _ hne
    exact Finset.mem_singleton.mp hm'
  rw [hEq]
  constructor
  · have : a0 ∈ Finset.univ.filter (fun a => inc word P a j) := by rw [ha0]; simp
    exact (Finset.mem_filter.mp this).2
  · intro a ha
    have : a ∈ Finset.univ.filter (fun b => inc word P b j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    rw [ha0, Finset.mem_singleton] at this
    exact this

noncomputable def otherEdge (a : Fin m) (j : Fin h) : Fin h :=
  uniqueOther (Finset.univ.filter (fun j' => inc word P a j')) j

noncomputable def otherVert (j : Fin h) (a : Fin m) : Fin m :=
  uniqueOther (Finset.univ.filter (fun a' => inc word P a' j)) a

lemma otherEdge_spec (hcov : coversP (p := p) hm word P) {a : Fin m} {j : Fin h}
    (hinc : inc word P a j) :
    inc word P a (otherEdge word P a j) ∧
    otherEdge word P a j ≠ j ∧
    ∀ j', inc word P a j' → j' ≠ j → j' = otherEdge word P a j := by
  have hst := coversP_structure hm word P hcov
  have hspec := uniqueOther_spec (hst.2.2.1 a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
  refine ⟨(Finset.mem_filter.mp hspec.1).2, hspec.2.1, ?_⟩
  intro j' hj' hne
  exact hspec.2.2 j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩) hne

lemma otherEdge_invol (hcov : coversP (p := p) hm word P) {a : Fin m} {j : Fin h}
    (hinc : inc word P a j) :
    otherEdge word P a (otherEdge word P a j) = j := by
  have hst := coversP_structure hm word P hcov
  exact uniqueOther_invol (hst.2.2.1 a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)

lemma otherVert_spec (hcov : coversP (p := p) hm word P) {j : Fin h} {a : Fin m}
    (hj : j ∈ S2 P) (hinc : inc word P a j) :
    inc word P (otherVert word P j a) j ∧
    otherVert word P j a ≠ a ∧
    ∀ a', inc word P a' j → a' ≠ a → a' = otherVert word P j a := by
  have hst := coversP_structure hm word P hcov
  have hspec := uniqueOther_spec (hst.2.2.2.2.1 j hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)
  refine ⟨(Finset.mem_filter.mp hspec.1).2, hspec.2.1, ?_⟩
  intro a' ha' hne
  exact hspec.2.2 a' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩) hne

lemma otherVert_invol (hcov : coversP (p := p) hm word P) {j : Fin h} {a : Fin m}
    (hj : j ∈ S2 P) (hinc : inc word P a j) :
    otherVert word P j (otherVert word P j a) = a := by
  have hst := coversP_structure hm word P hcov
  exact uniqueOther_invol (hst.2.2.2.2.1 j hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinc⟩)

lemma inc_mem_S1_or_S2 (hcov : coversP (p := p) hm word P) {a : Fin m} {j : Fin h}
    (hinc : inc word P a j) : j ∈ S1 P ∨ j ∈ S2 P := by
  have hst := coversP_structure hm word P hcov
  rcases hst.2.1 j with hc0 | hc1 | hc2
  · exact False.elim (hst.2.2.2.2.2 j hc0 a hinc)
  · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
  · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩

noncomputable def walkStep (a : Fin m) (j : Fin h) : Option (Fin m × Fin h) :=
  let j' := otherEdge word P a j
  if j' ∈ S2 P then some (otherVert word P j' a, j') else none

noncomputable def walkState (j0 : Fin h) : Nat → Option (Fin m × Fin h)
  | 0 => some (labelOf1 hm word P j0, j0)
  | k + 1 =>
    match walkState j0 k with
    | none => none
    | some (a, j) => walkStep word P a j

lemma walkState_inv (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    ∀ k a j, walkState hm word P j0 k = some (a, j) →
      inc word P a j ∧ (k = 0 → j = j0) ∧ (0 < k → j ∈ S2 P) := by
  intro k
  induction k with
  | zero =>
    intro a j hst
    simp only [walkState, Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact ⟨(labelOf1_spec hm word P hcov hj0).1, fun _ => rfl, fun h => by omega⟩
  | succ k ih =>
    intro a j hst
    simp only [walkState] at hst
    cases hprev : walkState hm word P j0 k with
    | none => rw [hprev] at hst; simp at hst
    | some st =>
      rcases st with ⟨a0, jprev⟩
      rw [hprev] at hst
      have hih := ih a0 jprev hprev
      dsimp [walkStep] at hst
      split_ifs at hst with hj'
      simp only [Option.some.injEq, Prod.mk.injEq] at hst
      rcases hst with ⟨rfl, rfl⟩
      have hoe := otherEdge_spec hm word P hcov hih.1
      have hov := otherVert_spec hm word P hcov hj' hoe.1
      exact ⟨hov.1, fun h => by omega, fun _ => hj'⟩

lemma walkState_none_mono (j0 : Fin h) {k l : Nat} (hkl : k ≤ l)
    (hnone : walkState hm word P j0 k = none) :
    walkState hm word P j0 l = none := by
  induction l with
  | zero =>
    have hk : k = 0 := by omega
    rwa [← hk]
  | succ l ih =>
    by_cases hkl' : k ≤ l
    · simp only [walkState, ih hkl']
    · have hk : k = l + 1 := by omega
      rwa [← hk]

lemma walkState_prev (_hcov : coversP (p := p) hm word P) {j0 : Fin h} (_hj0 : j0 ∈ S1 P)
    {k : Nat} {a : Fin m} {j : Fin h}
    (hst : walkState hm word P j0 (k + 1) = some (a, j)) :
    ∃ a0 j0', walkState hm word P j0 k = some (a0, j0') ∧
      j = otherEdge word P a0 j0' ∧ j ∈ S2 P ∧ a = otherVert word P j a0 := by
  simp only [walkState] at hst
  cases hprev : walkState hm word P j0 k with
  | none => rw [hprev] at hst; simp at hst
  | some st =>
    rcases st with ⟨a0, j0'⟩
    rw [hprev] at hst
    dsimp [walkStep] at hst
    split_ifs at hst with hj'
    simp only [Option.some.injEq, Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    exact ⟨a0, j0', rfl, rfl, hj', rfl⟩

lemma walkState_no_revisit (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    ∀ k i : Nat, i < k → ∀ a1 j1 a2 j2,
      walkState hm word P j0 i = some (a1, j1) →
      walkState hm word P j0 k = some (a2, j2) → a1 ≠ a2 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro i hik a1 j1 a2 j2 hi hk heq
    subst heq
    have hkpos : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', rfl⟩ := hkpos
    obtain ⟨ap, jp, hprev, hj2_eq, hj2S2, ha1_eq⟩ := walkState_prev hm word P hcov hj0 hk
    have hinv_p := walkState_inv hm word P hcov hj0 k' ap jp hprev
    have hinv_i := walkState_inv hm word P hcov hj0 i a1 j1 hi
    have hinv_k := walkState_inv hm word P hcov hj0 (k' + 1) a1 j2 hk
    have hstep_i : ∃ a1' j1', walkState hm word P j0 (i + 1) = some (a1', j1') := by
      cases hnext : walkState hm word P j0 (i + 1) with
      | none =>
        have hbad := walkState_none_mono hm word P j0 (by omega : i + 1 ≤ k' + 1) hnext
        rw [hk] at hbad; simp at hbad
      | some st => exact ⟨st.1, st.2, rfl⟩
    obtain ⟨a1', j1', hi1⟩ := hstep_i
    obtain ⟨a1b, j1b, hi_b, hj1'_eq, hj1'S2, ha1'_eq⟩ := walkState_prev hm word P hcov hj0 hi1
    rw [hi] at hi_b
    simp only [Option.some.injEq, Prod.mk.injEq] at hi_b
    rcases hi_b with ⟨rfl, rfl⟩
    have hj2_cases : j2 = j1 ∨ j2 = j1' := by
      by_cases h1 : j2 = j1
      · exact Or.inl h1
      · right
        rw [hj1'_eq]
        exact (otherEdge_spec hm word P hcov hinv_i.1).2.2 j2 hinv_k.1 h1
    rcases hj2_cases with rfl | rfl
    · have hipos : 0 < i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        have hj2_j0 : j2 = j0 := hinv_i.2.1 hi0
        rw [hj2_j0] at hj2S2
        have hc1 := (Finset.mem_filter.mp hj0).2
        have hc2 := (Finset.mem_filter.mp hj2S2).2
        omega
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      obtain ⟨ai', ji', hi'_prev, hj2_eq', _, ha1_eq'⟩ := walkState_prev hm word P hcov hj0 hi
      have hinv_i' := walkState_inv hm word P hcov hj0 i' ai' ji' hi'_prev
      have hoe_p := otherEdge_spec hm word P hcov hinv_p.1
      have hoe_i' := otherEdge_spec hm word P hcov hinv_i'.1
      have hap_eq : ap = otherVert word P j2 a1 := by
        rw [ha1_eq, otherVert_invol hm word P hcov hj2S2 (hj2_eq ▸ hoe_p.1)]
      have hai'_eq : ai' = otherVert word P j2 a1 := by
        rw [ha1_eq', otherVert_invol hm word P hcov hj2S2 (hj2_eq' ▸ hoe_i'.1)]
      exact ih k' (by omega) i' (by omega) ai' ji' ap jp hi'_prev hprev (hai'_eq.trans hap_eq.symm)
    · have hoe_p := otherEdge_spec hm word P hcov hinv_p.1
      have hoe_i := otherEdge_spec hm word P hcov hinv_i.1
      have hap_eq : ap = a1' := by
        rw [ha1'_eq, ha1_eq, otherVert_invol hm word P hcov hj1'S2 (hj2_eq ▸ hoe_p.1)]
      have hk'_ne_i : k' ≠ i := by
        intro hki
        subst hki
        rw [hi] at hprev
        simp only [Option.some.injEq, Prod.mk.injEq] at hprev
        have : a1 = a1' := hprev.1.trans hap_eq
        exact (otherVert_spec hm word P hcov hj1'S2 (hj1'_eq ▸ hoe_i.1)).2.1 (ha1'_eq.symm.trans this.symm)
      have hk'_ne_i1 : k' ≠ i + 1 := by
        intro hki1
        subst hki1
        rw [hi1] at hprev
        simp only [Option.some.injEq, Prod.mk.injEq] at hprev
        rcases hprev with ⟨rfl, rfl⟩
        have hne := (otherEdge_spec hm word P hcov hinv_p.1).2.1
        exact hne hj2_eq.symm
      exact ih k' (by omega) (i + 1) (by omega) a1' j2 ap jp hi1 hprev hap_eq.symm

lemma walkState_terminates (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    ∃ L < m, (walkState hm word P j0 L).isSome ∧ walkState hm word P j0 (L + 1) = none := by
  have hm_none : walkState hm word P j0 m = none := by
    by_contra hsome
    have hall : ∀ i : Fin (m + 1), ∃ a j, walkState hm word P j0 i.val = some (a, j) := by
      intro i
      cases hst : walkState hm word P j0 i.val with
      | none =>
        have hbad := walkState_none_mono hm word P j0 (by have := i.isLt; omega : i.val ≤ m) hst
        exact False.elim (hsome hbad)
      | some st => exact ⟨st.1, st.2, rfl⟩
    let f : Fin (m + 1) → Fin m := fun i => (hall i).choose
    have hf_inj : Function.Injective f := by
      intro i1 i2 heq
      by_contra hne
      have h1 := (hall i1).choose_spec
      have h2 := (hall i2).choose_spec
      obtain ⟨j1, hj1⟩ := h1
      obtain ⟨j2, hj2⟩ := h2
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact walkState_no_revisit hm word P hcov hj0 i2.val i1.val hlt (f i1) j1 (f i2) j2 hj1 hj2 heq
      · exact walkState_no_revisit hm word P hcov hj0 i1.val i2.val hgt (f i2) j2 (f i1) j1 hj2 hj1 heq.symm
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  have hex : ∃ k, walkState hm word P j0 k = none := ⟨m, hm_none⟩
  let k0 := Nat.find hex
  have hk0_none : walkState hm word P j0 k0 = none := Nat.find_spec hex
  have hk0_le : k0 ≤ m := Nat.find_min' hex hm_none
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have hk0' : k0 = 0 := by omega
    rw [hk0'] at hk0_none
    simp [walkState] at hk0_none
  have hprev_some : (walkState hm word P j0 (k0 - 1)).isSome := by
    cases hst : walkState hm word P j0 (k0 - 1) with
    | none => exact False.elim (Nat.find_min hex (by omega : k0 - 1 < k0) hst)
    | some _ => rfl
  refine ⟨k0 - 1, by omega, hprev_some, ?_⟩
  have heq : k0 - 1 + 1 = k0 := by omega
  rwa [heq]

noncomputable def walkLen (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) : Nat :=
  (walkState_terminates hm word P hcov hj0).choose

lemma walkLen_spec (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    walkLen hm word P hcov hj0 < m ∧
    (walkState hm word P j0 (walkLen hm word P hcov hj0)).isSome ∧
    walkState hm word P j0 (walkLen hm word P hcov hj0 + 1) = none :=
  (walkState_terminates hm word P hcov hj0).choose_spec

lemma walkState_isSome_iff (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P)
    (k : Nat) :
    (walkState hm word P j0 k).isSome ↔ k ≤ walkLen hm word P hcov hj0 := by
  have hspec := walkLen_spec hm word P hcov hj0
  constructor
  · intro hs
    by_contra hgt
    have hnone := walkState_none_mono hm word P j0 (by omega : walkLen hm word P hcov hj0 + 1 ≤ k) hspec.2.2
    rw [hnone] at hs; simp at hs
  · intro hle
    cases hst : walkState hm word P j0 k with
    | none =>
      have hbad := walkState_none_mono hm word P j0 hle hst
      rw [hbad] at hspec; simp at hspec
    | some _ => rfl

noncomputable def walkVert (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P)
    (k : Nat) (hk : k ≤ walkLen hm word P hcov hj0) : Fin m :=
  (Option.get _ ((walkState_isSome_iff hm word P hcov hj0 k).mpr hk)).1

noncomputable def walkInEdge (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P)
    (k : Nat) (hk : k ≤ walkLen hm word P hcov hj0) : Fin h :=
  (Option.get _ ((walkState_isSome_iff hm word P hcov hj0 k).mpr hk)).2

lemma walkState_eq_vert_edge (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P)
    (k : Nat) (hk : k ≤ walkLen hm word P hcov hj0) :
    walkState hm word P j0 k =
      some (walkVert hm word P hcov hj0 k hk, walkInEdge hm word P hcov hj0 k hk) := by
  dsimp [walkVert, walkInEdge]
  exact (Option.some_get ((walkState_isSome_iff hm word P hcov hj0 k).mpr hk)).symm

noncomputable def mate (hcov : coversP (p := p) hm word P) (j0 : Fin h) : Fin h :=
  if hj0 : j0 ∈ S1 P then
    let L := walkLen hm word P hcov hj0
    otherEdge word P (walkVert hm word P hcov hj0 L (le_refl _))
      (walkInEdge hm word P hcov hj0 L (le_refl _))
  else j0

lemma mate_mem_S1 (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    mate hm word P hcov j0 ∈ S1 P := by
  dsimp [mate]
  simp only [hj0, ↓reduceDIte]
  set L := walkLen hm word P hcov hj0
  have hst := walkState_eq_vert_edge hm word P hcov hj0 L (le_refl _)
  have hinv := walkState_inv hm word P hcov hj0 L _ _ hst
  have hoe := otherEdge_spec hm word P hcov hinv.1
  have hnone : walkState hm word P j0 (L + 1) = none := (walkLen_spec hm word P hcov hj0).2.2
  simp only [walkState] at hnone
  rw [hst] at hnone
  dsimp [walkStep] at hnone
  have hnotS2 : otherEdge word P (walkVert hm word P hcov hj0 L (le_refl _))
      (walkInEdge hm word P hcov hj0 L (le_refl _)) ∉ S2 P := by
    intro hS2
    simp only [hS2, ↓reduceIte] at hnone
    simp at hnone
  rcases inc_mem_S1_or_S2 hm word P hcov hoe.1 with h1 | h2
  · exact h1
  · exact False.elim (hnotS2 h2)

lemma mate_ne_self (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    mate hm word P hcov j0 ≠ j0 := by
  dsimp [mate]
  simp only [hj0, ↓reduceDIte]
  set L := walkLen hm word P hcov hj0
  have hst := walkState_eq_vert_edge hm word P hcov hj0 L (le_refl _)
  have hinv := walkState_inv hm word P hcov hj0 L _ _ hst
  have hoe := otherEdge_spec hm word P hcov hinv.1
  by_cases hL0 : L = 0
  · have hjeq := hinv.2.1 hL0
    intro heq
    exact hoe.2.1 (heq.trans hjeq.symm)
  · intro heq
    have hinc_end : inc word P (walkVert hm word P hcov hj0 L (le_refl _)) j0 := by
      have h1 := hoe.1
      rwa [heq] at h1
    have hlab := (labelOf1_spec hm word P hcov hj0).2 _ hinc_end
    have hst0 : walkState hm word P j0 0 = some (labelOf1 hm word P j0, j0) := rfl
    exact walkState_no_revisit hm word P hcov hj0 L 0 (by omega) _ _ _ _ hst0 hst hlab.symm

lemma walkState_rev (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    let j1 := mate hm word P hcov j0
    let L := walkLen hm word P hcov hj0
    ∀ t (ht : t ≤ L),
      walkState hm word P j1 t =
        some (walkVert hm word P hcov hj0 (L - t) (by omega),
              if h0 : t = 0 then j1
              else walkInEdge hm word P hcov hj0 (L - t + 1) (by omega)) := by
  intro j1 L t
  induction t with
  | zero =>
    intro _
    simp only [walkState, Nat.sub_zero, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
    have hj1S1 : j1 ∈ S1 P := mate_mem_S1 hm word P hcov hj0
    have hstL := walkState_eq_vert_edge hm word P hcov hj0 L (le_refl _)
    have hinvL := walkState_inv hm word P hcov hj0 L _ _ hstL
    have hj1_def : j1 = otherEdge word P (walkVert hm word P hcov hj0 L (le_refl _))
        (walkInEdge hm word P hcov hj0 L (le_refl _)) := by
      dsimp [j1, mate]; simp only [hj0, ↓reduceDIte]; rfl
    have hinc : inc word P (walkVert hm word P hcov hj0 L (le_refl _)) j1 := by
      rw [hj1_def]; exact (otherEdge_spec hm word P hcov hinvL.1).1
    exact ((labelOf1_spec hm word P hcov hj1S1).2 _ hinc).symm
  | succ t ih =>
    intro ht
    have hprev := ih (by omega)
    simp only [walkState, hprev, walkStep]
    have hst_cur := walkState_eq_vert_edge hm word P hcov hj0 (L - t) (by omega)
    have hst_prev := walkState_eq_vert_edge hm word P hcov hj0 (L - (t + 1)) (by omega)
    have hsub : L - (t + 1) + 1 = L - t := by omega
    have hst_cur' : walkState hm word P j0 (L - (t + 1) + 1) =
        some (walkVert hm word P hcov hj0 (L - t) (by omega),
              walkInEdge hm word P hcov hj0 (L - t) (by omega)) := by
      rw [hsub]; exact hst_cur
    have hstep := walkState_prev hm word P hcov hj0 hst_cur'
    obtain ⟨ap, jp, hst_p, he_cur, hS2_cur, hv_cur⟩ := hstep
    rw [hst_prev] at hst_p
    simp only [Option.some.injEq, Prod.mk.injEq] at hst_p
    rcases hst_p with ⟨hap, hjp⟩
    rw [← hap, ← hjp] at he_cur
    rw [← hap] at hv_cur
    have hinv_p := walkState_inv hm word P hcov hj0 (L - (t + 1)) _ _ hst_prev
    have hinv_c := walkState_inv hm word P hcov hj0 (L - t) _ _ hst_cur
    have hoe_p := otherEdge_spec hm word P hcov hinv_p.1
    have hov_c : otherVert word P (walkInEdge hm word P hcov hj0 (L - t) (by omega))
        (walkVert hm word P hcov hj0 (L - t) (by omega)) =
        walkVert hm word P hcov hj0 (L - (t + 1)) (by omega) := by
      rw [hv_cur, otherVert_invol hm word P hcov hS2_cur (he_cur ▸ hoe_p.1)]
    have hnext_edge : otherEdge word P (walkVert hm word P hcov hj0 (L - t) (by omega))
        (if h0 : t = 0 then j1
         else walkInEdge hm word P hcov hj0 (L - t + 1) (by omega)) =
        walkInEdge hm word P hcov hj0 (L - t) (by omega) := by
      split_ifs with ht0
      · subst ht0
        have hj1_def : j1 = otherEdge word P (walkVert hm word P hcov hj0 L (le_refl _))
            (walkInEdge hm word P hcov hj0 L (le_refl _)) := by
          dsimp [j1, mate]; simp only [hj0, ↓reduceDIte]; rfl
        simp only [Nat.sub_zero] at hinv_c ⊢
        rw [hj1_def, otherEdge_invol hm word P hcov hinv_c.1]
      · have hst_nxt := walkState_eq_vert_edge hm word P hcov hj0 (L - t + 1) (by omega)
        obtain ⟨ac, jc, hst_c', he_nxt, _, _⟩ := walkState_prev hm word P hcov hj0 hst_nxt
        rw [hst_cur] at hst_c'
        simp only [Option.some.injEq, Prod.mk.injEq] at hst_c'
        rcases hst_c' with ⟨hac, hjc⟩
        rw [← hac, ← hjc] at he_nxt
        rw [he_nxt, otherEdge_invol hm word P hcov hinv_c.1]
    rw [hnext_edge]
    simp only [hS2_cur, ↓reduceIte, hov_c]
    have hneq0 : t + 1 ≠ 0 := by omega
    simp only [hneq0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and]
    congr 1; omega

lemma mate_invol (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) :
    mate hm word P hcov (mate hm word P hcov j0) = j0 := by
  set j1 := mate hm word P hcov j0
  set L := walkLen hm word P hcov hj0
  have hj1S1 : j1 ∈ S1 P := mate_mem_S1 hm word P hcov hj0
  have hrev := walkState_rev hm word P hcov hj0 L (le_refl L)
  have hst0 := walkState_eq_vert_edge hm word P hcov hj0 0 (Nat.zero_le _)
  have he0 : walkInEdge hm word P hcov hj0 0 (Nat.zero_le _) = j0 := by
    simp only [walkState, Option.some.injEq, Prod.mk.injEq] at hst0
    exact hst0.2.symm
  have hfinal_edge : otherEdge word P (walkVert hm word P hcov hj0 (L - L) (by omega))
      (if h0 : L = 0 then j1
       else walkInEdge hm word P hcov hj0 (L - L + 1) (by omega)) = j0 := by
    split_ifs with hL0
    · have hj1_def : j1 = otherEdge word P (walkVert hm word P hcov hj0 L (le_refl _))
          (walkInEdge hm word P hcov hj0 L (le_refl _)) := by
        dsimp [j1, mate]; simp only [hj0, ↓reduceDIte]; rfl
      have hv_eq : walkVert hm word P hcov hj0 (L - L) (by omega) =
          walkVert hm word P hcov hj0 L (le_refl _) := by congr 1; omega
      have hstL := walkState_eq_vert_edge hm word P hcov hj0 L (le_refl _)
      have hinvL := walkState_inv hm word P hcov hj0 L _ _ hstL
      rw [hv_eq, hj1_def, otherEdge_invol hm word P hcov hinvL.1, hinvL.2.1 hL0]
    · have hst1 := walkState_eq_vert_edge hm word P hcov hj0 1 (by omega)
      obtain ⟨a0, j0', hst0', he1, _, _⟩ := walkState_prev hm word P hcov hj0 hst1
      rw [hst0] at hst0'
      simp only [Option.some.injEq, Prod.mk.injEq] at hst0'
      rcases hst0' with ⟨ha0, hj0'⟩
      rw [← ha0, ← hj0'] at he1
      have hinv0 := walkState_inv hm word P hcov hj0 0 _ _ hst0
      have hv_eq : walkVert hm word P hcov hj0 (L - L) (by omega) =
          walkVert hm word P hcov hj0 0 (Nat.zero_le _) := by congr 1; omega
      have he_eq : walkInEdge hm word P hcov hj0 (L - L + 1) (by omega) =
          walkInEdge hm word P hcov hj0 1 (by omega) := by congr 1; omega
      rw [hv_eq, he_eq, he1, otherEdge_invol hm word P hcov hinv0.1, he0]
  have hnext_none : walkState hm word P j1 (L + 1) = none := by
    simp only [walkState]
    rw [hrev]
    dsimp [walkStep]
    rw [hfinal_edge]
    have hnotS2 : j0 ∉ S2 P := by
      intro hS2
      have hc1 := (Finset.mem_filter.mp hj0).2
      have hc2 := (Finset.mem_filter.mp hS2).2
      omega
    simp only [hnotS2, ↓reduceIte]
  have hL1 : walkLen hm word P hcov hj1S1 = L := by
    have hspec1 := walkLen_spec hm word P hcov hj1S1
    have hle : L ≤ walkLen hm word P hcov hj1S1 :=
      (walkState_isSome_iff hm word P hcov hj1S1 L).mp (by rw [hrev]; rfl)
    have hge : walkLen hm word P hcov hj1S1 ≤ L := by
      by_contra hgt
      have hbad := walkState_none_mono hm word P j1 (by omega : L + 1 ≤ walkLen hm word P hcov hj1S1) hnext_none
      rw [hbad] at hspec1; simp at hspec1
    omega
  dsimp [mate]
  simp only [hj1S1, ↓reduceDIte]
  have hstL1 := walkState_eq_vert_edge hm word P hcov hj1S1 L (by omega)
  rw [hrev] at hstL1
  simp only [Option.some.injEq, Prod.mk.injEq] at hstL1
  have hv_eq : walkVert hm word P hcov hj1S1 (walkLen hm word P hcov hj1S1) (le_refl _) =
      walkVert hm word P hcov hj1S1 L (by omega) := by congr 1
  have he_eq : walkInEdge hm word P hcov hj1S1 (walkLen hm word P hcov hj1S1) (le_refl _) =
      walkInEdge hm word P hcov hj1S1 L (by omega) := by congr 1
  rw [hv_eq, he_eq, ← hstL1.1, ← hstL1.2]
  exact hfinal_edge

def onWalk (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) (a : Fin m) : Prop :=
  ∃ k, ∃ hk : k ≤ walkLen hm word P hcov hj0,
    walkVert hm word P hcov hj0 k hk = a

lemma onWalk_mate (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P) (a : Fin m) :
    onWalk hm word P hcov (mate_mem_S1 hm word P hcov hj0) a ↔
      onWalk hm word P hcov hj0 a := by
  have himp : ∀ {u : Fin h} (hu : u ∈ S1 P),
      onWalk hm word P hcov hu a →
      onWalk hm word P hcov (mate_mem_S1 hm word P hcov hu) a := by
    intro u hu ⟨k, hk, hvk⟩
    set L := walkLen hm word P hcov hu
    have hrev := walkState_rev hm word P hcov hu (L - k) (by omega)
    have hmS1 := mate_mem_S1 hm word P hcov hu
    have hle : L - k ≤ walkLen hm word P hcov hmS1 :=
      (walkState_isSome_iff hm word P hcov hmS1 (L - k)).mp (by rw [hrev]; rfl)
    refine ⟨L - k, hle, ?_⟩
    have hst := walkState_eq_vert_edge hm word P hcov hmS1 (L - k) hle
    rw [hrev] at hst
    simp only [Option.some.injEq, Prod.mk.injEq] at hst
    have hsub : L - (L - k) = k := by omega
    have hv_eq : walkVert hm word P hcov hu (L - (L - k)) (by omega) =
        walkVert hm word P hcov hu k hk := by congr 1
    rw [← hst.1, hv_eq, hvk]
  constructor
  · intro h
    have h2 := himp (mate_mem_S1 hm word P hcov hj0) h
    have heq := mate_invol hm word P hcov hj0
    rcases h2 with ⟨k, hk, hvk⟩
    have hk' : k ≤ walkLen hm word P hcov hj0 := by
      have hs := (walkState_isSome_iff hm word P hcov (mate_mem_S1 hm word P hcov (mate_mem_S1 hm word P hcov hj0)) k).mpr hk
      rw [heq] at hs
      exact (walkState_isSome_iff hm word P hcov hj0 k).mp hs
    refine ⟨k, hk', ?_⟩
    have hst1 := walkState_eq_vert_edge hm word P hcov _ k hk
    have hst2 := walkState_eq_vert_edge hm word P hcov hj0 k hk'
    have hws : walkState hm word P (mate hm word P hcov (mate hm word P hcov j0)) k =
        walkState hm word P j0 k := congrArg (fun u => walkState hm word P u k) heq
    rw [hws, hst2] at hst1
    simp only [Option.some.injEq, Prod.mk.injEq] at hst1
    rw [hst1.1, hvk]
  · exact himp hj0

lemma onWalk_closed (hcov : coversP (p := p) hm word P) {j0 : Fin h} (hj0 : j0 ∈ S1 P)
    {a b : Fin m} {j : Fin h} (ha : onWalk hm word P hcov hj0 a)
    (hjS2 : j ∈ S2 P) (hinca : inc word P a j) (hincb : inc word P b j) :
    onWalk hm word P hcov hj0 b := by
  by_cases hab : b = a
  · rwa [hab]
  · obtain ⟨k, hk, rfl⟩ := ha
    have hst := walkState_eq_vert_edge hm word P hcov hj0 k hk
    have hinv := walkState_inv hm word P hcov hj0 k _ _ hst
    have hb_eq : b = otherVert word P j (walkVert hm word P hcov hj0 k hk) :=
      (otherVert_spec hm word P hcov hjS2 hinca).2.2 b hincb hab
    by_cases hj_eq : j = walkInEdge hm word P hcov hj0 k hk
    · have hkpos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        have hj_j0 := hinv.2.1 hk0
        rw [hj_eq, hj_j0] at hjS2
        have hc1 := (Finset.mem_filter.mp hj0).2
        have hc2 := (Finset.mem_filter.mp hjS2).2
        omega
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨ap, jp, hprev, he_k, hS2_k, hv_k⟩ := walkState_prev hm word P hcov hj0 hst
      have hst_p := walkState_eq_vert_edge hm word P hcov hj0 k' (by omega)
      rw [hst_p] at hprev
      simp only [Option.some.injEq, Prod.mk.injEq] at hprev
      rcases hprev with ⟨hap, hjp⟩
      rw [← hap, ← hjp] at he_k hv_k
      have hinv_p := walkState_inv hm word P hcov hj0 k' _ _ hst_p
      have hoe_p := otherEdge_spec hm word P hcov hinv_p.1
      refine ⟨k', by omega, ?_⟩
      rw [hb_eq, hj_eq, hv_k, otherVert_invol hm word P hcov hS2_k (he_k ▸ hoe_p.1)]
    · have hj_out : j = otherEdge word P (walkVert hm word P hcov hj0 k hk)
          (walkInEdge hm word P hcov hj0 k hk) :=
        (otherEdge_spec hm word P hcov hinv.1).2.2 j hinca hj_eq
      have hst_next : walkState hm word P j0 (k + 1) =
          some (otherVert word P j (walkVert hm word P hcov hj0 k hk), j) := by
        simp only [walkState, hst, walkStep, ← hj_out, hjS2, ↓reduceIte]
      have hk1 : k + 1 ≤ walkLen hm word P hcov hj0 :=
        (walkState_isSome_iff hm word P hcov hj0 (k + 1)).mp (by rw [hst_next]; rfl)
      refine ⟨k + 1, hk1, ?_⟩
      have hst1 := walkState_eq_vert_edge hm word P hcov hj0 (k + 1) hk1
      rw [hst_next] at hst1
      simp only [Option.some.injEq, Prod.mk.injEq] at hst1
      rw [← hst1.1, hb_eq]

lemma onWalk_share_implies_eq_or_mate (hcov : coversP (p := p) hm word P)
    {j0 j1 : Fin h} (hj0 : j0 ∈ S1 P) (hj1 : j1 ∈ S1 P)
    {a : Fin m} (h0 : onWalk hm word P hcov hj0 a)
    (h1 : onWalk hm word P hcov hj1 a) :
    j1 = j0 ∨ j1 = mate hm word P hcov j0 := by
  have h1_all : ∀ k (hk : k ≤ walkLen hm word P hcov hj1),
      onWalk hm word P hcov hj0 (walkVert hm word P hcov hj1 k hk) →
      onWalk hm word P hcov hj0 (walkVert hm word P hcov hj1 0 (Nat.zero_le _)) := by
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih =>
      intro hk hcur
      have hst := walkState_eq_vert_edge hm word P hcov hj1 (k + 1) hk
      obtain ⟨ap, jp, hprev, he_k, hS2_k, hv_k⟩ := walkState_prev hm word P hcov hj1 hst
      have hst_p := walkState_eq_vert_edge hm word P hcov hj1 k (by omega)
      rw [hst_p] at hprev
      simp only [Option.some.injEq, Prod.mk.injEq] at hprev
      rcases hprev with ⟨hap, hjp⟩
      rw [← hap, ← hjp] at he_k hv_k
      have hinv_p := walkState_inv hm word P hcov hj1 k _ _ hst_p
      have hinv_c := walkState_inv hm word P hcov hj1 (k + 1) _ _ hst
      have hoe_p := otherEdge_spec hm word P hcov hinv_p.1
      have hon_p := onWalk_closed hm word P hcov hj0 hcur hS2_k hinv_c.1 (he_k ▸ hoe_p.1)
      exact ih (by omega) hon_p
  obtain ⟨k1, hk1, hvk1⟩ := h1
  have hstart : onWalk hm word P hcov hj0 (walkVert hm word P hcov hj1 0 (Nat.zero_le _)) :=
    h1_all k1 hk1 (by rwa [hvk1])
  have hst10 := walkState_eq_vert_edge hm word P hcov hj1 0 (Nat.zero_le _)
  have hinc1 : inc word P (walkVert hm word P hcov hj1 0 (Nat.zero_le _)) j1 := by
    have h1 := (walkState_inv hm word P hcov hj1 0 _ _ hst10).1
    have hjeq := (walkState_inv hm word P hcov hj1 0 _ _ hst10).2.1 rfl
    rwa [hjeq] at h1
  obtain ⟨k0, hk0, hvk0⟩ := hstart
  rw [← hvk0] at hinc1
  have hst0 := walkState_eq_vert_edge hm word P hcov hj0 k0 hk0
  have hinv0 := walkState_inv hm word P hcov hj0 k0 _ _ hst0
  by_cases hj1_in : j1 = walkInEdge hm word P hcov hj0 k0 hk0
  · left
    by_cases hk00 : k0 = 0
    · rw [hj1_in, hinv0.2.1 hk00]
    · have hS2 := hinv0.2.2 (by omega)
      rw [← hj1_in] at hS2
      have hc1 := (Finset.mem_filter.mp hj1).2
      have hc2 := (Finset.mem_filter.mp hS2).2
      omega
  · right
    have hj1_out : j1 = otherEdge word P (walkVert hm word P hcov hj0 k0 hk0)
        (walkInEdge hm word P hcov hj0 k0 hk0) :=
      (otherEdge_spec hm word P hcov hinv0.1).2.2 j1 hinc1 hj1_in
    have hnone_k0 : walkState hm word P j0 (k0 + 1) = none := by
      simp only [walkState, hst0, walkStep, ← hj1_out]
      have hnotS2 : j1 ∉ S2 P := by
        intro hS2
        have hc1 := (Finset.mem_filter.mp hj1).2
        have hc2 := (Finset.mem_filter.mp hS2).2
        omega
      simp only [hnotS2, ↓reduceIte]
    have hk0_eq : k0 = walkLen hm word P hcov hj0 := by
      by_contra hne
      have hlt : k0 + 1 ≤ walkLen hm word P hcov hj0 := by omega
      have hs := (walkState_isSome_iff hm word P hcov hj0 (k0 + 1)).mpr hlt
      rw [hnone_k0] at hs; simp at hs
    dsimp [mate]
    simp only [hj0, ↓reduceDIte]
    have hv_eq : walkVert hm word P hcov hj0 k0 hk0 =
        walkVert hm word P hcov hj0 (walkLen hm word P hcov hj0) (le_refl _) := by
      subst hk0_eq; rfl
    have he_eq : walkInEdge hm word P hcov hj0 k0 hk0 =
        walkInEdge hm word P hcov hj0 (walkLen hm word P hcov hj0) (le_refl _) := by
      subst hk0_eq; rfl
    rw [hj1_out, hv_eq, he_eq]

lemma exists_onWalk (hcov : coversP (p := p) hm word P) (a : Fin m) :
    ∃ j0, ∃ hj0 : j0 ∈ S1 P, onWalk hm word P hcov hj0 a := by
  by_contra hnone
  let T : Finset (Fin m) := Finset.univ.filter (fun b =>
    ¬ ∃ j0, ∃ hj0 : j0 ∈ S1 P, onWalk hm word P hcov hj0 b)
  have hTne : T.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnone⟩⟩
  have hcut := hcov.2.2.2 T hTne
  have hemp : Finset.univ.filter (fun j => ((P j).filter (fun x => word x ∈ T)).card % 2 = 1) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hodd
    have hst := coversP_structure hm word P hcov
    rcases hst.2.1 j with hc0 | hc1 | hc2
    · have he : P j = ∅ := Finset.card_eq_zero.mp hc0
      simp [he] at hodd
    · have hjS1 : j ∈ S1 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      rw [hx] at hodd
      have hwxT : word x ∈ T := by
        by_contra hnot
        rw [Finset.filter_singleton] at hodd
        simp only [hnot, ↓reduceIte, Finset.card_empty] at hodd
        omega
      have hnot_on := (Finset.mem_filter.mp hwxT).2
      apply hnot_on
      refine ⟨j, hjS1, 0, Nat.zero_le _, ?_⟩
      have hst0 := walkState_eq_vert_edge hm word P hcov hjS1 0 (Nat.zero_le _)
      simp only [walkState, Option.some.injEq, Prod.mk.injEq] at hst0
      have hincx : inc word P (word x) j := by
        dsimp [inc]; rw [hx, Finset.filter_singleton]; simp
      rw [← hst0.1]
      exact ((labelOf1_spec hm word P hcov hjS1).2 _ hincx).symm
    · have hjS2 : j ∈ S2 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
      rcases hcov.1 j with h1 | ⟨x, hx⟩
      · omega
      · rw [hx] at hodd
        have hne_s := succ2m_ne_self hm x
        have hwx_ne : word x ≠ word (succ2m hm x) := by
          intro heq
          have h2 := hst.2.2.2.2.1 j hjS2
          have hsub : Finset.univ.filter (fun b => inc word P b j) ⊆ {word x} := by
            intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              inc, hx] at hb ⊢
            by_contra hnb
            have hemp' : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z = b) = ∅ := by
              ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨rfl | rfl, rfl⟩
              · exact hnb rfl
              · exact hnb heq.symm
            rw [hemp', Finset.card_empty] at hb; omega
          have hle := Finset.card_le_card hsub
          rw [h2, Finset.card_singleton] at hle; omega
        have hinc_x : inc word P (word x) j := by
          dsimp [inc]; rw [hx]
          have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z = word x) = {x} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hw⟩ => by rcases h with rfl | rfl; rfl; exact False.elim (hwx_ne hw.symm),
              fun h => ⟨Or.inl h, h ▸ rfl⟩⟩
          rw [hf, Finset.card_singleton]
        have hinc_sx : inc word P (word (succ2m hm x)) j := by
          dsimp [inc]; rw [hx]
          have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z = word (succ2m hm x)) = {succ2m hm x} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hw⟩ => by rcases h with rfl | rfl; exact False.elim (hwx_ne hw); rfl,
              fun h => ⟨Or.inr h, h ▸ rfl⟩⟩
          rw [hf, Finset.card_singleton]
        by_cases h1 : word x ∈ T <;> by_cases h2 : word (succ2m hm x) ∈ T
        · have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z ∈ T) = {x, succ2m hm x} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
          rw [hf, Finset.card_pair hne_s.symm] at hodd; omega
        · have hnot2 := (Finset.mem_filter.mp h1).2
          have hex2 : ∃ j0, ∃ hj0 : j0 ∈ S1 P, onWalk hm word P hcov hj0 (word (succ2m hm x)) := by
            by_contra hn; exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          obtain ⟨j0, hj0, hon2⟩ := hex2
          exact hnot2 ⟨j0, hj0, onWalk_closed hm word P hcov hj0 hon2 hjS2 hinc_sx hinc_x⟩
        · have hnot1 := (Finset.mem_filter.mp h2).2
          have hex1 : ∃ j0, ∃ hj0 : j0 ∈ S1 P, onWalk hm word P hcov hj0 (word x) := by
            by_contra hn; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          obtain ⟨j0, hj0, hon1⟩ := hex1
          exact hnot1 ⟨j0, hj0, onWalk_closed hm word P hcov hj0 hon1 hjS2 hinc_x hinc_sx⟩
        · have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z ∈ T) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
              Finset.notMem_empty, iff_false]
            rintro ⟨rfl | rfl, hT⟩ <;> contradiction
          rw [hf, Finset.card_empty] at hodd; omega
  rw [hemp, Finset.card_empty] at hcut
  omega

end WalkAnalysis

def linksP (m : Nat) : Finset (Fin m × Fin m) :=
  (Finset.univ : Finset (Fin m × Fin m)).filter (fun e => e.2.val = e.1.val + 1)

lemma card_linksP (m : Nat) (hm : 0 < m) : (linksP m).card = m - 1 := by
  let f : Fin (m - 1) → Fin m × Fin m :=
    fun i => (⟨i.val, by have := i.isLt; omega⟩, ⟨i.val + 1, by have := i.isLt; omega⟩)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h1 := congrArg (fun p => p.1.val) hab
    dsimp [f] at h1
    exact Fin.ext h1
  have himg : linksP m = (Finset.univ : Finset (Fin (m - 1))).image f := by
    ext e
    simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro he
      refine ⟨⟨e.1.val, by have := e.2.isLt; omega⟩, ?_⟩
      ext <;> simp [f, he]
    · rintro ⟨i, rfl⟩
      simp [f]
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

def multP {m : Nat} (hm : 0 < m) (word : Fin (2 * m) → Fin m) (a b : Fin m) : Nat :=
  (Finset.univ.filter (fun x : Fin (2 * m) =>
    (word x = a ∧ word (succ2m hm x) = b) ∨ (word x = b ∧ word (succ2m hm x) = a))).card

def endsOf {m : Nat} (hm : 0 < m) (C : Finset (Fin m × Fin m)) : Finset (Fin m) :=
  insert ⟨m - 1, by omega⟩ (C.image Prod.fst)

lemma card_endsOf {m p : Nat} (hm : 0 < m) (hp : 0 < p) (_hpm : p ≤ m)
    {C : Finset (Fin m × Fin m)} (hC : C ∈ (linksP m).powersetCard (p - 1)) :
    (endsOf hm C).card = p := by
  rw [Finset.mem_powersetCard] at hC
  have hnotmem : (⟨m - 1, by omega⟩ : Fin m) ∉ C.image Prod.fst := by
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨e, heC, he1⟩ := hmem
    have hel := hC.1 heC
    simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel
    have hv := congrArg Fin.val he1
    dsimp at hv
    have h2 := e.2.isLt
    omega
  have hinj : Set.InjOn Prod.fst (C : Set (Fin m × Fin m)) := by
    intro e1 he1 e2 he2 heq
    have hl1 := hC.1 he1
    have hl2 := hC.1 he2
    simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hl1 hl2
    apply Prod.ext heq
    apply Fin.ext
    rw [hl1, hl2, heq]
  dsimp [endsOf]
  rw [Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj, hC.2]
  omega

noncomputable def endR {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (r : Fin p) : Fin m :=
  (endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2) r

noncomputable def startL {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (r : Fin p) : Fin m :=
  if hr : r.val = 0 then ⟨0, hm⟩
  else ⟨(endR hm hp hpm C ⟨r.val - 1, by omega⟩).val + 1, by
    have hlt : endR hm hp hpm C ⟨r.val - 1, by omega⟩ < endR hm hp hpm C r :=
      ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)).strictMono (by
        change r.val - 1 < r.val; omega)
    have hrlt := (endR hm hp hpm C r).isLt
    change (endR hm hp hpm C ⟨r.val - 1, by omega⟩).val < (endR hm hp hpm C r).val at hlt
    omega⟩

lemma startL_le_endR {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (r : Fin p) :
    (startL hm hp hpm C r).val ≤ (endR hm hp hpm C r).val := by
  dsimp [startL]
  split_ifs with hr
  · dsimp; omega
  · have hlt : endR hm hp hpm C ⟨r.val - 1, by omega⟩ < endR hm hp hpm C r :=
      ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)).strictMono (by
        change r.val - 1 < r.val; omega)
    change (endR hm hp hpm C ⟨r.val - 1, by omega⟩).val < (endR hm hp hpm C r).val at hlt
    dsimp; omega

lemma endR_last {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) :
    endR hm hp hpm C ⟨p - 1, by omega⟩ = ⟨m - 1, by omega⟩ := by
  have hmem : (⟨m - 1, by omega⟩ : Fin m) ∈ endsOf hm C.1 := by
    dsimp [endsOf]; simp
  have hrange := Finset.range_orderEmbOfFin (endsOf hm C.1) (card_endsOf hm hp hpm C.2)
  have hmemR : (⟨m - 1, by omega⟩ : Fin m) ∈ Set.range ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)) := by
    rw [hrange]; exact hmem
  obtain ⟨r, hr⟩ := hmemR
  have hle : endR hm hp hpm C r ≤ endR hm hp hpm C ⟨p - 1, by omega⟩ :=
    ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)).monotone (by
      change r.val ≤ p - 1; have := r.isLt; omega)
  dsimp [endR] at hle
  rw [hr] at hle
  apply Fin.ext
  have hlt := (endR hm hp hpm C ⟨p - 1, by omega⟩).isLt
  change m - 1 ≤ (endR hm hp hpm C ⟨p - 1, by omega⟩).val at hle
  dsimp [endR] at hlt hle ⊢
  omega

lemma mem_C_iff_exists_endR {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (e : Fin m × Fin m)
    (hel : e ∈ linksP m) :
    e ∈ C.1 ↔ ∃ r : Fin p, e.1 = endR hm hp hpm C r := by
  have hsub := (Finset.mem_powersetCard.mp C.2).1
  have hrange := Finset.range_orderEmbOfFin (endsOf hm C.1) (card_endsOf hm hp hpm C.2)
  have h1lt : e.1.val < m - 1 := by
    simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel
    have := e.2.isLt; omega
  constructor
  · intro heC
    have hmem : e.1 ∈ endsOf hm C.1 := by
      dsimp [endsOf]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ heC)
    have hmemR : e.1 ∈ Set.range ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)) := by
      rw [hrange]; exact hmem
    obtain ⟨r, hr⟩ := hmemR
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩
    have hmem : e.1 ∈ endsOf hm C.1 := by
      rw [hr]
      have : endR hm hp hpm C r ∈ Set.range ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)) := ⟨r, rfl⟩
      rwa [hrange] at this
    dsimp [endsOf] at hmem
    rw [Finset.mem_insert] at hmem
    rcases hmem with hlast | himg
    · have hv := congrArg Fin.val hlast
      dsimp at hv
      omega
    · rw [Finset.mem_image] at himg
      obtain ⟨e', he'C, he'1⟩ := himg
      have hl' := hsub he'C
      simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel hl'
      have heq : e = e' := by
        apply Prod.ext he'1.symm
        apply Fin.ext
        rw [hel, hl', he'1]
      rwa [heq]

lemma interval_partition {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (i : Fin m) :
    ∃! r : Fin p, (startL hm hp hpm C r).val ≤ i.val ∧ i.val ≤ (endR hm hp hpm C r).val := by
  have hex : ∃ r : Fin p, i.val ≤ (endR hm hp hpm C r).val := by
    refine ⟨⟨p - 1, by omega⟩, ?_⟩
    rw [endR_last hm hp hpm C]
    dsimp; have := i.isLt; omega
  let S := Finset.univ.filter (fun r : Fin p => i.val ≤ (endR hm hp hpm C r).val)
  have hSne : S.Nonempty := by
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  let r0 := S.min' hSne
  have hr0_mem : r0 ∈ S := Finset.min'_mem S hSne
  have hr0_ge : i.val ≤ (endR hm hp hpm C r0).val := (Finset.mem_filter.mp hr0_mem).2
  have hr0_le : (startL hm hp hpm C r0).val ≤ i.val := by
    dsimp [startL]
    split_ifs with h0
    · dsimp; omega
    · by_contra hlt
      dsimp at hlt
      have hle' : i.val ≤ (endR hm hp hpm C ⟨r0.val - 1, by omega⟩).val := by omega
      have hmem' : (⟨r0.val - 1, by omega⟩ : Fin p) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩
      have hmin := Finset.min'_le S ⟨r0.val - 1, by omega⟩ hmem'
      change r0.val ≤ r0.val - 1 at hmin
      omega
  refine ⟨r0, ⟨hr0_le, hr0_ge⟩, ?_⟩
  intro r hr
  by_contra hne
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hle : r.val ≤ r0.val - 1 := by omega
    have hmono : (endR hm hp hpm C r).val ≤ (endR hm hp hpm C ⟨r0.val - 1, by omega⟩).val :=
      ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)).monotone hle
    have h0 : r0.val ≠ 0 := by omega
    dsimp [startL] at hr0_le
    simp only [h0, ↓reduceDIte] at hr0_le
    omega
  · have hle : r0.val ≤ r.val - 1 := by omega
    have hmono : (endR hm hp hpm C r0).val ≤ (endR hm hp hpm C ⟨r.val - 1, by omega⟩).val :=
      ((endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2)).monotone hle
    have h0 : r.val ≠ 0 := by omega
    have hst := hr.1
    dsimp [startL] at hst
    simp only [h0, ↓reduceDIte] at hst
    omega

lemma link_mem_sdiff {m p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (C : {C // C ∈ (linksP m).powersetCard (p - 1)}) (r : Fin p)
    (k : Nat) (hk1 : (startL hm hp hpm C r).val ≤ k) (hk2 : k < (endR hm hp hpm C r).val) :
    ((⟨k, lt_trans hk2 (endR hm hp hpm C r).isLt⟩,
      ⟨k + 1, by have := (endR hm hp hpm C r).isLt; omega⟩) : Fin m × Fin m) ∈ linksP m \ C.1 := by
  have hRr_lt := (endR hm hp hpm C r).isLt
  have hel : ((⟨k, lt_trans hk2 hRr_lt⟩, ⟨k + 1, by omega⟩) : Fin m × Fin m) ∈ linksP m := by
    simp [linksP]
  rw [Finset.mem_sdiff]
  refine ⟨hel, ?_⟩
  intro heC
  rw [mem_C_iff_exists_endR hm hp hpm C _ hel] at heC
  obtain ⟨r', hr'⟩ := heC
  have hv : k = (endR hm hp hpm C r').val := congrArg Fin.val hr'
  obtain ⟨r0, _, huniq⟩ := interval_partition hm hp hpm C ⟨k, lt_trans hk2 hRr_lt⟩
  have hr1 : r = r0 := huniq r ⟨hk1, by dsimp; omega⟩
  have hr2 : r' = r0 := huniq r' ⟨by have := startL_le_endR hm hp hpm C r'; dsimp; omega, by dsimp; omega⟩
  have hrr' : r = r' := hr1.trans hr2.symm
  rw [← hrr'] at hv
  omega

abbrev EdgeSite (m : Nat) (hm : 0 < m) (word : Fin (2 * m) → Fin m)
    (σ : Equiv.Perm (Fin m)) (C : Finset (Fin m × Fin m)) :=
  (e : {e // e ∈ linksP m \ C}) →
    {x : Fin (2 * m) //
      (word x = σ e.1.1 ∧ word (succ2m hm x) = σ e.1.2) ∨
      (word x = σ e.1.2 ∧ word (succ2m hm x) = σ e.1.1)}

abbrev SlotMap (m h p : Nat) (C : Finset (Fin m × Fin m)) :=
  ({e // e ∈ linksP m \ C} ⊕ (Fin p × Fin 2)) ↪ Fin h

abbrev Tuple (m h p : Nat) (hm : 0 < m) (word : Fin (2 * m) → Fin m) :=
  Σ (σ : Equiv.Perm (Fin m)) (C : {C // C ∈ (linksP m).powersetCard (p - 1)}),
    EdgeSite m hm word σ C.1 × (Fin p → Fin 2 × Fin 2) × SlotMap m h p C.1

lemma card_Tuple (m h p : Nat) (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m) :
    Fintype.card (Tuple m h p hm word) =
      h.descFactorial (m + p) * 4 ^ p *
        ∑ σ : Equiv.Perm (Fin m), ∑ C ∈ (linksP m).powersetCard (p - 1),
          ∏ e ∈ linksP m \ C, multP hm word (σ e.1) (σ e.2) := by
  dsimp [Tuple]
  rw [Fintype.card_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.card_sigma, Finset.mul_sum]
  have hcoe : (∑ C : {C // C ∈ (linksP m).powersetCard (p - 1)},
      h.descFactorial (m + p) * 4 ^ p * ∏ e ∈ linksP m \ C.1, multP hm word (σ e.1) (σ e.2)) =
      ∑ C ∈ (linksP m).powersetCard (p - 1),
        h.descFactorial (m + p) * 4 ^ p * ∏ e ∈ linksP m \ C, multP hm word (σ e.1) (σ e.2) := by
    convert Finset.sum_coe_sort ((linksP m).powersetCard (p - 1))
      (fun C => h.descFactorial (m + p) * 4 ^ p * ∏ e ∈ linksP m \ C, multP hm word (σ e.1) (σ e.2))
  rw [← hcoe]
  apply Fintype.sum_congr
  intro C
  rw [Fintype.card_prod, Fintype.card_prod]
  have hE : Fintype.card (EdgeSite m hm word σ C.1) =
      ∏ e ∈ linksP m \ C.1, multP hm word (σ e.1) (σ e.2) := by
    dsimp [EdgeSite]
    rw [Fintype.card_pi]
    have hprod_coe : (∏ e : {e // e ∈ linksP m \ C.1}, multP hm word (σ e.1.1) (σ e.1.2)) =
        ∏ e ∈ linksP m \ C.1, multP hm word (σ e.1) (σ e.2) := by
      convert Finset.prod_coe_sort (linksP m \ C.1) (fun e => multP hm word (σ e.1) (σ e.2))
    rw [← hprod_coe]
    apply Fintype.prod_congr
    intro e
    dsimp [multP]
    rw [Fintype.card_subtype]
  have hSp : Fintype.card (Fin p → Fin 2 × Fin 2) = 4 ^ p := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hSl : Fintype.card (SlotMap m h p C.1) = h.descFactorial (m + p) := by
    dsimp [SlotMap]
    rw [Fintype.card_embedding_eq, Fintype.card_sum, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    have hsub := (Finset.mem_powersetCard.mp C.2).1
    have hCc := (Finset.mem_powersetCard.mp C.2).2
    have hsdiff : (linksP m \ C.1).card = m - p := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [card_linksP m hm, hCc] at h1
      omega
    rw [hsdiff]
    have hsum : m - p + p * 2 = m + p := by omega
    rw [hsum]
  rw [hE, hSp, hSl]
  ring

noncomputable def toCover {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) (j : Fin h) : Finset (Fin (2 * m)) :=
  let σ := τ.1
  let C := τ.2.1
  let edgeSite := τ.2.2.1
  let spokeSite := τ.2.2.2.1
  let slots := τ.2.2.2.2
  if h1 : ∃ e : {e // e ∈ linksP m \ C.1}, slots (Sum.inl e) = j then
    let x := (edgeSite h1.choose).1
    {x, succ2m hm x}
  else if h2 : ∃ rs : Fin p × Fin 2, slots (Sum.inr rs) = j then
    let rs := h2.choose
    if rs.2.val = 0 then
      {pickSite word hword (σ (startL hm hp hpm C rs.1)) (spokeSite rs.1).1}
    else
      {pickSite word hword (σ (endR hm hp hpm C rs.1)) (spokeSite rs.1).2}
  else ∅

lemma toCover_inl {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) (e : {e // e ∈ linksP m \ τ.2.1.1}) :
    toCover hm hp hpm word hword τ (τ.2.2.2.2 (Sum.inl e)) =
      {(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} := by
  dsimp [toCover]
  have h1 : ∃ e' : {e // e ∈ linksP m \ τ.2.1.1}, τ.2.2.2.2 (Sum.inl e') = τ.2.2.2.2 (Sum.inl e) := ⟨e, rfl⟩
  simp only [h1, ↓reduceDIte]
  have heq : h1.choose = e := Sum.inl.inj (τ.2.2.2.2.injective h1.choose_spec)
  rw [heq]

lemma toCover_inr0 {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) (r : Fin p) :
    toCover hm hp hpm word hword τ (τ.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩))) =
      {pickSite word hword (τ.1 (startL hm hp hpm τ.2.1 r)) (τ.2.2.2.1 r).1} := by
  dsimp [toCover]
  have hnot1 : ¬ ∃ e' : {e // e ∈ linksP m \ τ.2.1.1},
      τ.2.2.2.2 (Sum.inl e') = τ.2.2.2.2 (Sum.inr (r, 0)) := by
    rintro ⟨e', he'⟩
    have := τ.2.2.2.2.injective he'
    simp at this
  have h2 : ∃ rs : Fin p × Fin 2,
      τ.2.2.2.2 (Sum.inr rs) = τ.2.2.2.2 (Sum.inr (r, 0)) := ⟨(r, 0), rfl⟩
  simp only [hnot1, h2, ↓reduceDIte]
  have heq : h2.choose = (r, 0) := Sum.inr.inj (τ.2.2.2.2.injective h2.choose_spec)
  rw [heq]
  simp

lemma toCover_inr1 {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) (r : Fin p) :
    toCover hm hp hpm word hword τ (τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩))) =
      {pickSite word hword (τ.1 (endR hm hp hpm τ.2.1 r)) (τ.2.2.2.1 r).2} := by
  dsimp [toCover]
  have hnot1 : ¬ ∃ e' : {e // e ∈ linksP m \ τ.2.1.1},
      τ.2.2.2.2 (Sum.inl e') = τ.2.2.2.2 (Sum.inr (r, 1)) := by
    rintro ⟨e', he'⟩
    have := τ.2.2.2.2.injective he'
    simp at this
  have h2 : ∃ rs : Fin p × Fin 2,
      τ.2.2.2.2 (Sum.inr rs) = τ.2.2.2.2 (Sum.inr (r, 1)) := ⟨(r, 1), rfl⟩
  simp only [hnot1, h2, ↓reduceDIte]
  have heq : h2.choose = (r, 1) := Sum.inr.inj (τ.2.2.2.2.injective h2.choose_spec)
  rw [heq]
  simp

lemma toCover_coversP {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) :
    coversP (p := p) hm word (toCover hm hp hpm word hword τ) := by
  set σ := τ.1
  set C := τ.2.1
  set edgeSite := τ.2.2.1
  set spokeSite := τ.2.2.2.1
  set slots := τ.2.2.2.2
  set P := toCover hm hp hpm word hword τ
  have hS1_eq : S1 P = (Finset.univ : Finset (Fin p × Fin 2)).image (fun rs => slots (Sum.inr rs)) := by
    ext j
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      dsimp [P, toCover] at hj
      split_ifs at hj with h1 h2
      · rw [Finset.card_pair (succ2m_ne_self hm _).symm] at hj; omega
      · exact h2
      · exact h2
      · simp at hj
    · rintro ⟨⟨r, side⟩, rfl⟩
      have hside := side.isLt
      by_cases hs0 : side.val = 0
      · have heq : side = ⟨0, by omega⟩ := Fin.ext hs0
        rw [heq]
        show (toCover hm hp hpm word hword τ (slots (Sum.inr (r, ⟨0, by omega⟩)))).card = 1
        rw [toCover_inr0, Finset.card_singleton]
      · have heq : side = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        show (toCover hm hp hpm word hword τ (slots (Sum.inr (r, ⟨1, by omega⟩)))).card = 1
        rw [toCover_inr1, Finset.card_singleton]
  have hS2_eq : S2 P = (Finset.univ : Finset {e // e ∈ linksP m \ C.1}).image (fun e => slots (Sum.inl e)) := by
    ext j
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      dsimp [P, toCover] at hj
      split_ifs at hj with h1 h2
      · exact h1
      · simp at hj
      · simp at hj
      · simp at hj
    · rintro ⟨e, rfl⟩
      show (toCover hm hp hpm word hword τ (slots (Sum.inl e))).card = 2
      rw [toCover_inl, Finset.card_pair (succ2m_ne_self hm _).symm]
  have hS1_card : (S1 P).card = 2 * p := by
    rw [hS1_eq, Finset.card_image_of_injective]
    · simp [Nat.mul_comm]
    · intro a b hab; exact Sum.inr.inj (slots.injective hab)
  have hS2_card : (S2 P).card = m - p := by
    rw [hS2_eq, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Fintype.card_coe]
      have hsub := (Finset.mem_powersetCard.mp C.2).1
      have hCc := (Finset.mem_powersetCard.mp C.2).2
      have h1 := Finset.card_sdiff_add_card_eq_card hsub
      rw [card_linksP m hm, hCc] at h1
      change (linksP m \ C.1).card = m - p
      omega
    · intro a b hab; exact Sum.inl.inj (slots.injective hab)
  refine ⟨?_, ?_, hS1_card, ?_⟩
  · intro j
    dsimp [P, toCover]
    split_ifs with h1 h2
    · right; exact ⟨(edgeSite h1.choose).1, rfl⟩
    · left; simp
    · left; simp
    · left; simp
  · have hpart : ∑ j : Fin h, (P j).card = (S1 P).card + 2 * (S2 P).card := by
      have h1 : (S1 P).card = ∑ j : Fin h, if (P j).card = 1 then 1 else 0 := by
        dsimp [S1]; rw [Finset.card_filter]
      have h2 : (S2 P).card = ∑ j : Fin h, if (P j).card = 2 then 1 else 0 := by
        dsimp [S2]; rw [Finset.card_filter]
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have hcardj : (P j).card = 0 ∨ (P j).card = 1 ∨ (P j).card = 2 := by
        dsimp [P, toCover]
        split_ifs
        · right; right; exact Finset.card_pair (succ2m_ne_self hm _).symm
        · right; left; exact Finset.card_singleton _
        · right; left; exact Finset.card_singleton _
        · left; exact Finset.card_empty
      rcases hcardj with hc | hc | hc <;> simp [hc]
    rw [hpart, hS1_card, hS2_card]
    omega
  · intro T hTne
    obtain ⟨a0, ha0⟩ := hTne
    obtain ⟨r, ⟨hrL, hrR⟩, _⟩ := interval_partition hm hp hpm C (σ.symm a0)
    let Lr := (startL hm hp hpm C r).val
    let Rr := (endR hm hp hpm C r).val
    let IT : Finset Nat := (Finset.Icc Lr Rr).filter (fun k =>
      ∃ hk : k < m, σ ⟨k, hk⟩ ∈ T)
    have hITne : IT.Nonempty := by
      refine ⟨(σ.symm a0).val, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrL, hrR⟩,
        (σ.symm a0).isLt, ?_⟩⟩
      simpa using ha0
    let kmin := IT.min' hITne
    let kmax := IT.max' hITne
    have hkmin_mem : kmin ∈ IT := Finset.min'_mem IT hITne
    have hkmax_mem : kmax ∈ IT := Finset.max'_mem IT hITne
    have hkmin_le_kmax : kmin ≤ kmax := Finset.min'_le IT kmax hkmax_mem
    have hkmin_in := Finset.mem_filter.mp hkmin_mem
    have hkmax_in := Finset.mem_filter.mp hkmax_mem
    have hkmin_bounds := Finset.mem_Icc.mp hkmin_in.1
    have hkmax_bounds := Finset.mem_Icc.mp hkmax_in.1
    have hRr_lt : Rr < m := (endR hm hp hpm C r).isLt
    have hlink_mem : ∀ (k : Nat) (hk1 : Lr ≤ k) (hk2 : k < Rr),
        ((⟨k, by omega⟩, ⟨k + 1, by omega⟩) : Fin m × Fin m) ∈ linksP m \ C.1 :=
      fun k hk1 hk2 => link_mem_sdiff hm hp hpm C r k hk1 hk2
    have hedge_cross : ∀ (e : {e // e ∈ linksP m \ C.1}),
        (σ e.1.1 ∈ T ∧ σ e.1.2 ∉ T) ∨ (σ e.1.1 ∉ T ∧ σ e.1.2 ∈ T) →
        ((P (slots (Sum.inl e))).filter (fun x => word x ∈ T)).card % 2 = 1 := by
      intro e hxor
      change ((toCover hm hp hpm word hword τ (slots (Sum.inl e))).filter (fun x => word x ∈ T)).card % 2 = 1
      rw [toCover_inl]
      set x := (edgeSite e).1
      have hxspec := (edgeSite e).2
      have hne_s := succ2m_ne_self hm x
      have hx_xor : (word x ∈ T ∧ word (succ2m hm x) ∉ T) ∨
          (word x ∉ T ∧ word (succ2m hm x) ∈ T) := by
        rcases hxspec with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> tauto
      rcases hx_xor with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
      · have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z ∈ T) = {x} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hz⟩ => by rcases h with rfl | rfl; rfl; exact False.elim (ht2 hz),
            fun h => ⟨Or.inl h, h ▸ ht1⟩⟩
        rw [hf, Finset.card_singleton]
      · have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z ∈ T) = {succ2m hm x} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h, hz⟩ => by rcases h with rfl | rfl; exact False.elim (ht1 hz); rfl,
            fun h => ⟨Or.inr h, h ▸ ht2⟩⟩
        rw [hf, Finset.card_singleton]
    have hexL : ∃ uL : {e // e ∈ linksP m \ C.1} ⊕ (Fin p × Fin 2),
        ((P (slots uL)).filter (fun x => word x ∈ T)).card % 2 = 1 ∧
        (uL = Sum.inr (r, ⟨0, by omega⟩) ∨ ∃ eL, uL = Sum.inl eL ∧ eL.1.1.val = kmin - 1 ∧ Lr < kmin) := by
      by_cases hL : kmin = Lr
      · refine ⟨Sum.inr (r, ⟨0, by omega⟩), ?_, Or.inl rfl⟩
        change ((toCover hm hp hpm word hword τ (slots (Sum.inr (r, ⟨0, by omega⟩)))).filter (fun x => word x ∈ T)).card % 2 = 1
        rw [toCover_inr0]
        obtain ⟨hkmin_lt, hmemT⟩ := hkmin_in.2
        have hst_eq : startL hm hp hpm C r = ⟨kmin, hkmin_lt⟩ := Fin.ext hL.symm
        rw [hst_eq, Finset.filter_singleton]
        have hpw : word (pickSite word hword (τ.1 ⟨kmin, hkmin_lt⟩) (τ.2.2.2.1 r).1) ∈ T := by
          rw [pickSite_word word hword]; exact hmemT
        simp only [hpw, ↓reduceIte, Finset.card_singleton]
      · have hgt : Lr < kmin := by omega
        let eL : {e // e ∈ linksP m \ C.1} :=
          ⟨(⟨kmin - 1, by omega⟩, ⟨kmin, by omega⟩), by
            have := hlink_mem (kmin - 1) (by omega) (by omega)
            have heq : kmin - 1 + 1 = kmin := by omega
            simpa only [heq] using this⟩
        refine ⟨Sum.inl eL, ?_, Or.inr ⟨eL, rfl, rfl, hgt⟩⟩
        apply hedge_cross eL
        right
        obtain ⟨hkmin_lt, hmemT⟩ := hkmin_in.2
        refine ⟨?_, hmemT⟩
        intro hbad
        have hmem_prev : kmin - 1 ∈ IT := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hbad⟩
        have hle := Finset.min'_le IT (kmin - 1) hmem_prev
        omega
    have hexR : ∃ uR : {e // e ∈ linksP m \ C.1} ⊕ (Fin p × Fin 2),
        ((P (slots uR)).filter (fun x => word x ∈ T)).card % 2 = 1 ∧
        (uR = Sum.inr (r, ⟨1, by omega⟩) ∨ ∃ eR, uR = Sum.inl eR ∧ eR.1.1.val = kmax ∧ kmax < Rr) := by
      by_cases hR : kmax = Rr
      · refine ⟨Sum.inr (r, ⟨1, by omega⟩), ?_, Or.inl rfl⟩
        change ((toCover hm hp hpm word hword τ (slots (Sum.inr (r, ⟨1, by omega⟩)))).filter (fun x => word x ∈ T)).card % 2 = 1
        rw [toCover_inr1]
        obtain ⟨hkmax_lt, hmemT⟩ := hkmax_in.2
        have hend_eq : endR hm hp hpm C r = ⟨kmax, hkmax_lt⟩ := Fin.ext hR.symm
        rw [hend_eq, Finset.filter_singleton]
        have hpw : word (pickSite word hword (τ.1 ⟨kmax, hkmax_lt⟩) (τ.2.2.2.1 r).2) ∈ T := by
          rw [pickSite_word word hword]; exact hmemT
        simp only [hpw, ↓reduceIte, Finset.card_singleton]
      · have hlt : kmax < Rr := by omega
        let eR : {e // e ∈ linksP m \ C.1} :=
          ⟨(⟨kmax, by omega⟩, ⟨kmax + 1, by omega⟩), hlink_mem kmax (by omega) hlt⟩
        refine ⟨Sum.inl eR, ?_, Or.inr ⟨eR, rfl, rfl, hlt⟩⟩
        apply hedge_cross eR
        left
        obtain ⟨hkmax_lt, hmemT⟩ := hkmax_in.2
        refine ⟨hmemT, ?_⟩
        intro hbad
        have hmem_next : kmax + 1 ∈ IT := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hbad⟩
        have hle := Finset.le_max' IT (kmax + 1) hmem_next
        omega
    obtain ⟨uL, hcrossL, hinfoL⟩ := hexL
    obtain ⟨uR, hcrossR, hinfoR⟩ := hexR
    have hne_u : uL ≠ uR := by
      rcases hinfoL with rfl | ⟨eL, rfl, hvL, hgtL⟩ <;>
        rcases hinfoR with rfl | ⟨eR, rfl, hvR, hltR⟩
      · intro h; simp at h
      · intro h; simp at h
      · intro h; simp at h
      · intro h
        have heq := Sum.inl.inj h
        have hv := congrArg (fun e : {e // e ∈ linksP m \ C.1} => e.1.1.val) heq
        omega
    have hne_j : slots uL ≠ slots uR := fun h => hne_u (slots.injective h)
    have hsub : ({slots uL, slots uR} : Finset (Fin h)) ⊆
        Finset.univ.filter (fun j => ((P j).filter (fun x => word x ∈ T)).card % 2 = 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcrossL⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcrossR⟩
    calc 2 = ({slots uL, slots uR} : Finset (Fin h)).card := (Finset.card_pair hne_j).symm
      _ ≤ (Finset.univ.filter (fun j => ((P j).filter (fun x => word x ∈ T)).card % 2 = 1)).card :=
          Finset.card_le_card hsub

lemma toCover_walkState {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (τ : Tuple m h p hm word) (r : Fin p) :
    let P := toCover hm hp hpm word hword τ
    let Lr := (startL hm hp hpm τ.2.1 r).val
    let Rr := (endR hm hp hpm τ.2.1 r).val
    let j0 := τ.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩))
    (∀ k (hk : k ≤ Rr - Lr),
      walkState hm word P j0 k =
        some (τ.1 ⟨Lr + k, by have := (endR hm hp hpm τ.2.1 r).isLt; omega⟩,
              if h0 : k = 0 then j0
              else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + k - 1, by have := (endR hm hp hpm τ.2.1 r).isLt; omega⟩,
                                        ⟨Lr + k, by have := (endR hm hp hpm τ.2.1 r).isLt; omega⟩), by
                have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + k - 1) (by omega) (by omega)
                have h1 : Lr + k - 1 + 1 = Lr + k := by omega
                simpa only [h1] using hlm⟩))) ∧
    walkState hm word P j0 (Rr - Lr + 1) = none ∧
    mate hm word P (toCover_coversP hm hp hpm word hword τ) j0 =
      τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩)) := by
  intro P Lr Rr j0
  have hcov := toCover_coversP hm hp hpm word hword τ
  have hRr_lt : Rr < m := (endR hm hp hpm τ.2.1 r).isLt
  have hLr_le : Lr ≤ Rr := startL_le_endR hm hp hpm τ.2.1 r
  have hj0_S1 : j0 ∈ S1 P := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, P, j0]
    rw [toCover_inr0, Finset.card_singleton]
  have hj1_S1 : τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩)) ∈ S1 P := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, P]
    rw [toCover_inr1, Finset.card_singleton]
  have hlink_mem : ∀ (k : Nat) (hk : k < Rr - Lr),
      ((⟨Lr + k, by omega⟩, ⟨Lr + k + 1, by omega⟩) : Fin m × Fin m) ∈ linksP m \ τ.2.1.1 :=
    fun k hk => link_mem_sdiff hm hp hpm τ.2.1 r (Lr + k) (by omega) (by omega)
  have hedge_inc : ∀ (e : {e // e ∈ linksP m \ τ.2.1.1}),
      inc word P (τ.1 e.1.1) (τ.2.2.2.2 (Sum.inl e)) ∧
      inc word P (τ.1 e.1.2) (τ.2.2.2.2 (Sum.inl e)) ∧
      τ.2.2.2.2 (Sum.inl e) ∈ S2 P := by
    intro e
    have hP : P (τ.2.2.2.2 (Sum.inl e)) = {(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} :=
      toCover_inl hm hp hpm word hword τ e
    have hne_lab : τ.1 e.1.1 ≠ τ.1 e.1.2 := by
      intro heq
      have h1 := τ.1.injective heq
      have hel := (Finset.mem_sdiff.mp e.2).1
      simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel
      have hv := congrArg Fin.val h1
      omega
    have hspec := (τ.2.2.1 e).2
    have hS2e : τ.2.2.2.2 (Sum.inl e) ∈ S2 P := by
      simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, hP]
      exact Finset.card_pair (succ2m_ne_self hm _).symm
    refine ⟨?_, ?_, hS2e⟩
    · dsimp [inc]; rw [hP]
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hf : ({(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} : Finset (Fin (2 * m))).filter
            (fun z => word z = τ.1 e.1.1) = {(τ.2.2.1 e).1} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hw⟩ => by rcases hz with rfl | rfl; rfl; exact False.elim (hne_lab (hw.symm.trans h2)),
            fun hz => ⟨Or.inl hz, hz ▸ h1⟩⟩
        rw [hf, Finset.card_singleton]
      · have hf : ({(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} : Finset (Fin (2 * m))).filter
            (fun z => word z = τ.1 e.1.1) = {succ2m hm (τ.2.2.1 e).1} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hw⟩ => by rcases hz with rfl | rfl; exact False.elim (hne_lab (hw.symm.trans h1)); rfl,
            fun hz => ⟨Or.inr hz, hz ▸ h2⟩⟩
        rw [hf, Finset.card_singleton]
    · dsimp [inc]; rw [hP]
      rcases hspec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hf : ({(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} : Finset (Fin (2 * m))).filter
            (fun z => word z = τ.1 e.1.2) = {succ2m hm (τ.2.2.1 e).1} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hw⟩ => by rcases hz with rfl | rfl; exact False.elim (hne_lab (h1.symm.trans hw)); rfl,
            fun hz => ⟨Or.inr hz, hz ▸ h2⟩⟩
        rw [hf, Finset.card_singleton]
      · have hf : ({(τ.2.2.1 e).1, succ2m hm (τ.2.2.1 e).1} : Finset (Fin (2 * m))).filter
            (fun z => word z = τ.1 e.1.2) = {(τ.2.2.1 e).1} := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hz, hw⟩ => by rcases hz with rfl | rfl; rfl; exact False.elim (hne_lab (h2.symm.trans hw)),
            fun hz => ⟨Or.inl hz, hz ▸ h1⟩⟩
        rw [hf, Finset.card_singleton]
  have hwalk : ∀ k (hk : k ≤ Rr - Lr),
      walkState hm word P j0 k =
        some (τ.1 ⟨Lr + k, by omega⟩,
              if h0 : k = 0 then j0
              else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + k - 1, by omega⟩, ⟨Lr + k, by omega⟩), by
                have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + k - 1) (by omega) (by omega)
                have h1 : Lr + k - 1 + 1 = Lr + k := by omega
                simpa only [h1] using hlm⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [walkState, Nat.add_zero, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
      have hinc0 : inc word P (τ.1 (startL hm hp hpm τ.2.1 r)) j0 := by
        dsimp [inc, P, j0]
        have htc0 := toCover_inr0 hm hp hpm word hword τ r
        dsimp at htc0
        rw [htc0, Finset.filter_singleton]
        have hpw : word (pickSite word hword (τ.1 (startL hm hp hpm τ.2.1 r)) (τ.2.2.2.1 r).1) =
            τ.1 (startL hm hp hpm τ.2.1 r) := pickSite_word word hword _ _
        simp only [hpw, ↓reduceIte, Finset.card_singleton]
      have hlab := (labelOf1_spec hm word P hcov hj0_S1).2 _ hinc0
      exact hlab.symm
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      simp only [walkState, hprev, walkStep]
      let ek : {e // e ∈ linksP m \ τ.2.1.1} :=
        ⟨(⟨Lr + k, by omega⟩, ⟨Lr + k + 1, by omega⟩), hlink_mem k (by omega)⟩
      have hek := hedge_inc ek
      have hinv_p := walkState_inv hm word P hcov hj0_S1 k _ _ hprev
      have hne_prev : τ.2.2.2.2 (Sum.inl ek) ≠
          (if h0 : k = 0 then j0
           else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + k - 1, by omega⟩, ⟨Lr + k, by omega⟩), by
             have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + k - 1) (by omega) (by omega)
             have h1 : Lr + k - 1 + 1 = Lr + k := by omega
             simpa only [h1] using hlm⟩)) := by
        split_ifs with hk0
        · intro heq; have := τ.2.2.2.2.injective heq; simp at this
        · intro heq
          have h1 := Sum.inl.inj (τ.2.2.2.2.injective heq)
          have hv := congrArg (fun e : {e // e ∈ linksP m \ τ.2.1.1} => e.1.1.val) h1
          dsimp [ek] at hv
          omega
      have hoe_eq : otherEdge word P (τ.1 ⟨Lr + k, by omega⟩)
          (if h0 : k = 0 then j0
           else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + k - 1, by omega⟩, ⟨Lr + k, by omega⟩), by
             have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + k - 1) (by omega) (by omega)
             have h1 : Lr + k - 1 + 1 = Lr + k := by omega
             simpa only [h1] using hlm⟩)) = τ.2.2.2.2 (Sum.inl ek) :=
        ((otherEdge_spec hm word P hcov hinv_p.1).2.2 _ hek.1 hne_prev).symm
      rw [hoe_eq]
      simp only [hek.2.2, ↓reduceIte]
      have hne_v : τ.1 ⟨Lr + k + 1, by omega⟩ ≠ τ.1 ⟨Lr + k, by omega⟩ := by
        intro heq; have := congrArg Fin.val (τ.1.injective heq); dsimp at this; omega
      have hov_eq : otherVert word P (τ.2.2.2.2 (Sum.inl ek)) (τ.1 ⟨Lr + k, by omega⟩) =
          τ.1 ⟨Lr + k + 1, by omega⟩ :=
        ((otherVert_spec hm word P hcov hek.2.2 hek.1).2.2 _ hek.2.1 hne_v).symm
      rw [hov_eq]
      have hne0 : k + 1 ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · congr 1
      · congr 2
  have hlast := hwalk (Rr - Lr) (le_refl _)
  have hinv_last := walkState_inv hm word P hcov hj0_S1 (Rr - Lr) _ _ hlast
  have hsumR : Lr + (Rr - Lr) = Rr := by omega
  have hinc_end : inc word P (τ.1 ⟨Lr + (Rr - Lr), by omega⟩)
      (τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩))) := by
    have hfin : (⟨Lr + (Rr - Lr), by omega⟩ : Fin m) = endR hm hp hpm τ.2.1 r := Fin.ext hsumR
    rw [hfin]
    dsimp [inc, P]
    have htc1 := toCover_inr1 hm hp hpm word hword τ r
    dsimp at htc1
    rw [htc1, Finset.filter_singleton]
    have hpw : word (pickSite word hword (τ.1 (endR hm hp hpm τ.2.1 r)) (τ.2.2.2.1 r).2) =
        τ.1 (endR hm hp hpm τ.2.1 r) := pickSite_word word hword _ _
    simp only [hpw, ↓reduceIte, Finset.card_singleton]
  have hne_end : τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩)) ≠
      (if h0 : Rr - Lr = 0 then j0
       else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + (Rr - Lr) - 1, by omega⟩, ⟨Lr + (Rr - Lr), by omega⟩), by
         have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + (Rr - Lr) - 1) (by omega) (by omega)
         have h1 : Lr + (Rr - Lr) - 1 + 1 = Lr + (Rr - Lr) := by omega
         simpa only [h1] using hlm⟩)) := by
    split_ifs with h0
    · intro heq; have := Sum.inr.inj (τ.2.2.2.2.injective heq); simp at this
    · intro heq; have := τ.2.2.2.2.injective heq; simp at this
  have hoe_end : otherEdge word P (τ.1 ⟨Lr + (Rr - Lr), by omega⟩)
      (if h0 : Rr - Lr = 0 then j0
       else τ.2.2.2.2 (Sum.inl ⟨(⟨Lr + (Rr - Lr) - 1, by omega⟩, ⟨Lr + (Rr - Lr), by omega⟩), by
         have hlm := link_mem_sdiff hm hp hpm τ.2.1 r (Lr + (Rr - Lr) - 1) (by omega) (by omega)
         have h1 : Lr + (Rr - Lr) - 1 + 1 = Lr + (Rr - Lr) := by omega
         simpa only [h1] using hlm⟩)) = τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩)) :=
    ((otherEdge_spec hm word P hcov hinv_last.1).2.2 _ hinc_end hne_end).symm
  have hnone_end : walkState hm word P j0 (Rr - Lr + 1) = none := by
    simp only [walkState, hlast, walkStep, hoe_end]
    have hnotS2 : τ.2.2.2.2 (Sum.inr (r, ⟨1, by omega⟩)) ∉ S2 P := by
      intro hS2
      have hc1 := (Finset.mem_filter.mp hj1_S1).2
      have hc2 := (Finset.mem_filter.mp hS2).2
      omega
    simp only [hnotS2, ↓reduceIte]
  have hL_eq : walkLen hm word P hcov hj0_S1 = Rr - Lr := by
    have hspec := walkLen_spec hm word P hcov hj0_S1
    have hle : Rr - Lr ≤ walkLen hm word P hcov hj0_S1 :=
      (walkState_isSome_iff hm word P hcov hj0_S1 (Rr - Lr)).mp (by rw [hlast]; rfl)
    have hge : walkLen hm word P hcov hj0_S1 ≤ Rr - Lr := by
      by_contra hgt
      have hbad := walkState_none_mono hm word P j0 (k := Rr - Lr + 1) (l := walkLen hm word P hcov hj0_S1) (by omega) hnone_end
      rw [hbad] at hspec; simp at hspec
    omega
  refine ⟨hwalk, hnone_end, ?_⟩
  dsimp [mate]
  simp only [hj0_S1, ↓reduceDIte]
  have hstL := walkState_eq_vert_edge hm word P hcov hj0_S1 (Rr - Lr) (by omega)
  rw [hlast] at hstL
  simp only [Option.some.injEq, Prod.mk.injEq] at hstL
  have hv_eq : walkVert hm word P hcov hj0_S1 (walkLen hm word P hcov hj0_S1) (le_refl _) =
      walkVert hm word P hcov hj0_S1 (Rr - Lr) (by omega) := by congr 1
  have he_eq : walkInEdge hm word P hcov hj0_S1 (walkLen hm word P hcov hj0_S1) (le_refl _) =
      walkInEdge hm word P hcov hj0_S1 (Rr - Lr) (by omega) := by congr 1
  rw [hv_eq, he_eq, ← hstL.1, ← hstL.2]
  exact hoe_end

lemma fiber_inj {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (P : Fin h → Finset (Fin (2 * m))) (hcov : coversP (p := p) hm word P)
    {τ1 τ2 : Tuple m h p hm word}
    (hP1 : toCover hm hp hpm word hword τ1 = P)
    (hP2 : toCover hm hp hpm word hword τ2 = P)
    (hfeq : (fun r : Fin p => τ1.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩))) =
            (fun r : Fin p => τ2.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩)))) :
    τ1 = τ2 := by
  let mt := mate hm word P hcov
  rcases τ1 with ⟨σ1, C1, ⟨e1, sp1, sl1⟩⟩
  rcases τ2 with ⟨σ2, C2, ⟨e2, sp2, sl2⟩⟩
  have hstart_eq : ∀ r : Fin p,
      sl1 (Sum.inr (r, (0 : Fin 2))) = sl2 (Sum.inr (r, (0 : Fin 2))) :=
    fun r => congrFun hfeq r
  have hlen_eq : ∀ r : Fin p,
      (endR hm hp hpm C1 r).val - (startL hm hp hpm C1 r).val =
      (endR hm hp hpm C2 r).val - (startL hm hp hpm C2 r).val := by
    intro r
    have hw1 := toCover_walkState hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r
    have hw2 := toCover_walkState hm hp hpm word hword ⟨σ2, C2, e2, sp2, sl2⟩ r
    have hw1_1 := hw1.1; have hw1_n := hw1.2.1
    have hw2_1 := hw2.1; have hw2_n := hw2.2.1
    dsimp at hw1_1 hw1_n hw2_1 hw2_n
    rw [hP1] at hw1_1 hw1_n
    rw [hP2, ← hstart_eq r] at hw2_1 hw2_n
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hsome := hw2_1 ((endR hm hp hpm C1 r).val - (startL hm hp hpm C1 r).val + 1) (by omega)
      rw [hw1_n] at hsome; simp at hsome
    · have hsome := hw1_1 ((endR hm hp hpm C2 r).val - (startL hm hp hpm C2 r).val + 1) (by omega)
      rw [hw2_n] at hsome; simp at hsome
  have hend_eq : ∀ r : Fin p,
      startL hm hp hpm C1 r = startL hm hp hpm C2 r ∧
      endR hm hp hpm C1 r = endR hm hp hpm C2 r := by
    intro r
    have haux : ∀ k (hk : k < p),
        startL hm hp hpm C1 ⟨k, hk⟩ = startL hm hp hpm C2 ⟨k, hk⟩ ∧
        endR hm hp hpm C1 ⟨k, hk⟩ = endR hm hp hpm C2 ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have hL : startL hm hp hpm C1 ⟨0, hk⟩ = startL hm hp hpm C2 ⟨0, hk⟩ := by
          simp [startL]
        have hle1 := startL_le_endR hm hp hpm C1 ⟨0, hk⟩
        have hle2 := startL_le_endR hm hp hpm C2 ⟨0, hk⟩
        have hdl := hlen_eq ⟨0, hk⟩
        have hLv := congrArg Fin.val hL
        exact ⟨hL, Fin.ext (by omega)⟩
      | succ k ih =>
        intro hk
        have hip := ih (by omega)
        have hL : startL hm hp hpm C1 ⟨k + 1, hk⟩ = startL hm hp hpm C2 ⟨k + 1, hk⟩ := by
          apply Fin.ext
          dsimp [startL]
          rw [hip.2]
        have hle1 := startL_le_endR hm hp hpm C1 ⟨k + 1, hk⟩
        have hle2 := startL_le_endR hm hp hpm C2 ⟨k + 1, hk⟩
        have hdl := hlen_eq ⟨k + 1, hk⟩
        have hLv := congrArg Fin.val hL
        exact ⟨hL, Fin.ext (by omega)⟩
    exact haux r.val r.isLt
  have hC_eq : C1 = C2 := by
    apply Subtype.ext
    ext e
    by_cases hel : e ∈ linksP m
    · rw [mem_C_iff_exists_endR hm hp hpm C1 e hel, mem_C_iff_exists_endR hm hp hpm C2 e hel]
      constructor
      · rintro ⟨r, hr⟩; exact ⟨r, by rw [← (hend_eq r).2]; exact hr⟩
      · rintro ⟨r, hr⟩; exact ⟨r, by rw [(hend_eq r).2]; exact hr⟩
    · have h1 := (Finset.mem_powersetCard.mp C1.2).1
      have h2 := (Finset.mem_powersetCard.mp C2.2).1
      exact ⟨fun h => False.elim (hel (h1 h)), fun h => False.elim (hel (h2 h))⟩
  subst hC_eq
  have hσ_eq : σ1 = σ2 := by
    ext i
    obtain ⟨r, ⟨hrL, hrR⟩, _⟩ := interval_partition hm hp hpm C1 i
    have hki1 : i.val - (startL hm hp hpm C1 r).val ≤ (endR hm hp hpm C1 r).val - (startL hm hp hpm C1 r).val := by omega
    have hw1 := (toCover_walkState hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r).1
      (i.val - (startL hm hp hpm C1 r).val) hki1
    have hw2 := (toCover_walkState hm hp hpm word hword ⟨σ2, C1, e2, sp2, sl2⟩ r).1
      (i.val - (startL hm hp hpm C1 r).val) hki1
    dsimp at hw1 hw2
    rw [hP1] at hw1
    rw [hP2, ← hstart_eq r] at hw2
    rw [hw1] at hw2
    simp only [Option.some.injEq, Prod.mk.injEq] at hw2
    have hfin : (⟨(startL hm hp hpm C1 r).val + (i.val - (startL hm hp hpm C1 r).val),
        by have := (endR hm hp hpm C1 r).isLt; omega⟩ : Fin m) = i := by
      apply Fin.ext; dsimp; omega
    rw [hfin] at hw2
    exact congrArg Fin.val hw2.1
  subst hσ_eq
  have hsl_eq : sl1 = sl2 := by
    apply Function.Embedding.ext
    intro u
    rcases u with e | ⟨r, side⟩
    · have hel := (Finset.mem_sdiff.mp e.2).1
      have hnotC := (Finset.mem_sdiff.mp e.2).2
      obtain ⟨r, ⟨hrL, hrR⟩, _⟩ := interval_partition hm hp hpm C1 e.1.1
      have hltR : e.1.1.val < (endR hm hp hpm C1 r).val := by
        by_contra hge
        have heq : e.1.1 = endR hm hp hpm C1 r := Fin.ext (by omega)
        exact hnotC ((mem_C_iff_exists_endR hm hp hpm C1 e.1 hel).mpr ⟨r, heq⟩)
      let k := e.1.1.val - (startL hm hp hpm C1 r).val + 1
      have hk_le : k ≤ (endR hm hp hpm C1 r).val - (startL hm hp hpm C1 r).val := by dsimp [k]; omega
      have hw1 := (toCover_walkState hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r).1 k hk_le
      have hw2 := (toCover_walkState hm hp hpm word hword ⟨σ1, C1, e2, sp2, sl2⟩ r).1 k hk_le
      dsimp at hw1 hw2
      rw [hP1] at hw1
      rw [hP2, ← hstart_eq r] at hw2
      rw [hw1] at hw2
      simp only [Option.some.injEq, Prod.mk.injEq] at hw2
      have heq_s := hw2.2
      have he_eq : (⟨(⟨(startL hm hp hpm C1 r).val + k - 1, by have := (endR hm hp hpm C1 r).isLt; omega⟩,
                      ⟨(startL hm hp hpm C1 r).val + k, by have := (endR hm hp hpm C1 r).isLt; omega⟩), by
        have hlm := link_mem_sdiff hm hp hpm C1 r ((startL hm hp hpm C1 r).val + k - 1) (by omega) (by omega)
        have h1 : (startL hm hp hpm C1 r).val + k - 1 + 1 = (startL hm hp hpm C1 r).val + k := by omega
        simpa only [h1] using hlm⟩ : {e // e ∈ linksP m \ C1.1}) = e := by
        apply Subtype.ext
        simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel
        ext <;> dsimp [k] <;> omega
      rw [he_eq] at heq_s
      exact heq_s
    · have hs := side.isLt
      by_cases h0 : side.val = 0
      · have heq : side = (0 : Fin 2) := Fin.ext h0
        rw [heq]; exact hstart_eq r
      · have heq : side = (1 : Fin 2) := Fin.ext (by dsimp; omega)
        rw [heq]
        have hm1 := (toCover_walkState hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r).2.2
        have hm2 := (toCover_walkState hm hp hpm word hword ⟨σ1, C1, e2, sp2, sl2⟩ r).2.2
        dsimp at hm1 hm2
        have h1 : mt (sl1 (Sum.inr (r, (0 : Fin 2)))) = sl1 (Sum.inr (r, (1 : Fin 2))) := by
          subst hP1; exact hm1
        have h2 : mt (sl2 (Sum.inr (r, (0 : Fin 2)))) = sl2 (Sum.inr (r, (1 : Fin 2))) := by
          subst hP2; exact hm2
        rw [← h1, hstart_eq r, h2]
  subst hsl_eq
  have he_eq : e1 = e2 := by
    funext e
    have h2m : 2 ≤ m := by
      have hel := (Finset.mem_sdiff.mp e.2).1
      simp only [linksP, Finset.mem_filter, Finset.mem_univ, true_and] at hel
      have := e.1.2.isLt; omega
    have hp1 := toCover_inl hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ e
    have hp2 := toCover_inl hm hp hpm word hword ⟨σ1, C1, e2, sp2, sl1⟩ e
    rw [hP1] at hp1; rw [hP2] at hp2
    have hpair : ({(e1 e).1, succ2m hm (e1 e).1} : Finset (Fin (2 * m))) =
        {(e2 e).1, succ2m hm (e2 e).1} := hp1.symm.trans hp2
    exact Subtype.ext ((pair_eq_iff_of_two_le h2m).mp hpair)
  have hsp_eq : sp1 = sp2 := by
    funext r
    have h0_1 := toCover_inr0 hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r
    have h0_2 := toCover_inr0 hm hp hpm word hword ⟨σ1, C1, e2, sp2, sl1⟩ r
    rw [hP1] at h0_1; rw [hP2] at h0_2
    have hs0 : pickSite word hword (σ1 (startL hm hp hpm C1 r)) (sp1 r).1 =
        pickSite word hword (σ1 (startL hm hp hpm C1 r)) (sp2 r).1 :=
      Finset.singleton_injective (h0_1.symm.trans h0_2)
    have h1_1 := toCover_inr1 hm hp hpm word hword ⟨σ1, C1, e1, sp1, sl1⟩ r
    have h1_2 := toCover_inr1 hm hp hpm word hword ⟨σ1, C1, e2, sp2, sl1⟩ r
    rw [hP1] at h1_1; rw [hP2] at h1_2
    have hs1 : pickSite word hword (σ1 (endR hm hp hpm C1 r)) (sp1 r).2 =
        pickSite word hword (σ1 (endR hm hp hpm C1 r)) (sp2 r).2 :=
      Finset.singleton_injective (h1_1.symm.trans h1_2)
    exact Prod.ext (pickSite_inj word hword _ hs0) (pickSite_inj word hword _ hs1)
  subst he_eq
  subst hsp_eq
  rfl

lemma fiber_surj {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (P : Fin h → Finset (Fin (2 * m))) (hcov : coversP (p := p) hm word P)
    (f : Fin p → Fin h)
    (hfS1 : ∀ r, f r ∈ S1 P)
    (hfpair : ∀ r1 r2, r1 ≠ r2 → f r1 ≠ f r2 ∧ f r1 ≠ mate hm word P hcov (f r2)) :
    ∃ τ : Tuple m h p hm word,
      toCover hm hp hpm word hword τ = P ∧
      (fun r : Fin p => τ.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩))) = f := by
  let mt := mate hm word P hcov
  have hS1_cover : ∀ j ∈ S1 P, ∃ r : Fin p, j = f r ∨ j = mt (f r) := by
      intro j hj
      let img : Finset (Fin h) := (Finset.univ : Finset (Fin p)).biUnion (fun r => {f r, mt (f r)})
      have himg_sub : img ⊆ S1 P := by
        intro y hy
        simp only [img, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hy
        obtain ⟨r, rfl | rfl⟩ := hy
        · exact hfS1 r
        · exact mate_mem_S1 hm word P hcov (hfS1 r)
      have himg_card : img.card = 2 * p := by
        dsimp [img]
        rw [Finset.card_biUnion]
        · calc ∑ r : Fin p, ({f r, mt (f r)} : Finset (Fin h)).card
              = ∑ _r : Fin p, 2 := Finset.sum_congr rfl (fun r _ =>
                  Finset.card_pair (mate_ne_self hm word P hcov (hfS1 r)).symm)
            _ = 2 * p := by simp [Nat.mul_comm]
        · intro r1 _ r2 _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
          have hp12 := hfpair r1 r2 hne
          have hp21 := hfpair r2 r1 hne.symm
          rcases hy1 with rfl | rfl <;> rcases hy2 with h1 | h2
          · exact hp12.1 h1
          · exact hp12.2 h2
          · exact hp21.2 h1.symm
          · have : f r1 = f r2 := by
              have hinv1 := mate_invol hm word P hcov (hfS1 r1)
              have hinv2 := mate_invol hm word P hcov (hfS1 r2)
              dsimp [mt] at h2
              rw [← hinv1, h2, hinv2]
            exact hp12.1 this
      have himg_eq : img = S1 P :=
        Finset.eq_of_subset_of_card_le himg_sub (by dsimp [S1]; rw [himg_card, hcov.2.2.1])
      rw [← himg_eq] at hj
      simp only [img, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hj
      exact hj
  let pLen : Fin p → Nat := fun r => walkLen hm word P hcov (hfS1 r) + 1
  let pVerts : Fin p → Finset (Fin m) := fun r =>
    Finset.univ.filter (fun a => onWalk hm word P hcov (hfS1 r) a)
  have hpVerts_card : ∀ r : Fin p, (pVerts r).card = pLen r := by
    intro r
    let g : Fin (pLen r) → Fin m := fun k =>
      walkVert hm word P hcov (hfS1 r) k.val (by have := k.isLt; dsimp [pLen] at this; omega)
    have hg_inj : Function.Injective g := by
      intro k1 k2 heq
      by_contra hne
      have hst1 := walkState_eq_vert_edge hm word P hcov (hfS1 r) k1.val (by have := k1.isLt; dsimp [pLen] at this; omega)
      have hst2 := walkState_eq_vert_edge hm word P hcov (hfS1 r) k2.val (by have := k2.isLt; dsimp [pLen] at this; omega)
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact walkState_no_revisit hm word P hcov (hfS1 r) k2.val k1.val hlt _ _ _ _ hst1 hst2 heq
      · exact walkState_no_revisit hm word P hcov (hfS1 r) k1.val k2.val hgt _ _ _ _ hst2 hst1 heq.symm
    have himg : pVerts r = (Finset.univ : Finset (Fin (pLen r))).image g := by
      ext a
      dsimp [pVerts]
      rw [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨k, hk, hvk⟩⟩
        exact ⟨⟨k, by dsimp [pLen]; omega⟩, Finset.mem_univ _, hvk⟩
      · rintro ⟨k, _, rfl⟩
        exact ⟨Finset.mem_univ _, ⟨k.val, by have := k.isLt; dsimp [pLen] at this; omega, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  have hpVerts_disj : Pairwise (fun r1 r2 => Disjoint (pVerts r1) (pVerts r2)) := by
    intro r1 r2 hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hon1 := (Finset.mem_filter.mp ha1).2
    have hon2 := (Finset.mem_filter.mp ha2).2
    rcases onWalk_share_implies_eq_or_mate hm word P hcov (hfS1 r1) (hfS1 r2) hon1 hon2 with h1 | h2
    · exact (hfpair r1 r2 hne).1 h1.symm
    · exact (hfpair r2 r1 hne.symm).2 h2
  have hpVerts_univ : (Finset.univ : Finset (Fin p)).biUnion pVerts = Finset.univ := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pVerts, Finset.mem_filter, iff_true]
    obtain ⟨j0, hj0, hon⟩ := exists_onWalk hm word P hcov a
    obtain ⟨r, rfl | rfl⟩ := hS1_cover j0 hj0
    · exact ⟨r, hon⟩
    · exact ⟨r, (onWalk_mate hm word P hcov (hfS1 r) a).mp hon⟩
  have hsum_len : ∑ r : Fin p, pLen r = m := by
    have h1 := congrArg Finset.card hpVerts_univ
    rw [Finset.card_biUnion (fun r1 _ r2 _ hne => hpVerts_disj hne),
      Finset.card_univ, Fintype.card_fin] at h1
    simp_rw [hpVerts_card] at h1
    exact h1
  let pref : Fin p → Nat := fun r =>
    (∑ k : Fin p, if k.val ≤ r.val then pLen k else 0) - 1
  have hpref_strict : StrictMono pref := by
    intro r1 r2 hlt
    have hsub : Finset.univ.filter (fun k : Fin p => k.val ≤ r1.val) ⊆
        (Finset.univ.filter (fun k : Fin p => k.val ≤ r2.val)).erase r2 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hk ⊢
      have hltv : r1.val < r2.val := hlt
      exact ⟨fun h => by subst h; omega, by omega⟩
    have hle := Finset.sum_le_sum_of_subset (f := pLen) hsub
    have hadd := Finset.add_sum_erase (Finset.univ.filter (fun k : Fin p => k.val ≤ r2.val))
      pLen (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩)
    have hpos : 0 < pLen r2 := by dsimp [pLen]; omega
    have hpos1 : 0 < ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val ≤ r1.val), pLen k := by
      have hmem : r1 ∈ Finset.univ.filter (fun k : Fin p => k.val ≤ r1.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
      have := Finset.single_le_sum (f := pLen) (fun _ _ => Nat.zero_le _) hmem
      dsimp [pLen] at this ⊢; omega
    dsimp [pref]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    omega
  have hpref_last : pref ⟨p - 1, by omega⟩ = m - 1 := by
    dsimp [pref]
    have hall : (∑ k : Fin p, if k.val ≤ p - 1 then pLen k else 0) = ∑ k : Fin p, pLen k := by
      apply Finset.sum_congr rfl
      intro k _
      have hk : k.val ≤ p - 1 := by have := k.isLt; omega
      simp only [hk, ↓reduceIte]
    rw [hall, hsum_len]
  have hpref_lt : ∀ r : Fin p, pref r < m := by
    intro r
    have hle : pref r ≤ pref ⟨p - 1, by omega⟩ := hpref_strict.monotone (by
      change r.val ≤ p - 1; have := r.isLt; omega)
    rw [hpref_last] at hle
    omega
  have hpref_step : ∀ r : Fin p, (hr : 0 < r.val) →
      pref r = pref ⟨r.val - 1, by omega⟩ + pLen r := by
    intro r hr
    have hsplit : Finset.univ.filter (fun k : Fin p => k.val ≤ r.val) =
        insert r (Finset.univ.filter (fun k : Fin p => k.val ≤ r.val - 1)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        by_cases hkr : k = r
        · exact Or.inl hkr
        · right; have : k.val ≠ r.val := fun h => hkr (Fin.ext h); omega
      · rintro (rfl | hk)
        · exact le_refl _
        · omega
    have hnotmem : r ∉ Finset.univ.filter (fun k : Fin p => k.val ≤ r.val - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hpos_prev : 0 < ∑ k ∈ Finset.univ.filter (fun k : Fin p => k.val ≤ r.val - 1), pLen k := by
      have hmem : (⟨r.val - 1, by omega⟩ : Fin p) ∈ Finset.univ.filter (fun k : Fin p => k.val ≤ r.val - 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl _⟩
      have := Finset.single_le_sum (f := pLen) (fun _ _ => Nat.zero_le _) hmem
      dsimp [pLen] at this ⊢; omega
    dsimp [pref]
    rw [← Finset.sum_filter, ← Finset.sum_filter, hsplit, Finset.sum_insert hnotmem]
    omega
  have hpref_zero : pref ⟨0, hp⟩ = pLen ⟨0, hp⟩ - 1 := by
    dsimp [pref]
    have hfilt : Finset.univ.filter (fun k : Fin p => k.val ≤ 0) = {⟨0, hp⟩} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hk => Fin.ext (by dsimp; omega), fun h => by rw [h]⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
  let Cset : Finset (Fin m × Fin m) :=
    (linksP m).filter (fun e => ∃ r : Fin p, r.val + 1 < p ∧ e.1.val = pref r)
  have hCmem : Cset ∈ (linksP m).powersetCard (p - 1) := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    let g : Fin (p - 1) → Fin m × Fin m := fun r =>
      (⟨pref ⟨r.val, by have := r.isLt; omega⟩, hpref_lt _⟩,
       ⟨pref ⟨r.val, by have := r.isLt; omega⟩ + 1, by
         have hlt : pref ⟨r.val, by have := r.isLt; omega⟩ < pref ⟨p - 1, by omega⟩ :=
           hpref_strict (by change r.val < p - 1; exact r.isLt)
         rw [hpref_last] at hlt; omega⟩)
    have hg_inj : Function.Injective g := by
      intro r1 r2 heq
      have hv := congrArg (fun e => e.1.val) heq
      dsimp [g] at hv
      have hfin := hpref_strict.injective hv
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
    have himg : Cset = (Finset.univ : Finset (Fin (p - 1))).image g := by
      ext e
      simp only [Cset, Finset.mem_filter, linksP, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hel, ⟨r, hr, he1⟩⟩
        refine ⟨⟨r.val, by omega⟩, ?_⟩
        ext <;> dsimp [g] <;> omega
      · rintro ⟨r, rfl⟩
        refine ⟨by simp [g], ⟨⟨r.val, by have := r.isLt; omega⟩, by dsimp; have := r.isLt; omega, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]
  let C : {C // C ∈ (linksP m).powersetCard (p - 1)} := ⟨Cset, hCmem⟩
  have hendR_eq : ∀ r : Fin p, (endR hm hp hpm C r).val = pref r := by
    have hends_eq : endsOf hm C.1 = (Finset.univ : Finset (Fin p)).image (fun r => (⟨pref r, hpref_lt r⟩ : Fin m)) := by
      ext x
      simp only [endsOf, C, Cset, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        linksP, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨e, ⟨_, ⟨r, _, he1⟩⟩, rfl⟩)
        · exact ⟨⟨p - 1, by omega⟩, Fin.ext hpref_last⟩
        · exact ⟨r, Fin.ext he1.symm⟩
      · rintro ⟨r, rfl⟩
        by_cases hlast : r.val = p - 1
        · left; apply Fin.ext; dsimp
          have hr : r = ⟨p - 1, by omega⟩ := Fin.ext hlast
          rw [hr, hpref_last]
        · right
          have hrlt : r.val + 1 < p := by have := r.isLt; omega
          have hltm : pref r + 1 < m := by
            have hlt : pref r < pref ⟨p - 1, by omega⟩ := hpref_strict (by change r.val < p - 1; omega)
            rw [hpref_last] at hlt; omega
          refine ⟨(⟨pref r, hpref_lt r⟩, ⟨pref r + 1, hltm⟩), ⟨rfl, ⟨r, hrlt, rfl⟩⟩, rfl⟩
    let emb : Fin p ↪o Fin m := OrderEmbedding.ofStrictMono (fun r => ⟨pref r, hpref_lt r⟩)
      (fun a b hab => hpref_strict hab)
    have huniq : (endsOf hm C.1).orderEmbOfFin (card_endsOf hm hp hpm C.2) = emb := by
      apply DFunLike.ext
      intro r
      have h := Finset.orderEmbOfFin_unique (card_endsOf hm hp hpm C.2)
        (fun x => by rw [hends_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x))
        emb.strictMono
      exact (congrFun h r).symm
    intro r
    dsimp [endR]
    rw [huniq]
    rfl
  have hstartL_eq : ∀ r : Fin p, (startL hm hp hpm C r).val + pLen r - 1 = pref r := by
    intro r
    dsimp [startL]
    split_ifs with h0
    · have hr : r = ⟨0, hp⟩ := Fin.ext h0
      rw [hr, hpref_zero]; dsimp; omega
    · dsimp
      rw [hendR_eq ⟨r.val - 1, by omega⟩]
      have hst := hpref_step r (by omega)
      omega
  let toVert : Fin m → Fin m := fun i =>
    let r := (interval_partition hm hp hpm C i).choose
    have hr : (startL hm hp hpm C r).val ≤ i.val ∧ i.val ≤ (endR hm hp hpm C r).val :=
      (interval_partition hm hp hpm C i).choose_spec.1
    let k := i.val - (startL hm hp hpm C r).val
    walkVert hm word P hcov (hfS1 r) k (by
      have h1 := hendR_eq r
      have h2 := hstartL_eq r
      have hrl := hr.1
      have hrr := hr.2
      dsimp [pLen] at h2
      omega)
  have htoVert_eq : ∀ (r : Fin p) (i : Fin m)
      (hi : (startL hm hp hpm C r).val ≤ i.val ∧ i.val ≤ (endR hm hp hpm C r).val),
      toVert i = walkVert hm word P hcov (hfS1 r) (i.val - (startL hm hp hpm C r).val) (by
        have h1 := hendR_eq r; have h2 := hstartL_eq r; dsimp [pLen] at h2; omega) := by
    intro r i hi
    dsimp [toVert]
    have hru : (interval_partition hm hp hpm C i).choose = r :=
      ((interval_partition hm hp hpm C i).choose_spec.2 r hi).symm
    have hcongr : ∀ (r1 r2 : Fin p) (_ : r1 = r2)
        (h1 : f r1 ∈ S1 P) (h2 : f r2 ∈ S1 P)
        (k1 k2 : Nat) (_ : k1 = k2)
        (hl1 : k1 ≤ walkLen hm word P hcov h1) (hl2 : k2 ≤ walkLen hm word P hcov h2),
        walkVert hm word P hcov h1 k1 hl1 = walkVert hm word P hcov h2 k2 hl2 := by
      rintro r1 _ rfl _ _ k1 _ rfl _ _; rfl
    exact hcongr _ _ hru _ _ _ _ (by rw [hru]) _ _
  have htoVert_inj : Function.Injective toVert := by
    intro i1 i2 heq
    obtain ⟨r1, hr1, _⟩ := interval_partition hm hp hpm C i1
    obtain ⟨r2, hr2, _⟩ := interval_partition hm hp hpm C i2
    rw [htoVert_eq r1 i1 hr1, htoVert_eq r2 i2 hr2] at heq
    have hk1 : i1.val - (startL hm hp hpm C r1).val ≤ walkLen hm word P hcov (hfS1 r1) := by
      have h1 := hendR_eq r1; have h2 := hstartL_eq r1; dsimp [pLen] at h2; omega
    have hk2 : i2.val - (startL hm hp hpm C r2).val ≤ walkLen hm word P hcov (hfS1 r2) := by
      have h1 := hendR_eq r2; have h2 := hstartL_eq r2; dsimp [pLen] at h2; omega
    have hon1 : onWalk hm word P hcov (hfS1 r1)
        (walkVert hm word P hcov (hfS1 r1) (i1.val - (startL hm hp hpm C r1).val) hk1) :=
      ⟨_, hk1, rfl⟩
    have hon2 : onWalk hm word P hcov (hfS1 r2)
        (walkVert hm word P hcov (hfS1 r1) (i1.val - (startL hm hp hpm C r1).val) hk1) :=
      ⟨_, hk2, heq.symm⟩
    have hr_eq : r1 = r2 := by
      by_contra hne
      have hdisj : Disjoint (pVerts r1) (pVerts r2) := hpVerts_disj hne
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hon2⟩)
    subst hr_eq
    have hst1 := walkState_eq_vert_edge hm word P hcov (hfS1 r1) (i1.val - (startL hm hp hpm C r1).val) hk1
    have hst2 := walkState_eq_vert_edge hm word P hcov (hfS1 r1) (i2.val - (startL hm hp hpm C r1).val) hk2
    have hk_eq : i1.val - (startL hm hp hpm C r1).val = i2.val - (startL hm hp hpm C r1).val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact walkState_no_revisit hm word P hcov (hfS1 r1) _ _ hlt _ _ _ _ hst1 hst2 heq
      · exact walkState_no_revisit hm word P hcov (hfS1 r1) _ _ hgt _ _ _ _ hst2 hst1 heq.symm
    exact Fin.ext (by omega)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective toVert (Finite.injective_iff_bijective.mp htoVert_inj)
  have hσ_app : ∀ (r : Fin p) (i : Fin m)
      (hi : (startL hm hp hpm C r).val ≤ i.val ∧ i.val ≤ (endR hm hp hpm C r).val),
      σ i = walkVert hm word P hcov (hfS1 r) (i.val - (startL hm hp hpm C r).val) (by
        have h1 := hendR_eq r; have h2 := hstartL_eq r; dsimp [pLen] at h2; omega) :=
    fun r i hi => htoVert_eq r i hi
  let edgeSlot : {e // e ∈ linksP m \ C.1} → Fin h := fun e =>
    let r := (interval_partition hm hp hpm C e.1.1).choose
    have hr : (startL hm hp hpm C r).val ≤ e.1.1.val ∧ e.1.1.val ≤ (endR hm hp hpm C r).val :=
      (interval_partition hm hp hpm C e.1.1).choose_spec.1
    have hrl := hr.1
    have hrr := hr.2
    have hltR : e.1.1.val < (endR hm hp hpm C r).val := by
      by_contra hge
      have heq : e.1.1 = endR hm hp hpm C r := Fin.ext (by omega)
      exact (Finset.mem_sdiff.mp e.2).2 ((mem_C_iff_exists_endR hm hp hpm C e.1 (Finset.mem_sdiff.mp e.2).1).mpr ⟨r, heq⟩)
    walkInEdge hm word P hcov (hfS1 r) (e.1.1.val - (startL hm hp hpm C r).val + 1) (by
      have h1 := hendR_eq r; have h2 := hstartL_eq r; dsimp [pLen] at h2; omega)
  have hedgeSlot_spec : ∀ (e : {e // e ∈ linksP m \ C.1}),
      edgeSlot e ∈ S2 P ∧ inc word P (σ e.1.1) (edgeSlot e) ∧ inc word P (σ e.1.2) (edgeSlot e) := by
    intro e
    set r := (interval_partition hm hp hpm C e.1.1).choose
    have hr : (startL hm hp hpm C r).val ≤ e.1.1.val ∧ e.1.1.val ≤ (endR hm hp hpm C r).val :=
      (interval_partition hm hp hpm C e.1.1).choose_spec.1
    have hrl := hr.1
    have hrr := hr.2
    have hel := (Finset.mem_sdiff.mp e.2).1
    have hnotC := (Finset.mem_sdiff.mp e.2).2
    have hltR : e.1.1.val < (endR hm hp hpm C r).val := by
      by_contra hge
      have heq : e.1.1 = endR hm hp hpm C r := Fin.ext (by omega)
      exact hnotC ((mem_C_iff_exists_endR hm hp hpm C e.1 hel).mpr ⟨r, heq⟩)
    have h1 := hendR_eq r; have h2 := hstartL_eq r; dsimp [pLen] at h2
    set k := e.1.1.val - (startL hm hp hpm C r).val
    have hk1 : k + 1 ≤ walkLen hm word P hcov (hfS1 r) := by omega
    have hst_next := walkState_eq_vert_edge hm word P hcov (hfS1 r) (k + 1) hk1
    have hst_cur := walkState_eq_vert_edge hm word P hcov (hfS1 r) k (by omega)
    obtain ⟨ap, jp, hprev, he_eq, hS2_k, _⟩ := walkState_prev hm word P hcov (hfS1 r) hst_next
    rw [hst_cur] at hprev
    simp only [Option.some.injEq, Prod.mk.injEq] at hprev
    rcases hprev with ⟨hap, hjp⟩
    rw [← hap, ← hjp] at he_eq
    have hinv_c := walkState_inv hm word P hcov (hfS1 r) k _ _ hst_cur
    have hinv_n := walkState_inv hm word P hcov (hfS1 r) (k + 1) _ _ hst_next
    have hoe := otherEdge_spec hm word P hcov hinv_c.1
    have hσ1 : σ e.1.1 = walkVert hm word P hcov (hfS1 r) k (by omega) := hσ_app r e.1.1 hr
    have he2_val : e.1.2.val = e.1.1.val + 1 := (Finset.mem_filter.mp hel).2
    have hσ2 : σ e.1.2 = walkVert hm word P hcov (hfS1 r) (k + 1) hk1 := by
      have hr2 : (startL hm hp hpm C r).val ≤ e.1.2.val ∧ e.1.2.val ≤ (endR hm hp hpm C r).val := by omega
      have h := hσ_app r e.1.2 hr2
      have hk_eq : e.1.2.val - (startL hm hp hpm C r).val = k + 1 := by omega
      rw [h]; congr 1
    have hslot_eq : edgeSlot e = walkInEdge hm word P hcov (hfS1 r) (k + 1) hk1 := rfl
    rw [hslot_eq, hσ1, hσ2]
    exact ⟨hS2_k, he_eq ▸ hoe.1, hinv_n.1⟩
  let slotFun : ({e // e ∈ linksP m \ C.1} ⊕ (Fin p × Fin 2)) → Fin h
    | Sum.inl e => edgeSlot e
    | Sum.inr (r, side) => if side.val = 0 then f r else mt (f r)
  have hslot_inj : Function.Injective slotFun := by
    intro u1 u2 heq
    rcases u1 with e1 | ⟨r1, s1⟩ <;> rcases u2 with e2 | ⟨r2, s2⟩
    · dsimp [slotFun] at heq
      have hs1 := hedgeSlot_spec e1
      have hs2 := hedgeSlot_spec e2
      rw [heq] at hs1
      have hst := coversP_structure hm word P hcov
      have hne1 : σ e1.1.1 ≠ σ e1.1.2 := by
        intro h; have := congrArg Fin.val (σ.injective h)
        have hl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp e1.2).1).2; omega
      have hset1 : Finset.univ.filter (fun a => inc word P a (edgeSlot e2)) = {σ e1.1.1, σ e1.1.2} := by
        apply Finset.eq_of_subset_of_card_le
        · intro a ha
          by_contra hnot
          have hsub : ({σ e1.1.1, σ e1.1.2} : Finset (Fin m)) ⊆ Finset.univ.filter (fun b => inc word P b (edgeSlot e2)) := by
            intro b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.2.1⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1.2.2⟩
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ ha)⟩)
          rw [Finset.card_pair hne1, hst.2.2.2.2.1 _ hs2.1] at hlt; omega
        · rw [Finset.card_pair hne1, hst.2.2.2.2.1 _ hs2.1]
      have hmem1 : σ e2.1.1 ∈ ({σ e1.1.1, σ e1.1.2} : Finset (Fin m)) := by
        rw [← hset1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2.2.1⟩
      have hmem2 : σ e2.1.2 ∈ ({σ e1.1.1, σ e1.1.2} : Finset (Fin m)) := by
        rw [← hset1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs2.2.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      have hhl1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp e1.2).1).2
      have hhl2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp e2.2).1).2
      rcases hmem1 with h11 | h12 <;> rcases hmem2 with h21 | h22
      · have := σ.injective (h11.trans h21.symm)
        have hv := congrArg Fin.val this; omega
      · have ha := σ.injective h11
        have hb := σ.injective h22
        exact congrArg Sum.inl (Subtype.ext (Prod.ext ha.symm hb.symm))
      · have ha := σ.injective h12
        have hb := σ.injective h21
        have hva := congrArg Fin.val ha
        have hvb := congrArg Fin.val hb
        omega
      · have := σ.injective (h12.trans h22.symm)
        have hv := congrArg Fin.val this; omega
    · exfalso
      dsimp [slotFun] at heq
      have hS2e := (hedgeSlot_spec e1).1
      have hS1r : (if s2.val = 0 then f r2 else mt (f r2)) ∈ S1 P := by
        split_ifs
        · exact hfS1 r2
        · exact mate_mem_S1 hm word P hcov (hfS1 r2)
      rw [heq] at hS2e
      have hc1 := (Finset.mem_filter.mp hS1r).2
      have hc2 := (Finset.mem_filter.mp hS2e).2
      omega
    · exfalso
      dsimp [slotFun] at heq
      have hS2e := (hedgeSlot_spec e2).1
      have hS1r : (if s1.val = 0 then f r1 else mt (f r1)) ∈ S1 P := by
        split_ifs
        · exact hfS1 r1
        · exact mate_mem_S1 hm word P hcov (hfS1 r1)
      rw [← heq] at hS2e
      have hc1 := (Finset.mem_filter.mp hS1r).2
      have hc2 := (Finset.mem_filter.mp hS2e).2
      omega
    · dsimp [slotFun] at heq
      have hs1 := s1.isLt; have hs2 := s2.isLt
      by_cases hrr : r1 = r2
      · subst hrr
        split_ifs at heq with h1 h2
        · congr 2; exact Fin.ext (by omega)
        · exact False.elim ((mate_ne_self hm word P hcov (hfS1 r1)).symm heq)
        · exact False.elim ((mate_ne_self hm word P hcov (hfS1 r1)) heq)
        · congr 2; exact Fin.ext (by omega)
      · exfalso
        have hp12 := hfpair r1 r2 hrr
        have hp21 := hfpair r2 r1 (Ne.symm hrr)
        split_ifs at heq with h1 h2
        · exact hp12.1 heq
        · exact hp12.2 heq
        · exact hp21.2 heq.symm
        · have hinv1 := mate_invol hm word P hcov (hfS1 r1)
          have hinv2 := mate_invol hm word P hcov (hfS1 r2)
          dsimp [mt] at heq
          exact hp12.1 (by rw [← hinv1, heq, hinv2])
  let slots : SlotMap m h p C.1 := ⟨slotFun, hslot_inj⟩
  have hedgeSite_ex : ∀ e : {e // e ∈ linksP m \ C.1},
      ∃ x : Fin (2 * m), P (edgeSlot e) = {x, succ2m hm x} ∧
        ((word x = σ e.1.1 ∧ word (succ2m hm x) = σ e.1.2) ∨
         (word x = σ e.1.2 ∧ word (succ2m hm x) = σ e.1.1)) := by
    intro e
    have hs := hedgeSlot_spec e
    have hc2 : (P (edgeSlot e)).card = 2 := (Finset.mem_filter.mp hs.1).2
    rcases hcov.1 (edgeSlot e) with h1 | ⟨x, hx⟩
    · omega
    · refine ⟨x, hx, ?_⟩
      have hne_lab : σ e.1.1 ≠ σ e.1.2 := by
        intro heq; have := congrArg Fin.val (σ.injective heq)
        have hl := (Finset.mem_filter.mp (Finset.mem_sdiff.mp e.2).1).2; omega
      have hmem_of_inc : ∀ a, inc word P a (edgeSlot e) → a = word x ∨ a = word (succ2m hm x) := by
        intro a ha
        by_contra hnot; push Not at hnot
        dsimp [inc] at ha; rw [hx] at ha
        have hf : ({x, succ2m hm x} : Finset (Fin (2 * m))).filter (fun z => word z = a) = ∅ := by
          ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, rfl⟩
          · exact hnot.1 rfl
          · exact hnot.2 rfl
        rw [hf, Finset.card_empty] at ha; omega
      rcases hmem_of_inc (σ e.1.1) hs.2.1 with h11 | h12 <;>
        rcases hmem_of_inc (σ e.1.2) hs.2.2 with h21 | h22
      · exact False.elim (hne_lab (h11.trans h21.symm))
      · exact Or.inl ⟨h11.symm, h22.symm⟩
      · exact Or.inr ⟨h21.symm, h12.symm⟩
      · exact False.elim (hne_lab (h12.trans h22.symm))
  let edgeSite : EdgeSite m hm word σ C.1 := fun e =>
    ⟨(hedgeSite_ex e).choose, (hedgeSite_ex e).choose_spec.2⟩
  have hspoke0_ex : ∀ r : Fin p,
      ∃ b : Fin 2, P (f r) = {pickSite word hword (σ (startL hm hp hpm C r)) b} := by
    intro r
    have hc1 : (P (f r)).card = 1 := (Finset.mem_filter.mp (hfS1 r)).2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨b, hb⟩ := exists_pickSite word hword x
    have hincx : inc word P (word x) (f r) := by dsimp [inc]; rw [hx, Finset.filter_singleton]; simp
    have hlab := (labelOf1_spec hm word P hcov (hfS1 r)).2 _ hincx
    have hst0 := walkState_eq_vert_edge hm word P hcov (hfS1 r) 0 (Nat.zero_le _)
    simp only [walkState, Option.some.injEq, Prod.mk.injEq] at hst0
    have hσL := hσ_app r (startL hm hp hpm C r) ⟨le_refl _, startL_le_endR hm hp hpm C r⟩
    have hwx : word x = σ (startL hm hp hpm C r) := by
      rw [hσL, hlab]
      have hsub0 : (startL hm hp hpm C r).val - (startL hm hp hpm C r).val = 0 := Nat.sub_self _
      have hv_eq : walkVert hm word P hcov (hfS1 r)
          ((startL hm hp hpm C r).val - (startL hm hp hpm C r).val) (by omega) =
          walkVert hm word P hcov (hfS1 r) 0 (Nat.zero_le _) := by congr 1
      rw [hv_eq, ← hst0.1]
    rw [hwx] at hb
    exact ⟨b, by rw [hx, hb]⟩
  have hspoke1_ex : ∀ r : Fin p,
      ∃ b : Fin 2, P (mt (f r)) = {pickSite word hword (σ (endR hm hp hpm C r)) b} := by
    intro r
    have hmS1 := mate_mem_S1 hm word P hcov (hfS1 r)
    have hc1 : (P (mt (f r))).card = 1 := (Finset.mem_filter.mp hmS1).2
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨b, hb⟩ := exists_pickSite word hword x
    have hincx : inc word P (word x) (mt (f r)) := by dsimp [inc]; rw [hx, Finset.filter_singleton]; simp
    set L := walkLen hm word P hcov (hfS1 r)
    have hstL := walkState_eq_vert_edge hm word P hcov (hfS1 r) L (le_refl _)
    have hinvL := walkState_inv hm word P hcov (hfS1 r) L _ _ hstL
    have hmt_def : mt (f r) = otherEdge word P (walkVert hm word P hcov (hfS1 r) L (le_refl _))
        (walkInEdge hm word P hcov (hfS1 r) L (le_refl _)) := by
      dsimp [mt, mate]; simp only [hfS1 r, ↓reduceDIte]; rfl
    have hincL : inc word P (walkVert hm word P hcov (hfS1 r) L (le_refl _)) (mt (f r)) := by
      rw [hmt_def]; exact (otherEdge_spec hm word P hcov hinvL.1).1
    have hlab1 := (labelOf1_spec hm word P hcov hmS1).2 _ hincx
    have hlab2 := (labelOf1_spec hm word P hcov hmS1).2 _ hincL
    have hσR := hσ_app r (endR hm hp hpm C r) ⟨startL_le_endR hm hp hpm C r, le_refl _⟩
    have hwx : word x = σ (endR hm hp hpm C r) := by
      rw [hσR, hlab1.trans hlab2.symm]
      have h1 := hendR_eq r; have h2 := hstartL_eq r; dsimp [pLen] at h2
      have hdiff : (endR hm hp hpm C r).val - (startL hm hp hpm C r).val = L := by omega
      congr 1; exact hdiff.symm
    rw [hwx] at hb
    exact ⟨b, by rw [hx, hb]⟩
  let spokeSite : Fin p → Fin 2 × Fin 2 := fun r =>
    ((hspoke0_ex r).choose, (hspoke1_ex r).choose)
  let τ : Tuple m h p hm word := ⟨σ, C, edgeSite, spokeSite, slots⟩
  have htoP : toCover hm hp hpm word hword τ = P := by
    funext j
    by_cases h1 : ∃ e : {e // e ∈ linksP m \ C.1}, slots (Sum.inl e) = j
    · obtain ⟨e, rfl⟩ := h1
      rw [toCover_inl]
      exact ((hedgeSite_ex e).choose_spec.1).symm
    · by_cases h2 : ∃ rs : Fin p × Fin 2, slots (Sum.inr rs) = j
      · obtain ⟨⟨r, side⟩, rfl⟩ := h2
        have hs := side.isLt
        by_cases h0 : side.val = 0
        · have heq : side = ⟨0, by omega⟩ := Fin.ext h0
          rw [heq, toCover_inr0]
          exact ((hspoke0_ex r).choose_spec).symm
        · have heq : side = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, toCover_inr1]
          exact ((hspoke1_ex r).choose_spec).symm
      · have htc : toCover hm hp hpm word hword τ j = ∅ := by
          dsimp [toCover, τ]; simp only [h1, h2, ↓reduceDIte]
        rw [htc]
        have hst := coversP_structure hm word P hcov
        rcases hst.2.1 j with hc0 | hc1 | hc2
        · exact (Finset.card_eq_zero.mp hc0).symm
        · exfalso
          have hjS1 : j ∈ S1 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩
          obtain ⟨r, rfl | rfl⟩ := hS1_cover j hjS1
          · exact h2 ⟨(r, ⟨0, by omega⟩), rfl⟩
          · exact h2 ⟨(r, ⟨1, by omega⟩), by simp [slots, slotFun]⟩
        · exfalso
          have hjS2 : j ∈ S2 P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2⟩
          have hS2_img : (Finset.univ : Finset {e // e ∈ linksP m \ C.1}).image edgeSlot = S2 P := by
            apply Finset.eq_of_subset_of_card_le
            · intro y hy
              rw [Finset.mem_image] at hy
              obtain ⟨e, _, rfl⟩ := hy
              exact (hedgeSlot_spec e).1
            · rw [Finset.card_image_of_injective _ (fun a b hab => Sum.inl.inj (hslot_inj hab)),
                Finset.card_univ, Fintype.card_coe, hst.1]
              have hsub := (Finset.mem_powersetCard.mp C.2).1
              have hCc := (Finset.mem_powersetCard.mp C.2).2
              have h1 := Finset.card_sdiff_add_card_eq_card hsub
              rw [card_linksP m hm, hCc] at h1
              omega
          rw [← hS2_img, Finset.mem_image] at hjS2
          obtain ⟨e, _, hej⟩ := hjS2
          exact h1 ⟨e, hej⟩
  refine ⟨τ, htoP, ?_⟩
  funext r
  rfl

lemma fiber_card {m h p : Nat} (hm : 0 < m) (hp : 0 < p) (hpm : p ≤ m)
    (word : Fin (2 * m) → Fin m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2)
    (P : Fin h → Finset (Fin (2 * m))) (hcov : coversP (p := p) hm word P) :
    (Finset.univ.filter (fun τ : Tuple m h p hm word =>
      toCover hm hp hpm word hword τ = P)).card = p.factorial * 2 ^ p := by
  let mt := mate hm word P hcov
  let Good : Finset (Fin p → Fin h) := Finset.univ.filter (fun f =>
    (∀ r, f r ∈ S1 P) ∧ (∀ r1 r2, r1 ≠ r2 → f r1 ≠ f r2 ∧ f r1 ≠ mt (f r2)))
  have hGood_card : Good.card = p.factorial * 2 ^ p :=
    card_goodStarts mt p (S1 P) hcov.2.2.1
      (fun x hx => mate_mem_S1 hm word P hcov hx)
      (fun x hx => mate_ne_self hm word P hcov hx)
      (fun x hx => mate_invol hm word P hcov hx)
  let phiF : Tuple m h p hm word → (Fin p → Fin h) :=
    fun τ r => τ.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩))
  let Fib := Finset.univ.filter (fun τ : Tuple m h p hm word =>
    toCover hm hp hpm word hword τ = P)
  have hphi_mem : ∀ τ ∈ Fib, phiF τ ∈ Good := by
    intro τ hτ
    have hP : toCover hm hp hpm word hword τ = P := (Finset.mem_filter.mp hτ).2
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro r
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, phiF]
      have h1 : (toCover hm hp hpm word hword τ (τ.2.2.2.2 (Sum.inr (r, ⟨0, by omega⟩)))).card = 1 := by
        rw [toCover_inr0, Finset.card_singleton]
      rwa [hP] at h1
    · intro r1 r2 hne
      have hmt := (toCover_walkState hm hp hpm word hword τ r2).2.2
      have hmt' : mt (phiF τ r2) = τ.2.2.2.2 (Sum.inr (r2, ⟨1, by omega⟩)) := by
        subst hP; exact hmt
      rw [hmt']
      constructor
      · intro heq
        have := Prod.mk.inj (Sum.inr.inj (τ.2.2.2.2.injective heq))
        exact hne this.1
      · intro heq
        have := Prod.mk.inj (Sum.inr.inj (τ.2.2.2.2.injective heq))
        simp at this
  have hphi_inj : Set.InjOn phiF (Fib : Set (Tuple m h p hm word)) := by
    intro τ1 hτ1 τ2 hτ2 hfeq
    exact fiber_inj hm hp hpm word hword P hcov
      (Finset.mem_filter.mp hτ1).2 (Finset.mem_filter.mp hτ2).2 hfeq
  have himg : Fib.image phiF = Good := by
    ext f
    rw [Finset.mem_image]
    constructor
    · rintro ⟨τ, hτ, rfl⟩; exact hphi_mem τ hτ
    · intro hf
      obtain ⟨hfS1, hfpair⟩ := (Finset.mem_filter.mp hf).2
      obtain ⟨τ, htoP, hfeq⟩ := fiber_surj hm hp hpm word hword P hcov f hfS1 hfpair
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoP⟩, hfeq⟩
  rw [← hGood_card, ← himg, Finset.card_image_of_injOn hphi_inj]

lemma main_eq (m h p : Nat) (word : Fin (2 * m) → Fin m)
    (hp : 0 < p) (hpm : p ≤ m)
    (hword : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) :
    p.factorial * (Finset.univ.filter (coversP (h := h) (p := p) (by omega) word)).card =
      h.descFactorial (m + p) * 2 ^ p *
        ∑ σ : Equiv.Perm (Fin m), ∑ C ∈ (linksP m).powersetCard (p - 1),
          ∏ e ∈ linksP m \ C, multP (by omega) word (σ e.1) (σ e.2) := by
  have hm : 0 < m := by omega
  have h1 : Fintype.card (Tuple m h p hm word) =
      ∑ P ∈ Finset.univ.filter (coversP (h := h) (p := p) hm word),
        (Finset.univ.filter (fun τ : Tuple m h p hm word =>
          toCover hm hp hpm word hword τ = P)).card := by
    rw [← Finset.card_univ, ← Finset.card_biUnion]
    · congr 1
      ext τ
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨toCover hm hp hpm word hword τ, toCover_coversP hm hp hpm word hword τ, rfl⟩
    · intro P1 _ P2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro τ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have h2 : ∑ P ∈ Finset.univ.filter (coversP (h := h) (p := p) hm word),
        (Finset.univ.filter (fun τ : Tuple m h p hm word =>
          toCover hm hp hpm word hword τ = P)).card =
      (Finset.univ.filter (coversP (h := h) (p := p) hm word)).card * (p.factorial * 2 ^ p) := by
    rw [Finset.sum_congr rfl (fun P hP => fiber_card hm hp hpm word hword P (Finset.mem_filter.mp hP).2),
      Finset.sum_const, smul_eq_mul]
  rw [h2, card_Tuple m h p hm hp hpm word] at h1
  have h4 : (4 : Nat) ^ p = 2 ^ p * 2 ^ p := by
    rw [← mul_pow]; norm_num
  have hpos : 0 < 2 ^ p := pow_pos (by omega) p
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc p.factorial * (Finset.univ.filter (coversP (h := h) (p := p) hm word)).card * 2 ^ p
      = (Finset.univ.filter (coversP (h := h) (p := p) hm word)).card * (p.factorial * 2 ^ p) := by ring
    _ = h.descFactorial (m + p) * 4 ^ p *
        ∑ σ : Equiv.Perm (Fin m), ∑ C ∈ (linksP m).powersetCard (p - 1),
          ∏ e ∈ linksP m \ C, multP hm word (σ e.1) (σ e.2) := h1.symm
    _ = h.descFactorial (m + p) * 2 ^ p *
        (∑ σ : Equiv.Perm (Fin m), ∑ C ∈ (linksP m).powersetCard (p - 1),
          ∏ e ∈ linksP m \ C, multP hm word (σ e.1) (σ e.2)) * 2 ^ p := by
        rw [h4]; ring

lemma card_filter_eq_of_iff {α : Type*} {f1 f2 : Fintype α}
    {p q : α → Prop} {d1 : DecidablePred p} {d2 : DecidablePred q}
    (h : ∀ x, p x ↔ q x) :
    (@Finset.filter α p d1 (@Finset.univ α f1)).card =
    (@Finset.filter α q d2 (@Finset.univ α f2)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

lemma sum_univ_eq_of_eq {α : Type*} {f1 f2 : Fintype α}
    {g1 g2 : α → Nat} (h : ∀ x, g1 x = g2 x) :
    @Finset.sum α Nat _ (@Finset.univ α f1) g1 =
    @Finset.sum α Nat _ (@Finset.univ α f2) g2 := by
  have hu : @Finset.univ α f1 = @Finset.univ α f2 := by ext x; simp
  rw [hu]
  exact Finset.sum_congr rfl (fun x _ => h x)

lemma main_eq_bridge (m h p : Nat) (word : Fin (2 * m) → Fin m)
    (hp : 0 < p) (hpm : p ≤ m)
    {dw : ∀ a : Fin m, DecidablePred (fun x : Fin (2 * m) => word x = a)}
    (hword : ∀ a, (@Finset.filter (Fin (2 * m)) (fun x => word x = a) (dw a) Finset.univ).card = 2)
    {fCov : Fintype (Fin h → Finset (Fin (2 * m)))}
    {pCov : (Fin h → Finset (Fin (2 * m))) → Prop}
    {dCov : DecidablePred pCov}
    (hpCov : ∀ P, pCov P ↔ coversP (h := h) (p := p) (by omega) word P)
    {fPerm : Fintype (Equiv.Perm (Fin m))}
    {gPerm : Equiv.Perm (Fin m) → Nat}
    (hgPerm : ∀ σ, gPerm σ = ∑ C ∈ (linksP m).powersetCard (p - 1),
      ∏ e ∈ linksP m \ C, multP (by omega) word (σ e.1) (σ e.2)) :
    p.factorial * (@Finset.filter _ pCov dCov (@Finset.univ _ fCov)).card =
      h.descFactorial (m + p) * 2 ^ p *
        @Finset.sum (Equiv.Perm (Fin m)) Nat _ (@Finset.univ _ fPerm) gPerm := by
  have hmain := main_eq m h p word hp hpm (fun a => by
    have ha := hword a
    convert ha using 2
    ext x
    simp)
  have hL : (@Finset.filter _ pCov dCov (@Finset.univ _ fCov)).card =
      (@Finset.filter _ (coversP (h := h) (p := p) (by omega) word) _ (@Finset.univ _ Pi.instFintype)).card :=
    card_filter_eq_of_iff hpCov
  have hR : @Finset.sum (Equiv.Perm (Fin m)) Nat _ (@Finset.univ _ fPerm) gPerm =
      ∑ σ : Equiv.Perm (Fin m), ∑ C ∈ (linksP m).powersetCard (p - 1),
        ∏ e ∈ linksP m \ C, multP (by omega) word (σ e.1) (σ e.2) :=
    sum_univ_eq_of_eq hgPerm
  rw [hL, hR]
  convert hmain

end PEqualNP.Outside.L_lib_1921

theorem PEqualNP.Outside.L_lib_1921 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m h p : Nat) (word : Fin (2*m) → Fin m), 0 < p → p ≤ m →
  (∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) →
  let Col := Finset (Fin (2*m))
  let follows := fun x y : Fin (2*m) => y.val = (x.val+1) % (2*m)
  let mult := fun a b : Fin m => (Finset.univ.filter (fun x =>
    ∃ y, follows x y ∧ ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card
  let links := (Finset.univ : Finset (Fin m × Fin m)).filter (fun e =>
    e.2.val = e.1.val+1)
  let total := ∑ σ : Equiv.Perm (Fin m), ∑ C ∈ links.powersetCard (p-1),
    ∏ e ∈ links \ C, mult (σ e.1) (σ e.2)
  let good := fun π : Equiv.Perm (Fin (2*m)) => ∀ i, word (π i) = word i
  let covers := fun P : Fin h → Col =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
    (∑ j, (P j).card) = 2*m ∧ (Finset.univ.filter (fun j => (P j).card = 1)).card = 2*p ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin (2*m))), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  p.factorial * (Finset.univ.filter covers).card =
    h.descFactorial (m+p) * 2^p * total) := by
  dsimp only
  intro m h p word hp hpm hword
  have hm : 0 < m := by omega
  apply PEqualNP.Outside.L_lib_1921.main_eq_bridge m h p word hp hpm hword
  · intro P
    dsimp only [PEqualNP.Outside.L_lib_1921.coversP]
    have hword_std : ∀ a : Fin m,
        (@Finset.filter (Fin (2 * m)) (fun x => word x = a) (fun x => instDecidableEqFin m (word x) a) Finset.univ).card = 2 := by
      intro a
      have ha := hword a
      convert ha using 2
      ext x
      simp
    have hshape_iff : (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2 * m), y.val = (x.val + 1) % (2 * m) ∧
          P j = @insert (Fin (2 * m)) _ (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b))) x {y}) ↔
        (∀ j, (P j).card ≤ 1 ∨ ∃ x : Fin (2 * m),
          P j = @insert (Fin (2 * m)) _ (@Finset.instInsert _ (instDecidableEqFin (2 * m))) x
            {PEqualNP.Outside.L_lib_1921.succ2m hm x}) := by
      constructor
      · intro h1 j
        rcases h1 j with hle | ⟨x, y, hy, hxy⟩
        · exact Or.inl hle
        · right
          have hy' : y = PEqualNP.Outside.L_lib_1921.succ2m hm x := Fin.ext hy
          refine ⟨x, ?_⟩
          rw [hxy, hy']
          ext z
          simp
      · intro h1 j
        rcases h1 j with hle | ⟨x, hx⟩
        · exact Or.inl hle
        · right
          refine ⟨x, PEqualNP.Outside.L_lib_1921.succ2m hm x, rfl, ?_⟩
          rw [hx]
          ext z
          simp
    have hS1_eq : (@Finset.filter (Fin h) (fun j => (P j).card = 1) (fun j => Classical.propDecidable _) Finset.univ).card =
        (@Finset.filter (Fin h) (fun j => (P j).card = 1) (fun j => instDecidableEqNat (P j).card 1) Finset.univ).card :=
      PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff (fun _ => Iff.rfl)
    have hcut_iff := PEqualNP.Outside.L_lib_1921.cut_cond_iff word hword_std P
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨hshape_iff.mp h1, h2, hS1_eq ▸ h3, ?_⟩
      intro T hT
      have h5 := hcut_iff.mp (fun U π ρ hπ hρ hne => by
        have hne' : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U ≠
            @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U := by
          have hA : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U =
              Finset.image (fun i => π i) U := by ext x; simp
          have hB : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U =
              Finset.image (fun i => ρ i) U := by ext x; simp
          rwa [hA, hB]
        apply le_trans (h4 U π ρ hπ hρ hne')
        apply le_of_eq
        apply PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff
        intro j
        apply Iff.of_eq
        congr 1
        · congr 2; ext x; simp
        · congr 2; ext x; simp) T hT
      apply le_trans h5
      apply le_of_eq
      apply PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff
      intro j
      apply Iff.of_eq
      congr 3
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨hshape_iff.mpr h1, h2, hS1_eq.symm ▸ h3, ?_⟩
      intro U π ρ hπ hρ hne
      have hne' : Finset.image (fun i => π i) U ≠ Finset.image (fun i => ρ i) U := by
        have hA : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => π i) U =
            Finset.image (fun i => π i) U := by ext x; simp
        have hB : @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (fun i => ρ i) U =
            Finset.image (fun i => ρ i) U := by ext x; simp
        rwa [hA, hB] at hne
      have h5 := hcut_iff.mpr (fun T hT => by
        apply le_trans (h4 T hT)
        apply le_of_eq
        apply PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff
        intro j
        apply Iff.of_eq
        congr 3) U π ρ hπ hρ hne'
      apply le_trans h5
      apply le_of_eq
      apply PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff
      intro j
      apply Iff.of_eq
      congr 1
      · congr 2; ext x; simp
      · congr 2; ext x; simp
  · intro σ
    have hlinks_eq : (@Finset.filter (Fin m × Fin m) (fun e => e.2.val = e.1.val + 1)
        (fun _ => Classical.propDecidable _) Finset.univ) = PEqualNP.Outside.L_lib_1921.linksP m := by
      ext e
      simp only [PEqualNP.Outside.L_lib_1921.linksP, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hlinks_eq]
    apply Finset.sum_congr rfl
    intro C _
    have hsdiff : (@SDiff.sdiff (Finset (Fin m × Fin m)) (@Finset.instSDiff _ (fun a b => Classical.propDecidable (a = b)))
        (PEqualNP.Outside.L_lib_1921.linksP m) C) =
        PEqualNP.Outside.L_lib_1921.linksP m \ C := by
      ext e; simp
    rw [hsdiff]
    apply Finset.prod_congr rfl
    intro e _
    dsimp [PEqualNP.Outside.L_lib_1921.multP]
    apply PEqualNP.Outside.L_lib_1921.card_filter_eq_of_iff
    intro x
    constructor
    · rintro ⟨y, hy, hxy⟩
      have heq : y = PEqualNP.Outside.L_lib_1921.succ2m hm x := Fin.ext hy
      rwa [← heq]
    · intro hx
      exact ⟨PEqualNP.Outside.L_lib_1921.succ2m hm x, rfl, hx⟩
