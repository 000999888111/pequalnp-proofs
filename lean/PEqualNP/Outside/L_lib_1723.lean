import Mathlib.Tactic
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1723_aux

noncomputable section

open scoped Classical

def good {n : Nat} (E : Fin n → Fin n → Prop) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, E i (π i)

def share {n : Nat} (E : Fin n → Fin n → Prop) (x y : Fin n) : Prop :=
  ∃ i π ρ, good E π ∧ good E ρ ∧ π i = x ∧ ρ i = y

def comp {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun y => Relation.ReflTransGen (share E) x y)

def parts {n : Nat} (E : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).image (comp E)

def pairs {n : Nat} (E : Fin n → Fin n → Prop) : Finset (Finset (Fin n)) :=
  (parts E).filter (fun B => B.card = 2)

def img {n : Nat} (U : Finset (Fin n)) (π : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  U.image (fun i => π i)

def active {n : Nat} (E : Fin n → Fin n → Prop) (Q : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (pairs E).filter (fun B => (B ∩ Q).card = 1)

lemma share_symm {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : share E x y) : share E y x := by
  rcases h with ⟨i, π, ρ, hπ, hρ, hx, hy⟩
  exact ⟨i, ρ, π, hρ, hπ, hy, hx⟩

lemma rtg_symm {α : Type*} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a)
    {x y : α} (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hs _ _ hbc) ih

lemma rtg_share_symm {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : Relation.ReflTransGen (share E) x y) : Relation.ReflTransGen (share E) y x :=
  rtg_symm (fun _ _ => share_symm) h

lemma mem_comp_self {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) : x ∈ comp E x := by
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.refl

lemma comp_eq_of_mem {n : Nat} {E : Fin n → Fin n → Prop} {x y : Fin n}
    (h : y ∈ comp E x) : comp E y = comp E x := by
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and] at h
  ext z
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz; exact Relation.ReflTransGen.trans h hz
  · intro hz; exact Relation.ReflTransGen.trans (rtg_share_symm h) hz

lemma mem_comp_of_parts {n : Nat} {E : Fin n → Fin n → Prop} {B : Finset (Fin n)} {x : Fin n}
    (hB : B ∈ parts E) (hx : x ∈ B) : B = comp E x := by
  rcases Finset.mem_image.mp hB with ⟨a, _, rfl⟩
  exact (comp_eq_of_mem hx).symm

lemma parts_disjoint {n : Nat} {E : Fin n → Fin n → Prop} {B₁ B₂ : Finset (Fin n)}
    (h₁ : B₁ ∈ parts E) (h₂ : B₂ ∈ parts E) (hne : B₁ ≠ B₂) : Disjoint B₁ B₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [mem_comp_of_parts h₁ hx₁, mem_comp_of_parts h₂ hx₂]

lemma mem_comp_of_good {n : Nat} {E : Fin n → Fin n → Prop} {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) (i : Fin n) : π i ∈ comp E (ρ i) := by
  simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Relation.ReflTransGen.single ⟨i, ρ, π, hρ, hπ, rfl, rfl⟩

lemma card_eq_sum_parts {n : Nat} (E : Fin n → Fin n → Prop) (X : Finset (Fin n)) :
    X.card = ∑ B ∈ parts E, (X ∩ B).card := by
  have hdisj : Set.PairwiseDisjoint (parts E : Set (Finset (Fin n))) (fun B => X ∩ B) := by
    intro B₁ hB₁ B₂ hB₂ hne
    exact (parts_disjoint hB₁ hB₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_inter]
  constructor
  · intro hx
    exact ⟨comp E x, Finset.mem_image_of_mem _ (Finset.mem_univ x), hx, mem_comp_self E x⟩
  · rintro ⟨_, _, hx, _⟩
    exact hx

lemma rtg_step_of_two {α : Type*} {R : α → α → Prop} {x y z : α}
    (hxz : Relation.ReflTransGen R x z) (hzx : z ≠ x)
    (hsub : ∀ w, Relation.ReflTransGen R x w → w = x ∨ w = y) : R x y := by
  induction hxz with
  | refl => exact absurd rfl hzx
  | @tail b c hxb hbc ih =>
    have hcy : c = y := (hsub c (hxb.tail hbc)).resolve_left hzx
    by_cases hbx : b = x
    · subst hbx; subst hcy; exact hbc
    · exact ih hbx

lemma pair_complete {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (hπ₀ : good E π₀) {B : Finset (Fin n)} (hB : B ∈ pairs E) :
    ∀ i, π₀ i ∈ B → ∀ z ∈ B, E i z := by
  have hBp : B ∈ parts E := (Finset.mem_filter.mp hB).1
  have hBc : B.card = 2 := (Finset.mem_filter.mp hB).2
  rcases Finset.card_eq_two.mp hBc with ⟨x, y, hxy, hBxy⟩
  have hxB : x ∈ B := by rw [hBxy]; simp
  have hyB : y ∈ B := by rw [hBxy]; simp
  have hBcx : B = comp E x := mem_comp_of_parts hBp hxB
  have hrtg : Relation.ReflTransGen (share E) x y := by
    have : y ∈ comp E x := hBcx ▸ hyB
    exact (Finset.mem_filter.mp this).2
  have hsub : ∀ w, Relation.ReflTransGen (share E) x w → w = x ∨ w = y := by
    intro w hw
    have : w ∈ B := by rw [hBcx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
    rw [hBxy] at this
    simpa using this
  have hsh : share E x y := rtg_step_of_two hrtg hxy.symm hsub
  rcases hsh with ⟨i₁, π, ρ, hπ, hρ, hπ1, hρ1⟩
  let i₂ : Fin n := π.symm y
  have hπ2 : π i₂ = y := π.apply_symm_apply y
  have hi12 : i₁ ≠ i₂ := by
    intro heq
    apply hxy
    rw [← hπ1, heq, hπ2]
  have hρ2B : ρ i₂ ∈ B := by
    rw [hBcx, ← comp_eq_of_mem (hBcx ▸ hyB), ← hπ2]
    exact mem_comp_of_good hρ hπ i₂
  have hρ2 : ρ i₂ = x := by
    rw [hBxy] at hρ2B
    simp only [Finset.mem_insert, Finset.mem_singleton] at hρ2B
    rcases hρ2B with h1 | h2
    · exact h1
    · exfalso; apply hi12; exact ρ.injective (hρ1.trans h2.symm)
  intro i hiB z hzB
  have hπiB : π i ∈ B := by
    rw [mem_comp_of_parts hBp hiB]
    exact mem_comp_of_good hπ hπ₀ i
  rw [hBxy] at hπiB hzB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hπiB hzB
  rcases hπiB with hix | hiy
  · have hi : i = i₁ := π.injective (hix.trans hπ1.symm)
    rw [hi]
    rcases hzB with rfl | rfl
    · rw [← hπ1]; exact hπ i₁
    · rw [← hρ1]; exact hρ i₁
  · have hi : i = i₂ := π.injective (hiy.trans hπ2.symm)
    rw [hi]
    rcases hzB with rfl | rfl
    · rw [← hρ2]; exact hρ i₂
    · rw [← hπ2]; exact hπ i₂

def pairOther {n : Nat} (E : Fin n → Fin n → Prop) (x : Fin n) : Fin n :=
  if h : ((comp E x).erase x).Nonempty then Classical.choose h else x

lemma pairOther_mem {n : Nat} {E : Fin n → Fin n → Prop} {x : Fin n}
    (hx : comp E x ∈ pairs E) : pairOther E x ∈ comp E x ∧ pairOther E x ≠ x := by
  have hcard : (comp E x).card = 2 := (Finset.mem_filter.mp hx).2
  have hne : ((comp E x).erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_comp_self E x), hcard]
    omega
  have hspec := Classical.choose_spec hne
  rw [pairOther, dif_pos hne]
  exact ⟨Finset.mem_of_mem_erase hspec, Finset.ne_of_mem_erase hspec⟩

lemma pairOther_invol {n : Nat} {E : Fin n → Fin n → Prop} {x : Fin n}
    (hx : comp E x ∈ pairs E) : pairOther E (pairOther E x) = x := by
  have ⟨hy_mem, hy_ne⟩ := pairOther_mem hx
  have hcomp_eq : comp E (pairOther E x) = comp E x := comp_eq_of_mem hy_mem
  have hy_pair : comp E (pairOther E x) ∈ pairs E := hcomp_eq ▸ hx
  have ⟨hz_mem, hz_ne⟩ := pairOther_mem hy_pair
  rw [hcomp_eq] at hz_mem
  have hcard : (comp E x).card = 2 := (Finset.mem_filter.mp hx).2
  have hsub : ({x, pairOther E x} : Finset (Fin n)) ⊆ comp E x := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_comp_self E w
    · exact hy_mem
  have heq : ({x, pairOther E x} : Finset (Fin n)) = comp E x := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Finset.card_pair hy_ne.symm]
  rw [← heq] at hz_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz_mem
  exact hz_mem.resolve_right hz_ne

def swapMap {n : Nat} (E : Fin n → Fin n → Prop)
    (D : Finset (Finset (Fin n))) (x : Fin n) : Fin n :=
  if comp E x ∈ D then pairOther E x else x

lemma swapMap_invol {n : Nat} {E : Fin n → Fin n → Prop} {D : Finset (Finset (Fin n))}
    (hD : D ⊆ pairs E) (x : Fin n) : swapMap E D (swapMap E D x) = x := by
  by_cases hx : comp E x ∈ D
  · have hxp : comp E x ∈ pairs E := hD hx
    have ⟨hy_mem, _⟩ := pairOther_mem hxp
    have hcy : comp E (pairOther E x) = comp E x := comp_eq_of_mem hy_mem
    simp only [swapMap, if_pos hx, hcy]
    exact pairOther_invol hxp
  · simp [swapMap, hx]

def swapPerm {n : Nat} (E : Fin n → Fin n → Prop)
    (D : Finset (Finset (Fin n))) (hD : D ⊆ pairs E) : Equiv.Perm (Fin n) :=
  ⟨swapMap E D, swapMap E D, swapMap_invol hD, swapMap_invol hD⟩

lemma exists_good_swap {n : Nat} {E : Fin n → Fin n → Prop} {π₀ : Equiv.Perm (Fin n)}
    (hπ₀ : good E π₀) {D : Finset (Finset (Fin n))} (hD : D ⊆ pairs E) :
    ∃ (U : Finset (Fin n)) (ρ : Equiv.Perm (Fin n)),
      good E ρ ∧
      (∀ B ∈ parts E, img U π₀ ∩ B ≠ img U ρ ∩ B ↔ B ∈ D) := by
  let σ := swapPerm E D hD
  let ρ : Equiv.Perm (Fin n) := π₀.trans σ
  have hρ : good E ρ := by
    intro i
    change E i (swapMap E D (π₀ i))
    by_cases h : comp E (π₀ i) ∈ D
    · rw [swapMap, if_pos h]
      have hpair : comp E (π₀ i) ∈ pairs E := hD h
      exact pair_complete hπ₀ hpair i (mem_comp_self E (π₀ i)) _ (pairOther_mem hpair).1
    · rw [swapMap, if_neg h]
      exact hπ₀ i
  have hrep : ∀ B ∈ D, B.Nonempty := by
    intro B hB
    have hc : B.card = 2 := (Finset.mem_filter.mp (hD hB)).2
    exact Finset.card_pos.mp (by omega)
  let f : Finset (Fin n) → Finset (Fin n) := fun B =>
    if h : B.Nonempty then {π₀.symm (Classical.choose h)} else ∅
  let U : Finset (Fin n) := D.biUnion f
  refine ⟨U, ρ, hρ, ?_⟩
  intro B hBp
  have hπ0_img : ∀ x, x ∈ img U π₀ ↔ ∃ B' ∈ D, ∃ h : B'.Nonempty, x = Classical.choose h := by
    intro x
    simp only [img, U, Finset.mem_image, Finset.mem_biUnion, f]
    constructor
    · rintro ⟨i, ⟨B', hB'D, hi⟩, rfl⟩
      have hne : B'.Nonempty := hrep B' hB'D
      rw [dif_pos hne, Finset.mem_singleton] at hi
      subst hi
      exact ⟨B', hB'D, hne, π₀.apply_symm_apply _⟩
    · rintro ⟨B', hB'D, hne, rfl⟩
      refine ⟨π₀.symm (Classical.choose hne), ⟨B', hB'D, ?_⟩, π₀.apply_symm_apply _⟩
      rw [dif_pos hne]; simp
  have hρ_img : ∀ x, x ∈ img U ρ ↔ ∃ B' ∈ D, ∃ h : B'.Nonempty, x = swapMap E D (Classical.choose h) := by
    intro x
    simp only [img, U, Finset.mem_image, Finset.mem_biUnion, f]
    constructor
    · rintro ⟨i, ⟨B', hB'D, hi⟩, rfl⟩
      have hne : B'.Nonempty := hrep B' hB'D
      rw [dif_pos hne, Finset.mem_singleton] at hi
      subst hi
      exact ⟨B', hB'D, hne, by simp [ρ, σ, swapPerm]⟩
    · rintro ⟨B', hB'D, hne, rfl⟩
      refine ⟨π₀.symm (Classical.choose hne), ⟨B', hB'D, ?_⟩, by simp [ρ, σ, swapPerm]⟩
      rw [dif_pos hne]; simp
  by_cases hBD : B ∈ D
  · constructor
    · intro _; exact hBD
    · intro _
      have hne : B.Nonempty := hrep B hBD
      set x := Classical.choose hne
      have hxB : x ∈ B := Classical.choose_spec hne
      have hcx : comp E x = B := (mem_comp_of_parts hBp hxB).symm
      have hx_in : x ∈ img U π₀ ∩ B := by
        rw [Finset.mem_inter]
        exact ⟨(hπ0_img x).mpr ⟨B, hBD, hne, rfl⟩, hxB⟩
      have hx_not : x ∉ img U ρ ∩ B := by
        intro hmem
        have hxρ := (hρ_img x).mp (Finset.mem_inter.mp hmem).1
        rcases hxρ with ⟨B', hB'D, hne', heq⟩
        set y := Classical.choose hne'
        have hyB' : y ∈ B' := Classical.choose_spec hne'
        have hB'p : B' ∈ parts E := (Finset.mem_filter.mp (hD hB'D)).1
        have hcy : comp E y = B' := (mem_comp_of_parts hB'p hyB').symm
        have hsw : swapMap E D y ∈ B' := by
          rw [swapMap, if_pos (hcy.symm ▸ hB'D), ← hcy]
          exact (pairOther_mem (hcy.symm ▸ hD hB'D)).1
        have hBB' : B = B' := by
          by_contra hneq
          exact Finset.disjoint_left.mp (parts_disjoint hBp hB'p hneq) hxB (heq ▸ hsw)
        subst hBB'
        have hyx : y = x := rfl
        rw [hyx, swapMap, if_pos (hcx.symm ▸ hBD)] at heq
        exact (pairOther_mem (hcx.symm ▸ hD hBD)).2 heq.symm
      intro heq
      exact hx_not (heq ▸ hx_in)
  · constructor
    · intro hneq
      exfalso; apply hneq
      have hem1 : img U π₀ ∩ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hxB⟩
        rcases (hπ0_img x).mp hx1 with ⟨B', hB'D, hne', rfl⟩
        have hB'p : B' ∈ parts E := (Finset.mem_filter.mp (hD hB'D)).1
        have hneq' : B ≠ B' := fun h => hBD (h ▸ hB'D)
        exact Finset.disjoint_left.mp (parts_disjoint hBp hB'p hneq') hxB (Classical.choose_spec hne')
      have hem2 : img U ρ ∩ B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hx1, hxB⟩
        rcases (hρ_img x).mp hx1 with ⟨B', hB'D, hne', rfl⟩
        set y := Classical.choose hne'
        have hyB' : y ∈ B' := Classical.choose_spec hne'
        have hB'p : B' ∈ parts E := (Finset.mem_filter.mp (hD hB'D)).1
        have hcy : comp E y = B' := (mem_comp_of_parts hB'p hyB').symm
        have hsw : swapMap E D y ∈ B' := by
          rw [swapMap, if_pos (hcy.symm ▸ hB'D), ← hcy]
          exact (pairOther_mem (hcy.symm ▸ hD hB'D)).1
        have hneq' : B ≠ B' := fun h => hBD (h ▸ hB'D)
        exact Finset.disjoint_left.mp (parts_disjoint hBp hB'p hneq') hxB hsw
      rw [hem1, hem2]
    · intro h; exact absurd h hBD

lemma img_inter_card_eq {n : Nat} {E : Fin n → Fin n → Prop}
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) {B : Finset (Fin n)} (hBp : B ∈ parts E) :
    (img U π ∩ B).card = (img U ρ ∩ B).card := by
  have h1 : img U π ∩ B = (U.filter (fun i => π i ∈ B)).image π := by
    ext x
    simp only [img, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hxB⟩; exact ⟨i, ⟨hi, hxB⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hxB⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxB⟩
  have h2 : img U ρ ∩ B = (U.filter (fun i => ρ i ∈ B)).image ρ := by
    ext x
    simp only [img, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hxB⟩; exact ⟨i, ⟨hi, hxB⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hxB⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxB⟩
  rw [h1, h2, Finset.card_image_of_injective _ π.injective, Finset.card_image_of_injective _ ρ.injective]
  congr 1
  ext i
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hi, hπi⟩
    refine ⟨hi, ?_⟩
    rw [mem_comp_of_parts hBp hπi]
    exact mem_comp_of_good hρ hπ i
  · rintro ⟨hi, hρi⟩
    refine ⟨hi, ?_⟩
    rw [mem_comp_of_parts hBp hρi]
    exact mem_comp_of_good hπ hρ i

lemma img_inter_eq_of_card_le_one {n : Nat} {E : Fin n → Fin n → Prop}
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) {B : Finset (Fin n)} (hBp : B ∈ parts E)
    (hB1 : B.card ≤ 1) : img U π ∩ B = img U ρ ∩ B := by
  have hcard := img_inter_card_eq U hπ hρ hBp
  have h1 : img U π ∩ B ⊆ B := Finset.inter_subset_right
  have h2 : img U ρ ∩ B ⊆ B := Finset.inter_subset_right
  have hc1 : (img U π ∩ B).card ≤ 1 := (Finset.card_le_card h1).trans hB1
  interval_cases h : (img U π ∩ B).card
  · have h20 : (img U ρ ∩ B).card = 0 := hcard.symm
    rw [Finset.card_eq_zero.mp h, Finset.card_eq_zero.mp h20]
  · have hBeq : B.card = 1 := le_antisymm hB1 (h ▸ Finset.card_le_card h1)
    rw [Finset.eq_of_subset_of_card_le h1 (by omega),
        Finset.eq_of_subset_of_card_le h2 (by omega)]

lemma pair_diff_sum_card {n : Nat} {E : Fin n → Fin n → Prop}
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) {B : Finset (Fin n)} (hBp : B ∈ pairs E)
    (hne : img U π ∩ B ≠ img U ρ ∩ B) (Q : Finset (Fin n)) :
    (img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card = (B ∩ Q).card := by
  have hBparts : B ∈ parts E := (Finset.mem_filter.mp hBp).1
  have hBcard : B.card = 2 := (Finset.mem_filter.mp hBp).2
  have hceq := img_inter_card_eq U hπ hρ hBparts
  have hsub1 : img U π ∩ B ⊆ B := Finset.inter_subset_right
  have hsub2 : img U ρ ∩ B ⊆ B := Finset.inter_subset_right
  have hc1_le : (img U π ∩ B).card ≤ 2 := hBcard ▸ Finset.card_le_card hsub1
  have hc1 : (img U π ∩ B).card = 1 := by
    by_contra hne1
    have h02 : (img U π ∩ B).card = 0 ∨ (img U π ∩ B).card = 2 := by omega
    rcases h02 with h0 | h2
    · apply hne
      rw [Finset.card_eq_zero.mp h0, Finset.card_eq_zero.mp (hceq.symm.trans h0)]
    · apply hne
      rw [Finset.eq_of_subset_of_card_le hsub1 (by omega),
          Finset.eq_of_subset_of_card_le hsub2 (by omega)]
  have hc2 : (img U ρ ∩ B).card = 1 := hceq.symm.trans hc1
  rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
  rcases Finset.card_eq_one.mp hc2 with ⟨y, hy⟩
  have hxy : x ≠ y := by
    intro h; subst h; exact hne (hx.trans hy.symm)
  have hB_eq : B = {x, y} := by
    apply (Finset.eq_of_subset_of_card_le _ (by rw [hBcard, Finset.card_pair hxy])).symm
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hsub1 (hx.symm ▸ Finset.mem_singleton_self z)
    · exact hsub2 (hy.symm ▸ Finset.mem_singleton_self z)
  have hrew1 : img U π ∩ Q ∩ B = {x} ∩ Q := by
    rw [Finset.inter_right_comm, hx]
  have hrew2 : img U ρ ∩ Q ∩ B = {y} ∩ Q := by
    rw [Finset.inter_right_comm, hy]
  rw [hrew1, hrew2, hB_eq]
  have hdisj : Disjoint ({x} ∩ Q) ({y} ∩ Q) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzx : z = x := Finset.mem_singleton.mp (Finset.mem_inter.mp hz1).1
    have hzy : z = y := Finset.mem_singleton.mp (Finset.mem_inter.mp hz2).1
    exact hxy (hzx.symm.trans hzy)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext z
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
  tauto

lemma diff_parity_iff {n : Nat} {E : Fin n → Fin n → Prop}
    (hparts : ∀ B ∈ parts E, B.card ≤ 2)
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) (Q : Finset (Fin n)) :
    ((img U π ∩ Q).card % 2 ≠ (img U ρ ∩ Q).card % 2) ↔
    (((pairs E).filter (fun B => img U π ∩ B ≠ img U ρ ∩ B)) ∩ active E Q).card % 2 = 1 := by
  set D := (pairs E).filter (fun B => img U π ∩ B ≠ img U ρ ∩ B)
  have hD_sub : D ⊆ parts E :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hsum : (img U π ∩ Q).card + (img U ρ ∩ Q).card =
      ∑ B ∈ parts E, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card) := by
    rw [Finset.sum_add_distrib, ← card_eq_sum_parts E (img U π ∩ Q), ← card_eq_sum_parts E (img U ρ ∩ Q)]
  have hsplit : ∑ B ∈ parts E, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card) =
      (∑ B ∈ D, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card)) +
      (∑ B ∈ parts E \ D, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hD_sub]
  have hrest_even : (∑ B ∈ parts E \ D, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card)) % 2 = 0 := by
    have heq : ∀ B ∈ parts E \ D, (img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card =
        2 * (img U π ∩ Q ∩ B).card := by
      intro B hB
      rcases Finset.mem_sdiff.mp hB with ⟨hBp, hBnD⟩
      have hB_same : img U π ∩ B = img U ρ ∩ B := by
        by_cases hc2 : B.card = 2
        · have hBpair : B ∈ pairs E := Finset.mem_filter.mpr ⟨hBp, hc2⟩
          by_contra hne
          exact hBnD (Finset.mem_filter.mpr ⟨hBpair, hne⟩)
        · have hle2 := hparts B hBp
          exact img_inter_eq_of_card_le_one U hπ hρ hBp (by omega)
      have : img U π ∩ Q ∩ B = img U ρ ∩ Q ∩ B := by
        rw [Finset.inter_right_comm, hB_same, Finset.inter_right_comm]
      rw [this]; omega
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    omega
  have hD_mod : (∑ B ∈ D, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card)) % 2 =
      (D ∩ active E Q).card % 2 := by
    have hD_eq : ∑ B ∈ D, ((img U π ∩ Q ∩ B).card + (img U ρ ∩ Q ∩ B).card) =
        ∑ B ∈ D, (B ∩ Q).card := by
      apply Finset.sum_congr rfl
      intro B hB
      rcases Finset.mem_filter.mp hB with ⟨hBpair, hBne⟩
      exact pair_diff_sum_card U hπ hρ hBpair hBne Q
    rw [hD_eq]
    have hcard_inter : (D ∩ active E Q).card = ∑ B ∈ D, (if (B ∩ Q).card = 1 then 1 else 0) := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext B
      simp only [Finset.mem_inter, Finset.mem_filter, active]
      constructor
      · rintro ⟨hBD, _, h1⟩; exact ⟨hBD, h1⟩
      · rintro ⟨hBD, h1⟩; exact ⟨hBD, (Finset.mem_filter.mp hBD).1, h1⟩
    rw [hcard_inter]
    have hmod_sum : ∀ S : Finset (Finset (Fin n)), (∀ B ∈ S, B.card = 2) →
        (∑ B ∈ S, (B ∩ Q).card) % 2 = (∑ B ∈ S, (if (B ∩ Q).card = 1 then 1 else 0)) % 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert B S hBS ih =>
        intro hS
        rw [Finset.sum_insert hBS, Finset.sum_insert hBS]
        have hBc : B.card = 2 := hS B (Finset.mem_insert_self B S)
        have hle : (B ∩ Q).card ≤ 2 := hBc ▸ Finset.card_le_card Finset.inter_subset_left
        have hih := ih (fun B' hB' => hS B' (Finset.mem_insert_of_mem hB'))
        by_cases h1 : (B ∩ Q).card = 1
        · rw [if_pos h1]; omega
        · rw [if_neg h1]; omega
    exact hmod_sum D (fun B hB => (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2)
  have htot : ((img U π ∩ Q).card + (img U ρ ∩ Q).card) % 2 = (D ∩ active E Q).card % 2 := by
    rw [hsum, hsplit]
    omega
  omega

lemma img_ne_iff_diff_nonempty {n : Nat} {E : Fin n → Fin n → Prop}
    (hparts : ∀ B ∈ parts E, B.card ≤ 2)
    (U : Finset (Fin n)) {π ρ : Equiv.Perm (Fin n)}
    (hπ : good E π) (hρ : good E ρ) :
    img U π ≠ img U ρ ↔ ((pairs E).filter (fun B => img U π ∩ B ≠ img U ρ ∩ B)).Nonempty := by
  constructor
  · intro hne
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    apply hne
    ext x
    let B := comp E x
    have hBp : B ∈ parts E := Finset.mem_image_of_mem _ (Finset.mem_univ x)
    have hxB : x ∈ B := mem_comp_self E x
    have hBeq : img U π ∩ B = img U ρ ∩ B := by
      by_cases hc2 : B.card = 2
      · have hBpair : B ∈ pairs E := Finset.mem_filter.mpr ⟨hBp, hc2⟩
        by_contra hBne
        have : B ∈ (pairs E).filter (fun B => img U π ∩ B ≠ img U ρ ∩ B) :=
          Finset.mem_filter.mpr ⟨hBpair, hBne⟩
        rw [hem] at this
        exact Finset.notMem_empty B this
      · exact img_inter_eq_of_card_le_one U hπ hρ hBp (by have := hparts B hBp; omega)
    have hiff : x ∈ img U π ∩ B ↔ x ∈ img U ρ ∩ B := by rw [hBeq]
    simpa [hxB] using hiff
  · rintro ⟨B, hB⟩ heq
    exact (Finset.mem_filter.mp hB).2 (by rw [heq])

lemma works_iff_cut {n h r : Nat} {E : Fin n → Fin n → Prop}
    (hgood : ∃ π, good E π) (hparts : ∀ B ∈ parts E, B.card ≤ 2)
    (P : Fin h → Finset (Fin n)) :
    (∀ U π ρ, good E π → good E ρ → img U π ≠ img U ρ →
      r ≤ (Finset.univ.filter (fun j =>
        ((img U π) ∩ P j).card % 2 ≠ ((img U ρ) ∩ P j).card % 2)).card) ↔
    (∀ D ⊆ pairs E, D.Nonempty →
      r ≤ (Finset.univ.filter (fun j => (D ∩ active E (P j)).card % 2 = 1)).card) := by
  constructor
  · intro hw D hD hDne
    rcases hgood with ⟨π₀, hπ₀⟩
    rcases exists_good_swap hπ₀ hD with ⟨U, ρ, hρ, hdiff⟩
    have hDeq : (pairs E).filter (fun B => img U π₀ ∩ B ≠ img U ρ ∩ B) = D := by
      ext B
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hBp, hne⟩
        exact (hdiff B (Finset.mem_filter.mp hBp).1).mp hne
      · intro hBD
        exact ⟨hD hBD, (hdiff B (Finset.mem_filter.mp (hD hBD)).1).mpr hBD⟩
    have hne : img U π₀ ≠ img U ρ :=
      (img_ne_iff_diff_nonempty hparts U hπ₀ hρ).mpr (hDeq.symm ▸ hDne)
    have hle := hw U π₀ ρ hπ₀ hρ hne
    convert hle using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [diff_parity_iff hparts U hπ₀ hρ (P j), hDeq]
  · intro hcut U π ρ hπ hρ hne
    let D := (pairs E).filter (fun B => img U π ∩ B ≠ img U ρ ∩ B)
    have hDne : D.Nonempty := (img_ne_iff_diff_nonempty hparts U hπ hρ).mp hne
    have hle := hcut D (Finset.filter_subset _ _) hDne
    convert hle using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact diff_parity_iff hparts U hπ hρ (P j)

lemma active_card_le {n : Nat} (E : Fin n → Fin n → Prop) (Q : Finset (Fin n)) :
    (active E Q).card ≤ Q.card := by
  have hdisj : Set.PairwiseDisjoint (active E Q : Set (Finset (Fin n))) (fun B => B ∩ Q) := by
    intro B₁ hB₁ B₂ hB₂ hne
    have h₁ : B₁ ∈ parts E := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₁).1).1
    have h₂ : B₂ ∈ parts E := (Finset.mem_filter.mp (Finset.mem_filter.mp hB₂).1).1
    exact (parts_disjoint h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc (active E Q).card
      = ∑ B ∈ active E Q, 1 := by simp
    _ = ∑ B ∈ active E Q, (B ∩ Q).card := by
        apply Finset.sum_congr rfl
        intro B hB
        exact (Finset.mem_filter.mp hB).2.symm
    _ = ((active E Q).biUnion (fun B => B ∩ Q)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Q.card := by
        apply Finset.card_le_card
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx'⟩
        exact (Finset.mem_inter.mp hx').2

lemma cost_lower_bound {n h r : Nat} {E : Fin n → Fin n → Prop}
    (P : Fin h → Finset (Fin n))
    (hcut : ∀ D ⊆ pairs E, D.Nonempty →
      r ≤ (Finset.univ.filter (fun j => (D ∩ active E (P j)).card % 2 = 1)).card) :
    r * (pairs E).card ≤ ∑ j : Fin h, (active E (P j)).card := by
  have hB : ∀ B ∈ pairs E, r ≤ ∑ j : Fin h, (if B ∈ active E (P j) then 1 else 0) := by
    intro B hBp
    have hle := hcut {B} (Finset.singleton_subset_iff.mpr hBp) (Finset.singleton_nonempty B)
    rw [Finset.sum_boole, Nat.cast_id]
    convert hle using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hj : B ∈ active E (P j)
    · have : ({B} ∩ active E (P j)) = {B} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hj⟩⟩
      simp [hj, this]
    · have : ({B} ∩ active E (P j)) = ∅ := by
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hx⟩; exact hj hx
      simp [hj, this]
  calc r * (pairs E).card
      = ∑ _B ∈ pairs E, r := by simp [mul_comm]
    _ ≤ ∑ B ∈ pairs E, ∑ j : Fin h, (if B ∈ active E (P j) then 1 else 0) :=
        Finset.sum_le_sum hB
    _ = ∑ j : Fin h, ∑ B ∈ pairs E, (if B ∈ active E (P j) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ j : Fin h, (active E (P j)).card := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext B
        simp only [Finset.mem_filter, active]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma h_lower_ge_two {n h r : Nat} {E : Fin n → Fin n → Prop}
    (hm : 0 < (pairs E).card)
    (P : Fin h → Finset (Fin n)) (har : ∀ j, (P j).card ≤ 2)
    (hcut : ∀ D ⊆ pairs E, D.Nonempty →
      r ≤ (Finset.univ.filter (fun j => (D ∩ active E (P j)).card % 2 = 1)).card) :
    (r * ((pairs E).card + 1) + 1) / 2 ≤ h := by
  have h1 := cost_lower_bound P hcut
  have hroot : r ≤ ∑ j : Fin h, (if (active E (P j)).card = 1 then 1 else 0) := by
    have hle := hcut (pairs E) (Finset.Subset.refl _) (Finset.card_pos.mp hm)
    rw [Finset.sum_boole, Nat.cast_id]
    convert hle using 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hsub : active E (P j) ⊆ pairs E := Finset.filter_subset _ _
    have hinter : pairs E ∩ active E (P j) = active E (P j) := Finset.inter_eq_right.mpr hsub
    have hle2 : (active E (P j)).card ≤ 2 := (active_card_le E (P j)).trans (har j)
    rw [hinter]
    omega
  have h2 : r * ((pairs E).card + 1) ≤ 2 * h := by
    calc r * ((pairs E).card + 1)
        = r * (pairs E).card + r := by ring
      _ ≤ (∑ j : Fin h, (active E (P j)).card) +
          (∑ j : Fin h, (if (active E (P j)).card = 1 then 1 else 0)) := Nat.add_le_add h1 hroot
      _ = ∑ j : Fin h, ((active E (P j)).card + if (active E (P j)).card = 1 then 1 else 0) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ _j : Fin h, 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hle2 : (active E (P j)).card ≤ 2 := (active_card_le E (P j)).trans (har j)
          split_ifs <;> omega
      _ = 2 * h := by simp [mul_comm]
  omega

def adj {α : Type*} (es : List (α × α)) (a b : α) : Prop :=
  (a, b) ∈ es ∨ (b, a) ∈ es

def reach {α : Type*} (es : List (α × α)) (a b : α) : Prop :=
  Relation.ReflTransGen (adj es) a b

lemma reach_symm {α : Type*} {es : List (α × α)} {a b : α}
    (h : reach es a b) : reach es b a :=
  rtg_symm (fun _ _ h' => h'.symm) h

lemma reach_mono_cons {α : Type*} (e : α × α) (es : List (α × α)) {x y : α}
    (h : reach es x y) : reach (e :: es) x y := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hbc.imp (List.mem_cons_of_mem e) (List.mem_cons_of_mem e))

lemma reach_cons_iff {α : Type*} (e : α × α) (es : List (α × α)) (x y : α) :
    reach (e :: es) x y ↔
      reach es x y ∨ (reach es x e.1 ∧ reach es e.2 y) ∨ (reach es x e.2 ∧ reach es e.1 y) := by
  constructor
  · intro h
    induction h with
    | refl => left; exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      have hstep : adj es b c ∨ (b = e.1 ∧ c = e.2) ∨ (b = e.2 ∧ c = e.1) := by
        rcases hbc with h1 | h2
        · rcases List.mem_cons.mp h1 with h1' | h1'
          · right; left; exact ⟨congrArg Prod.fst h1', congrArg Prod.snd h1'⟩
          · left; left; exact h1'
        · rcases List.mem_cons.mp h2 with h2' | h2'
          · right; right; exact ⟨congrArg Prod.snd h2', congrArg Prod.fst h2'⟩
          · left; right; exact h2'
      rcases ih with hxb | ⟨hx1, h2b⟩ | ⟨hx2, h1b⟩
      · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; exact hxb.tail hbc'
        · right; left; exact ⟨hxb, Relation.ReflTransGen.refl⟩
        · right; right; exact ⟨hxb, Relation.ReflTransGen.refl⟩
      · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; left; exact ⟨hx1, h2b.tail hbc'⟩
        · right; left; exact ⟨hx1, Relation.ReflTransGen.refl⟩
        · left; exact hx1
      · rcases hstep with hbc' | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · right; right; exact ⟨hx2, h1b.tail hbc'⟩
        · left; exact hx2
        · right; right; exact ⟨hx2, Relation.ReflTransGen.refl⟩
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono_cons e es h
    · have h1' := reach_mono_cons e es h1
      have h2' := reach_mono_cons e es h2
      have he : adj (e :: es) e.1 e.2 := Or.inl List.mem_cons_self
      exact Relation.ReflTransGen.trans (h1'.tail he) h2'
    · have h1' := reach_mono_cons e es h1
      have h2' := reach_mono_cons e es h2
      have he : adj (e :: es) e.2 e.1 := Or.inr List.mem_cons_self
      exact Relation.ReflTransGen.trans (h1'.tail he) h2'

def rcomp {α : Type*} (V : Finset α) (es : List (α × α)) (x : α) : Finset α :=
  V.filter (fun y => reach es x y)

def ncomp {α : Type*} (V : Finset α) (es : List (α × α)) : Nat :=
  (V.image (rcomp V es)).card

lemma rcomp_eq_of_reach {α : Type*} (V : Finset α) (es : List (α × α)) {x y : α}
    (h : reach es x y) : rcomp V es x = rcomp V es y := by
  ext z
  simp only [rcomp, Finset.mem_filter]
  constructor
  · rintro ⟨hz, hxz⟩; exact ⟨hz, Relation.ReflTransGen.trans (reach_symm h) hxz⟩
  · rintro ⟨hz, hyz⟩; exact ⟨hz, Relation.ReflTransGen.trans h hyz⟩

lemma ncomp_cons_le {α : Type*} (V : Finset α) (e : α × α) (es : List (α × α))
    (he1 : e.1 ∈ V) (he2 : e.2 ∈ V) : ncomp V es ≤ ncomp V (e :: es) + 1 := by
  let C := V.image (rcomp V es)
  let C' := V.image (rcomp V (e :: es))
  let K1 := rcomp V es e.1
  let K2 := rcomp V es e.2
  have hmerge : rcomp V (e :: es) e.1 = K1 ∪ K2 := by
    ext z
    simp only [rcomp, K1, K2, Finset.mem_filter, Finset.mem_union, reach_cons_iff]
    constructor
    · rintro ⟨hz, h | ⟨_, h2⟩ | ⟨_, h1⟩⟩
      · left; exact ⟨hz, h⟩
      · right; exact ⟨hz, h2⟩
      · left; exact ⟨hz, h1⟩
    · rintro (⟨hz, h1⟩ | ⟨hz, h2⟩)
      · exact ⟨hz, Or.inl h1⟩
      · exact ⟨hz, Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, h2⟩)⟩
  have hsub : insert (K1 ∪ K2) ((C.erase K1).erase K2) ⊆ C' := by
    intro K hK
    rcases Finset.mem_insert.mp hK with rfl | hK'
    · rw [← hmerge]
      exact Finset.mem_image_of_mem _ he1
    · have hne2 : K ≠ K2 := Finset.ne_of_mem_erase hK'
      have hK1 := Finset.mem_of_mem_erase hK'
      have hne1 : K ≠ K1 := Finset.ne_of_mem_erase hK1
      have hKC : K ∈ C := Finset.mem_of_mem_erase hK1
      rcases Finset.mem_image.mp hKC with ⟨x, hxV, rfl⟩
      have hx_not1 : ¬ reach es x e.1 := fun h => hne1 (rcomp_eq_of_reach V es h)
      have hx_not2 : ¬ reach es x e.2 := fun h => hne2 (rcomp_eq_of_reach V es h)
      have heq : rcomp V (e :: es) x = rcomp V es x := by
        ext z
        simp only [rcomp, Finset.mem_filter, reach_cons_iff]
        tauto
      rw [← heq]
      exact Finset.mem_image_of_mem _ hxV
  have hnotmem : K1 ∪ K2 ∉ (C.erase K1).erase K2 := by
    intro hmem
    have hne1 : K1 ∪ K2 ≠ K1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hmem)
    have hKC : K1 ∪ K2 ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hmem)
    rcases Finset.mem_image.mp hKC with ⟨x, _, hx⟩
    have he1_in : e.1 ∈ rcomp V es x := by
      rw [hx]; exact Finset.mem_union_left K2 (Finset.mem_filter.mpr ⟨he1, Relation.ReflTransGen.refl⟩)
    have hr := (Finset.mem_filter.mp he1_in).2
    exact hne1 (hx.symm.trans (rcomp_eq_of_reach V es hr))
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at hcard1
  have hcard2 : C.card ≤ ((C.erase K1).erase K2).card + 2 := by
    have ha : (C.erase K1).card ≤ ((C.erase K1).erase K2).card + 1 := by
      by_cases h2 : K2 ∈ C.erase K1
      · rw [Finset.card_erase_of_mem h2]; omega
      · rw [Finset.erase_eq_of_notMem h2]; omega
    have hb : C.card ≤ (C.erase K1).card + 1 := by
      by_cases h1 : K1 ∈ C
      · rw [Finset.card_erase_of_mem h1]; omega
      · rw [Finset.erase_eq_of_notMem h1]; omega
    omega
  change C.card ≤ C'.card + 1
  omega

lemma card_le_ncomp_add_length {α : Type*} (V : Finset α) (es : List (α × α))
    (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V) : V.card ≤ ncomp V es + es.length := by
  induction es with
  | nil =>
    have h0 : ncomp V ([] : List (α × α)) = V.card := by
      unfold ncomp
      have : V.image (rcomp V []) = V.image (fun x => ({x} : Finset α)) := by
        apply Finset.image_congr
        intro x hx
        ext y
        dsimp only [rcomp]
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          cases h with
          | refl => rfl
          | tail _ h' => simp [adj] at h'
        · rintro rfl; exact ⟨hx, Relation.ReflTransGen.refl⟩
      rw [this, Finset.card_image_of_injective _ Finset.singleton_injective]
    simp [h0]
  | cons e rest ih =>
    have h1 := ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
    have ⟨he1, he2⟩ := hes e List.mem_cons_self
    have h2 := ncomp_cons_le V e rest he1 he2
    simp only [List.length_cons]
    omega

lemma connected_edges_ge {α : Type*} (V : Finset α) (es : List (α × α))
    (hVne : V.Nonempty) (hes : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V)
    (hconn : ∀ A ⊆ V, A.Nonempty → A ≠ V →
      ∃ e ∈ es, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A)) :
    V.card ≤ es.length + 1 := by
  have h1 := card_le_ncomp_add_length V es hes
  rcases hVne with ⟨v₀, hv₀⟩
  have hA_eq : rcomp V es v₀ = V := by
    by_contra hne
    have hsub : rcomp V es v₀ ⊆ V := Finset.filter_subset _ _
    have hAne : (rcomp V es v₀).Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨hv₀, Relation.ReflTransGen.refl⟩⟩
    rcases hconn (rcomp V es v₀) hsub hAne hne with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · apply h2
      have ⟨_, he2⟩ := hes e he
      exact Finset.mem_filter.mpr ⟨he2, (Finset.mem_filter.mp h1).2.tail (Or.inl he)⟩
    · apply h2
      have ⟨he1, _⟩ := hes e he
      exact Finset.mem_filter.mpr ⟨he1, (Finset.mem_filter.mp h1).2.tail (Or.inr he)⟩
  have hn1 : ncomp V es = 1 := by
    unfold ncomp
    have himg : V.image (rcomp V es) = {V} := by
      ext K
      simp only [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxV, rfl⟩
        have hxA : x ∈ rcomp V es v₀ := hA_eq.symm ▸ hxV
        have hrx := (Finset.mem_filter.mp hxA).2
        rw [← rcomp_eq_of_reach V es hrx, hA_eq]
      · rintro rfl
        exact ⟨v₀, hv₀, hA_eq⟩
    rw [himg, Finset.card_singleton]
  omega

lemma h_lower_one {n h r : Nat} {E : Fin n → Fin n → Prop}
    (hr : 0 < r) (P : Fin h → Finset (Fin n)) (har : ∀ j, (P j).card ≤ 2)
    (hcut : ∀ D ⊆ pairs E, D.Nonempty →
      r ≤ (Finset.univ.filter (fun j => (D ∩ active E (P j)).card % 2 = 1)).card) :
    (pairs E).card ≤ h := by
  let V : Finset (Option (Finset (Fin n))) := insert none ((pairs E).image some)
  have hVcard : V.card = (pairs E).card + 1 := by
    have hnot : none ∉ (pairs E).image some := by simp
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (Option.some_injective _)]
  let edgeOf : Fin h → Option (Finset (Fin n)) × Option (Finset (Fin n)) := fun j =>
    let S := active E (P j)
    if h1 : S.card = 1 then
      (none, some (Classical.choose (Finset.card_eq_one.mp h1)))
    else if h2 : S.card = 2 then
      let B1 := Classical.choose (Finset.card_eq_two.mp h2)
      let B2 := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2))
      (some B1, some B2)
    else (none, none)
  let es := (List.finRange h).map edgeOf
  have hesV : ∀ e ∈ es, e.1 ∈ V ∧ e.2 ∈ V := by
    intro e he
    rcases List.mem_map.mp he with ⟨j, _, rfl⟩
    dsimp only [edgeOf]
    by_cases h1 : (active E (P j)).card = 1
    · rw [dif_pos h1]
      set B1 := Classical.choose (Finset.card_eq_one.mp h1)
      have hspec : active E (P j) = {B1} := Classical.choose_spec (Finset.card_eq_one.mp h1)
      have hB1act : B1 ∈ active E (P j) := by rw [hspec]; simp
      have hmem : B1 ∈ pairs E := (Finset.mem_filter.mp hB1act).1
      exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem)⟩
    · rw [dif_neg h1]
      by_cases h2 : (active E (P j)).card = 2
      · rw [dif_pos h2]
        set B1 := Classical.choose (Finset.card_eq_two.mp h2)
        set B2 := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2))
        have hspec : B1 ≠ B2 ∧ active E (P j) = {B1, B2} :=
          Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp h2))
        have hB1act : B1 ∈ active E (P j) := hspec.2.symm ▸ Finset.mem_insert_self B1 {B2}
        have hB2act : B2 ∈ active E (P j) := hspec.2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B2)
        have hB1 : B1 ∈ pairs E := (Finset.mem_filter.mp hB1act).1
        have hB2 : B2 ∈ pairs E := (Finset.mem_filter.mp hB2act).1
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB1),
               Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hB2)⟩
      · rw [dif_neg h2]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
  have hconn : ∀ A ⊆ V, A.Nonempty → A ≠ V →
      ∃ e ∈ es, (e.1 ∈ A ∧ e.2 ∉ A) ∨ (e.2 ∈ A ∧ e.1 ∉ A) := by
    intro A hAV hAne hAneV
    let D : Finset (Finset (Fin n)) :=
      if none ∈ A then (pairs E).filter (fun B => some B ∉ A)
      else (pairs E).filter (fun B => some B ∈ A)
    have hDsub : D ⊆ pairs E := by
      dsimp only [D]; split_ifs <;> exact Finset.filter_subset _ _
    have hDne : D.Nonempty := by
      by_cases h0 : none ∈ A
      · have hss : A ⊂ V := Finset.ssubset_iff_subset_ne.mpr ⟨hAV, hAneV⟩
        rcases Finset.exists_of_ssubset hss with ⟨v, hvV, hvA⟩
        rcases Finset.mem_insert.mp hvV with rfl | hvI
        · exact absurd h0 hvA
        · rcases Finset.mem_image.mp hvI with ⟨B, hBp, rfl⟩
          exact ⟨B, by simp [D, h0, hBp, hvA]⟩
      · rcases hAne with ⟨v, hvA⟩
        have hvV := hAV hvA
        rcases Finset.mem_insert.mp hvV with rfl | hvI
        · exact absurd hvA h0
        · rcases Finset.mem_image.mp hvI with ⟨B, hBp, rfl⟩
          exact ⟨B, by simp [D, h0, hBp, hvA]⟩
    have hle := hcut D hDsub hDne
    have hpos : 0 < (Finset.univ.filter (fun j => (D ∩ active E (P j)).card % 2 = 1)).card :=
      lt_of_lt_of_le hr hle
    rcases Finset.card_pos.mp hpos with ⟨j, hj⟩
    have hodd : (D ∩ active E (P j)).card % 2 = 1 := (Finset.mem_filter.mp hj).2
    refine ⟨edgeOf j, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩, ?_⟩
    have hScard_le : (active E (P j)).card ≤ 2 := (active_card_le E (P j)).trans (har j)
    have hD_mem : ∀ B ∈ pairs E, (B ∈ D) ↔ ((some B ∈ A) ≠ (none ∈ A)) := by
      intro B hBp
      by_cases h0 : none ∈ A <;> simp [D, h0, hBp]
    dsimp only [edgeOf]
    by_cases h1 : (active E (P j)).card = 1
    · rw [dif_pos h1]
      set B1 := Classical.choose (Finset.card_eq_one.mp h1)
      have hSeq : active E (P j) = {B1} := Classical.choose_spec (Finset.card_eq_one.mp h1)
      have hB1act : B1 ∈ active E (P j) := by rw [hSeq]; simp
      have hB1p : B1 ∈ pairs E := (Finset.mem_filter.mp hB1act).1
      have hB1D : B1 ∈ D := by
        by_contra hnot
        have : D ∩ active E (P j) = ∅ := by
          rw [hSeq, Finset.eq_empty_iff_forall_notMem]
          intro x hx; rcases Finset.mem_inter.mp hx with ⟨hxD, hx1⟩
          rw [Finset.mem_singleton.mp hx1] at hxD; exact hnot hxD
        rw [this] at hodd; simp at hodd
      have hiff := (hD_mem B1 hB1p).mp hB1D
      by_cases h0 : none ∈ A
      · left; exact ⟨h0, by tauto⟩
      · right; exact ⟨by tauto, h0⟩
    · rw [dif_neg h1]
      by_cases h2 : (active E (P j)).card = 2
      · rw [dif_pos h2]
        set B1 := Classical.choose (Finset.card_eq_two.mp h2)
        set B2 := Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h2))
        have hspec := Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp h2))
        have hne12 : B1 ≠ B2 := hspec.1
        have hSeq : active E (P j) = {B1, B2} := hspec.2
        have hB1act : B1 ∈ active E (P j) := by rw [hSeq]; simp
        have hB2act : B2 ∈ active E (P j) := by rw [hSeq]; simp
        have hB1p : B1 ∈ pairs E := (Finset.mem_filter.mp hB1act).1
        have hB2p : B2 ∈ pairs E := (Finset.mem_filter.mp hB2act).1
        have hxor : (B1 ∈ D) ≠ (B2 ∈ D) := by
          by_contra heq
          by_cases h1D : B1 ∈ D
          · have h2D : B2 ∈ D := by tauto
            have : D ∩ active E (P j) = {B1, B2} := by
              rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · exact fun h => h.2
              · rintro (rfl | rfl) <;> simp [h1D, h2D]
            rw [this, Finset.card_pair hne12] at hodd; simp at hodd
          · have h2D : B2 ∉ D := by tauto
            have : D ∩ active E (P j) = ∅ := by
              rw [hSeq]; ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                Finset.notMem_empty, iff_false]
              rintro ⟨hxD, rfl | rfl⟩ <;> tauto
            rw [this] at hodd; simp at hodd
        have h1iff := hD_mem B1 hB1p
        have h2iff := hD_mem B2 hB2p
        by_cases hA1 : some B1 ∈ A
        · left; exact ⟨hA1, by tauto⟩
        · right; exact ⟨by tauto, hA1⟩
      · have h0 : (active E (P j)).card = 0 := by omega
        rw [Finset.card_eq_zero.mp h0, Finset.inter_empty] at hodd
        simp at hodd
  have hge := connected_edges_ge V es ⟨none, Finset.mem_insert_self _ _⟩ hesV hconn
  have hlen : es.length = h := by simp [es]
  omega

def loopless {N : Nat} (es : List (Fin N × Fin N)) : Prop :=
  ∀ e ∈ es, e.1 ≠ e.2

def deg {N : Nat} (es : List (Fin N × Fin N)) (v : Fin N) : Nat :=
  (es.map (fun e => (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0))).sum

def cut {N : Nat} (es : List (Fin N × Fin N)) (A : Finset (Fin N)) : Nat :=
  (es.map (fun e => if (e.1 ∈ A) ≠ (e.2 ∈ A) then 1 else 0)).sum

lemma deg_append {N : Nat} (es₁ es₂ : List (Fin N × Fin N)) (v : Fin N) :
    deg (es₁ ++ es₂) v = deg es₁ v + deg es₂ v := by
  simp [deg, List.map_append, List.sum_append]

lemma cut_append {N : Nat} (es₁ es₂ : List (Fin N × Fin N)) (A : Finset (Fin N)) :
    cut (es₁ ++ es₂) A = cut es₁ A + cut es₂ A := by
  simp [cut, List.map_append, List.sum_append]

lemma deg_replicate_flatten {N : Nat} (k : Nat) (es : List (Fin N × Fin N)) (v : Fin N) :
    deg (List.replicate k es).flatten v = k * deg es v := by
  induction k with
  | zero => simp [deg]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, deg_append, ih]
    ring

lemma cut_replicate_flatten {N : Nat} (k : Nat) (es : List (Fin N × Fin N)) (A : Finset (Fin N)) :
    cut (List.replicate k es).flatten A = k * cut es A := by
  induction k with
  | zero => simp [cut]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, cut_append, ih]
    ring

lemma loopless_replicate_flatten {N : Nat} {k : Nat} {es : List (Fin N × Fin N)}
    (h : loopless es) : loopless (List.replicate k es).flatten := by
  intro e he
  rcases List.mem_flatten.mp he with ⟨l, hl, hel⟩
  rw [List.eq_of_mem_replicate hl] at hel
  exact h e hel

lemma length_replicate_flatten {α : Type*} (k : Nat) (es : List α) :
    (List.replicate k es).flatten.length = k * es.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
    ring

lemma list_nodup_map_sum {α : Type*} (l : List α) (hnd : l.Nodup) (f : α → Nat) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

lemma finRange_sum_eq_finset_sum {N : Nat} (f : Fin N → Nat) :
    ((List.finRange N).map f).sum = ∑ i : Fin N, f i := by
  rw [list_nodup_map_sum _ (List.nodup_finRange N)]
  congr 1
  ext i
  simp

lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → Nat) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (n := t.length) (fun i => f ((a :: t).get i))).symm

def nextFin {N : Nat} (hN : 0 < N) (i : Fin N) : Fin N :=
  ⟨(i.val + 1) % N, Nat.mod_lt _ hN⟩

def cycleEdges (N : Nat) (hN : 0 < N) : List (Fin N × Fin N) :=
  (List.finRange N).map (fun i => (i, nextFin hN i))

lemma cycleEdges_length (N : Nat) (hN : 0 < N) : (cycleEdges N hN).length = N := by
  simp [cycleEdges]

lemma cycleEdges_loopless (N : Nat) (hN : 3 ≤ N) : loopless (cycleEdges N (by omega)) := by
  intro e he
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  intro heq
  have hval : i.val = (i.val + 1) % N := congrArg Fin.val heq
  by_cases hlt : i.val + 1 < N
  · rw [Nat.mod_eq_of_lt hlt] at hval; omega
  · have hi : i.val + 1 = N := by omega
    rw [hi, Nat.mod_self] at hval; omega

lemma cycleEdges_deg (N : Nat) (hN : 3 ≤ N) (v : Fin N) :
    deg (cycleEdges N (by omega)) v = 2 := by
  unfold deg cycleEdges
  rw [List.map_map, finRange_sum_eq_finset_sum]
  simp only [Function.comp_apply]
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin N, if i = v then 1 else 0) = 1 := by simp
  let prev : Fin N := ⟨(v.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩
  have h2 : (∑ i : Fin N, if nextFin (by omega : 0 < N) i = v then 1 else 0) = 1 := by
    have heq : ∀ i : Fin N, (nextFin (by omega : 0 < N) i = v) ↔ i = prev := by
      intro i
      constructor
      · intro h
        have hv : (i.val + 1) % N = v.val := congrArg Fin.val h
        apply Fin.ext
        dsimp only [prev]
        by_cases hi : i.val + 1 < N
        · rw [Nat.mod_eq_of_lt hi] at hv
          have : v.val + N - 1 = i.val + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi' : i.val + 1 = N := by omega
          rw [hi', Nat.mod_self] at hv
          have hv0 : v.val = 0 := hv.symm
          rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      · rintro rfl
        apply Fin.ext
        dsimp only [nextFin, prev]
        have hvlt := v.isLt
        by_cases hv0 : v.val = 0
        · rw [hv0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
          have : N - 1 + 1 = N := by omega
          rw [this, Nat.mod_self]
        · have : v.val + N - 1 = (v.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : v.val - 1 < N)]
          have : v.val - 1 + 1 = v.val := by omega
          rw [this, Nat.mod_eq_of_lt hvlt]
    simp_rw [heq]
    simp
  rw [h1, h2]

lemma exists_transition (P : Nat → Prop) : ∀ k, P 0 → ¬ P k → ∃ t < k, P t ∧ ¬ P (t + 1) := by
  intro k
  induction k with
  | zero => intro h0 hn; exact absurd h0 hn
  | succ k ih =>
    intro h0 hnk
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, hnk⟩
    · rcases ih h0 hk with ⟨t, ht, h1, h2⟩
      exact ⟨t, Nat.lt_succ_of_lt ht, h1, h2⟩

lemma cycle_has_transitions {N : Nat} (hN : 0 < N) (A : Finset (Fin N))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    ∃ i j : Fin N, i ∈ A ∧ nextFin hN i ∉ A ∧ j ∉ A ∧ nextFin hN j ∈ A := by
  rcases hne with ⟨a, ha⟩
  have hcomp : (Finset.univ \ A).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
    exact hnu (Finset.Subset.antisymm (Finset.subset_univ A) hem)
  rcases hcomp with ⟨b, hb⟩
  have hbA : b ∉ A := (Finset.mem_sdiff.mp hb).2
  let step : Fin N → Nat → Fin N := fun x t => ⟨(x.val + t) % N, Nat.mod_lt _ hN⟩
  have hstep_next : ∀ x t, nextFin hN (step x t) = step x (t + 1) := by
    intro x t
    apply Fin.ext
    simp only [nextFin, step]
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hstep0 : ∀ x, step x 0 = x := by
    intro x; apply Fin.ext; simp [step, Nat.mod_eq_of_lt x.isLt]
  have hreach : ∀ x y : Fin N, ∃ k, step x k = y := by
    intro x y
    refine ⟨y.val + N - x.val, ?_⟩
    apply Fin.ext
    simp only [step]
    have hx := x.isLt
    have hy := y.isLt
    have : x.val + (y.val + N - x.val) = y.val + N := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]
  rcases hreach a b with ⟨k1, hk1⟩
  have h01 : step a 0 ∈ A := by rw [hstep0]; exact ha
  have hn1 : step a k1 ∉ A := by rw [hk1]; exact hbA
  rcases exists_transition (fun t => step a t ∈ A) k1 h01 hn1 with ⟨t1, _, ht1a, ht1b⟩
  rcases hreach b a with ⟨k2, hk2⟩
  have h02 : step b 0 ∉ A := by rw [hstep0]; exact hbA
  have hn2 : ¬ (step b k2 ∉ A) := by rw [hk2]; exact not_not.mpr ha
  rcases exists_transition (fun t => step b t ∉ A) k2 h02 hn2 with ⟨t2, _, ht2a, ht2b⟩
  refine ⟨step a t1, step b t2, ht1a, ?_, ht2a, ?_⟩
  · rw [hstep_next]; exact ht1b
  · rw [hstep_next]; exact not_not.mp ht2b

lemma cycleEdges_cut_ge_two {N : Nat} (hN : 0 < N) (A : Finset (Fin N))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) : 2 ≤ cut (cycleEdges N hN) A := by
  rcases cycle_has_transitions hN A hne hnu with ⟨i, j, hiA, hiN, hjA, hjN⟩
  have hij : i ≠ j := fun h => hjA (h ▸ hiA)
  unfold cut cycleEdges
  rw [List.map_map, finRange_sum_eq_finset_sum]
  simp only [Function.comp_apply]
  have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.sum_le_sum_of_subset (f := fun x : Fin N =>
    if (x ∈ A) ≠ (nextFin hN x ∈ A) then 1 else 0) hsub
  rw [Finset.sum_pair hij] at hle
  have hci : (if (i ∈ A) ≠ (nextFin hN i ∈ A) then 1 else 0) = 1 := by
    rw [if_pos]; tauto
  have hcj : (if (j ∈ A) ≠ (nextFin hN j ∈ A) then 1 else 0) = 1 := by
    rw [if_pos]; tauto
  rw [hci, hcj] at hle
  exact hle

def antiEdges (q : Nat) : List (Fin (2 * q) × Fin (2 * q)) :=
  (List.finRange q).map (fun i => (⟨i.val, by omega⟩, ⟨i.val + q, by omega⟩))

lemma antiEdges_length (q : Nat) : (antiEdges q).length = q := by
  simp [antiEdges]

lemma antiEdges_loopless (q : Nat) (hq : 0 < q) : loopless (antiEdges q) := by
  intro e he
  rcases List.mem_map.mp he with ⟨i, _, rfl⟩
  intro heq
  have := congrArg Fin.val heq
  dsimp at this
  omega

lemma antiEdges_deg (q : Nat) (v : Fin (2 * q)) : deg (antiEdges q) v = 1 := by
  unfold deg antiEdges
  rw [List.map_map, finRange_sum_eq_finset_sum]
  simp only [Function.comp_apply]
  rw [Finset.sum_add_distrib]
  by_cases hv : v.val < q
  · have h1 : (∑ i : Fin q, if (⟨i.val, by omega⟩ : Fin (2 * q)) = v then 1 else 0) = 1 := by
      have heq : ∀ i : Fin q, ((⟨i.val, by omega⟩ : Fin (2 * q)) = v) ↔ i = ⟨v.val, hv⟩ := by
        intro i; constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at this ⊢ <;> omega
      simp_rw [heq]; simp
    have h2 : (∑ i : Fin q, if (⟨i.val + q, by omega⟩ : Fin (2 * q)) = v then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _; rw [if_neg]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    omega
  · have h1 : (∑ i : Fin q, if (⟨i.val, by omega⟩ : Fin (2 * q)) = v then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _; rw [if_neg]; intro h; have := congrArg Fin.val h; dsimp at this; omega
    have h2 : (∑ i : Fin q, if (⟨i.val + q, by omega⟩ : Fin (2 * q)) = v then 1 else 0) = 1 := by
      have heq : ∀ i : Fin q, ((⟨i.val + q, by omega⟩ : Fin (2 * q)) = v) ↔ i = ⟨v.val - q, by omega⟩ := by
        intro i; constructor <;> intro h <;> apply Fin.ext <;>
          have := congrArg Fin.val h <;> dsimp at this ⊢ <;> omega
      simp_rw [heq]; simp
    omega

def evenOddEdges (q k : Nat) (hq : 0 < q) : List (Fin (2 * q) × Fin (2 * q)) :=
  (List.replicate k (cycleEdges (2 * q) (by omega))).flatten ++ antiEdges q

lemma evenOddEdges_cut {q k : Nat} (hq : 2 ≤ q) (hk : 1 ≤ k) (A : Finset (Fin (2 * q)))
    (hne : A.Nonempty) (hnu : A ≠ Finset.univ) :
    2 * k + 1 ≤ cut (evenOddEdges q k (by omega)) A := by
  unfold evenOddEdges
  rw [cut_append, cut_replicate_flatten]
  by_cases ha : 1 ≤ cut (antiEdges q) A
  · have hc := cycleEdges_cut_ge_two (by omega : 0 < 2 * q) A hne hnu
    nlinarith
  · have ha0 : cut (antiEdges q) A = 0 := by omega
    have hsym : ∀ x : Fin (2 * q), (x ∈ A) ↔ (⟨(x.val + q) % (2 * q), Nat.mod_lt _ (by omega)⟩ : Fin (2 * q)) ∈ A := by
      have h0 : ∀ i : Fin q, ((⟨i.val, by omega⟩ : Fin (2 * q)) ∈ A) ↔ ((⟨i.val + q, by omega⟩ : Fin (2 * q)) ∈ A) := by
        intro i
        unfold cut antiEdges at ha0
        rw [List.map_map, finRange_sum_eq_finset_sum, Finset.sum_eq_zero_iff] at ha0
        have hi := ha0 i (Finset.mem_univ i)
        simp only [Function.comp_apply] at hi
        by_contra hne'
        have hpos : (if ((⟨i.val, by omega⟩ : Fin (2 * q)) ∈ A) ≠ ((⟨i.val + q, by omega⟩ : Fin (2 * q)) ∈ A) then 1 else 0) = 1 :=
          if_pos (by intro h; exact hne' (iff_of_eq h))
        rw [hpos] at hi
        omega
      intro x
      by_cases hx : x.val < q
      · have heq2 : (⟨(x.val + q) % (2 * q), Nat.mod_lt _ (by omega)⟩ : Fin (2 * q)) = ⟨x.val + q, by omega⟩ := by
          apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : x.val + q < 2 * q)]
        rw [heq2]
        exact h0 ⟨x.val, hx⟩
      · have hmod : (x.val + q) % (2 * q) = x.val - q := by
          have : x.val + q = (x.val - q) + 2 * q := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have heq2 : (⟨(x.val + q) % (2 * q), Nat.mod_lt _ (by omega)⟩ : Fin (2 * q)) = ⟨x.val - q, by omega⟩ := by
          apply Fin.ext; exact hmod
        have hback := (h0 ⟨x.val - q, by omega⟩).symm
        have heq1 : (⟨x.val - q + q, by omega⟩ : Fin (2 * q)) = x := by
          apply Fin.ext; dsimp; omega
        rw [heq1] at hback
        rw [heq2]
        exact hback
    let shift : Fin (2 * q) → Fin (2 * q) := fun x => ⟨(x.val + q) % (2 * q), Nat.mod_lt _ (by omega)⟩
    have hshift_ne : ∀ x, shift x ≠ x := by
      intro x heq
      have hv : (x.val + q) % (2 * q) = x.val := congrArg Fin.val heq
      by_cases hx : x.val < q
      · rw [Nat.mod_eq_of_lt (by omega : x.val + q < 2 * q)] at hv; omega
      · have : x.val + q = (x.val - q) + 2 * q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hshift_next : ∀ x, nextFin (by omega : 0 < 2 * q) (shift x) = shift (nextFin (by omega : 0 < 2 * q) x) := by
      intro x
      apply Fin.ext
      simp only [nextFin, shift]
      rw [Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    rcases cycle_has_transitions (by omega : 0 < 2 * q) A hne hnu with ⟨i, j, hiA, hiN, hjA, hjN⟩
    let i' := shift i
    let j' := shift j
    have hi'A : i' ∈ A := (hsym i).mp hiA
    have hi'N : nextFin (by omega : 0 < 2 * q) i' ∉ A := by
      rw [hshift_next]; exact fun h => hiN ((hsym _).mpr h)
    have hj'A : j' ∉ A := fun h => hjA ((hsym j).mpr h)
    have hj'N : nextFin (by omega : 0 < 2 * q) j' ∈ A := by
      rw [hshift_next]; exact (hsym _).mp hjN
    have hS4 : ({i, i', j, j'} : Finset (Fin (2 * q))).card = 4 := by
      have h1 : i ≠ i' := (hshift_ne i).symm
      have h2 : i ≠ j := fun h => hjA (h ▸ hiA)
      have h3 : i ≠ j' := fun h => hj'A (h ▸ hiA)
      have h4 : i' ≠ j := fun h => hjA (h ▸ hi'A)
      have h5 : i' ≠ j' := fun h => hj'A (h ▸ hi'A)
      have h6 : j ≠ j' := (hshift_ne j).symm
      rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
          Finset.card_insert_of_notMem (by simp [h4, h5]),
          Finset.card_pair h6]
    have hcut4 : 4 ≤ cut (cycleEdges (2 * q) (by omega)) A := by
      unfold cut cycleEdges
      rw [List.map_map, finRange_sum_eq_finset_sum]
      simp only [Function.comp_apply]
      have hsub : ({i, i', j, j'} : Finset (Fin (2 * q))) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x : Fin (2 * q) =>
        if (x ∈ A) ≠ (nextFin (by omega : 0 < 2 * q) x ∈ A) then 1 else 0) hsub
      have hall : ∀ x ∈ ({i, i', j, j'} : Finset (Fin (2 * q))),
          (if (x ∈ A) ≠ (nextFin (by omega : 0 < 2 * q) x ∈ A) then 1 else 0) = 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> (rw [if_pos]; tauto)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one, hS4] at hle
      exact hle
    nlinarith

lemma cut_contract {M N : Nat} (φ : Fin M → Fin N) (es : List (Fin M × Fin M)) (A : Finset (Fin N)) :
    cut ((es.map (fun e => (φ e.1, φ e.2))).filter (fun e => decide (e.1 ≠ e.2))) A =
    cut es (Finset.univ.filter (fun x => φ x ∈ A)) := by
  induction es with
  | nil => simp [cut]
  | cons e rest ih =>
    unfold cut at ih ⊢
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    by_cases hne : φ e.1 ≠ φ e.2
    · have hdt : decide (φ e.1 ≠ φ e.2) = true := decide_eq_true hne
      rw [if_pos hdt, List.map_cons, List.sum_cons, ih]
      congr 1
      simp
    · have heq : φ e.1 = φ e.2 := not_not.mp hne
      rw [if_neg (by simp [hne])]
      have h0 : (if (e.1 ∈ Finset.univ.filter (fun x => φ x ∈ A)) ≠
          (e.2 ∈ Finset.univ.filter (fun x => φ x ∈ A)) then 1 else 0) = 0 := by
        rw [if_neg]; simp [heq]
      rw [h0, zero_add, ih]

lemma deg_contract {M N : Nat} (φ : Fin M → Fin N) (es : List (Fin M × Fin M))
    (hloop : loopless es) (v : Fin N) (x₀ : Fin M) (hpre : ∀ x, φ x = v ↔ x = x₀) :
    deg ((es.map (fun e => (φ e.1, φ e.2))).filter (fun e => decide (e.1 ≠ e.2))) v = deg es x₀ := by
  induction es with
  | nil => simp [deg]
  | cons e rest ih =>
    have hrest := ih (fun e' he' => hloop e' (List.mem_cons_of_mem e he'))
    have he_ne : e.1 ≠ e.2 := hloop e List.mem_cons_self
    unfold deg at hrest ⊢
    simp only [List.map_cons, List.filter_cons, List.sum_cons]
    by_cases hne : φ e.1 ≠ φ e.2
    · rw [if_pos (decide_eq_true_eq.mpr hne)]
      simp only [List.map_cons, List.sum_cons, hpre]
      rw [hrest]
    · have heq : φ e.1 = φ e.2 := not_not.mp hne
      have h1 : e.1 ≠ x₀ := by
        intro h1; apply he_ne
        have hφ1 : φ e.1 = v := (hpre e.1).mpr h1
        have hφ2 : φ e.2 = v := heq.symm.trans hφ1
        exact h1.trans ((hpre e.2).mp hφ2).symm
      have h2 : e.2 ≠ x₀ := by
        intro h2; apply he_ne
        have hφ2 : φ e.2 = v := (hpre e.2).mpr h2
        have hφ1 : φ e.1 = v := heq.trans hφ2
        exact ((hpre e.1).mp hφ1).trans h2.symm
      rw [if_neg (by simp [hne]), if_neg h1, if_neg h2, add_zero, zero_add, hrest]

lemma filter_map_length_replicate_flatten {α β : Type*} (k : Nat) (l : List α) (f : α → β) (p : β → Bool) :
    (((List.replicate k l).flatten.map f).filter p).length = k * ((l.map f).filter p).length := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.filter_append, List.length_append, ih]
    ring

lemma exists_multigraph (m r : Nat) (hm : 0 < m) (hr : 0 < r) :
    ∃ es : List (Fin (m + 1) × Fin (m + 1)),
      es.length = (if r = 1 then m else (r * (m + 1) + 1) / 2) ∧
      loopless es ∧
      (∀ v : Fin (m + 1), v ≠ 0 → deg es v = r) ∧
      (∀ A : Finset (Fin (m + 1)), A.Nonempty → A ≠ Finset.univ → r ≤ cut es A) := by
  by_cases hr1 : r = 1
  · subst hr1
    let es : List (Fin (m + 1) × Fin (m + 1)) := (List.finRange m).map (fun i => (0, i.succ))
    refine ⟨es, by simp [es], ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      exact (Fin.succ_ne_zero i).symm
    · intro v hv
      unfold deg es
      rw [List.map_map, finRange_sum_eq_finset_sum]
      simp only [Function.comp_apply]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ _i : Fin m, if (0 : Fin (m + 1)) = v then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i _; rw [if_neg hv.symm]
      have h2 : (∑ i : Fin m, if i.succ = v then 1 else 0) = 1 := by
        let i0 : Fin m := ⟨v.val - 1, by have := v.isLt; have : v.val ≠ 0 := fun h => hv (Fin.ext h); omega⟩
        have heq : ∀ i : Fin m, i.succ = v ↔ i = i0 := by
          intro i; constructor <;> intro h <;> apply Fin.ext <;>
            have := congrArg Fin.val h <;> dsimp [i0, Fin.succ] at this ⊢ <;>
            have : v.val ≠ 0 := fun h0 => hv (Fin.ext h0) <;> omega
        simp_rw [heq]; simp
      omega
    · intro A hAne hAnu
      unfold cut es
      rw [List.map_map, finRange_sum_eq_finset_sum]
      simp only [Function.comp_apply]
      by_cases h0 : (0 : Fin (m + 1)) ∈ A
      · have hcomp : (Finset.univ \ A).Nonempty := by
          by_contra hem
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hem
          exact hAnu (Finset.Subset.antisymm (Finset.subset_univ A) hem)
        rcases hcomp with ⟨v, hv⟩
        have hvA : v ∉ A := (Finset.mem_sdiff.mp hv).2
        have hv0 : v ≠ 0 := fun h => hvA (h ▸ h0)
        let i0 : Fin m := ⟨v.val - 1, by have := v.isLt; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega⟩
        have hi0 : i0.succ = v := by apply Fin.ext; dsimp [i0, Fin.succ]; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
        have hle := Finset.single_le_sum (f := fun i : Fin m => if ((0 : Fin (m + 1)) ∈ A) ≠ (i.succ ∈ A) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        rw [hi0, if_pos (by tauto)] at hle
        exact hle
      · rcases hAne with ⟨v, hvA⟩
        have hv0 : v ≠ 0 := fun h => h0 (h ▸ hvA)
        let i0 : Fin m := ⟨v.val - 1, by have := v.isLt; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega⟩
        have hi0 : i0.succ = v := by apply Fin.ext; dsimp [i0, Fin.succ]; have : v.val ≠ 0 := fun h => hv0 (Fin.ext h); omega
        have hle := Finset.single_le_sum (f := fun i : Fin m => if ((0 : Fin (m + 1)) ∈ A) ≠ (i.succ ∈ A) then 1 else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
        rw [hi0, if_pos (by tauto)] at hle
        exact hle
  · simp only [if_neg hr1]
    by_cases hm1 : m = 1
    · subst hm1
      let es : List (Fin 2 × Fin 2) := List.replicate r ((0 : Fin 2), (1 : Fin 2))
      refine ⟨es, by simp [es]; omega, ?_, ?_, ?_⟩
      · intro e he
        rw [List.eq_of_mem_replicate he]; decide
      · intro v hv
        have hv1 : v = 1 := by fin_cases v <;> simp_all
        subst hv1
        unfold deg es
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
        simp
      · intro A hAne hAnu
        have hdiff : ((0 : Fin 2) ∈ A) ≠ ((1 : Fin 2) ∈ A) := by
          by_contra heq
          by_cases h0 : (0 : Fin 2) ∈ A
          · have h1 : (1 : Fin 2) ∈ A := by tauto
            apply hAnu; ext x; fin_cases x <;> simp [h0, h1]
          · have h1 : (1 : Fin 2) ∉ A := by tauto
            rcases hAne with ⟨x, hx⟩; fin_cases x <;> tauto
        unfold cut es
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul, if_pos hdiff, mul_one]
    · have hN3 : 3 ≤ m + 1 := by omega
      by_cases hreven : r % 2 = 0
      · let k := r / 2
        have hr2k : r = 2 * k := by omega
        let es := (List.replicate k (cycleEdges (m + 1) (by omega))).flatten
        refine ⟨es, ?_, ?_, ?_, ?_⟩
        · rw [length_replicate_flatten, cycleEdges_length]
          have hmul : r * (m + 1) = 2 * (k * (m + 1)) := by rw [hr2k]; ring
          rw [hmul]; omega
        · exact loopless_replicate_flatten (cycleEdges_loopless (m + 1) hN3)
        · intro v _
          rw [deg_replicate_flatten, cycleEdges_deg (m + 1) hN3 v]; omega
        · intro A hAne hAnu
          rw [cut_replicate_flatten]
          have hc := cycleEdges_cut_ge_two (by omega : 0 < m + 1) A hAne hAnu
          nlinarith
      · let k := r / 2
        have hk1 : 1 ≤ k := by omega
        have hr2k : r = 2 * k + 1 := by omega
        by_cases hNeven : (m + 1) % 2 = 0
        · let q := (m + 1) / 2
          have hq2 : 2 ≤ q := by omega
          have hN2q : m + 1 = 2 * q := by omega
          let castE : Fin (2 * q) ≃ Fin (m + 1) := finCongr hN2q.symm
          let es0 := evenOddEdges q k (by omega)
          let es : List (Fin (m + 1) × Fin (m + 1)) := es0.map (fun e => (castE e.1, castE e.2))
          refine ⟨es, ?_, ?_, ?_, ?_⟩
          · simp only [es, List.length_map, es0, evenOddEdges, List.length_append,
              length_replicate_flatten, cycleEdges_length, antiEdges_length]
            have hmul : r * (m + 1) = 2 * (k * (2 * q) + q) := by
              rw [hr2k, hN2q]; ring
            rw [hmul]; omega
          · intro e he
            rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
            intro heq
            have h0 : e0.1 = e0.2 := castE.injective heq
            rcases List.mem_append.mp he0 with h1 | h2
            · exact loopless_replicate_flatten (cycleEdges_loopless (2 * q) (by omega)) e0 h1 h0
            · exact antiEdges_loopless q (by omega) e0 h2 h0
          · intro v _
            have hdeg : deg es v = deg es0 (castE.symm v) := by
              unfold deg es
              rw [List.map_map]
              congr 1; apply List.map_congr_left
              intro e0 _
              simp only [Function.comp_apply, Equiv.apply_eq_iff_eq_symm_apply]
            rw [hdeg]
            unfold es0 evenOddEdges
            rw [deg_append, deg_replicate_flatten, cycleEdges_deg (2 * q) (by omega), antiEdges_deg]
            omega
          · intro A hAne hAnu
            let A0 : Finset (Fin (2 * q)) := A.map castE.symm.toEmbedding
            have hcut_eq : cut es A = cut es0 A0 := by
              unfold cut es
              rw [List.map_map]
              congr 1; apply List.map_congr_left
              intro e0 _
              have hm1' : ∀ x : Fin (2 * q), castE x ∈ A ↔ x ∈ A0 := by
                intro x
                simp only [A0, Finset.mem_map, Equiv.toEmbedding_apply]
                constructor
                · intro h; exact ⟨castE x, h, castE.symm_apply_apply x⟩
                · rintro ⟨y, hy, rfl⟩; simpa using hy
              simp only [Function.comp_apply, hm1']
            rw [hcut_eq]
            have hA0ne : A0.Nonempty := by
              rcases hAne with ⟨x, hx⟩
              exact ⟨castE.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
            have hA0nu : A0 ≠ Finset.univ := by
              intro h
              apply hAnu
              ext x
              simp only [Finset.mem_univ, iff_true]
              have : castE.symm x ∈ A0 := h ▸ Finset.mem_univ _
              rcases Finset.mem_map.mp this with ⟨y, hy, hyx⟩
              have : y = x := castE.symm.injective hyx
              exact this ▸ hy
            have hc := evenOddEdges_cut hq2 hk1 A0 hA0ne hA0nu
            rw [hr2k]; exact hc
        · let q := (m + 2) / 2
          have hq2 : 2 ≤ q := by omega
          have h2q : 2 * q = m + 2 := by omega
          let φ : Fin (2 * q) → Fin (m + 1) := fun x =>
            if hx : x.val < m + 1 then ⟨x.val, hx⟩ else 0
          let es0 := evenOddEdges q k (by omega)
          let es : List (Fin (m + 1) × Fin (m + 1)) :=
            (es0.map (fun e => (φ e.1, φ e.2))).filter (fun e => decide (e.1 ≠ e.2))
          have hloop0 : loopless es0 := by
            intro e he
            rcases List.mem_append.mp he with h1 | h2
            · exact loopless_replicate_flatten (cycleEdges_loopless (2 * q) (by omega)) e h1
            · exact antiEdges_loopless q (by omega) e h2
          refine ⟨es, ?_, ?_, ?_, ?_⟩
          · dsimp only [es, es0, evenOddEdges]
            rw [List.map_append, List.filter_append, List.length_append, filter_map_length_replicate_flatten]
            have hcyc_len : (((cycleEdges (2 * q) (by omega)).map (fun e => (φ e.1, φ e.2))).filter
                (fun e => decide (e.1 ≠ e.2))).length = m + 1 := by
              unfold cycleEdges
              rw [List.map_map]
              have hlen_eq : ∀ (l : List (Fin (2 * q))),
                  ((l.map ((fun e => (φ e.1, φ e.2)) ∘ fun i => (i, nextFin (by omega : 0 < 2 * q) i))).filter
                    (fun e => decide (e.1 ≠ e.2))).length =
                  (l.map (fun i => if φ i ≠ φ (nextFin (by omega : 0 < 2 * q) i) then 1 else 0)).sum := by
                intro l
                induction l with
                | nil => simp
                | cons a t ih =>
                  simp only [List.map_cons, List.filter_cons, Function.comp_apply, List.sum_cons]
                  by_cases h : φ a ≠ φ (nextFin (by omega : 0 < 2 * q) a)
                  · rw [if_pos (decide_eq_true_eq.mpr h), if_pos h, List.length_cons, ih]; omega
                  · rw [if_neg (by simp [h]), if_neg h, zero_add, ih]
              rw [hlen_eq, finRange_sum_eq_finset_sum]
              have hpred : ∀ i : Fin (2 * q),
                  (φ i ≠ φ (nextFin (by omega : 0 < 2 * q) i)) ↔ i.val ≠ m + 1 := by
                intro i
                dsimp only [φ, nextFin]
                by_cases hi : i.val = m + 1
                · have hmod : (i.val + 1) % (2 * q) = 0 := by
                    have : i.val + 1 = 2 * q := by omega
                    rw [this, Nat.mod_self]
                  have hlt0 : ¬ (i.val < m + 1) := by omega
                  have hlt1 : (i.val + 1) % (2 * q) < m + 1 := by rw [hmod]; omega
                  rw [dif_neg hlt0, dif_pos hlt1]
                  constructor
                  · intro h; exfalso; apply h; apply Fin.ext; simp [hmod]
                  · intro h; exact absurd hi h
                · have hlt0 : i.val < m + 1 := by omega
                  rw [dif_pos hlt0]
                  by_cases hi2 : i.val = m
                  · have hmod : (i.val + 1) % (2 * q) = m + 1 := by
                      rw [Nat.mod_eq_of_lt (by omega)]
                      omega
                    have hlt1 : ¬ ((i.val + 1) % (2 * q) < m + 1) := by rw [hmod]; omega
                    rw [dif_neg hlt1]
                    constructor
                    · intro _; exact hi
                    · intro _ heq; have := congrArg Fin.val heq; simp at this; omega
                  · have hmod : (i.val + 1) % (2 * q) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
                    have hlt1 : (i.val + 1) % (2 * q) < m + 1 := by rw [hmod]; omega
                    rw [dif_pos hlt1]
                    constructor
                    · intro _; exact hi
                    · intro _ heq; have := congrArg Fin.val heq; simp [hmod] at this
              have hsum_eq : (∑ i : Fin (2 * q), if φ i ≠ φ (nextFin (by omega : 0 < 2 * q) i) then 1 else 0) =
                  (∑ i : Fin (2 * q), if i ≠ ⟨m + 1, by omega⟩ then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro i _
                have hiff : (i ≠ (⟨m + 1, by omega⟩ : Fin (2 * q))) ↔ i.val ≠ m + 1 := by
                  constructor
                  · intro h hv; exact h (Fin.ext hv)
                  · intro hv h; exact hv (congrArg Fin.val h)
                simp only [hpred i, hiff]
              rw [hsum_eq, Finset.sum_boole, Nat.cast_id]
              have : (Finset.univ.filter (fun i : Fin (2 * q) => i ≠ ⟨m + 1, by omega⟩)) =
                  Finset.univ.erase ⟨m + 1, by omega⟩ := by
                ext i; simp [Finset.mem_erase]
              rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              omega
            have hanti_len : (((antiEdges q).map (fun e => (φ e.1, φ e.2))).filter
                (fun e => decide (e.1 ≠ e.2))).length = q := by
              have hall : ∀ e ∈ (antiEdges q).map (fun e => (φ e.1, φ e.2)), decide (e.1 ≠ e.2) = true := by
                intro e he
                rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
                rcases List.mem_map.mp he0 with ⟨i, _, rfl⟩
                simp only [decide_eq_true_eq]
                dsimp only [φ]
                have hi1 : i.val < m + 1 := by omega
                rw [dif_pos hi1]
                by_cases hi2 : i.val + q < m + 1
                · rw [dif_pos hi2]; intro heq; have := congrArg Fin.val heq; simp at this; omega
                · rw [dif_neg hi2]; intro heq; have := congrArg Fin.val heq; simp at this; omega
              rw [List.filter_eq_self.mpr hall, List.length_map, antiEdges_length]
            rw [hcyc_len, hanti_len]
            have hmul : r * (m + 1) + 1 = 2 * (k * (m + 1) + q) := by
              have h1 : 2 * (k * (m + 1) + q) = 2 * k * (m + 1) + 2 * q := by ring
              rw [h1, h2q, hr2k]; ring
            rw [hmul]; omega
          · intro e he
            exact of_decide_eq_true (List.mem_filter.mp he).2
          · intro v hv
            let x₀ : Fin (2 * q) := ⟨v.val, by omega⟩
            have hpre : ∀ x : Fin (2 * q), φ x = v ↔ x = x₀ := by
              intro x
              dsimp only [φ, x₀]
              by_cases hx : x.val < m + 1
              · rw [dif_pos hx]
                constructor
                · intro h
                  have hval : x.val = v.val := congrArg (Fin.val (n := m + 1)) h
                  exact Fin.ext hval
                · rintro rfl; apply Fin.ext; rfl
              · rw [dif_neg hx]
                constructor
                · intro h; exact absurd h.symm hv
                · intro h; have := congrArg (Fin.val (n := 2 * q)) h; dsimp at this; omega
            rw [deg_contract φ es0 hloop0 v x₀ hpre]
            unfold es0 evenOddEdges
            rw [deg_append, deg_replicate_flatten, cycleEdges_deg (2 * q) (by omega), antiEdges_deg]
            omega
          · intro A hAne hAnu
            rw [cut_contract]
            let A' := Finset.univ.filter (fun x : Fin (2 * q) => φ x ∈ A)
            have hsurj : ∀ y : Fin (m + 1), φ ⟨y.val, by omega⟩ = y := by
              intro y; dsimp only [φ]; rw [dif_pos y.isLt]
            have hA'ne : A'.Nonempty := by
              rcases hAne with ⟨y, hy⟩
              exact ⟨⟨y.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsurj]; exact hy⟩⟩
            have hA'nu : A' ≠ Finset.univ := by
              intro h
              apply hAnu
              ext y
              simp only [Finset.mem_univ, iff_true]
              have : (⟨y.val, by omega⟩ : Fin (2 * q)) ∈ A' := h ▸ Finset.mem_univ _
              have := (Finset.mem_filter.mp this).2
              rwa [hsurj] at this
            have hc := evenOddEdges_cut hq2 hk1 A' hA'ne hA'nu
            rw [hr2k]; exact hc

lemma exists_construction {n h r : Nat} {E : Fin n → Fin n → Prop}
    (hgood : ∃ π, good E π) (hparts : ∀ B ∈ parts E, B.card ≤ 2)
    (hr : 0 < r)
    (hh : (if (pairs E).card = 0 then 0 else if r = 1 then (pairs E).card else (r * ((pairs E).card + 1) + 1) / 2) ≤ h) :
    ∃ P : Fin h → Finset (Fin n),
      (∀ j, (P j).card ≤ 2) ∧
      (∀ U π ρ, good E π → good E ρ → img U π ≠ img U ρ →
        r ≤ (Finset.univ.filter (fun j =>
          ((img U π) ∩ P j).card % 2 ≠ ((img U ρ) ∩ P j).card % 2)).card) ∧
      (∑ j : Fin h, (P j).card) = r * (pairs E).card := by
  set m := (pairs E).card
  by_cases hm0 : m = 0
  · refine ⟨fun _ => ∅, fun _ => by simp, ?_, by simp [hm0]⟩
    rw [works_iff_cut hgood hparts]
    intro D hD hDne
    have hpe : pairs E = ∅ := Finset.card_eq_zero.mp hm0
    rw [hpe, Finset.subset_empty] at hD
    rw [hD] at hDne
    exact absurd hDne Finset.not_nonempty_empty
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    rw [if_neg hm0] at hh
    rcases exists_multigraph m r hm hr with ⟨es, hlen, hloop, hdeg, hcut_g⟩
    have hcard_sub : Fintype.card {B // B ∈ pairs E} = m := Fintype.card_coe (pairs E)
    let enum : Fin m ≃ {B // B ∈ pairs E} := (Fintype.equivFinOfCardEq hcard_sub).symm
    let pairOf : (v : Fin (m + 1)) → v ≠ 0 → Finset (Fin n) := fun v hv =>
      (enum ⟨v.val - 1, by have := v.isLt; have : v.val ≠ 0 := fun h => hv (Fin.ext h); omega⟩).val
    have hpairOf_mem : ∀ v hv, pairOf v hv ∈ pairs E := fun v hv =>
      (enum ⟨v.val - 1, _⟩).property
    have hpairOf_inj : ∀ u hu v hv, pairOf u hu = pairOf v hv → u = v := by
      intro u hu v hv heq
      have h1 : enum ⟨u.val - 1, _⟩ = enum ⟨v.val - 1, _⟩ := Subtype.ext heq
      have h2 := congrArg (Fin.val (n := m)) (enum.injective h1)
      apply Fin.ext
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
      have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
      dsimp at h2; omega
    have hpairOf_surj : ∀ B ∈ pairs E, ∃ v : Fin (m + 1), ∃ hv : v ≠ 0, pairOf v hv = B := by
      intro B hB
      let i := enum.symm ⟨B, hB⟩
      refine ⟨i.succ, Fin.succ_ne_zero i, ?_⟩
      dsimp only [pairOf]
      have : (⟨i.succ.val - 1, by simp [Fin.val_succ]⟩ : Fin m) = i := by
        apply Fin.ext; simp [Fin.val_succ]
      rw [this]
      exact congrArg Subtype.val (enum.apply_symm_apply ⟨B, hB⟩)
    let rep : (v : Fin (m + 1)) → v ≠ 0 → Fin n := fun v hv =>
      Classical.choose (Finset.card_pos.mp (by
        have := (Finset.mem_filter.mp (hpairOf_mem v hv)).2; omega : 0 < (pairOf v hv).card))
    have hrep_mem : ∀ v hv, rep v hv ∈ pairOf v hv := fun v hv =>
      Classical.choose_spec (Finset.card_pos.mp (by
        have := (Finset.mem_filter.mp (hpairOf_mem v hv)).2; omega : 0 < (pairOf v hv).card))
    let ptSet : Fin (m + 1) → Finset (Fin n) := fun v =>
      if hv : v ≠ 0 then {rep v hv} else ∅
    let edgeSet : Fin (m + 1) × Fin (m + 1) → Finset (Fin n) := fun e =>
      ptSet e.1 ∪ ptSet e.2
    have hpt_disj : ∀ u v, u ≠ v → Disjoint (ptSet u) (ptSet v) := by
      intro u v huv
      dsimp only [ptSet]
      by_cases hu : u ≠ 0 <;> by_cases hv : v ≠ 0 <;> simp [hu, hv]
      intro heq
      apply huv
      apply hpairOf_inj u hu v hv
      have hup : pairOf u hu ∈ parts E := (Finset.mem_filter.mp (hpairOf_mem u hu)).1
      have hvp : pairOf v hv ∈ parts E := (Finset.mem_filter.mp (hpairOf_mem v hv)).1
      by_contra hne
      exact Finset.disjoint_left.mp (parts_disjoint hup hvp hne) (hrep_mem u hu) (heq ▸ hrep_mem v hv)
    have hedge_card : ∀ e : Fin (m + 1) × Fin (m + 1), e.1 ≠ e.2 →
        (edgeSet e).card = (if e.1 ≠ 0 then 1 else 0) + (if e.2 ≠ 0 then 1 else 0) := by
      intro e he
      rw [Finset.card_union_of_disjoint (hpt_disj e.1 e.2 he)]
      dsimp only [ptSet]
      by_cases h1 : e.1 ≠ 0 <;> by_cases h2 : e.2 ≠ 0 <;> simp [h1, h2]
    have hlen_le : es.length ≤ h := hlen ▸ hh
    let P : Fin h → Finset (Fin n) := fun j =>
      if hj : j.val < es.length then edgeSet (es.get ⟨j.val, hj⟩) else ∅
    refine ⟨P, ?_, ?_, ?_⟩
    · intro j
      dsimp only [P]
      by_cases hj : j.val < es.length
      · rw [dif_pos hj]
        have hne := hloop _ (List.get_mem es ⟨j.val, hj⟩)
        rw [hedge_card _ hne]
        split_ifs <;> omega
      · rw [dif_neg hj]; simp
    · rw [works_iff_cut hgood hparts]
      intro D hD hDne
      let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun v => ∃ hv : v ≠ 0, pairOf v hv ∈ D)
      have h0A : (0 : Fin (m + 1)) ∉ A := by simp [A]
      have hAne : A.Nonempty := by
        rcases hDne with ⟨B, hBD⟩
        rcases hpairOf_surj B (hD hBD) with ⟨v, hv, rfl⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hBD⟩⟩
      have hAnu : A ≠ Finset.univ := fun h => h0A (h ▸ Finset.mem_univ 0)
      have hcut_ge := hcut_g A hAne hAnu
      have hdetect : ∀ e : Fin (m + 1) × Fin (m + 1), e.1 ≠ e.2 →
          ((D ∩ active E (edgeSet e)).card % 2 = 1 ↔ (e.1 ∈ A) ≠ (e.2 ∈ A)) := by
        intro e he
        have hmem_act : ∀ B ∈ pairs E, B ∈ active E (edgeSet e) ↔
            (∃ h1 : e.1 ≠ 0, pairOf e.1 h1 = B) ∨ (∃ h2 : e.2 ≠ 0, pairOf e.2 h2 = B) := by
          intro B hBp
          have hBparts : B ∈ parts E := (Finset.mem_filter.mp hBp).1
          have hinter_pt : ∀ v, (B ∩ ptSet v).card = if ∃ hv : v ≠ 0, pairOf v hv = B then 1 else 0 := by
            intro v
            dsimp only [ptSet]
            by_cases hv : v ≠ 0
            · rw [dif_pos hv]
              by_cases hvb : pairOf v hv = B
              · rw [if_pos ⟨hv, hvb⟩]
                have hmem : rep v hv ∈ B := hvb ▸ hrep_mem v hv
                have : B ∩ {rep v hv} = {rep v hv} := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
                  exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
                rw [this, Finset.card_singleton]
              · rw [if_neg (by rintro ⟨_, h⟩; exact hvb h)]
                have hvp : pairOf v hv ∈ parts E := (Finset.mem_filter.mp (hpairOf_mem v hv)).1
                have hnot : rep v hv ∉ B := fun hm =>
                  Finset.disjoint_left.mp (parts_disjoint hBparts hvp (Ne.symm hvb)) hm (hrep_mem v hv)
                have : B ∩ {rep v hv} = ∅ := by
                  ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
                  rintro ⟨hxB, rfl⟩; exact hnot hxB
                rw [this, Finset.card_empty]
            · rw [dif_neg hv, if_neg (by rintro ⟨h, _⟩; exact hv h)]; simp
          have hcard_e : (B ∩ edgeSet e).card =
              (if ∃ h1 : e.1 ≠ 0, pairOf e.1 h1 = B then 1 else 0) +
              (if ∃ h2 : e.2 ≠ 0, pairOf e.2 h2 = B then 1 else 0) := by
            have hdisj : Disjoint (B ∩ ptSet e.1) (B ∩ ptSet e.2) :=
              (hpt_disj e.1 e.2 he).mono Finset.inter_subset_right Finset.inter_subset_right
            rw [show B ∩ edgeSet e = (B ∩ ptSet e.1) ∪ (B ∩ ptSet e.2) by
              exact Finset.inter_union_distrib_left B (ptSet e.1) (ptSet e.2)]
            rw [Finset.card_union_of_disjoint hdisj, hinter_pt e.1, hinter_pt e.2]
          have hnotboth : ¬ ((∃ h1 : e.1 ≠ 0, pairOf e.1 h1 = B) ∧ (∃ h2 : e.2 ≠ 0, pairOf e.2 h2 = B)) := by
            rintro ⟨⟨h1, he1⟩, ⟨h2, he2⟩⟩
            exact he (hpairOf_inj e.1 h1 e.2 h2 (he1.trans he2.symm))
          simp only [active, Finset.mem_filter, hBp, true_and, hcard_e]
          by_cases c1 : ∃ h1 : e.1 ≠ 0, pairOf e.1 h1 = B <;>
          by_cases c2 : ∃ h2 : e.2 ≠ 0, pairOf e.2 h2 = B
          · exfalso; exact hnotboth ⟨c1, c2⟩
          · simp [c1, c2]
          · simp [c1, c2]
          · simp [c1, c2]
        let S1 : Finset (Finset (Fin n)) := if h1 : e.1 ∈ A then {pairOf e.1 (Finset.mem_filter.mp h1).2.1} else ∅
        let S2 : Finset (Finset (Fin n)) := if h2 : e.2 ∈ A then {pairOf e.2 (Finset.mem_filter.mp h2).2.1} else ∅
        have hDeq : D ∩ active E (edgeSet e) = S1 ∪ S2 := by
          ext B
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hBD, hBact⟩
            have hBp := hD hBD
            rcases (hmem_act B hBp).mp hBact with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
            · left
              have h1A : e.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hBD⟩
              simp [S1, h1A]
            · right
              have h2A : e.2 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hBD⟩
              simp [S2, h2A]
          · rintro (hB1 | hB2)
            · by_cases h1A : e.1 ∈ A
              · simp only [S1, dif_pos h1A, Finset.mem_singleton] at hB1
                subst hB1
                have h1ne := (Finset.mem_filter.mp h1A).2.1
                have h1D := (Finset.mem_filter.mp h1A).2.2
                exact ⟨h1D, (hmem_act _ (hD h1D)).mpr (Or.inl ⟨h1ne, rfl⟩)⟩
              · simp [S1, h1A] at hB1
            · by_cases h2A : e.2 ∈ A
              · simp only [S2, dif_pos h2A, Finset.mem_singleton] at hB2
                subst hB2
                have h2ne := (Finset.mem_filter.mp h2A).2.1
                have h2D := (Finset.mem_filter.mp h2A).2.2
                exact ⟨h2D, (hmem_act _ (hD h2D)).mpr (Or.inr ⟨h2ne, rfl⟩)⟩
              · simp [S2, h2A] at hB2
        have hSdisj : Disjoint S1 S2 := by
          dsimp only [S1, S2]
          by_cases h1A : e.1 ∈ A <;> by_cases h2A : e.2 ∈ A <;> simp [h1A, h2A]
          intro heq
          exact he (hpairOf_inj e.1 (Finset.mem_filter.mp h1A).2.1 e.2 (Finset.mem_filter.mp h2A).2.1 heq)
        rw [hDeq, Finset.card_union_of_disjoint hSdisj]
        dsimp only [S1, S2]
        by_cases h1A : e.1 ∈ A <;> by_cases h2A : e.2 ∈ A <;> simp [h1A, h2A]
      have hcard_eq : (Finset.univ.filter (fun j : Fin h => (D ∩ active E (P j)).card % 2 = 1)).card =
          cut es A := by
        rw [← Nat.cast_id (Finset.univ.filter _).card, ← Finset.sum_boole]
        have hsum_cut : cut es A = ∑ i : Fin es.length,
            if ((es.get i).1 ∈ A) ≠ ((es.get i).2 ∈ A) then 1 else 0 :=
          list_map_sum_eq_fin_sum es (fun e => if (e.1 ∈ A) ≠ (e.2 ∈ A) then 1 else 0)
        rw [hsum_cut]
        have hsplit : (∑ j : Fin h, if (D ∩ active E (P j)).card % 2 = 1 then 1 else 0) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin h => j.val < es.length),
              if (D ∩ active E (P j)).card % 2 = 1 then 1 else 0) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ j.val < es.length),
              if (D ∩ active E (P j)).card % 2 = 1 then 1 else 0) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ j.val < es.length),
            if (D ∩ active E (P j)).card % 2 = 1 then 1 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hnj : ¬ j.val < es.length := (Finset.mem_filter.mp hj).2
          have hPj : P j = ∅ := dif_neg hnj
          have hact0 : active E (∅ : Finset (Fin n)) = ∅ := by
            ext B; simp [active]
          simp [hPj, hact0]
        rw [htail, add_zero]
        apply Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin es.length))
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (Fin.val (n := es.length)) heq)
        · intro i _
          exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by apply Fin.ext; rfl⟩
        · intro j hj
          have hjlt : j.val < es.length := (Finset.mem_filter.mp hj).2
          have hPj : P j = edgeSet (es.get ⟨j.val, hjlt⟩) := dif_pos hjlt
          have hiff := hdetect _ (hloop _ (List.get_mem es ⟨j.val, hjlt⟩))
          rw [hPj]
          by_cases hq : ((es.get ⟨j.val, hjlt⟩).1 ∈ A) ≠ ((es.get ⟨j.val, hjlt⟩).2 ∈ A)
          · rw [if_pos (hiff.mpr hq), if_pos hq]
          · rw [if_neg (fun h => hq (hiff.mp h)), if_neg hq]
      omega
    · have hsum_cost : (∑ j : Fin h, (P j).card) =
          (es.map (fun e => (if e.1 ≠ 0 then 1 else 0) + (if e.2 ≠ 0 then 1 else 0))).sum := by
        have hsplit : (∑ j : Fin h, (P j).card) =
            (∑ j ∈ Finset.univ.filter (fun j : Fin h => j.val < es.length), (P j).card) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ j.val < es.length), (P j).card) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit]
        have htail : (∑ j ∈ Finset.univ.filter (fun j : Fin h => ¬ j.val < es.length), (P j).card) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hnj : ¬ j.val < es.length := (Finset.mem_filter.mp hj).2
          simp [P, hnj]
        rw [htail, add_zero]
        have hlist : (es.map (fun e => (if e.1 ≠ 0 then 1 else 0) + (if e.2 ≠ 0 then 1 else 0))).sum =
            ∑ i : Fin es.length,
              ((if (es.get i).1 ≠ 0 then 1 else 0) + (if (es.get i).2 ≠ 0 then 1 else 0)) :=
          list_map_sum_eq_fin_sum es (fun e => (if e.1 ≠ 0 then 1 else 0) + (if e.2 ≠ 0 then 1 else 0))
        rw [hlist]
        apply Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin es.length))
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (congrArg (Fin.val (n := es.length)) heq)
        · intro i _
          exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hlen_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by apply Fin.ext; rfl⟩
        · intro j hj
          have hjlt : j.val < es.length := (Finset.mem_filter.mp hj).2
          rw [show P j = edgeSet (es.get ⟨j.val, hjlt⟩) from dif_pos hjlt]
          exact hedge_card _ (hloop _ (List.get_mem es ⟨j.val, hjlt⟩))
      rw [hsum_cost]
      have hdeg_sum : ∀ l : List (Fin (m + 1) × Fin (m + 1)),
          (l.map (fun e => (if e.1 ≠ 0 then 1 else 0) + (if e.2 ≠ 0 then 1 else 0))).sum =
          ∑ v ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, deg l v := by
        intro l
        induction l with
        | nil => simp [deg]
        | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons, deg] at ih ⊢
          rw [Finset.sum_add_distrib, ← ih]
          congr 1
          rw [Finset.sum_add_distrib]
          have hpt : ∀ x : Fin (m + 1),
              (if x ≠ 0 then 1 else 0) =
              ∑ v ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, if x = v then 1 else 0 := by
            intro x
            by_cases hx : x = 0
            · subst hx
              rw [if_neg (not_not.mpr rfl)]
              symm; apply Finset.sum_eq_zero
              intro v hv; rw [if_neg (Finset.ne_of_mem_erase hv).symm]
            · rw [if_pos hx]
              symm
              rw [Finset.sum_eq_single x]
              · simp
              · intro v _ hvx; rw [if_neg hvx.symm]
              · intro hxnot; exfalso; exact hxnot (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
          rw [hpt e.1, hpt e.2]
      rw [hdeg_sum es]
      have hcongr : ∑ v ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, deg es v =
          ∑ _v ∈ (Finset.univ : Finset (Fin (m + 1))).erase 0, r := by
        apply Finset.sum_congr rfl
        intro v hv
        exact hdeg v (Finset.ne_of_mem_erase hv)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_fin, smul_eq_mul]
      simp [mul_comm]

end

end PEqualNP.Outside.L_lib_1723_aux

theorem PEqualNP.Outside.L_lib_1723 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n : Nat) (E : Fin n → Fin n → Prop),
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, E i (π i)
  (∃ π, good π) →
  let share := fun x y : Fin n => ∃ i π ρ, good π ∧ good ρ ∧ π i = x ∧ ρ i = y
  let comp := fun x => Finset.univ.filter (fun y => Relation.ReflTransGen share x y)
  let parts := (Finset.univ : Finset (Fin n)).image comp
  let pairs := parts.filter (fun B => B.card = 2)
  let RowSet := Finset (Fin n)
  let image := fun (U : RowSet) (π : Equiv.Perm (Fin n)) => U.image (fun i => π i)
  let cost := fun {h : Nat} (P : Fin h → RowSet) => ∑ j, (P j).card
  let works := fun {h : Nat} (P : Fin h → RowSet) (r : Nat) =>
    ∀ U π ρ, good π → good ρ → image U π ≠ image U ρ →
      r ≤ (Finset.univ.filter (fun j =>
        ((image U π) ∩ P j).card % 2 ≠ ((image U ρ) ∩ P j).card % 2)).card
  (∀ B ∈ parts, B.card ≤ 2) →
  let m := pairs.card
  ∀ h r : Nat, 0 < r →
    let arityTwo := fun (P : Fin h → RowSet) => ∀ j, (P j).card ≤ 2
    let lower := if m = 0 then 0 else if r = 1 then m else (r*(m+1)+1)/2
    (∀ P : Fin h → RowSet, arityTwo P → works P r → lower ≤ h ∧ r*m ≤ cost P) ∧
    (lower ≤ h ↔ ∃ P : Fin h → RowSet, arityTwo P ∧ works P r ∧ cost P = r*m) := by
  intro n E good hgood share comp parts pairs RowSet image cost works hparts m h r hr arityTwo lower
  have hcomp_eq : ∀ x : Fin n, comp x = PEqualNP.Outside.L_lib_1723_aux.comp E x := by
    intro x
    ext y
    simp only [comp, PEqualNP.Outside.L_lib_1723_aux.comp, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hparts_eq : parts = PEqualNP.Outside.L_lib_1723_aux.parts E := by
    ext B
    simp only [parts, PEqualNP.Outside.L_lib_1723_aux.parts, Finset.mem_image, Finset.mem_univ,
      true_and, hcomp_eq]
  have hpairs_eq : pairs = PEqualNP.Outside.L_lib_1723_aux.pairs E := by
    ext B
    simp only [pairs, PEqualNP.Outside.L_lib_1723_aux.pairs, Finset.mem_filter, hparts_eq]
  have hm_eq : m = (PEqualNP.Outside.L_lib_1723_aux.pairs E).card := by
    simp only [m, hpairs_eq]
  have hparts' : ∀ B ∈ PEqualNP.Outside.L_lib_1723_aux.parts E, B.card ≤ 2 := by
    rw [← hparts_eq]; exact hparts
  have himg_eq : ∀ U π, image U π = PEqualNP.Outside.L_lib_1723_aux.img U π := by
    intro U π
    ext x
    simp only [image, PEqualNP.Outside.L_lib_1723_aux.img, Finset.mem_image]
  have hworks_iff : ∀ P : Fin h → RowSet, works P r ↔
      (∀ U π ρ, PEqualNP.Outside.L_lib_1723_aux.good E π →
        PEqualNP.Outside.L_lib_1723_aux.good E ρ →
        PEqualNP.Outside.L_lib_1723_aux.img U π ≠ PEqualNP.Outside.L_lib_1723_aux.img U ρ →
        r ≤ (Finset.univ.filter (fun j =>
          ((PEqualNP.Outside.L_lib_1723_aux.img U π) ∩ P j).card % 2 ≠
          ((PEqualNP.Outside.L_lib_1723_aux.img U ρ) ∩ P j).card % 2)).card) := by
    intro P
    have hmod_iff : ∀ a b c d : Nat, a = c → b = d → (a % 2 ≠ b % 2 ↔ c % 2 ≠ d % 2) := by
      rintro a b _ _ rfl rfl; exact Iff.rfl
    constructor <;> intro hw U π ρ hπ hρ hne
    · have hne' : image U π ≠ image U ρ := by rw [himg_eq, himg_eq]; exact hne
      have hle := hw U π ρ hπ hρ hne'
      convert hle using 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply hmod_iff <;> (congr 1; ext x; simp [himg_eq])
    · have hne' : PEqualNP.Outside.L_lib_1723_aux.img U π ≠ PEqualNP.Outside.L_lib_1723_aux.img U ρ := by
        rw [← himg_eq, ← himg_eq]; exact hne
      have hle := hw U π ρ hπ hρ hne'
      convert hle using 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply hmod_iff <;> (congr 1; ext x; simp [himg_eq])
  have hlow : ∀ P : Fin h → RowSet, arityTwo P → works P r → lower ≤ h ∧ r * m ≤ cost P := by
    intro P har hw
    have hw' := (hworks_iff P).mp hw
    have hcut := (PEqualNP.Outside.L_lib_1723_aux.works_iff_cut hgood hparts' P).mp hw'
    dsimp only [lower, cost]
    rw [hm_eq]
    constructor
    · by_cases hm0 : (PEqualNP.Outside.L_lib_1723_aux.pairs E).card = 0
      · simp [hm0]
      · rw [if_neg hm0]
        by_cases hr1 : r = 1
        · rw [if_pos hr1]
          exact PEqualNP.Outside.L_lib_1723_aux.h_lower_one hr P har hcut
        · rw [if_neg hr1]
          exact PEqualNP.Outside.L_lib_1723_aux.h_lower_ge_two (Nat.pos_of_ne_zero hm0) P har hcut
    · calc r * (PEqualNP.Outside.L_lib_1723_aux.pairs E).card
          ≤ ∑ j : Fin h, (PEqualNP.Outside.L_lib_1723_aux.active E (P j)).card :=
            PEqualNP.Outside.L_lib_1723_aux.cost_lower_bound P hcut
        _ ≤ ∑ j : Fin h, (P j).card :=
            Finset.sum_le_sum (fun j _ => PEqualNP.Outside.L_lib_1723_aux.active_card_le E (P j))
  constructor
  · exact hlow
  · constructor
    · intro hh
      have hh' : (if (PEqualNP.Outside.L_lib_1723_aux.pairs E).card = 0 then 0
          else if r = 1 then (PEqualNP.Outside.L_lib_1723_aux.pairs E).card
          else (r * ((PEqualNP.Outside.L_lib_1723_aux.pairs E).card + 1) + 1) / 2) ≤ h := by
        simpa only [lower, hm_eq] using hh
      rcases PEqualNP.Outside.L_lib_1723_aux.exists_construction hgood hparts' hr hh' with ⟨P, har, hw', hcost⟩
      refine ⟨P, har, (hworks_iff P).mpr hw', ?_⟩
      simpa only [cost, hm_eq] using hcost
    · rintro ⟨P, har, hw, _⟩
      exact (hlow P har hw).1
