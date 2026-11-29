import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1922

open Finset

section Parity
variable {α : Type*} [DecidableEq α]

theorem card_inter_pair (Z : Finset α) {x y : α} (hxy : x ≠ y) :
    (Z ∩ {x, y}).card = (if x ∈ Z then 1 else 0) + (if y ∈ Z then 1 else 0) := by
  by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z <;>
    simp [hx, hy, Finset.inter_insert_of_mem, Finset.inter_insert_of_notMem, hxy]

theorem parity_symmDiff (A B P : Finset α) :
    ((A ∩ P).card % 2 ≠ (B ∩ P).card % 2) ↔ ((symmDiff A B) ∩ P).card % 2 = 1 := by
  have key : (A ∩ P).card + (B ∩ P).card =
      ((symmDiff A B) ∩ P).card + 2 * (A ∩ B ∩ P).card := by
    have e1 : symmDiff A B ∩ P = ((A ∩ P) \ (B ∩ P)) ∪ ((B ∩ P) \ (A ∩ P)) := by
      ext z; simp only [Finset.mem_inter, Finset.mem_symmDiff, Finset.mem_union,
        Finset.mem_sdiff]; tauto
    have hd : Disjoint ((A ∩ P) \ (B ∩ P)) ((B ∩ P) \ (A ∩ P)) := disjoint_sdiff_sdiff
    rw [e1, Finset.card_union_of_disjoint hd]
    have h1 := Finset.card_sdiff_add_card_inter (A ∩ P) (B ∩ P)
    have h2 := Finset.card_sdiff_add_card_inter (B ∩ P) (A ∩ P)
    have e2 : (A ∩ P) ∩ (B ∩ P) = A ∩ B ∩ P := by
      ext z; simp only [Finset.mem_inter]; tauto
    have e3 : (B ∩ P) ∩ (A ∩ P) = A ∩ B ∩ P := by
      ext z; simp only [Finset.mem_inter]; tauto
    rw [e2] at h1; rw [e3] at h2
    omega
  omega

end Parity

section Partner
variable {n m : ℕ} (word : Fin n → Fin m)

theorem partner_exists (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (x : Fin n) :
    ∃ y, y ≠ x ∧ word y = word x := by
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp (hw (word x))
  have hp : p ∈ univ.filter (fun z => word z = word x) := by rw [he]; simp
  have hq : q ∈ univ.filter (fun z => word z = word x) := by rw [he]; simp
  simp only [mem_filter, mem_univ, true_and] at hp hq
  by_cases h : p = x
  · exact ⟨q, fun h' => hpq (h.trans h'.symm), hq⟩
  · exact ⟨p, h, hp⟩

theorem label_two (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (x : Fin n) :
    ∀ y z, word y = word x → word z = word x → y ≠ x → z ≠ x → y = z := by
  intro y z hy hz hyx hzx
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp (hw (word x))
  have mem : ∀ w, word w = word x → w = p ∨ w = q := by
    intro w hw'
    have : w ∈ univ.filter (fun z => word z = word x) := by simp [hw']
    rw [he] at this; simpa using this
  rcases mem x rfl with hx | hx <;> rcases mem y hy with h1 | h1 <;>
    rcases mem z hz with h2 | h2 <;> grind

noncomputable def partner (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (x : Fin n) : Fin n :=
  Classical.choose (partner_exists word hw x)

variable (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)

theorem partner_ne (x : Fin n) : partner word hw x ≠ x :=
  (Classical.choose_spec (partner_exists word hw x)).1

theorem partner_word (x : Fin n) : word (partner word hw x) = word x :=
  (Classical.choose_spec (partner_exists word hw x)).2

theorem label_cases {x z : Fin n} (hz : word z = word x) : z = x ∨ z = partner word hw x := by
  by_cases h : z = x
  · exact Or.inl h
  · exact Or.inr (label_two word hw x z _ hz (partner_word word hw x) h (partner_ne word hw x))

theorem partner_partner (x : Fin n) : partner word hw (partner word hw x) = x := by
  have h1 := partner_ne word hw (partner word hw x)
  have h2 := partner_word word hw (partner word hw x)
  rcases label_cases word hw (x := x) (z := partner word hw (partner word hw x))
    (h2.trans (partner_word word hw x)) with h | h
  · exact h
  · exact absurd h h1

theorem label_class (x : Fin n) :
    univ.filter (fun z => word z = word x) = {x, partner word hw x} := by
  ext z
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · intro hz; exact label_cases word hw hz
  · rintro (rfl | rfl)
    · rfl
    · exact partner_word word hw x

end Partner

section WorksCut
variable {n m : ℕ} (word : Fin n → Fin m)

theorem works_cut_iff (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) {h : ℕ}
    (P : Fin h → Finset (Fin n)) :
    (∀ (U : Finset (Fin n)) (π ρ : Equiv.Perm (Fin n)), (∀ i, word (π i) = word i) →
        (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (univ.filter (fun j =>
          ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
            ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card)
    ↔ ∀ S : Finset (Fin m), S.Nonempty →
        2 ≤ (univ.filter (fun j =>
          ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1)).card := by
  constructor
  · intro H S hS
    set τ := partner word hw with hτdef
    let f : Fin n → Fin n := fun x => if word x ∈ S then τ x else x
    have hf : Function.Involutive f := by
      intro x
      by_cases hx : word x ∈ S
      · have : word (τ x) ∈ S := by rw [partner_word word hw x]; exact hx
        simp only [f, hx, ite_true, this, τ, partner_partner word hw x]
      · simp only [f, hx, ite_false]
    let ρ : Equiv.Perm (Fin n) := hf.toPerm f
    have hρ : ∀ x, ρ x = f x := fun x => rfl
    let U := univ.filter (fun x => word x ∈ S ∧ x < τ x)
    have hA : ∀ z, z ∈ U.image (fun i => (Equiv.refl (Fin n)) i) ↔ word z ∈ S ∧ z < τ z := by
      intro z; simp [U]
    have hB : ∀ z, z ∈ U.image (fun i => ρ i) ↔ word z ∈ S ∧ τ z < z := by
      intro z
      constructor
      · intro hz
        obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
        simp only [U, mem_filter, mem_univ, true_and] at hu
        rw [hρ]
        have e : f u = τ u := by simp only [f, hu.1, ite_true]
        have e2 : τ (τ u) = u := partner_partner word hw u
        have e3 : word (τ u) = word u := partner_word word hw u
        rw [e, e2, e3]
        exact ⟨hu.1, hu.2⟩
      · rintro ⟨h1, h2⟩
        refine mem_image.mpr ⟨τ z, ?_, ?_⟩
        · simp only [U, mem_filter, mem_univ, true_and, τ, partner_word word hw z,
            partner_partner word hw z]
          exact ⟨h1, h2⟩
        · rw [hρ]
          simp only [f, τ, partner_word word hw z, h1, ite_true, partner_partner word hw z]
    have hsd : symmDiff (U.image (fun i => (Equiv.refl (Fin n)) i)) (U.image (fun i => ρ i)) =
        univ.filter (fun x => word x ∈ S) := by
      ext z
      rw [mem_symmDiff, hA, hB]
      simp only [mem_filter, mem_univ, true_and]
      have hne : τ z ≠ z := partner_ne word hw z
      rcases lt_trichotomy z (τ z) with h1 | h1 | h1
      · constructor
        · rintro (⟨⟨hs, _⟩, _⟩ | ⟨⟨hs, _⟩, _⟩) <;> exact hs
        · intro hs; exact Or.inl ⟨⟨hs, h1⟩, fun h => absurd (lt_trans h.2 h1) (lt_irrefl _)⟩
      · exact absurd h1.symm hne
      · constructor
        · rintro (⟨⟨hs, _⟩, _⟩ | ⟨⟨hs, _⟩, _⟩) <;> exact hs
        · intro hs; exact Or.inr ⟨⟨hs, h1⟩, fun h => absurd (lt_trans h.2 h1) (lt_irrefl _)⟩
    have hne : U.image (fun i => (Equiv.refl (Fin n)) i) ≠ U.image (fun i => ρ i) := by
      intro heq
      obtain ⟨a, ha⟩ := hS
      have hpos : 0 < (univ.filter (fun x => word x = a)).card := by rw [hw a]; norm_num
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      simp only [mem_filter, mem_univ, true_and] at hx
      have : x ∈ univ.filter (fun x => word x ∈ S) := by simp [hx, ha]
      rw [← hsd, heq, symmDiff_self] at this
      simp at this
    have hgood : ∀ i, word (ρ i) = word i := by
      intro i
      rw [hρ]
      simp only [f]
      split_ifs
      · exact partner_word word hw i
      · rfl
    have key := H U (Equiv.refl _) ρ (fun i => rfl) hgood hne
    have heqf : (univ.filter (fun j =>
          ((U.image (fun i => (Equiv.refl (Fin n)) i)) ∩ P j).card % 2 ≠
            ((U.image (fun i => ρ i)) ∩ P j).card % 2)) =
        univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      rw [parity_symmDiff, hsd]
    rw [heqf] at key
    exact key
  · intro H U π ρ hπ hρ hne
    set A := U.image (fun i => π i) with hAdef
    set B := U.image (fun i => ρ i) with hBdef
    clear_value A B
    set S := (symmDiff A B).image word with hSdef

    have himg : ∀ (σ : Equiv.Perm (Fin n)), (∀ i, word (σ i) = word i) → ∀ a : Fin m,
        (U.image (fun i => σ i)) ∩ univ.filter (fun w => word w = a) =
          (U ∩ univ.filter (fun w => word w = a)).image (fun i => σ i) := by
      intro σ hσ a
      ext w
      simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hwa⟩
        exact ⟨u, ⟨hu, by rw [← hσ u]; exact hwa⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hwa⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rw [hσ u]; exact hwa⟩
    have hcard : ∀ a : Fin m, (A ∩ univ.filter (fun w => word w = a)).card =
        (B ∩ univ.filter (fun w => word w = a)).card := by
      intro a
      rw [hAdef, hBdef, himg π hπ a, himg ρ hρ a,
        card_image_of_injective _ π.injective, card_image_of_injective _ ρ.injective]
    have hsd : symmDiff A B = univ.filter (fun x => word x ∈ S) := by
      ext z
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hz; exact mem_image.mpr ⟨z, hz, rfl⟩
      · intro hz
        obtain ⟨y, hy, hyz⟩ := mem_image.mp hz
        rcases label_cases word hw hyz with h1 | h1
        · rw [← h1]; exact hy
        ·
          have hc := hcard (word z)
          rw [label_class word hw z, card_inter_pair _ (partner_ne word hw z).symm,
            card_inter_pair _ (partner_ne word hw z).symm] at hc
          rw [h1] at hy
          rw [mem_symmDiff] at hy ⊢
          revert hc hy
          by_cases a1 : z ∈ A <;> by_cases a2 : z ∈ B <;>
            by_cases a3 : partner word hw z ∈ A <;> by_cases a4 : partner word hw z ∈ B <;>
            simp [a1, a2, a3, a4]
    have hS : S.Nonempty := by
      have : (symmDiff A B).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        exact hne (symmDiff_eq_empty.mp he)
      exact this.image word
    have key := H S hS
    have heqf : (univ.filter (fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)) =
        univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      rw [parity_symmDiff, hsd]
    rw [heqf]
    exact key

end WorksCut

section Degree
variable {n m : ℕ} (word : Fin n → Fin m)

theorem card_inter_single {α : Type*} [DecidableEq α] (Z : Finset α) (x : α) :
    (Z ∩ {x}).card = if x ∈ Z then 1 else 0 := by
  by_cases hx : x ∈ Z
  · simp [hx, Finset.inter_singleton_of_mem]
  · simp [hx, Finset.inter_singleton_of_notMem]

theorem weight_le (Q : Finset (Fin n)) (hQ : Q.card ≤ 2) :
    (univ.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1)).card +
      (if Q.card % 2 = 1 then 1 else 0) ≤ 2 ∧
    ((univ.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1)).card +
      (if Q.card % 2 = 1 then 1 else 0) = 2 →
      Q.card = 1 ∨ ∃ x y, x ≠ y ∧ word x ≠ word y ∧ Q = {x, y}) := by
  rcases (by omega : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2) with hc | hc | hc
  · have : Q = ∅ := Finset.card_eq_zero.mp hc
    subst this
    simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    have e : univ.filter (fun a => ((univ.filter (fun z => word z = a)) ∩ {x}).card % 2 = 1) =
        {word x} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton, card_inter_single]
      constructor
      · intro h; by_contra hne; rw [if_neg (fun h' => hne h'.symm)] at h; simp at h
      · rintro rfl; simp
    rw [e]
    simp
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    by_cases hl : word x = word y
    · have e : univ.filter (fun a => ((univ.filter (fun z => word z = a)) ∩ {x, y}).card % 2 = 1) =
          ∅ := by
        ext a
        simp only [mem_filter, mem_univ, true_and, card_inter_pair _ hxy, Finset.notMem_empty,
          iff_false]
        rw [hl]
        split_ifs <;> simp
      rw [e, hc]
      simp
    · have e : univ.filter (fun a => ((univ.filter (fun z => word z = a)) ∩ {x, y}).card % 2 = 1) =
          {word x, word y} := by
        ext a
        simp only [mem_filter, mem_univ, true_and, card_inter_pair _ hxy, mem_insert,
          mem_singleton]
        by_cases h1 : word x = a <;> by_cases h2 : word y = a
        · exact absurd (h1.trans h2.symm) hl
        · simp [h1, h2]
        · simp [h1, h2]
        · simp only [h1, h2, if_false]
          constructor
          · intro h; simp at h
          · rintro (h | h)
            · exact absurd h.symm h1
            · exact absurd h.symm h2
      rw [e, hc, Finset.card_pair hl]
      refine ⟨by simp, fun _ => Or.inr ⟨x, y, hxy, hl, rfl⟩⟩

theorem degree_two (hm : 0 < m) {P : Fin (m+1) → Finset (Fin n)} (hshape : ∀ j, (P j).card ≤ 2)
    (H : ∀ S : Finset (Fin m), S.Nonempty →
        2 ≤ (univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1)).card) :
    (∀ a, (univ.filter (fun j => ((univ.filter (fun x => word x = a)) ∩ P j).card % 2 = 1)).card
        = 2) ∧
    (univ.filter (fun j => (P j).card % 2 = 1)).card = 2 ∧
    (∀ j, (P j).card = 1 ∨ ∃ x y, x ≠ y ∧ word x ≠ word y ∧ P j = {x, y}) := by
  set deg : Fin m → ℕ := fun a =>
    (univ.filter (fun j => ((univ.filter (fun x => word x = a)) ∩ P j).card % 2 = 1)).card
    with hdegdef
  set gdeg : ℕ := (univ.filter (fun j => (P j).card % 2 = 1)).card with hgdef
  set w : Fin (m+1) → ℕ := fun j =>
    (univ.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ P j).card % 2 = 1)).card +
      (if (P j).card % 2 = 1 then 1 else 0) with hwdef
  have hdeg : ∀ a, 2 ≤ deg a := by
    intro a
    have := H {a} (singleton_nonempty a)
    simpa [hdegdef] using this
  have hg : 2 ≤ gdeg := by
    have := H univ ⟨⟨0, hm⟩, mem_univ _⟩
    simpa [hgdef] using this
  have hsum : ∑ a, deg a + gdeg = ∑ j, w j := by
    rw [hwdef, hdegdef, hgdef]
    simp only [Finset.sum_add_distrib, Finset.card_filter]
    rw [Finset.sum_comm]
  have hw2 : ∀ j, w j ≤ 2 := fun j => (weight_le word (P j) (hshape j)).1
  have hle : ∑ j, w j ≤ 2 * (m+1) := by
    calc ∑ j, w j ≤ ∑ _j : Fin (m+1), 2 := Finset.sum_le_sum (fun j _ => hw2 j)
      _ = 2 * (m+1) := by simp; ring
  have hge : 2 * m ≤ ∑ a, deg a := by
    calc 2 * m = ∑ _a : Fin m, 2 := by simp; ring
      _ ≤ ∑ a, deg a := Finset.sum_le_sum (fun a _ => hdeg a)
  have hc2 : ∑ _a : Fin m, (2:ℕ) = 2 * m := by simp; ring
  have hc3 : ∑ _j : Fin (m+1), (2:ℕ) = 2 * (m+1) := by simp; ring
  have hdeq : ∑ a : Fin m, deg a = ∑ _a : Fin m, 2 := by omega
  have hd2 : ∀ a, deg a = 2 := by
    intro a
    have := (Finset.sum_eq_sum_iff_of_le (fun a _ => hdeg a)).mp hdeq.symm a (mem_univ a)
    omega
  have hweq : ∑ j, w j = ∑ _j : Fin (m+1), 2 := by omega
  have hw2' : ∀ j, w j = 2 := by
    intro j
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hw2 j)).mp hweq j (mem_univ j)
  refine ⟨hd2, by omega, fun j => (weight_le word (P j) (hshape j)).2 (hw2' j)⟩

end Degree

section Inj
variable {n m : ℕ} (word : Fin n → Fin m)

theorem card_LS_inter (S : Finset (Fin m)) (Q : Finset (Fin n)) :
    ((univ.filter (fun x => word x ∈ S)) ∩ Q).card =
      ∑ a ∈ S, ((univ.filter (fun x => word x = a)) ∩ Q).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := word) (t := S)]
  · apply Finset.sum_congr rfl
    intro a ha
    congr 1
    ext x
    simp only [mem_filter, mem_inter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hx⟩, rfl⟩; exact ⟨rfl, hx⟩
    · rintro ⟨rfl, hx⟩; exact ⟨⟨ha, hx⟩, rfl⟩
  · intro x hx
    rw [Finset.mem_coe] at hx ⊢
    exact (mem_filter.mp (mem_inter.mp hx).1).2

theorem filter_eq_pair_of {h : ℕ} {p : Fin h → Prop} [DecidablePred p] {i j : Fin h}
    (hij : i ≠ j) (hi : p i) (hj : p j) (hc : (univ.filter p).card = 2) :
    ∀ k, p k → k = i ∨ k = j := by
  intro k hk
  have hsub : ({i, j} : Finset (Fin h)) ⊆ univ.filter p := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hi, hj]
  have heq : ({i, j} : Finset (Fin h)) = univ.filter p :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hc, Finset.card_pair hij])
  have : k ∈ univ.filter p := by simp [hk]
  rw [← heq] at this
  simpa using this

theorem reports_injective (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (hm : 2 ≤ m)
    {P : Fin (m+1) → Finset (Fin n)} (hshape : ∀ j, (P j).card ≤ 2)
    (H : ∀ S : Finset (Fin m), S.Nonempty →
        2 ≤ (univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1)).card) :
    Function.Injective P := by
  obtain ⟨hdeg, hgdeg, hform⟩ := degree_two word (by omega) hshape H
  intro i j hij
  by_contra hne
  rcases hform i with hc | ⟨x, y, hxy, hl, hP⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
    have hxj : P j = {x} := by rw [← hij, hx]
    have hoa : ∀ k, ((univ.filter (fun z => word z = word x)) ∩ P k).card % 2 = 1 →
        k = i ∨ k = j := by
      apply filter_eq_pair_of hne
      · rw [hx, card_inter_single]; simp
      · rw [hxj, card_inter_single]; simp
      · exact hdeg (word x)
    have hog : ∀ k, (P k).card % 2 = 1 → k = i ∨ k = j := by
      apply filter_eq_pair_of hne
      · rw [hx]; simp
      · rw [hxj]; simp
      · exact hgdeg
    obtain ⟨b, hb⟩ : ∃ b : Fin m, b ≠ word x := by
      by_cases h0 : word x = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
    have hSne : (univ.erase (word x)).Nonempty := ⟨b, by simp [hb]⟩
    have key := H (univ.erase (word x)) hSne
    have hempty : univ.filter (fun k =>
        ((univ.filter (fun z => word z ∈ univ.erase (word x))) ∩ P k).card % 2 = 1) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hk
      have hsplit : ((univ.filter (fun z => word z ∈ univ.erase (word x))) ∩ P k).card +
          ((univ.filter (fun z => word z = word x)) ∩ P k).card = (P k).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext z
          simp only [mem_union, mem_inter, mem_filter, mem_univ, true_and, mem_erase]
          tauto
        · rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [mem_inter, mem_filter, mem_univ, true_and, mem_erase] at hz1 hz2
          exact hz1.1.1 hz2.1
      by_cases hk' : k = i ∨ k = j
      · have hPk : P k = {x} := by rcases hk' with rfl | rfl; exact hx; exact hxj
        rw [hPk, card_inter_single] at hk
        simp at hk
      · have h1 : ((univ.filter (fun z => word z = word x)) ∩ P k).card % 2 = 0 := by
          by_contra h; exact hk' (hoa k (by omega))
        have h2 : (P k).card % 2 = 0 := by
          by_contra h; exact hk' (hog k (by omega))
        omega
    rw [hempty] at key
    simp at key
  · have hPj : P j = {x, y} := by rw [← hij, hP]
    have hcnt : ∀ c : Fin m, ((univ.filter (fun z => word z = c)) ∩ {x, y}).card =
        (if word x = c then 1 else 0) + (if word y = c then 1 else 0) := by
      intro c
      rw [card_inter_pair _ hxy]
      simp
    have hoa : ∀ k, ((univ.filter (fun z => word z = word x)) ∩ P k).card % 2 = 1 →
        k = i ∨ k = j := by
      apply filter_eq_pair_of hne
      · rw [hP, hcnt]; simp [hl, Ne.symm hl]
      · rw [hPj, hcnt]; simp [hl, Ne.symm hl]
      · exact hdeg (word x)
    have hob : ∀ k, ((univ.filter (fun z => word z = word y)) ∩ P k).card % 2 = 1 →
        k = i ∨ k = j := by
      apply filter_eq_pair_of hne
      · rw [hP, hcnt]; simp [hl, Ne.symm hl]
      · rw [hPj, hcnt]; simp [hl, Ne.symm hl]
      · exact hdeg (word y)
    have key := H {word x, word y} (insert_nonempty _ _)
    have hempty : univ.filter (fun k =>
        ((univ.filter (fun z => word z ∈ ({word x, word y} : Finset (Fin m)))) ∩ P k).card % 2
          = 1) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hk
      rw [card_LS_inter, Finset.sum_pair hl] at hk
      by_cases hk' : k = i ∨ k = j
      · have hPk : P k = {x, y} := by rcases hk' with rfl | rfl; exact hP; exact hPj
        rw [hPk, hcnt, hcnt] at hk
        simp [hl, Ne.symm hl] at hk
      · have h1 : ((univ.filter (fun z => word z = word x)) ∩ P k).card % 2 = 0 := by
          by_contra h; exact hk' (hoa k (by omega))
        have h2 : ((univ.filter (fun z => word z = word y)) ∩ P k).card % 2 = 0 := by
          by_contra h; exact hk' (hob k (by omega))
        omega
    rw [hempty] at key
    simp at key

end Inj

section Factorial

theorem card_inj_image_eq {α : Type*} [Fintype α] [DecidableEq α] (h : ℕ) (T : Finset α)
    (hT : T.card = h) :
    (univ.filter (fun P : Fin h → α => Function.Injective P ∧ univ.image P = T)).card =
      h.factorial := by
  let e : {P : Fin h → α //
      P ∈ univ.filter (fun P : Fin h → α => Function.Injective P ∧ univ.image P = T)} ≃
      (Fin h ↪ T) :=
    { toFun := fun P => ⟨fun i => ⟨P.1 i, by
          have h1 := (mem_filter.mp P.2).2.2
          have h2 : P.1 i ∈ univ.image P.1 := mem_image_of_mem _ (mem_univ i)
          exact (Finset.ext_iff.mp h1 (P.1 i)).mp h2⟩,
        fun i j hij => (mem_filter.mp P.2).2.1 (congrArg Subtype.val hij)⟩
      invFun := fun f => ⟨fun i => (f i).1, by
          simp only [mem_filter, mem_univ, true_and]
          refine ⟨fun i j hij => f.injective (Subtype.ext hij), ?_⟩
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            obtain ⟨i, _, rfl⟩ := mem_image.mp hz
            exact (f i).2
          · rw [hT, card_image_of_injective _ (fun i j hij => f.injective (Subtype.ext hij))]
            simp⟩
      left_inv := fun P => Subtype.ext rfl
      right_inv := fun f => by ext; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp [hT, Nat.descFactorial_self]

theorem card_filter_eq_factorial_mul {α : Type*} [Fintype α] [DecidableEq α] (h : ℕ)
    (Q : (Fin h → α) → Prop) [DecidablePred Q] (R : Finset α → Prop) [DecidablePred R]
    (hQ : ∀ P, Q P ↔ Function.Injective P ∧ R (univ.image P)) :
    (univ.filter Q).card =
      h.factorial * (univ.filter (fun T : Finset α => T.card = h ∧ R T)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun P => univ.image P)
    (t := univ.filter (fun T : Finset α => T.card = h ∧ R T))]
  · rw [Finset.sum_congr rfl (g := fun _ => h.factorial), Finset.sum_const, smul_eq_mul, mul_comm]
    intro T hT
    simp only [mem_filter, mem_univ, true_and] at hT
    rw [← card_inj_image_eq h T hT.1]
    congr 1
    ext P
    simp only [mem_filter, mem_univ, true_and, hQ]
    constructor
    · rintro ⟨⟨hi, _⟩, he⟩; exact ⟨hi, he⟩
    · rintro ⟨hi, he⟩; exact ⟨⟨hi, he ▸ hT.2⟩, he⟩
  · intro P hP
    rw [Finset.mem_coe, mem_filter] at hP ⊢
    rw [hQ] at hP
    refine ⟨mem_univ _, ?_, hP.2.2⟩
    rw [card_image_of_injective _ hP.2.1]
    simp

theorem card_filter_comp_inj {α : Type*} [DecidableEq α] {h : ℕ} (P : Fin h → α)
    (hP : Function.Injective P) (p : α → Prop) [DecidablePred p] :
    (univ.filter (fun j => p (P j))).card = ((univ.image P).filter p).card := by
  rw [Finset.filter_image, card_image_of_injective _ hP]

end Factorial

section Tours

theorem rot_val {d : ℕ} (i : Fin d) : (finRotate d i).val = (i.val + 1) % d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := i.isLt; omega⟩
  rw [coe_finRotate]
  split_ifs with h
  · subst h; simp
  · have : i.val < n := Fin.val_lt_last h
    rw [Nat.mod_eq_of_lt (by omega)]

theorem rot_pow_zero_val {d : ℕ} (z : Fin d) (hz : z.val = 0) (k : ℕ) :
    ((finRotate d ^ k) z).val = k % d := by
  induction k with
  | zero => simp [hz]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, rot_val, ih]
    rw [Nat.add_mod (k % d), Nat.mod_mod, ← Nat.add_mod]

open Classical in

theorem tours_card_eq (d : ℕ) (root : Fin d) (arc : Fin d → Fin d → Prop) [DecidableRel arc] :
    (univ.filter (fun σ : Equiv.Perm (Fin d) => (∀ i : Fin d, i.val = 0 → σ i = root) ∧
      ∀ i j : Fin d, j.val = (i.val+1) % d → arc (σ i) (σ j))).card =
    (univ.filter (fun s : Equiv.Perm (Fin d) => (∀ i, arc i (s i)) ∧
      ∀ i, ∃ k : ℕ, (s ^ k) root = i)).card := by
  have hd : 0 < d := Fin.pos root
  apply Finset.card_nbij (fun σ => σ * finRotate d * σ⁻¹)
  · intro σ hσ
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ ⊢
    obtain ⟨h0, harc⟩ := hσ
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp only [Equiv.Perm.mul_apply]
      have := harc (σ⁻¹ i) (finRotate d (σ⁻¹ i)) (rot_val _)
      simpa using this
    · refine ⟨(σ⁻¹ i).val, ?_⟩
      rw [conj_pow, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      have hr : σ⁻¹ root = ⟨0, hd⟩ := by rw [← h0 ⟨0, hd⟩ rfl]; simp
      rw [hr]
      have : (finRotate d ^ (σ⁻¹ i).val) ⟨0, hd⟩ = σ⁻¹ i :=
        Fin.ext (by rw [rot_pow_zero_val _ rfl, Nat.mod_eq_of_lt (σ⁻¹ i).isLt])
      rw [this]
      simp
  · intro σ hσ σ' hσ' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hσ hσ'
    have heq' : σ * finRotate d * σ⁻¹ = σ' * finRotate d * σ'⁻¹ := heq
    have key : ∀ k : ℕ, ∀ hk : k < d, σ ⟨k, hk⟩ = σ' ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro hk; rw [hσ.1 _ rfl, hσ'.1 _ rfl]
      | succ k ih =>
        intro hk
        have e : (⟨k+1, hk⟩ : Fin d) = finRotate d ⟨k, by omega⟩ :=
          Fin.ext (by rw [rot_val]; simp [Nat.mod_eq_of_lt hk])
        have h1 : (σ * finRotate d * σ⁻¹) (σ ⟨k, by omega⟩) = σ (finRotate d ⟨k, by omega⟩) := by
          simp
        have h2 : (σ' * finRotate d * σ'⁻¹) (σ' ⟨k, by omega⟩) =
            σ' (finRotate d ⟨k, by omega⟩) := by
          simp
        rw [e, ← h1, ← h2, ih (by omega), heq']
    ext k
    exact congrArg Fin.val (key k.val k.isLt)
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hs
    obtain ⟨harc, hcyc⟩ := hs
    set p := Function.minimalPeriod s root with hpdef
    have hper : root ∈ Function.periodicPts s := s.injective.mem_periodicPts root
    have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hit : ∀ k : ℕ, (s ^ k) root = s^[k] root := fun k => by rw [Equiv.Perm.coe_pow]
    have hinj : Set.InjOn (fun k => s^[k] root) (Set.Iio p) :=
      Function.iterate_injOn_Iio_minimalPeriod
    have hmod : ∀ k, s^[k % p] root = s^[k] root := fun k => Function.iterate_mod_minimalPeriod_eq
    have hpd : p ≤ d := by
      have := Fintype.card_le_of_injective (fun k : Fin p => s^[k.val] root)
        (by intro a b hab; exact Fin.ext (hinj a.isLt b.isLt hab))
      simpa using this
    have hdp : d ≤ p := by
      have := Fintype.card_le_of_surjective (fun k : Fin p => s^[k.val] root) (by
        intro i
        obtain ⟨k, hk⟩ := hcyc i
        refine ⟨⟨k % p, Nat.mod_lt _ hp⟩, ?_⟩
        simp only
        rw [hmod, ← hit, hk])
      simpa using this
    have hpe : p = d := le_antisymm hpd hdp
    let f : Fin d → Fin d := fun k => s^[k.val] root
    have finj : Function.Injective f := by
      intro a b hab
      exact Fin.ext (hinj (show a.val < p by omega) (show b.val < p by omega) hab)
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective f finj.bijective_of_finite
    have hσ : ∀ k, σ k = s^[k.val] root := fun k => rfl
    have hstep : ∀ k : Fin d, σ (finRotate d k) = s (σ k) := by
      intro k
      have hm := hmod (k.val + 1)
      rw [hpe] at hm
      rw [hσ, hσ, rot_val, hm, Function.iterate_succ_apply']
    refine ⟨σ, ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      refine ⟨fun i hi => ?_, fun i j hij => ?_⟩
      · rw [hσ, hi]; rfl
      · have : j = finRotate d i := Fin.ext (by rw [rot_val]; exact hij)
        rw [this, hstep]
        exact harc _
    · show σ * finRotate d * σ⁻¹ = s
      ext x
      have hx : x = σ (σ⁻¹ x) := by simp
      simp only [Equiv.Perm.mul_apply]
      rw [hstep]
      simp

end Tours

section Struct

variable {d : ℕ}

def labA (i : Fin d) : Fin (3*d+1) := ⟨3*i.val, by have := i.isLt; omega⟩
def labB (i : Fin d) : Fin (3*d+1) := ⟨3*i.val+1, by have := i.isLt; omega⟩
def labC (i : Fin d) : Fin (3*d+1) := ⟨3*i.val+2, by have := i.isLt; omega⟩
def labE (d : ℕ) : Fin (3*d+1) := ⟨3*d, by omega⟩

@[simp] theorem labA_inj {i j : Fin d} : labA i = labA j ↔ i = j := by
  rw [Fin.ext_iff, Fin.ext_iff]; simp only [labA]; constructor <;> intro h <;> omega
@[simp] theorem labB_inj {i j : Fin d} : labB i = labB j ↔ i = j := by
  rw [Fin.ext_iff, Fin.ext_iff]; simp only [labB]; constructor <;> intro h <;> omega
@[simp] theorem labC_inj {i j : Fin d} : labC i = labC j ↔ i = j := by
  rw [Fin.ext_iff, Fin.ext_iff]; simp only [labC]; constructor <;> intro h <;> omega
@[simp] theorem labA_ne_labB (i j : Fin d) : labA i ≠ labB j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labA, labB]; omega
@[simp] theorem labA_ne_labC (i j : Fin d) : labA i ≠ labC j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labA, labC]; omega
@[simp] theorem labB_ne_labA (i j : Fin d) : labB i ≠ labA j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labA, labB]; omega
@[simp] theorem labB_ne_labC (i j : Fin d) : labB i ≠ labC j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labB, labC]; omega
@[simp] theorem labC_ne_labA (i j : Fin d) : labC i ≠ labA j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labA, labC]; omega
@[simp] theorem labC_ne_labB (i j : Fin d) : labC i ≠ labB j := by
  rw [ne_eq, Fin.ext_iff]; simp only [labB, labC]; omega
@[simp] theorem labA_ne_labE (i : Fin d) : labA i ≠ labE d := by
  rw [ne_eq, Fin.ext_iff]; simp only [labA, labE]; have := i.isLt; omega
@[simp] theorem labB_ne_labE (i : Fin d) : labB i ≠ labE d := by
  rw [ne_eq, Fin.ext_iff]; simp only [labB, labE]; have := i.isLt; omega
@[simp] theorem labC_ne_labE (i : Fin d) : labC i ≠ labE d := by
  rw [ne_eq, Fin.ext_iff]; simp only [labC, labE]; have := i.isLt; omega
@[simp] theorem labE_ne_labA (i : Fin d) : labE d ≠ labA i := (labA_ne_labE i).symm
@[simp] theorem labE_ne_labB (i : Fin d) : labE d ≠ labB i := (labB_ne_labE i).symm
@[simp] theorem labE_ne_labC (i : Fin d) : labE d ≠ labC i := (labC_ne_labE i).symm

def Intl (root : Fin d) (a b : ℕ) : Prop := ∃ i : Fin d,
    (a = 3*i.val ∧ b = 3*i.val+1) ∨
    (b = 3*i.val+2 ∧ ((i ≠ root ∧ a = 3*i.val+1) ∨ (i = root ∧ a = 3*d)))

def Extl (arc : Fin d → Fin d → Prop) (a b : ℕ) : Prop :=
  ∃ i j : Fin d, arc i j ∧ a = 3*i.val+2 ∧ b = 3*j.val

def Allowed (root : Fin d) (arc : Fin d → Fin d → Prop)
    (e : Finset (Option (Fin (3*d+1)))) : Prop :=
  (∃ a, e = {none, some a}) ∨ (∃ a b : Fin (3*d+1), e = {some a, some b} ∧
    (Intl root a.val b.val ∨ Intl root b.val a.val ∨ Extl arc a.val b.val ∨ Extl arc b.val a.val))

theorem allowed_cases {root : Fin d} {arc : Fin d → Fin d → Prop}
    {e : Finset (Option (Fin (3*d+1)))} (h : Allowed root arc e) :
    (∃ a, e = {none, some a}) ∨ (∃ i, e = {some (labA i), some (labB i)}) ∨
    (∃ i, i ≠ root ∧ e = {some (labB i), some (labC i)}) ∨
    e = {some (labE d), some (labC root)} ∨
    (∃ i j, arc i j ∧ e = {some (labC i), some (labA j)}) := by
  rcases h with ⟨a, rfl⟩ | ⟨a, b, rfl, hab⟩
  · exact Or.inl ⟨a, rfl⟩
  · right
    have key : ∀ x y : Fin (3*d+1), Intl root x.val y.val ∨ Extl arc x.val y.val →
        (∃ i, ({some x, some y} : Finset (Option (Fin (3*d+1)))) =
          {some (labA i), some (labB i)}) ∨
        (∃ i, i ≠ root ∧ ({some x, some y} : Finset (Option (Fin (3*d+1)))) =
          {some (labB i), some (labC i)}) ∨
        ({some x, some y} : Finset (Option (Fin (3*d+1)))) = {some (labE d), some (labC root)} ∨
        (∃ i j, arc i j ∧ ({some x, some y} : Finset (Option (Fin (3*d+1)))) =
          {some (labC i), some (labA j)}) := by
      intro x y hxy
      rcases hxy with ⟨i, ⟨hx, hy⟩ | ⟨hy, ⟨hi, hx⟩ | ⟨hi, hx⟩⟩⟩ | ⟨i, j, hij, hx, hy⟩
      · left
        exact ⟨i, by rw [show x = labA i from Fin.ext hx, show y = labB i from Fin.ext hy]⟩
      · right; left
        exact ⟨i, hi, by rw [show x = labB i from Fin.ext hx, show y = labC i from Fin.ext hy]⟩
      · right; right; left
        subst hi
        rw [show x = labE d from Fin.ext hx, show y = labC i from Fin.ext hy]
      · right; right; right
        exact ⟨i, j, hij, by rw [show x = labC i from Fin.ext hx, show y = labA j from Fin.ext hy]⟩
    rcases hab with h | h | h | h
    · exact key a b (Or.inl h)
    · rw [Finset.pair_comm]; exact key b a (Or.inl h)
    · exact key a b (Or.inr h)
    · rw [Finset.pair_comm]; exact key b a (Or.inr h)

theorem forced2 {α : Type*} [DecidableEq α] {K : Finset (Finset α)} {v : α} {e1 e2 : Finset α}
    (hdeg : (K.filter (fun e => v ∈ e)).card = 2) (hne : e1 ≠ e2)
    (hsub : ∀ e ∈ K, v ∈ e → e = e1 ∨ e = e2) : e1 ∈ K ∧ e2 ∈ K := by
  have hs : K.filter (fun e => v ∈ e) ⊆ {e1, e2} := by
    intro e he
    rw [mem_filter] at he
    rcases hsub e he.1 he.2 with rfl | rfl <;> simp
  have heq : K.filter (fun e => v ∈ e) = {e1, e2} :=
    Finset.eq_of_subset_of_card_le hs (by rw [hdeg, Finset.card_pair hne])
  have h1 : e1 ∈ K.filter (fun e => v ∈ e) := by rw [heq]; simp
  have h2 : e2 ∈ K.filter (fun e => v ∈ e) := by rw [heq]; simp
  exact ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1⟩

theorem only2 {α : Type*} [DecidableEq α] {K : Finset (Finset α)} {v : α} {e1 e2 : Finset α}
    (hdeg : (K.filter (fun e => v ∈ e)).card = 2) (hne : e1 ≠ e2) (h1 : e1 ∈ K) (h2 : e2 ∈ K)
    (hv1 : v ∈ e1) (hv2 : v ∈ e2) : ∀ e ∈ K, v ∈ e → e = e1 ∨ e = e2 := by
  have hs : ({e1, e2} : Finset (Finset α)) ⊆ K.filter (fun e => v ∈ e) := by
    intro e he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact mem_filter.mpr ⟨h1, hv1⟩
    · exact mem_filter.mpr ⟨h2, hv2⟩
  have heq := (Finset.eq_of_subset_of_card_le hs (by rw [hdeg, Finset.card_pair hne])).symm
  intro e he hve
  have : e ∈ K.filter (fun e => v ∈ e) := mem_filter.mpr ⟨he, hve⟩
  rw [heq] at this
  simpa using this

theorem other_exists {α : Type*} [DecidableEq α] {K : Finset (Finset α)} {v : α} {e1 : Finset α}
    (hdeg : (K.filter (fun e => v ∈ e)).card = 2) :
    ∃ e ∈ K, v ∈ e ∧ e ≠ e1 := by
  by_contra hc
  push_neg at hc
  have hs : K.filter (fun e => v ∈ e) ⊆ {e1} := by
    intro e he
    rw [mem_filter] at he
    simp [hc e he.1 he.2]
  have := Finset.card_le_card hs
  rw [hdeg] at this
  simp at this

theorem card_pair_inter {α : Type*} [DecidableEq α] (T : Finset α) {x y : α} (hxy : x ≠ y) :
    (({x, y} : Finset α) ∩ T).card = (if x ∈ T then 1 else 0) + (if y ∈ T then 1 else 0) := by
  rw [Finset.inter_comm, card_inter_pair _ hxy]

open Classical in

theorem structure_K (root : Fin d) (arc : Fin d → Fin d → Prop)
    (K : Finset (Finset (Option (Fin (3*d+1)))))
    (hdeg : ∀ v, (K.filter (fun e => v ∈ e)).card = 2)
    (hall : ∀ e ∈ K, Allowed root arc e)
    (hcut : ∀ S : Finset (Fin (3*d+1)), S.Nonempty →
      2 ≤ (K.filter (fun e => (e ∩ S.image some).card % 2 = 1)).card) :
    ∃ s : Equiv.Perm (Fin d), (∀ i, arc i (s i)) ∧ (∀ i, ∃ k : ℕ, (s ^ k) root = i) ∧
      ∀ e, e ∈ K ↔ (e = {none, some (labB root)} ∨ e = {none, some (labE d)} ∨
        e = {some (labE d), some (labC root)} ∨ (∃ i, e = {some (labA i), some (labB i)}) ∨
        (∃ i, i ≠ root ∧ e = {some (labB i), some (labC i)}) ∨
        (∃ i, e = {some (labC i), some (labA (s i))})) := by

  have V1 : ({none, some (labB root)} : Finset (Option (Fin (3*d+1)))) ∈ K ∧
      ({some (labA root), some (labB root)} : Finset (Option (Fin (3*d+1)))) ∈ K := by
    apply forced2 (hdeg (some (labB root)))
    · intro h
      have : (none : Option (Fin (3*d+1))) ∈
          ({some (labA root), some (labB root)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
    · intro e he hv
      rcases allowed_cases (hall e he) with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | rfl |
        ⟨i, j, hij, rfl⟩
      · simp at hv; subst hv; left; rfl
      · simp at hv; subst hv; right; rfl
      · simp at hv; subst hv; exact absurd rfl hi
      · simp at hv
      · simp at hv

  have V2 : ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) ∈ K ∧
      ({some (labE d), some (labC root)} : Finset (Option (Fin (3*d+1)))) ∈ K := by
    apply forced2 (hdeg (some (labE d)))
    · intro h
      have : (none : Option (Fin (3*d+1))) ∈
          ({some (labE d), some (labC root)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
    · intro e he hv
      rcases allowed_cases (hall e he) with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | rfl |
        ⟨i, j, hij, rfl⟩
      · simp at hv; subst hv; left; rfl
      · simp at hv
      · simp at hv
      · right; rfl
      · simp at hv

  have V3 : ∀ e ∈ K, none ∈ e → e = {none, some (labB root)} ∨ e = {none, some (labE d)} := by
    apply only2 (hdeg none) _ V1.1 V2.1 (by simp) (by simp)
    intro h
    have : some (labB root) ∈ ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) := by
      rw [← h]; simp
    simp at this

  have V4 : ∀ i, i ≠ root → ({some (labA i), some (labB i)} : Finset (Option (Fin (3*d+1)))) ∈ K ∧
      ({some (labB i), some (labC i)} : Finset (Option (Fin (3*d+1)))) ∈ K := by
    intro i hir
    apply forced2 (hdeg (some (labB i)))
    · intro h
      have : some (labA i) ∈ ({some (labB i), some (labC i)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
    · intro e he hv
      rcases allowed_cases (hall e he) with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | rfl |
        ⟨j, k, hjk, rfl⟩
      · simp at hv
        subst hv
        rcases V3 _ he (by simp) with h | h
        · have : some (labB i) ∈ ({none, some (labB root)} : Finset (Option (Fin (3*d+1)))) := by
            rw [← h]; simp
          simp at this
          exact absurd this hir
        · have : some (labB i) ∈ ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) := by
            rw [← h]; simp
          simp at this
      · simp at hv; subst hv; left; rfl
      · simp at hv; subst hv; right; rfl
      · simp at hv
      · simp at hv
  have AB : ∀ i, ({some (labA i), some (labB i)} : Finset (Option (Fin (3*d+1)))) ∈ K := by
    intro i
    by_cases h : i = root
    · subst h; exact V1.2
    · exact (V4 i h).1

  let eC : Fin d → Finset (Option (Fin (3*d+1))) := fun i =>
    if i = root then {some (labE d), some (labC root)} else {some (labB i), some (labC i)}
  have eC_mem : ∀ i, eC i ∈ K := by
    intro i
    by_cases h : i = root
    · simp only [eC, h, if_true]; exact V2.2
    · simp only [eC, h, if_false]; exact (V4 i h).2
  have eC_C : ∀ i, some (labC i) ∈ eC i := by
    intro i
    by_cases h : i = root
    · simp only [eC, h, if_true]; simp
    · simp only [eC, h, if_false]; simp
  have eC_A : ∀ i j, some (labA j) ∉ eC i := by
    intro i j
    by_cases h : i = root
    · simp only [eC, h, if_true]; simp
    · simp only [eC, h, if_false]; simp

  have V6 : ∀ i, ∃ j, arc i j ∧
      ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) ∈ K := by
    intro i
    obtain ⟨e, he, hv, hne⟩ := other_exists (e1 := eC i) (hdeg (some (labC i)))
    rcases allowed_cases (hall e he) with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | rfl |
      ⟨j, k, hjk, rfl⟩
    · simp at hv
      subst hv
      rcases V3 _ he (by simp) with h | h
      · have : some (labC i) ∈ ({none, some (labB root)} : Finset (Option (Fin (3*d+1)))) := by
          rw [← h]; simp
        simp at this
      · have : some (labC i) ∈ ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) := by
          rw [← h]; simp
        simp at this
    · simp at hv
    · simp at hv
      subst hv
      exact absurd (by simp only [eC, hj, if_false]) hne
    · simp at hv
      subst hv
      exact absurd (by simp only [eC, if_true]) hne
    · simp at hv
      subst hv
      exact ⟨k, hjk, he⟩
  have V6u : ∀ i j j', ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) ∈ K →
      ({some (labC i), some (labA j')} : Finset (Option (Fin (3*d+1)))) ∈ K → j = j' := by
    intro i j j' h1 h2
    have hne : ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) ≠ eC i := by
      intro h
      have : some (labA j) ∈ eC i := by rw [← h]; simp
      exact eC_A i j this
    rcases only2 (hdeg (some (labC i))) hne h1 (eC_mem i) (by simp) (eC_C i) _ h2 (by simp)
      with h | h
    · have : some (labA j') ∈ ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
      exact this.symm
    · have : some (labA j') ∈ eC i := by rw [← h]; simp
      exact absurd this (eC_A i j')

  have V5u : ∀ j i i', ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) ∈ K →
      ({some (labC i'), some (labA j)} : Finset (Option (Fin (3*d+1)))) ∈ K → i = i' := by
    intro j i i' h1 h2
    have hne : ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) ≠
        {some (labA j), some (labB j)} := by
      intro h
      have : some (labC i) ∈ ({some (labA j), some (labB j)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
    rcases only2 (hdeg (some (labA j))) hne h1 (AB j) (by simp) (by simp) _ h2 (by simp)
      with h | h
    · have : some (labC i') ∈ ({some (labC i), some (labA j)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this
      exact this.symm
    · have : some (labC i') ∈ ({some (labA j), some (labB j)} : Finset (Option (Fin (3*d+1)))) := by
        rw [← h]; simp
      simp at this

  choose f hf using V6
  have finj : Function.Injective f := by
    intro i i' h
    exact V5u (f i) i i' (hf i).2 (by rw [h]; exact (hf i').2)
  let s : Equiv.Perm (Fin d) := Equiv.ofBijective f finj.bijective_of_finite
  have hs : ∀ i, s i = f i := fun i => rfl
  have hchar : ∀ e, e ∈ K ↔ (e = {none, some (labB root)} ∨ e = {none, some (labE d)} ∨
        e = {some (labE d), some (labC root)} ∨ (∃ i, e = {some (labA i), some (labB i)}) ∨
        (∃ i, i ≠ root ∧ e = {some (labB i), some (labC i)}) ∨
        (∃ i, e = {some (labC i), some (labA (s i))})) := by
    intro e
    constructor
    · intro he
      rcases allowed_cases (hall e he) with ⟨a, rfl⟩ | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | rfl |
        ⟨i, j, hij, rfl⟩
      · rcases V3 _ he (by simp) with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inl rfl))
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ?_⟩))))
        rw [hs, V6u i j (f i) he (hf i).2]
    · rintro (rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
      · exact V1.1
      · exact V2.1
      · exact V2.2
      · exact AB i
      · exact (V4 i hi).2
      · rw [hs]; exact (hf i).2
  refine ⟨s, fun i => by rw [hs]; exact (hf i).1, ?_, hchar⟩

  by_contra hcyc
  push_neg at hcyc
  obtain ⟨i0, hi0⟩ := hcyc
  let O : Fin d → Prop := fun i => ∃ k : ℕ, (s ^ k) root = i
  have hO1 : ∀ i, O i → O (s i) := by
    rintro i ⟨k, hk⟩
    exact ⟨k+1, by rw [pow_succ', Equiv.Perm.mul_apply, hk]⟩
  have hO2 : ∀ i, O (s i) → O i := by
    rintro i ⟨k, hk⟩
    have ho : s ^ orderOf s = 1 := pow_orderOf_eq_one s
    have hpos : 0 < orderOf s := orderOf_pos s
    refine ⟨orderOf s - 1 + k, ?_⟩
    rw [pow_add, Equiv.Perm.mul_apply, hk, ← Equiv.Perm.mul_apply, ← pow_succ,
      Nat.sub_add_cancel hpos, ho]
    rfl
  have hOr : O root := ⟨0, by simp⟩
  let S : Finset (Fin (3*d+1)) := univ.filter (fun a => ∃ i, ¬ O i ∧
    (a = labA i ∨ a = labB i ∨ a = labC i))
  have mA : ∀ i, some (labA i) ∈ S.image some ↔ ¬ O i := by intro i; simp [S]
  have mB : ∀ i, some (labB i) ∈ S.image some ↔ ¬ O i := by intro i; simp [S]
  have mC : ∀ i, some (labC i) ∈ S.image some ↔ ¬ O i := by intro i; simp [S]
  have mE : some (labE d) ∉ S.image some := by simp [S]
  have mN : (none : Option (Fin (3*d+1))) ∉ S.image some := by simp
  have hnO : ¬ O i0 := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact hi0 k hk
  have hSne : S.Nonempty := ⟨labA i0, by
    simp only [S, mem_filter, mem_univ, true_and]
    exact ⟨i0, hnO, Or.inl rfl⟩⟩
  have key := hcut S hSne
  have hempty : K.filter (fun e => (e ∩ S.image some).card % 2 = 1) = ∅ := by
    ext e
    simp only [mem_filter, notMem_empty, iff_false, not_and]
    intro he
    rcases (hchar e).mp he with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
    · rw [card_pair_inter _ (by simp), if_neg mN, if_neg (by rw [mB]; exact not_not.mpr hOr)]
      simp
    · rw [card_pair_inter _ (by simp), if_neg mN, if_neg mE]
      simp
    · rw [card_pair_inter _ (by simp), if_neg mE, if_neg (by rw [mC]; exact not_not.mpr hOr)]
      simp
    · rw [card_pair_inter _ (by simp)]
      by_cases h : O i
      · rw [if_neg (by rw [mA]; exact not_not.mpr h), if_neg (by rw [mB]; exact not_not.mpr h)]
        simp
      · rw [if_pos ((mA i).mpr h), if_pos ((mB i).mpr h)]
        simp
    · rw [card_pair_inter _ (by simp)]
      by_cases h : O i
      · rw [if_neg (by rw [mB]; exact not_not.mpr h), if_neg (by rw [mC]; exact not_not.mpr h)]
        simp
      · rw [if_pos ((mB i).mpr h), if_pos ((mC i).mpr h)]
        simp
    · rw [card_pair_inter _ (by simp)]
      by_cases h : O i
      · rw [if_neg (by rw [mC]; exact not_not.mpr h),
          if_neg (by rw [mA]; exact not_not.mpr (hO1 i h))]
        simp
      · rw [if_pos ((mC i).mpr h), if_pos ((mA (s i)).mpr (fun h' => h (hO2 i h')))]
        simp
  rw [hempty] at key
  simp at key

end Struct

section Eps
variable {n m : ℕ} (word : Fin n → Fin m)

def eps (Q : Finset (Fin n)) : Finset (Option (Fin m)) :=
  (if Q.card % 2 = 1 then {none} else ∅) ∪
    (univ.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1)).image some

@[simp] theorem mem_eps_none (Q : Finset (Fin n)) :
    (none : Option (Fin m)) ∈ eps word Q ↔ Q.card % 2 = 1 := by
  unfold eps; split_ifs with h <;> simp [h]

@[simp] theorem mem_eps_some (Q : Finset (Fin n)) (a : Fin m) :
    some a ∈ eps word Q ↔ ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1 := by
  unfold eps; split_ifs <;> simp

theorem sum_mod_two_eq_card {ι : Type*} (S : Finset ι) (c : ι → ℕ) :
    (∑ a ∈ S, c a) % 2 = (S.filter (fun a => c a % 2 = 1)).card % 2 := by
  rw [Finset.sum_nat_mod, Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · exact h
  · omega

theorem eps_inter_image (Q : Finset (Fin n)) (S : Finset (Fin m)) :
    (eps word Q ∩ S.image some).card =
      (S.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1)).card := by
  have : eps word Q ∩ S.image some =
      (S.filter (fun a => ((univ.filter (fun x => word x = a)) ∩ Q).card % 2 = 1)).image some := by
    ext v
    cases v with
    | none => simp
    | some a => simp [and_comm]
  rw [this, card_image_of_injective _ (Option.some_injective _)]

theorem parity_bridge (Q : Finset (Fin n)) (S : Finset (Fin m)) :
    ((univ.filter (fun x => word x ∈ S)) ∩ Q).card % 2 = (eps word Q ∩ S.image some).card % 2 := by
  rw [card_LS_inter, sum_mod_two_eq_card, eps_inter_image]

theorem eps_single (x : Fin n) : eps word {x} = {none, some (word x)} := by
  ext v
  cases v with
  | none => simp
  | some a =>
    simp only [mem_eps_some, card_inter_single, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, reduceCtorEq, false_or, Option.some.injEq]
    constructor
    · intro h; by_contra hne; rw [if_neg (fun h' => hne h'.symm)] at h; simp at h
    · rintro rfl; simp

theorem eps_pair {x y : Fin n} (hxy : x ≠ y) (hl : word x ≠ word y) :
    eps word {x, y} = {some (word x), some (word y)} := by
  ext v
  cases v with
  | none => simp [Finset.card_pair hxy]
  | some a =>
    simp only [mem_eps_some, card_inter_pair _ hxy, mem_filter, mem_univ, true_and, mem_insert,
      mem_singleton, Option.some.injEq]
    by_cases h1 : word x = a <;> by_cases h2 : word y = a
    · exact absurd (h1.trans h2.symm) hl
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, if_false]
      constructor
      · intro h; simp at h
      · rintro (h | h)
        · exact absurd h.symm h1
        · exact absurd h.symm h2

theorem no_parallel {h : ℕ} (hm : 2 ≤ m) (E : Fin h → Finset (Option (Fin m)))
    (hE2 : ∀ j, (E j).card = 2) (hdeg : ∀ v, (univ.filter (fun j => v ∈ E j)).card = 2)
    (hcut : ∀ S : Finset (Fin m), S.Nonempty →
      2 ≤ (univ.filter (fun j => (E j ∩ S.image some).card % 2 = 1)).card) :
    Function.Injective E := by
  intro i j hij
  by_contra hne
  obtain ⟨u, v, huv, hEi⟩ := Finset.card_eq_two.mp (hE2 i)
  have hEj : E j = {u, v} := by rw [← hij, hEi]
  have hu : ∀ k, u ∈ E k → k = i ∨ k = j :=
    filter_eq_pair_of hne (by rw [hEi]; simp) (by rw [hEj]; simp) (hdeg u)
  have hv : ∀ k, v ∈ E k → k = i ∨ k = j :=
    filter_eq_pair_of hne (by rw [hEi]; simp) (by rw [hEj]; simp) (hdeg v)
  have main : ∀ S : Finset (Fin m), S.Nonempty →
      (({u, v} : Finset (Option (Fin m))) ∩ S.image some).card % 2 = 0 →
      (∀ k, u ∉ E k → v ∉ E k → (E k ∩ S.image some).card % 2 = 0) → False := by
    intro S hS h1 h2
    have key := hcut S hS
    have : univ.filter (fun j => (E j ∩ S.image some).card % 2 = 1) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      intro hk
      by_cases hk' : k = i ∨ k = j
      · rcases hk' with rfl | rfl
        · rw [hEi] at hk; omega
        · rw [hEj] at hk; omega
      · have hu' : u ∉ E k := fun h => hk' (hu k h)
        have hv' : v ∉ E k := fun h => hk' (hv k h)
        have := h2 k hu' hv'
        omega
    rw [this] at key
    simp at key
  have other : ∀ b : Fin m, ∃ c : Fin m, c ≠ b := by
    intro b
    by_cases h0 : b = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun h => h0 h.symm⟩
  cases u with
  | none =>
    cases v with
    | none => exact huv rfl
    | some b =>
      obtain ⟨c, hc⟩ := other b
      apply main (univ.erase b) ⟨c, by simp [hc]⟩
      · rw [card_pair_inter _ huv]; simp
      · intro k hu' hv'
        have : E k ∩ (univ.erase b).image some = E k := by
          apply Finset.inter_eq_left.mpr
          intro w hw
          cases w with
          | none => exact absurd hw hu'
          | some a =>
            simp only [mem_image, mem_erase, mem_univ, and_true, Option.some.injEq,
              exists_eq_right]
            intro hab; subst hab; exact hv' hw
        rw [this, hE2 k]
  | some a =>
    cases v with
    | none =>
      obtain ⟨c, hc⟩ := other a
      apply main (univ.erase a) ⟨c, by simp [hc]⟩
      · rw [card_pair_inter _ huv]; simp
      · intro k hu' hv'
        have : E k ∩ (univ.erase a).image some = E k := by
          apply Finset.inter_eq_left.mpr
          intro w hw
          cases w with
          | none => exact absurd hw hv'
          | some a' =>
            simp only [mem_image, mem_erase, mem_univ, and_true, Option.some.injEq,
              exists_eq_right]
            intro hab; subst hab; exact hu' hw
        rw [this, hE2 k]
    | some b =>
      apply main {a, b} (insert_nonempty _ _)
      · rw [card_pair_inter _ huv]; simp
      · intro k hu' hv'
        have : E k ∩ ({a, b} : Finset (Fin m)).image some = ∅ := by
          ext w
          simp only [mem_inter, mem_image, mem_insert, mem_singleton, notMem_empty, iff_false,
            not_and]
          intro hw
          rintro ⟨c, hc | hc, rfl⟩ <;> subst hc
          · exact hu' hw
          · exact hv' hw
        rw [this]
        simp

theorem eps_facts (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (hm : 2 ≤ m)
    {P : Fin (m+1) → Finset (Fin n)} (hshape : ∀ j, (P j).card ≤ 2)
    (H : ∀ S : Finset (Fin m), S.Nonempty →
        2 ≤ (univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1)).card) :
    Function.Injective (fun j => eps word (P j)) ∧
    (∀ j, (eps word (P j)).card = 2) ∧
    (∀ v, ((univ.image (fun j => eps word (P j))).filter (fun e => v ∈ e)).card = 2) ∧
    (∀ S : Finset (Fin m), S.Nonempty →
      2 ≤ ((univ.image (fun j => eps word (P j))).filter
        (fun e => (e ∩ S.image some).card % 2 = 1)).card) := by
  obtain ⟨hdeg, hgdeg, hform⟩ := degree_two word (by omega) hshape H
  have hE2 : ∀ j, (eps word (P j)).card = 2 := by
    intro j
    rcases hform j with hc | ⟨x, y, hxy, hl, hP⟩
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      rw [hx, eps_single]
      exact Finset.card_pair (by simp)
    · rw [hP, eps_pair word hxy hl]
      exact Finset.card_pair (by simpa using hl)
  have hdegE : ∀ v, (univ.filter (fun j => v ∈ eps word (P j))).card = 2 := by
    intro v
    cases v with
    | none => simpa using hgdeg
    | some a => simpa using hdeg a
  have hcutE : ∀ S : Finset (Fin m), S.Nonempty →
      2 ≤ (univ.filter (fun j => (eps word (P j) ∩ S.image some).card % 2 = 1)).card := by
    intro S hS
    have := H S hS
    have e : univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1) =
        univ.filter (fun j => (eps word (P j) ∩ S.image some).card % 2 = 1) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      rw [parity_bridge]
    rw [e] at this
    exact this
  have hinj := no_parallel hm (fun j => eps word (P j)) hE2 hdegE hcutE
  refine ⟨hinj, hE2, fun v => ?_, fun S hS => ?_⟩
  · rw [← card_filter_comp_inj _ hinj (fun e => v ∈ e)]
    exact hdegE v
  · rw [← card_filter_comp_inj _ hinj (fun e => (e ∩ S.image some).card % 2 = 1)]
    exact hcutE S hS

end Eps

section Converse

variable {d : ℕ}

theorem label_cases' (a : Fin (3*d+1)) :
    (∃ i, a = labA i) ∨ (∃ i, a = labB i) ∨ (∃ i, a = labC i) ∨ a = labE d := by
  by_cases h : a.val = 3*d
  · right; right; right; exact Fin.ext h
  · have hlt : a.val / 3 < d := by have := a.isLt; omega
    have h3 : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
    rcases h3 with h3 | h3 | h3
    · left; exact ⟨⟨a.val/3, hlt⟩, Fin.ext (by simp only [labA]; omega)⟩
    · right; left; exact ⟨⟨a.val/3, hlt⟩, Fin.ext (by simp only [labB]; omega)⟩
    · right; right; left; exact ⟨⟨a.val/3, hlt⟩, Fin.ext (by simp only [labC]; omega)⟩

def InC (root : Fin d) (s : Equiv.Perm (Fin d)) (e : Finset (Option (Fin (3*d+1)))) : Prop :=
  e = {none, some (labB root)} ∨ e = {none, some (labE d)} ∨
    e = {some (labE d), some (labC root)} ∨ (∃ i, e = {some (labA i), some (labB i)}) ∨
    (∃ i, i ≠ root ∧ e = {some (labB i), some (labC i)}) ∨
    (∃ i, e = {some (labC i), some (labA (s i))})

theorem card_two_of_eq {α : Type*} [DecidableEq α] {X : Finset α} {e1 e2 : α} (h : X = {e1, e2})
    (hne : e1 ≠ e2) : X.card = 2 := by
  rw [h, Finset.card_pair hne]

open Classical in

theorem inC_degree (root : Fin d) (s : Equiv.Perm (Fin d))
    (K : Finset (Finset (Option (Fin (3*d+1))))) (hK : ∀ e, e ∈ K ↔ InC root s e)
    (a : Fin (3*d+1)) : (K.filter (fun e => some a ∈ e)).card = 2 := by
  rcases label_cases' a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · apply card_two_of_eq (e1 := {some (labA i), some (labB i)})
      (e2 := {some (labC (s⁻¹ i)), some (labA i)})
    · ext e
      simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
        · simp at hv
        · simp at hv
        · simp at hv
        · simp at hv; subst hv; left; rfl
        · simp at hv
        · simp at hv; subst hv; right; simp
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), by simp⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s⁻¹ i, by simp⟩)))), by simp⟩
    · intro h
      have : some (labB i) ∈ ({some (labC (s⁻¹ i)), some (labA i)} :
          Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
      simp at this
  · by_cases hir : i = root
    · subst hir
      apply card_two_of_eq (e1 := {none, some (labB i)}) (e2 := {some (labA i), some (labB i)})
      · ext e
        simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
          · left; rfl
          · simp at hv
          · simp at hv
          · simp at hv; subst hv; right; rfl
          · simp at hv; subst hv; exact absurd rfl hj
          · simp at hv
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), by simp⟩
      · intro h
        have : (none : Option (Fin (3*d+1))) ∈ ({some (labA i), some (labB i)} :
            Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
        simp at this
    · apply card_two_of_eq (e1 := {some (labA i), some (labB i)})
        (e2 := {some (labB i), some (labC i)})
      · ext e
        simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
          · simp at hv; exact absurd hv hir
          · simp at hv
          · simp at hv
          · simp at hv; subst hv; left; rfl
          · simp at hv; subst hv; right; rfl
          · simp at hv
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))), by simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hir, rfl⟩)))), by simp⟩
      · intro h
        have : some (labA i) ∈ ({some (labB i), some (labC i)} :
            Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
        simp at this
  · by_cases hir : i = root
    · subst hir
      apply card_two_of_eq (e1 := {some (labE d), some (labC i)})
        (e2 := {some (labC i), some (labA (s i))})
      · ext e
        simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
          · simp at hv
          · simp at hv
          · left; rfl
          · simp at hv
          · simp at hv; subst hv; exact absurd rfl hj
          · simp at hv; subst hv; right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))), by simp⟩
      · intro h
        have : some (labE d) ∈ ({some (labC i), some (labA (s i))} :
            Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
        simp at this
    · apply card_two_of_eq (e1 := {some (labB i), some (labC i)})
        (e2 := {some (labC i), some (labA (s i))})
      · ext e
        simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
        constructor
        · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
          · simp at hv
          · simp at hv
          · simp at hv; exact absurd hv hir
          · simp at hv
          · simp at hv; subst hv; left; rfl
          · simp at hv; subst hv; right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hir, rfl⟩)))), by simp⟩
          · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))), by simp⟩
      · intro h
        have : some (labB i) ∈ ({some (labC i), some (labA (s i))} :
            Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
        simp at this
  · apply card_two_of_eq (e1 := {none, some (labE d)}) (e2 := {some (labE d), some (labC root)})
    · ext e
      simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
        · simp at hv
        · left; rfl
        · right; rfl
        · simp at hv
        · simp at hv
        · simp at hv
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), by simp⟩
        · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp⟩
    · intro h
      have : (none : Option (Fin (3*d+1))) ∈ ({some (labE d), some (labC root)} :
          Finset (Option (Fin (3*d+1)))) := by rw [← h]; simp
      simp at this

end Converse

section ConverseCut

variable {d : ℕ}

theorem reach_root (root : Fin d) (s : Equiv.Perm (Fin d)) (hcyc : ∀ i, ∃ k : ℕ, (s ^ k) root = i)
    (i : Fin d) : ∃ k : ℕ, (s ^ k) i = root := by
  obtain ⟨k, hk⟩ := hcyc i
  have hinv : s ^ (orderOf s - 1) = s⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos s), pow_orderOf_eq_one]
  refine ⟨(orderOf s - 1) * k, ?_⟩
  rw [pow_mul, hinv, inv_pow, Equiv.Perm.inv_eq_iff_eq, hk]

open Classical in

theorem inC_cut (root : Fin d) (s : Equiv.Perm (Fin d)) (hcyc : ∀ i, ∃ k : ℕ, (s ^ k) root = i)
    (K : Finset (Finset (Option (Fin (3*d+1))))) (hK : ∀ e, e ∈ K ↔ InC root s e)
    (S : Finset (Fin (3*d+1))) (hS : S.Nonempty) :
    2 ≤ (K.filter (fun e => (e ∩ S.image some).card % 2 = 1)).card := by
  set T := S.image some with hT
  have heven : (K.filter (fun e => (e ∩ T).card % 2 = 1)).card % 2 = 0 := by
    have hc : ∀ e : Finset (Option (Fin (3*d+1))), (e ∩ T).card = ∑ v ∈ T, if v ∈ e then 1 else 0 := by
      intro e
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp only [mem_inter, mem_filter]
      tauto
    have h1 : (∑ e ∈ K, (e ∩ T).card) = ∑ v ∈ T, (K.filter (fun e => v ∈ e)).card := by
      simp only [hc, Finset.card_filter]
      exact Finset.sum_comm
    have h2 : ∑ v ∈ T, (K.filter (fun e => v ∈ e)).card = ∑ _v ∈ T, 2 := by
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_image.mp hv
      exact inC_degree root s K hK a
    rw [← sum_mod_two_eq_card, h1, h2, Finset.sum_const, smul_eq_mul]
    omega
  by_contra hlt
  push_neg at hlt
  have hzero : (K.filter (fun e => (e ∩ T).card % 2 = 1)).card = 0 := by omega
  have hempty : K.filter (fun e => (e ∩ T).card % 2 = 1) = ∅ := Finset.card_eq_zero.mp hzero
  have hclo : ∀ u v, u ≠ v → InC root s {u, v} → (u ∈ T ↔ v ∈ T) := by
    intro u v huv hin
    have he : ({u, v} : Finset (Option (Fin (3*d+1)))) ∈ K := (hK _).mpr hin
    have h0 : ¬ (({u, v} : Finset (Option (Fin (3*d+1)))) ∩ T).card % 2 = 1 := by
      intro h
      have : ({u, v} : Finset (Option (Fin (3*d+1)))) ∈
          K.filter (fun e => (e ∩ T).card % 2 = 1) := mem_filter.mpr ⟨he, h⟩
      rw [hempty] at this
      simp at this
    rw [card_pair_inter _ huv] at h0
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T <;> simp [hu, hv] at h0 ⊢
  have hN : (none : Option (Fin (3*d+1))) ∉ T := by simp [hT]
  have cAB : ∀ i, (some (labA i) ∈ T ↔ some (labB i) ∈ T) := fun i =>
    hclo _ _ (by simp) (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
  have cBC : ∀ i, i ≠ root → (some (labB i) ∈ T ↔ some (labC i) ∈ T) := fun i hi =>
    hclo _ _ (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩)))))
  have cCA : ∀ i, (some (labC i) ∈ T ↔ some (labA (s i)) ∈ T) := fun i =>
    hclo _ _ (by simp) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))
  have cNB : ((none : Option (Fin (3*d+1))) ∈ T ↔ some (labB root) ∈ T) :=
    hclo _ _ (by simp) (Or.inl rfl)
  have cNE : ((none : Option (Fin (3*d+1))) ∈ T ↔ some (labE d) ∈ T) :=
    hclo _ _ (by simp) (Or.inr (Or.inl rfl))

  obtain ⟨a, ha⟩ := hS
  have haT : some a ∈ T := mem_image_of_mem _ ha
  obtain ⟨i0, hi0⟩ : ∃ i, some (labA i) ∈ T := by
    rcases label_cases' a with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact ⟨i, haT⟩
    · exact ⟨i, (cAB i).mpr haT⟩
    · exact ⟨s i, (cCA i).mp haT⟩
    · exact absurd (cNE.mpr haT) hN

  have hnr : ∀ i, some (labA i) ∈ T → i ≠ root := by
    intro i hi hir
    subst hir
    exact hN (cNB.mpr ((cAB i).mp hi))
  have hstep : ∀ i, some (labA i) ∈ T → some (labA (s i)) ∈ T := by
    intro i hi
    exact (cCA i).mp ((cBC i (hnr i hi)).mp ((cAB i).mp hi))
  have hall : ∀ k : ℕ, some (labA ((s ^ k) i0)) ∈ T := by
    intro k
    induction k with
    | zero => simpa using hi0
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep _ ih
  obtain ⟨k, hk⟩ := reach_root root s hcyc i0
  exact hnr _ (hall k) hk

end ConverseCut

section CountTools

def nxtc {h : ℕ} (k : Fin h) : Fin h := ⟨(k.val + 1) % h, Nat.mod_lt _ (by have := k.isLt; omega)⟩

theorem nxtc_val {h : ℕ} (k : Fin h) : (nxtc k).val = if k.val + 1 < h then k.val + 1 else 0 := by
  unfold nxtc
  have := k.isLt
  split_ifs with hk
  · exact Nat.mod_eq_of_lt hk
  · have : k.val + 1 = h := by omega
    simp [this]

theorem nxtc_ne {h : ℕ} (hh : 2 ≤ h) (x : Fin h) : nxtc x ≠ x := by
  intro e
  have h1 := congrArg Fin.val e
  have h2 := x.isLt
  rw [nxtc_val] at h1
  split_ifs at h1 <;> omega

theorem nxtc_nxtc_ne {h : ℕ} (hh : 3 ≤ h) (x : Fin h) : nxtc (nxtc x) ≠ x := by
  intro e
  have h1 := congrArg Fin.val e
  have h2 := x.isLt
  have h3 := nxtc_val x
  have h4 := nxtc_val (nxtc x)
  rw [h4] at h1
  split_ifs at h1 <;> split_ifs at h3 <;> omega

theorem follows_iff_c {h : ℕ} (x y : Fin h) : y.val = (x.val + 1) % h ↔ y = nxtc x := by
  constructor
  · intro e; ext; exact e
  · rintro rfl; rfl

theorem pairc_injective {h : ℕ} (hh : 3 ≤ h) :
    Function.Injective (fun x : Fin h => ({x, nxtc x} : Finset (Fin h))) := by
  intro x x' e
  simp only at e
  have hx : x ∈ ({x', nxtc x'} : Finset (Fin h)) := by rw [← e]; simp
  have hnx : nxtc x ∈ ({x', nxtc x'} : Finset (Fin h)) := by rw [← e]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hnx
  rcases hx with hx | hx
  · exact hx
  · exfalso
    rcases hnx with hnx | hnx
    · rw [hx] at hnx; exact nxtc_nxtc_ne hh x' hnx
    · rw [← hx] at hnx; exact nxtc_ne (by omega) x hnx

theorem count_bij_c {R E : Type*} [Fintype R] [Fintype E] [DecidableEq E] (ε : R → E) {h : ℕ}
    (C : Finset E) (hC : C.card = h) :
    (univ.filter (fun P : Fin h → R => Function.Injective (fun j => ε (P j)) ∧ ∀ j, ε (P j) ∈ C)).card
      = h.factorial * ∏ e ∈ C, (univ.filter (fun r => ε r = e)).card := by
  classical
  set G := univ.filter (fun g : Fin h → E => Function.Injective g ∧ ∀ j, g j ∈ C) with hG
  have hsplit : univ.filter (fun P : Fin h → R => Function.Injective (fun j => ε (P j)) ∧ ∀ j, ε (P j) ∈ C)
      = G.biUnion (fun g => Fintype.piFinset (fun j => univ.filter (fun r => ε r = g j))) := by
    ext P
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hi, hc⟩; exact ⟨fun j => ε (P j), ⟨hi, hc⟩, fun j => rfl⟩
    · rintro ⟨g, ⟨hi, hc⟩, hP⟩
      have : (fun j => ε (P j)) = g := funext hP
      exact ⟨by rw [this]; exact hi, fun j => by rw [hP j]; exact hc j⟩
  have hdisj : (G : Set (Fin h → E)).PairwiseDisjoint
      (fun g => Fintype.piFinset (fun j => univ.filter (fun r => ε r = g j))) := by
    intro g _ g' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (funext fun j => (h1 j).symm.trans (h2 j))
  have hterm : ∀ g ∈ G, (Fintype.piFinset (fun j => univ.filter (fun r => ε r = g j))).card =
      ∏ e ∈ C, (univ.filter (fun r => ε r = e)).card := by
    intro g hg
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and] at hg
    obtain ⟨hi, hc⟩ := hg
    rw [Fintype.card_piFinset]
    have himg : univ.image g = C := by
      apply Finset.eq_of_subset_of_card_le
      · intro e he; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he; exact hc j
      · rw [Finset.card_image_of_injective _ hi, hC, Finset.card_univ, Fintype.card_fin]
    apply Finset.prod_nbij g (fun j _ => hc j) (fun a _ b _ hab => hi hab)
    · intro e he
      rw [← himg] at he
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩
    · intro j _; rfl
  rw [hsplit, Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  congr 1
  have hGimg : G = (univ : Finset (Fin h ↪ {x // x ∈ C})).image (fun e j => (e j).val) := by
    ext g
    simp only [hG, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hi, hc⟩
      exact ⟨⟨fun j => ⟨g j, hc j⟩, fun a b hab => hi (congrArg Subtype.val hab)⟩, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨fun a b hab => e.injective (Subtype.ext hab), fun j => (e j).prop⟩
  rw [hGimg, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, hC,
      Nat.descFactorial_self]
  · intro e e' hee
    apply Function.Embedding.ext; intro j; apply Subtype.ext; exact congrFun hee j

end CountTools

section CountMain

open Classical

variable {d : ℕ}

theorem inC_degree_none (root : Fin d) (s : Equiv.Perm (Fin d))
    (K : Finset (Finset (Option (Fin (3*d+1))))) (hK : ∀ e, e ∈ K ↔ InC root s e) :
    (K.filter (fun e => (none : Option (Fin (3*d+1))) ∈ e)).card = 2 := by
  apply card_two_of_eq (e1 := {none, some (labB root)}) (e2 := {none, some (labE d)})
  · ext e
    simp only [mem_filter, hK, InC, mem_insert, mem_singleton]
    constructor
    · rintro ⟨(rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, rfl⟩), hv⟩
      · left; rfl
      · right; rfl
      all_goals simp at hv
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp⟩
  · intro h
    have : some (labB root) ∈ ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) := by
      rw [← h]; simp
    simp at this

theorem inC_card2 {root : Fin d} {s : Equiv.Perm (Fin d)} {e : Finset (Option (Fin (3*d+1)))}
    (h : InC root s e) : e.card = 2 := by
  rcases h with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩ <;>
    exact Finset.card_pair (by simp)

theorem inC_card (root : Fin d) (s : Equiv.Perm (Fin d))
    (K : Finset (Finset (Option (Fin (3*d+1))))) (hK : ∀ e, e ∈ K ↔ InC root s e) :
    K.card = 3*d+2 := by
  have h1 : ∑ e ∈ K, e.card = ∑ v : Option (Fin (3*d+1)), (K.filter (fun e => v ∈ e)).card := by
    have hc : ∀ e : Finset (Option (Fin (3*d+1))), e.card = ∑ v, if v ∈ e then 1 else 0 := by
      intro e; rw [← Finset.card_filter]; congr 1; ext v; simp
    simp only [hc, Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ v, (K.filter (fun e => v ∈ e)).card = 2 := by
    intro v
    cases v with
    | none => exact inC_degree_none root s K hK
    | some a => exact inC_degree root s K hK a
  have h3 : ∑ e ∈ K, e.card = ∑ _e ∈ K, 2 :=
    Finset.sum_congr rfl (fun e he => inC_card2 ((hK e).mp he))
  simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    smul_eq_mul] at h1 h3
  omega

theorem inC_determines {root : Fin d} {s s' : Equiv.Perm (Fin d)}
    (h : ∀ e, InC root s e → InC root s' e) : s = s' := by
  apply Equiv.ext
  intro i
  have := h {some (labC i), some (labA (s i))} (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))
  rcases this with h1 | h1 | h1 | ⟨j, h1⟩ | ⟨j, hj, h1⟩ | ⟨j, h1⟩
  · have hm : some (labC i) ∈ ({none, some (labB root)} : Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm
  · have hm : some (labC i) ∈ ({none, some (labE d)} : Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm
  · have hm : some (labA (s i)) ∈ ({some (labE d), some (labC root)} :
        Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm
  · have hm : some (labC i) ∈ ({some (labA j), some (labB j)} : Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm
  · have hm : some (labA (s i)) ∈ ({some (labB j), some (labC j)} :
        Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm
  · have hm1 : some (labC i) ∈ ({some (labC j), some (labA (s' j))} :
        Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    have hm2 : some (labA (s i)) ∈ ({some (labC j), some (labA (s' j))} :
        Finset (Option (Fin (3*d+1)))) := by
      rw [← h1]; simp
    simp at hm1 hm2
    subst hm1
    rw [hm2]

variable {n m : ℕ}

noncomputable def epsS (word : Fin n → Fin m) (Q : Finset (Fin n)) : Finset (Option (Fin m)) :=
  if (Q.card ≤ 1 ∨ ∃ x y : Fin n, y.val = (x.val+1) % n ∧ Q = {x, y}) then eps word Q else ∅

theorem eps_empty (word : Fin n → Fin m) : eps word ∅ = ∅ := by
  ext v; cases v <;> simp

theorem eps_pair_same (word : Fin n → Fin m) {x y : Fin n} (hxy : x ≠ y) (hl : word x = word y) :
    eps word {x, y} = ∅ := by
  ext v
  cases v with
  | none => simp [Finset.card_pair hxy]
  | some a =>
    simp only [mem_eps_some, card_inter_pair _ hxy, mem_filter, mem_univ, true_and,
      notMem_empty, iff_false]
    rw [hl]
    split_ifs <;> simp

theorem follows_ne (hn : 2 ≤ n) {x y : Fin n} (h : y.val = (x.val+1) % n) : x ≠ y := by
  intro e
  subst e
  have := x.isLt
  by_cases hx : x.val + 1 < n
  · rw [Nat.mod_eq_of_lt hx] at h; omega
  · have : x.val + 1 = n := by omega
    rw [this, Nat.mod_self] at h; omega

theorem epsS_eq (word : Fin n → Fin m) {Q : Finset (Fin n)} {e : Finset (Option (Fin m))}
    (he : e.Nonempty) (h : epsS word Q = e) :
    (Q.card ≤ 1 ∨ ∃ x y : Fin n, y.val = (x.val+1) % n ∧ Q = {x, y}) ∧ eps word Q = e := by
  unfold epsS at h
  split_ifs at h with hs
  · exact ⟨hs, h⟩
  · subst h; simp at he

theorem mult_ground (word : Fin n → Fin m) (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (hn : 2 ≤ n) (a : Fin m) :
    (univ.filter (fun Q => epsS word Q = {none, some a})).card = 2 := by
  have hset : univ.filter (fun Q => epsS word Q = {none, some a}) =
      (univ.filter (fun x => word x = a)).image (fun x => ({x} : Finset (Fin n))) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      obtain ⟨hs, he⟩ := epsS_eq word (by simp) h
      have hodd : Q.card % 2 = 1 := by
        have : (none : Option (Fin m)) ∈ eps word Q := by rw [he]; simp
        simpa using this
      rcases hs with hs | ⟨x, y, hxy, rfl⟩
      · have : Q.card = 1 := by omega
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp this
        rw [eps_single] at he
        have : some (word x) ∈ ({none, some a} : Finset (Option (Fin m))) := by rw [← he]; simp
        simp at this
        exact ⟨x, this, rfl⟩
      · rw [Finset.card_pair (follows_ne hn hxy)] at hodd
        omega
    · rintro ⟨x, hx, rfl⟩
      unfold epsS
      rw [if_pos (Or.inl (by simp)), eps_single, hx]
  rw [hset, card_image_of_injective _ Finset.singleton_injective, hw a]

theorem mult_pair (word : Fin n → Fin m) (hn : 3 ≤ n) (a b : Fin m) (hab : a ≠ b) :
    (univ.filter (fun Q => epsS word Q = {some a, some b})).card =
      (univ.filter (fun x => ∃ y, y.val = (x.val+1) % n ∧
        ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card := by
  have hset : univ.filter (fun Q => epsS word Q = {some a, some b}) =
      (univ.filter (fun x => ∃ y, y.val = (x.val+1) % n ∧
        ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).image
        (fun x => ({x, nxtc x} : Finset (Fin n))) := by
    ext Q
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h
      obtain ⟨hs, he⟩ := epsS_eq word (by simp) h
      have heven : ¬ Q.card % 2 = 1 := by
        intro hc
        have : (none : Option (Fin m)) ∈ eps word Q := by simpa using hc
        rw [he] at this
        simp at this
      rcases hs with hs | ⟨x, y, hxy, rfl⟩
      · have : Q.card = 0 := by omega
        rw [Finset.card_eq_zero.mp this, eps_empty] at he
        have : some a ∈ (∅ : Finset (Option (Fin m))) := by rw [he]; simp
        simp at this
      · have hne := follows_ne (by omega) hxy
        by_cases hl : word x = word y
        · rw [eps_pair_same word hne hl] at he
          have : some a ∈ (∅ : Finset (Option (Fin m))) := by rw [he]; simp
          simp at this
        · rw [eps_pair word hne hl] at he
          have h1 : some a ∈ ({some (word x), some (word y)} : Finset (Option (Fin m))) := by
            rw [he]; simp
          have h2 : some b ∈ ({some (word x), some (word y)} : Finset (Option (Fin m))) := by
            rw [he]; simp
          simp at h1 h2
          refine ⟨x, ⟨y, hxy, ?_⟩, ?_⟩
          · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact absurd (h1.trans h2.symm) hab
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
            · exact absurd (h1.trans h2.symm) hab
          · rw [(follows_iff_c x y).mp hxy]
    · rintro ⟨x, ⟨y, hxy, hl⟩, rfl⟩
      have hy : y = nxtc x := (follows_iff_c x y).mp hxy
      subst hy
      have hne := follows_ne (by omega) hxy
      have hl' : word x ≠ word (nxtc x) := by
        rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact hab
        · rw [h1, h2]; exact Ne.symm hab
      unfold epsS
      rw [if_pos (Or.inr ⟨x, nxtc x, hxy, rfl⟩), eps_pair word hne hl']
      rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Finset.pair_comm]
  rw [hset, card_image_of_injective _ (pairc_injective hn)]

end CountMain

section Final

open Classical

variable {d : ℕ}

theorem allowed_of_layout (root : Fin d) (arc : Fin d → Fin d → Prop)
    (word : Fin (2*(3*d+1)) → Fin (3*d+1))
    (hlay : ∀ a b : Fin (3*d+1), a ≠ b →
      (univ.filter (fun x => ∃ y, y.val = (x.val+1) % (2*(3*d+1)) ∧
        ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card =
      (if Intl root a.val b.val ∨ Intl root b.val a.val then 2 else
        if Extl arc a.val b.val ∨ Extl arc b.val a.val then 1 else 0))
    (Q : Finset (Fin (2*(3*d+1))))
    (hs : Q.card ≤ 1 ∨ ∃ x y : Fin (2*(3*d+1)), y.val = (x.val+1) % (2*(3*d+1)) ∧ Q = {x, y})
    (hc : (eps word Q).card = 2) : Allowed root arc (eps word Q) := by
  rcases hs with hs | ⟨x, y, hxy, rfl⟩
  · rcases (by omega : Q.card = 0 ∨ Q.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, eps_empty] at hc; simp at hc
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      rw [eps_single]; exact Or.inl ⟨word x, rfl⟩
  · have hne := follows_ne (by omega) hxy
    by_cases hl : word x = word y
    · rw [eps_pair_same word hne hl] at hc; simp at hc
    · rw [eps_pair word hne hl]
      right
      refine ⟨word x, word y, rfl, ?_⟩
      have hpos : 0 < (univ.filter (fun z => ∃ y', y'.val = (z.val+1) % (2*(3*d+1)) ∧
          ((word z = word x ∧ word y' = word y) ∨ (word z = word y ∧ word y' = word x)))).card :=
        Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, y, hxy, Or.inl ⟨rfl, rfl⟩⟩⟩
      rw [hlay _ _ hl] at hpos
      split_ifs at hpos with h1 h2
      · rcases h1 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases h2 with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · simp at hpos

theorem count_main (root : Fin d) (arc : Fin d → Fin d → Prop)
    (word : Fin (2*(3*d+1)) → Fin (3*d+1))
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (hlay : ∀ a b : Fin (3*d+1), a ≠ b →
      (univ.filter (fun x => ∃ y, y.val = (x.val+1) % (2*(3*d+1)) ∧
        ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card =
      (if Intl root a.val b.val ∨ Intl root b.val a.val then 2 else
        if Extl arc a.val b.val ∨ Extl arc b.val a.val then 1 else 0)) :
    (univ.filter (fun P : Fin (3*d+1+1) → Finset (Fin (2*(3*d+1))) =>
      (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*(3*d+1)), y.val = (x.val+1) % (2*(3*d+1)) ∧
        P j = {x,y}) ∧
      ∀ (U : Finset (Fin (2*(3*d+1)))) (π ρ : Equiv.Perm (Fin (2*(3*d+1)))),
        (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (univ.filter (fun j =>
          ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
            ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card)).card =
    (3*d+1+1).factorial * 2^(2*d+2) *
      (univ.filter (fun σ : Equiv.Perm (Fin d) => (∀ i : Fin d, i.val = 0 → σ i = root) ∧
        ∀ i j : Fin d, j.val = (i.val+1) % d → arc (σ i) (σ j))).card := by
  have hd : 0 < d := Fin.pos root
  have hm : 2 ≤ 3*d+1 := by omega
  have hn : 3 ≤ 2*(3*d+1) := by omega
  set Cs : Equiv.Perm (Fin d) → Finset (Finset (Option (Fin (3*d+1)))) :=
    fun s => univ.filter (fun e => InC root s e) with hCsdef
  have hCs : ∀ s e, e ∈ Cs s ↔ InC root s e := by intro s e; simp [hCsdef]
  have hCcard : ∀ s, (Cs s).card = 3*d+1+1 := fun s => inC_card root s (Cs s) (hCs s)
  set Ham := univ.filter (fun s : Equiv.Perm (Fin d) => (∀ i, arc i (s i)) ∧
    ∀ i, ∃ k : ℕ, (s ^ k) root = i) with hHam
  set F : Equiv.Perm (Fin d) → Finset (Fin (3*d+1+1) → Finset (Fin (2*(3*d+1)))) :=
    fun s => univ.filter (fun P => Function.Injective (fun j => epsS word (P j)) ∧
      ∀ j, epsS word (P j) ∈ Cs s) with hFdef

  have himg : ∀ (s : Equiv.Perm (Fin d)) (P : Fin (3*d+1+1) → Finset (Fin (2*(3*d+1)))),
      Function.Injective (fun j => epsS word (P j)) →
      (∀ j, epsS word (P j) ∈ Cs s) → univ.image (fun j => epsS word (P j)) = Cs s := by
    intro s P hi hc
    apply Finset.eq_of_subset_of_card_le
    · intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he; exact hc j
    · rw [card_image_of_injective _ hi, hCcard s, Finset.card_univ, Fintype.card_fin]
  have hsplit : univ.filter (fun P : Fin (3*d+1+1) → Finset (Fin (2*(3*d+1))) =>
      (∀ j, (P j).card ≤ 1 ∨ ∃ x y : Fin (2*(3*d+1)), y.val = (x.val+1) % (2*(3*d+1)) ∧
        P j = {x,y}) ∧
      ∀ (U : Finset (Fin (2*(3*d+1)))) (π ρ : Equiv.Perm (Fin (2*(3*d+1)))),
        (∀ i, word (π i) = word i) → (∀ i, word (ρ i) = word i) →
        U.image (fun i => π i) ≠ U.image (fun i => ρ i) →
        2 ≤ (univ.filter (fun j =>
          ((U.image (fun i => π i)) ∩ P j).card % 2 ≠
            ((U.image (fun i => ρ i)) ∩ P j).card % 2)).card) = Ham.biUnion F := by
    ext P
    simp only [hHam, hFdef, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨hshape, hcut0⟩
      have H := (works_cut_iff word hw P).mp hcut0
      have hshape' : ∀ j, (P j).card ≤ 2 := by
        intro j
        rcases hshape j with h | ⟨x, y, _, hP⟩
        · omega
        · rw [hP]; exact Finset.card_le_two
      obtain ⟨hinj, hE2, hdegK, hcutK⟩ := eps_facts word hw hm hshape' H
      have hS : ∀ j, epsS word (P j) = eps word (P j) := by
        intro j; unfold epsS; rw [if_pos (hshape j)]
      have hall : ∀ e ∈ univ.image (fun j => eps word (P j)), Allowed root arc e := by
        intro e he
        obtain ⟨j, _, rfl⟩ := mem_image.mp he
        exact allowed_of_layout root arc word hlay (P j) (hshape j) (hE2 j)
      obtain ⟨s, harc, hcyc, hchar⟩ := structure_K root arc _ hdegK hall hcutK
      refine ⟨s, ⟨harc, hcyc⟩, ?_, ?_⟩
      · intro i j hij
        apply hinj
        simp only at hij ⊢
        rw [← hS i, ← hS j]
        exact hij
      · intro j
        rw [hS j, hCs]
        exact (hchar _).mp (mem_image_of_mem _ (mem_univ j))
    · rintro ⟨s, ⟨harc, hcyc⟩, hi, hc⟩
      have hsh : ∀ j, ((P j).card ≤ 1 ∨ ∃ x y : Fin (2*(3*d+1)),
          y.val = (x.val+1) % (2*(3*d+1)) ∧ P j = {x, y}) ∧ eps word (P j) = epsS word (P j) := by
        intro j
        have hne : (epsS word (P j)).Nonempty := by
          rw [← Finset.card_pos, inC_card2 ((hCs s _).mp (hc j))]; norm_num
        obtain ⟨h1, h2⟩ := epsS_eq word hne rfl
        exact ⟨h1, h2⟩
      refine ⟨fun j => (hsh j).1, ?_⟩
      apply (works_cut_iff word hw P).mpr
      intro S hS
      have e1 : univ.filter (fun j => ((univ.filter (fun x => word x ∈ S)) ∩ P j).card % 2 = 1) =
          univ.filter (fun j => (epsS word (P j) ∩ S.image some).card % 2 = 1) := by
        ext j
        simp only [mem_filter, mem_univ, true_and]
        rw [parity_bridge, (hsh j).2]
      rw [e1, card_filter_comp_inj (fun j => epsS word (P j)) hi
        (fun e => (e ∩ S.image some).card % 2 = 1), himg s P hi hc]
      exact inC_cut root s hcyc (Cs s) (hCs s) S hS
  have hdisj : (Ham : Set (Equiv.Perm (Fin d))).PairwiseDisjoint F := by
    intro s _ s' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P h1 h2
    simp only [hFdef, mem_filter, mem_univ, true_and] at h1 h2
    apply hne
    apply inC_determines
    intro e he
    rw [← hCs, ← himg s' P h2.1 h2.2, himg s P h1.1 h1.2, hCs]
    exact he
  have hprod : ∀ s ∈ Ham, ∏ e ∈ Cs s, (univ.filter (fun Q => epsS word Q = e)).card =
      2^(2*d+2) := by
    intro s hs
    simp only [hHam, mem_filter, mem_univ, true_and] at hs
    obtain ⟨harc, _⟩ := hs
    have hmult : ∀ e ∈ Cs s, (univ.filter (fun Q => epsS word Q = e)).card =
        if (∃ i, e = {some (labC i), some (labA (s i))}) then 1 else 2 := by
      intro e he
      rcases (hCs s e).mp he with rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, rfl⟩
      · rw [if_neg, mult_ground word hw (by omega)]
        rintro ⟨i, hi⟩
        have : (none : Option (Fin (3*d+1))) ∈ ({some (labC i), some (labA (s i))} :
            Finset (Option (Fin (3*d+1)))) := by rw [← hi]; simp
        simp at this
      · rw [if_neg, mult_ground word hw (by omega)]
        rintro ⟨i, hi⟩
        have : (none : Option (Fin (3*d+1))) ∈ ({some (labC i), some (labA (s i))} :
            Finset (Option (Fin (3*d+1)))) := by rw [← hi]; simp
        simp at this
      · rw [if_neg, mult_pair word hn _ _ (by simp), hlay _ _ (by simp), if_pos]
        · left
          exact ⟨root, Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
        · rintro ⟨i, hi⟩
          have : some (labE d) ∈ ({some (labC i), some (labA (s i))} :
              Finset (Option (Fin (3*d+1)))) := by rw [← hi]; simp
          simp at this
      · rw [if_neg, mult_pair word hn _ _ (by simp), hlay _ _ (by simp), if_pos]
        · left
          exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
        · rintro ⟨j, hj⟩
          have : some (labB i) ∈ ({some (labC j), some (labA (s j))} :
              Finset (Option (Fin (3*d+1)))) := by rw [← hj]; simp
          simp at this
      · rw [if_neg, mult_pair word hn _ _ (by simp), hlay _ _ (by simp), if_pos]
        · left
          exact ⟨i, Or.inr ⟨rfl, Or.inl ⟨hi, rfl⟩⟩⟩
        · rintro ⟨j, hj⟩
          have : some (labB i) ∈ ({some (labC j), some (labA (s j))} :
              Finset (Option (Fin (3*d+1)))) := by rw [← hj]; simp
          simp at this
      · rw [if_pos ⟨i, rfl⟩, mult_pair word hn _ _ (by simp), hlay _ _ (by simp), if_neg, if_pos]
        · left
          exact ⟨i, s i, harc i, rfl, rfl⟩
        · have hsi := (s i).isLt
          rintro (⟨j, h⟩ | ⟨j, h⟩)
          · simp only [labA, labC] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
          · simp only [labA, labC] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, ⟨_, h2⟩ | ⟨_, h2⟩⟩ <;> omega
    rw [Finset.prod_congr rfl hmult, Finset.prod_ite, Finset.prod_const_one, one_mul,
      Finset.prod_const]
    congr 1
    have hCA : (Cs s).filter (fun e => ∃ i, e = {some (labC i), some (labA (s i))}) =
        univ.image (fun i => ({some (labC i), some (labA (s i))} : Finset (Option (Fin (3*d+1))))) := by
      ext e
      simp only [mem_filter, mem_image, mem_univ, true_and, hCs]
      constructor
      · rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))), i, rfl⟩
    have hCAcard : ((Cs s).filter (fun e => ∃ i, e = {some (labC i), some (labA (s i))})).card = d := by
      rw [hCA, card_image_of_injective, Finset.card_univ, Fintype.card_fin]
      intro i j hij
      have : some (labC i) ∈ ({some (labC j), some (labA (s j))} :
          Finset (Option (Fin (3*d+1)))) := by
        simp only at hij; rw [← hij]; simp
      simpa using this
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Cs s) (fun e => ∃ i, e = {some (labC i), some (labA (s i))})
    rw [hCcard s, hCAcard] at hsum
    omega
  rw [hsplit, Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl (fun s hs => by
    rw [count_bij_c (epsS word) (Cs s) (hCcard s), hprod s hs])]
  rw [Finset.sum_const, smul_eq_mul, tours_card_eq d root arc]
  ring

end Final

open Equiv Finset

theorem merge {α : Type*} [Fintype α] [DecidableEq α] (φ : Perm α) (p q : α)
    (hpq : ¬ φ.SameCycle p q) :
    ∀ x, (φ.SameCycle p x ∨ x = q) → (φ * swap p q).SameCycle p x := by
  set ψ := φ * swap p q with hψ
  have hψp : ψ p = φ q := by simp [hψ]
  have hψq : ψ q = φ p := by simp [hψ]
  have hψx : ∀ x, x ≠ p → x ≠ q → ψ x = φ x := by
    intro x h1 h2; simp [hψ, swap_apply_of_ne_of_ne h1 h2]
  have hex : ∃ i : ℕ, (φ ^ i) (φ q) = q :=
    (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl φ q)).exists_nat_pow_eq
  classical
  have hi : (φ ^ Nat.find hex) (φ q) = q := Nat.find_spec hex
  have hlt : ∀ j < Nat.find hex, (φ ^ j) (φ q) ≠ q := fun j hj => Nat.find_min hex hj
  have hstep : ∀ j ≤ Nat.find hex, (ψ ^ j) (φ q) = (φ ^ j) (φ q) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [pow_succ', Perm.mul_apply, h1, pow_succ', Perm.mul_apply]
      apply hψx
      · intro h
        apply hpq
        have : φ.SameCycle (φ q) p := ⟨(j : ℤ), by rw [zpow_natCast]; exact h⟩
        exact (Perm.sameCycle_apply_left.1 this).symm
      · exact hlt j (by omega)
  have hpq' : ψ.SameCycle p q := by
    have h1 : ψ.SameCycle (φ q) q :=
      ⟨(Nat.find hex : ℤ), by rw [zpow_natCast, hstep _ le_rfl, hi]⟩
    rw [← hψp] at h1
    exact Perm.sameCycle_apply_left.1 h1
  have hclos : ∀ x, ψ.SameCycle p x → ψ.SameCycle p (φ x) := by
    intro x hx
    by_cases h1 : x = p
    · rw [h1, ← hψq]; exact Perm.sameCycle_apply_right.2 hpq'
    by_cases h2 : x = q
    · rw [h2, ← hψp]; exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
    · rw [← hψx x h1 h2]; exact Perm.sameCycle_apply_right.2 hx
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i, hi⟩ := hx.exists_nat_pow_eq
    rw [← hi]
    clear hi
    induction i with
    | zero => simp only [pow_zero, Perm.one_apply]; exact Perm.SameCycle.refl _ _
    | succ i ih => rw [pow_succ', Perm.mul_apply]; exact hclos _ ih
  · rw [hx]; exact hpq'

theorem euler {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tl hd : E → V)
    (hbal : ∀ v, Fintype.card {e // hd e = v} = Fintype.card {e // tl e = v})
    (hconn : ∀ v w, Relation.ReflTransGen (fun a b => ∃ e, tl e = a ∧ hd e = b) v w) :
    ∃ φ : Perm E, (∀ e, tl (φ e) = hd e) ∧ ∀ e e', φ.SameCycle e e' := by
  classical
  let φ0 : Perm E := ((Equiv.sigmaFiberEquiv hd).symm.trans
      (Equiv.sigmaCongrRight (fun v => Fintype.equivOfCardEq (hbal v)))).trans
      (Equiv.sigmaFiberEquiv tl)
  have hφ0 : ∀ e, tl (φ0 e) = hd e := by
    intro e
    exact ((Fintype.equivOfCardEq (hbal (hd e))) ⟨e, rfl⟩).2
  rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
  · exact ⟨φ0, hφ0, fun e => (IsEmpty.false e).elim⟩
  let S := univ.filter (fun φ : Perm E => ∀ e, tl (φ e) = hd e)
  let f := fun φ : Perm E => (univ.filter (fun e => φ.SameCycle e₀ e)).card
  obtain ⟨φ, hφS, hmax⟩ := Finset.exists_max_image S f ⟨φ0, by simp [S, hφ0]⟩
  have hφ : ∀ e, tl (φ e) = hd e := by simpa [S] using hφS
  have hall : ∀ e, φ.SameCycle e₀ e := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨e₁, he₁⟩ := hcon
    have hpq : ∃ p q, hd p = hd q ∧ φ.SameCycle e₀ p ∧ ¬ φ.SameCycle e₀ q := by
      by_contra hno
      push_neg at hno
      have hgood : ∀ w, Relation.ReflTransGen (fun a b => ∃ e, tl e = a ∧ hd e = b) (hd e₀) w →
          ∃ e, hd e = w ∧ φ.SameCycle e₀ e := by
        intro w hw
        induction hw with
        | refl => exact ⟨e₀, rfl, Perm.SameCycle.refl _ _⟩
        | tail _ hbc ih =>
          obtain ⟨e, hte, hhe⟩ := hbc
          obtain ⟨p, hp, hpc⟩ := ih
          have h1 : hd (φ.symm e) = hd p := by
            rw [hp, ← hte, ← hφ (φ.symm e), Equiv.apply_symm_apply]
          have h2 : φ.SameCycle e₀ (φ.symm e) := hno p _ h1.symm hpc
          refine ⟨e, hhe, ?_⟩
          have := Perm.sameCycle_apply_right.2 h2
          rwa [Equiv.apply_symm_apply] at this
      obtain ⟨p, hp, hpc⟩ := hgood (hd e₁) (hconn _ _)
      exact he₁ (hno p e₁ hp hpc)
    obtain ⟨p, q, hhd, hp, hq⟩ := hpq
    have hnpq : ¬ φ.SameCycle p q := fun h => hq (hp.trans h)
    have hψS : φ * swap p q ∈ S := by
      simp only [S, mem_filter, mem_univ, true_and]
      intro x
      rw [Perm.mul_apply, hφ, swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hhd]
      · rw [h2, hhd]
      · rfl
    have hm := merge φ p q hnpq
    have hsub : insert q (univ.filter (fun e => φ.SameCycle e₀ e)) ⊆
        univ.filter (fun e => (φ * swap p q).SameCycle e₀ e) := by
      intro x hx
      have hpe : (φ * swap p q).SameCycle p e₀ := hm e₀ (Or.inl hp.symm)
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
      rcases hx with hx | hx
      · exact hpe.symm.trans (hm x (Or.inr hx))
      · exact hpe.symm.trans (hm x (Or.inl (hp.symm.trans hx)))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa using hq)] at hcard
    have := hmax _ hψS
    simp only [f] at this
    omega
  exact ⟨φ, hφ, fun e e' => (hall e).symm.trans (hall e')⟩

theorem period {E : Type*} [Fintype E] [DecidableEq E] (φ : Perm E) (e₀ : E)
    (hall : ∀ e, φ.SameCycle e₀ e) :
    (φ ^ Fintype.card E) e₀ = e₀ ∧
    ∀ a b, a < Fintype.card E → b < Fintype.card E → (φ ^ a) e₀ = (φ ^ b) e₀ → a = b := by
  classical
  have hex : ∃ L, 0 < L ∧ (φ ^ L) e₀ = e₀ :=
    ⟨orderOf φ, orderOf_pos φ, by rw [pow_orderOf_eq_one]; rfl⟩
  have hLpos : 0 < Nat.find hex := (Nat.find_spec hex).1
  have hLe : (φ ^ Nat.find hex) e₀ = e₀ := (Nat.find_spec hex).2
  have hmin : ∀ j, 0 < j → j < Nat.find hex → (φ ^ j) e₀ ≠ e₀ :=
    fun j h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩
  have hinj : ∀ a b, a < Nat.find hex → b < Nat.find hex → (φ ^ a) e₀ = (φ ^ b) e₀ → a = b := by
    intro a b ha hb hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hmin (b - a) (by omega) (by omega)
      apply (φ ^ a).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, hab]
    · apply hmin (a - b) (by omega) (by omega)
      apply (φ ^ b).injective
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' h.le, hab]
  have hmod : ∀ i, (φ ^ i) e₀ = (φ ^ (i % Nat.find hex)) e₀ := by
    intro i
    conv_lhs => rw [← Nat.mod_add_div i (Nat.find hex)]
    rw [pow_add, Perm.mul_apply, pow_mul]
    congr 1
    generalize i / Nat.find hex = k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Perm.mul_apply, hLe, ih]
  have hbij : Function.Bijective (fun j : Fin (Nat.find hex) => (φ ^ j.val) e₀) := by
    constructor
    · intro a b h; exact Fin.ext (hinj _ _ a.2 b.2 h)
    · intro e
      obtain ⟨i, hi⟩ := (hall e).exists_nat_pow_eq
      exact ⟨⟨i % Nat.find hex, Nat.mod_lt _ hLpos⟩, by simp only; rw [← hmod, hi]⟩
  have hcard : Fintype.card E = Nat.find hex := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [hcard]
  exact ⟨hLe, hinj⟩

open Classical in
theorem circuit (d : ℕ) (root : Fin d) (arc : Fin d → Fin d → Prop)
    (hconn : ∀ i j, Relation.ReflTransGen arc i j)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
      (Finset.univ.filter (fun j => arc j i)).card = 2) :
    ∃ u : ℕ → Fin d, u 0 = root ∧ (∀ j, u (j + 2*d) = u j) ∧ (∀ j, arc (u j) (u (j+1))) ∧
      (∀ a b, a < 2*d → b < 2*d → u a = u b → u (a+1) = u (b+1) → a = b) := by
  classical
  let E := {p : Fin d × Fin d // arc p.1 p.2}
  have hin : ∀ v, Fintype.card {e : E // e.1.2 = v} = 2 := by
    intro v
    rw [← (hdeg v).2, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1.1.1, by have h := x.1.2; rw [x.2] at h; exact h⟩
        invFun := fun j => ⟨⟨(j.1, v), j.2⟩, rfl⟩
        left_inv := by intro x; rcases x with ⟨⟨⟨a, b⟩, h⟩, hb⟩; cases hb; rfl
        right_inv := by intro j; rfl }
  have hout : ∀ v, Fintype.card {e : E // e.1.1 = v} = 2 := by
    intro v
    rw [← (hdeg v).1, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun x => ⟨x.1.1.2, by have h := x.1.2; rw [x.2] at h; exact h⟩
        invFun := fun j => ⟨⟨(v, j.1), j.2⟩, rfl⟩
        left_inv := by intro x; rcases x with ⟨⟨⟨a, b⟩, h⟩, hb⟩; cases hb; rfl
        right_inv := by intro j; rfl }
  have hcardE : Fintype.card E = 2 * d := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (fun e : E => e.1.1)), Fintype.card_sigma]
    simp [hout, mul_comm]
  have hconn' : ∀ v w, Relation.ReflTransGen
      (fun a b => ∃ e : E, e.1.1 = a ∧ e.1.2 = b) v w := by
    intro v w
    induction hconn v w with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact ih.tail ⟨⟨(_, _), hbc⟩, rfl, rfl⟩
  obtain ⟨φ, hφ, hall⟩ := euler (fun e : E => e.1.1) (fun e : E => e.1.2)
    (fun v => by rw [hin, hout]) hconn'
  have hne : 0 < Fintype.card {e : E // e.1.1 = root} := by rw [hout]; norm_num
  obtain ⟨⟨e₀, he₀⟩⟩ := Fintype.card_pos_iff.1 hne
  obtain ⟨hper, hinj⟩ := period φ e₀ (hall e₀)
  rw [hcardE] at hper hinj
  refine ⟨fun j => ((φ ^ j) e₀).1.1, ?_, ?_, ?_, ?_⟩
  · simpa using he₀
  · intro j
    simp only
    rw [pow_add, Perm.mul_apply, hper]
  · intro j
    simp only
    rw [pow_succ', Perm.mul_apply, hφ]
    exact ((φ ^ j) e₀).2
  · intro a b ha hb h1 h2
    simp only at h1 h2
    rw [pow_succ', Perm.mul_apply, hφ, pow_succ', Perm.mul_apply, hφ] at h2
    apply hinj a b ha hb
    exact Subtype.ext (Prod.ext h1 h2)

section L
open Classical

def Ch {α : Type*} : List (α × α) → α → α → Prop
  | [], s, t => s = t
  | (p :: L), s, t => p.1 = s ∧ Ch L p.2 t

theorem Ch_append {α : Type*} : ∀ (L1 L2 : List (α × α)) (s t u : α),
    Ch L1 s t → Ch L2 t u → Ch (L1 ++ L2) s u
  | [], L2, s, t, u, h1, h2 => by
      simp only [Ch] at h1; subst h1; simpa using h2
  | (p :: L1), L2, s, t, u, h1, h2 => by
      simp only [List.cons_append, Ch]
      exact ⟨h1.1, Ch_append L1 L2 p.2 t u h1.2 h2⟩

theorem Ch_head {α : Type*} (L : List (α × α)) (s t : α) (h : Ch L s t) (hL : 0 < L.length) :
    (L[0]).1 = s := by
  cases L with
  | nil => simp at hL
  | cons p L => exact h.1

theorem Ch_succ {α : Type*} : ∀ (L : List (α × α)) (s t : α), Ch L s t →
    ∀ i (h : i + 1 < L.length), (L[i]).2 = (L[i+1]).1
  | [], s, t, _, i, h => by simp at h
  | (p :: L), s, t, hc, 0, h => by
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      exact (Ch_head L p.2 t hc.2 (by simp at h; omega)).symm
  | (p :: L), s, t, hc, i+1, h => by
      simp only [List.getElem_cons_succ]
      exact Ch_succ L p.2 t hc.2 i (by simp at h; omega)

theorem Ch_last {α : Type*} : ∀ (L : List (α × α)) (s t : α), Ch L s t →
    ∀ i (h : i + 1 = L.length), (L[i]'(by omega)).2 = t
  | [], s, t, _, i, h => by simp at h
  | (p :: L), s, t, hc, 0, h => by
      simp only [List.getElem_cons_zero]
      have hL : L = [] := by
        cases L with
        | nil => rfl
        | cons _ _ => simp at h
      subst hL; exact hc.2
  | (p :: L), s, t, hc, i+1, h => by
      simp only [List.getElem_cons_succ]
      exact Ch_last L p.2 t hc.2 i (by simp at h; omega)

theorem Ch_cyc {α : Type*} (P : List (α × α)) (s : α) (hc : Ch P s s) (hP : 0 < P.length)
    (i : ℕ) (hi : i < P.length) :
    (P[i]).2 = (P[(i+1) % P.length]'(Nat.mod_lt _ hP)).1 := by
  by_cases h : i + 1 < P.length
  · rw [Ch_succ P s s hc i h]
    have : (i+1) % P.length = i+1 := Nat.mod_eq_of_lt h
    simp only [this]
  · have h' : i + 1 = P.length := by omega
    rw [Ch_last P s s hc i h', ← Ch_head P s s hc hP]
    have : (i+1) % P.length = 0 := by rw [h']; exact Nat.mod_self _
    simp only [this]

theorem card_filter_get' {β : Type*} (Q : β → Prop) [DecidablePred Q] :
    ∀ (L : List β) (n : ℕ) (h : L.length = n),
    (Finset.univ.filter (fun x : Fin n => Q (L[x.val]'(by have := x.2; omega)))).card =
      L.countP (fun b => decide (Q b))
  | [], n, h => by subst h; simp
  | (b :: L), n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨L.length, by simp at h; omega⟩
    rw [Finset.card_filter, Fin.sum_univ_succ, List.countP_cons,
      ← card_filter_get' Q L n (by simp at h; omega), Finset.card_filter]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    by_cases hb : Q b <;> simp [hb, add_comm]

variable {d : ℕ}

def lA (v : Fin d) : Fin (3*d+1) := ⟨3*v.val, by have := v.isLt; omega⟩
def lB (v : Fin d) : Fin (3*d+1) := ⟨3*v.val+1, by have := v.isLt; omega⟩
def lC (v : Fin d) : Fin (3*d+1) := ⟨3*v.val+2, by have := v.isLt; omega⟩
def lE (d : ℕ) : Fin (3*d+1) := ⟨3*d, by omega⟩

def pF (u : ℕ → Fin d) (r : Fin d) (i : ℕ) : List (Fin (3*d+1) × Fin (3*d+1)) :=
  if u i = r then [(lC r, lE d), (lE d, lE d), (lE d, lC r), (lC r, lA (u (i+1)))]
  else [(lA (u i), lB (u i)), (lB (u i), lC (u i)), (lC (u i), lA (u (i+1)))]

def pG (u : ℕ → Fin d) (r : Fin d) (i : ℕ) : List (Fin (3*d+1) × Fin (3*d+1)) :=
  if u i = r then [(lA r, lB r), (lB r, lB r), (lB r, lA r), (lA r, lC (u (i-1)))]
  else [(lC (u i), lB (u i)), (lB (u i), lA (u i)), (lA (u i), lC (u (i-1)))]

theorem FL_ch (u : ℕ → Fin d) (r : Fin d) (k : ℕ) (hu0 : u 0 = r)
    (hne : ∀ i, 0 < i → i < k → u i ≠ r) :
    ∀ j, 1 ≤ j → j ≤ k → Ch ((List.range j).flatMap (pF u r)) (lC r) (lA (u j)) ∧
      ((List.range j).flatMap (pF u r)).length = 3*j+1 := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ hj
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      simp [pF, hu0, Ch]
    · obtain ⟨ih1, ih2⟩ := ih hpos (by omega)
      have hj' := hne j hpos (by omega)
      refine ⟨Ch_append _ _ _ _ _ ih1 ?_, ?_⟩
      · simp [pF, hj', Ch]
      · rw [List.length_append, ih2]; simp [pF, hj']; ring

theorem GL_ch (u : ℕ → Fin d) (r : Fin d) (N k : ℕ) (huN : u N = r)
    (hne : ∀ i, k < i → i < N → u i ≠ r) :
    ∀ t, 1 ≤ t → t ≤ N - k →
      Ch ((List.range t).flatMap (fun t => pG u r (N - t))) (lA r) (lC (u (N - t))) ∧
      ((List.range t).flatMap (fun t => pG u r (N - t))).length = 3*t+1 := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ ht
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      simp only [List.range_zero, List.flatMap_nil, List.nil_append]
      simp [pG, huN, Ch]
    · obtain ⟨ih1, ih2⟩ := ih hpos (by omega)
      have ht' := hne (N - t) (by omega) (by omega)
      have hsub : N - t - 1 = N - (t+1) := by omega
      refine ⟨Ch_append _ _ _ _ _ ih1 ?_, ?_⟩
      · simp [pG, ht', Ch, hsub]
      · rw [List.length_append, ih2]; simp [pG, ht']; ring

theorem countP_flatMap_range {β : Type*} (R : β → Bool) (g : ℕ → List β) :
    ∀ M, ((List.range M).flatMap g).countP R = ∑ i ∈ Finset.range M, (g i).countP R
  | 0 => by simp
  | M+1 => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.countP_append,
      countP_flatMap_range R g M, Finset.sum_range_succ]

theorem sumsplit (u : ℕ → Fin d) (r : Fin d) (N k : ℕ) (hk0 : 0 < k) (hkN : k < N)
    (hu0 : u 0 = r) (huN : u N = r) (huk : u k = r)
    (hne : ∀ i, 0 < i → i < N → i ≠ k → u i ≠ r)
    (gF gG : ℕ → ℕ) (α : Fin d → ℕ) (β : ℕ → ℕ) (ρF ρG : ℕ)
    (hF : ∀ i < k, gF i = (if u i = r then ρF else α (u i)) + β i)
    (hG : ∀ i, k < i → i ≤ N → gG i = (if u i = r then ρG else α (u i)) + β (i-1)) :
    ∑ i ∈ Finset.range k, gF i + ∑ i ∈ Finset.range (N-k), gG (N - i) =
      ρF + ρG + ∑ i ∈ Finset.range N, (if u i = r then 0 else α (u i)) +
        ∑ i ∈ Finset.range N, β i := by
  set φ := fun i => if u i = r then 0 else α (u i) with hφ
  have e1 : ∑ i ∈ Finset.range (N-k), gG (N - i) = ∑ i ∈ Finset.Ico (k+1) (N+1), gG i := by
    apply Finset.sum_nbij' (fun t => N - t) (fun i => N - i)
    · intro a ha; simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at ha
      simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico] at ha
      simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio]; omega
    · intro a ha; simp only [Finset.mem_range, Finset.coe_range, Set.mem_Iio] at ha; omega
    · intro a ha; simp only [Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico] at ha; omega
    · intro a _; rfl
  have e2 : ∑ i ∈ Finset.range k, gF i =
      ∑ i ∈ Finset.range k, ((if i = 0 then ρF else 0) + φ i + β i) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [hF i hi]
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simp [hφ, hu0]
    · have := hne i h (by omega) (by omega)
      simp [hφ, this, Nat.pos_iff_ne_zero.1 h]
  have e3 : ∑ i ∈ Finset.Ico (k+1) (N+1), gG i =
      ∑ i ∈ Finset.Ico (k+1) (N+1), ((if i = N then ρG else 0) + φ i + β (i-1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_Ico] at hi
    rw [hG i (by omega) (by omega)]
    rcases Nat.lt_or_ge i N with h | h
    · have := hne i (by omega) h (by omega)
      simp [hφ, this, Nat.ne_of_lt h]
    · have hiN : i = N := by omega
      subst hiN; simp [hφ, huN]
  have t1 : ∑ i ∈ Finset.range k, ((if i = 0 then ρF else 0) + φ i + β i) =
      ρF + ∑ i ∈ Finset.range k, φ i + ∑ i ∈ Finset.range k, β i := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (by simp [hk0])]
  have t2 : ∑ i ∈ Finset.Ico (k+1) (N+1), ((if i = N then ρG else 0) + φ i + β (i-1)) =
      ρG + ∑ i ∈ Finset.Ico (k+1) (N+1), φ i + ∑ i ∈ Finset.Ico (k+1) (N+1), β (i-1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      if_pos (by simp [Finset.mem_Ico]; omega)]
  rw [e1, e2, e3, t1, t2]
  have hφk : φ k = 0 := by simp [hφ, huk]
  have hφN : φ N = 0 := by simp [hφ, huN]
  have s1 : ∑ i ∈ Finset.range k, φ i + ∑ i ∈ Finset.Ico (k+1) (N+1), φ i =
      ∑ i ∈ Finset.range N, φ i := by
    have := Finset.sum_range_add_sum_Ico φ (show k ≤ N+1 by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot (show k < N+1 by omega), hφk, zero_add,
      Finset.sum_range_succ, hφN, add_zero] at this
    exact this
  have s2 : ∑ i ∈ Finset.range k, β i + ∑ i ∈ Finset.Ico (k+1) (N+1), β (i-1) =
      ∑ i ∈ Finset.range N, β i := by
    have h1 : ∑ i ∈ Finset.Ico (k+1) (N+1), β (i-1) = ∑ i ∈ Finset.Ico k N, β i := by
      have := Finset.sum_Ico_add' (fun i => β (i-1)) k N 1
      simp only [Nat.add_sub_cancel] at this
      exact this.symm
    rw [h1]
    exact Finset.sum_range_add_sum_Ico β (by omega)
  have : ∑ i ∈ Finset.range N, (if u i = r then 0 else α (u i)) = ∑ i ∈ Finset.range N, φ i := rfl
  rw [this]
  omega

theorem arcsum (arc : Fin d → Fin d → Prop) (u : ℕ → Fin d)
    (hcard : (Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2)).card = 2*d)
    (harc : ∀ j, arc (u j) (u (j+1)))
    (hinj : ∀ a b, a < 2*d → b < 2*d → u a = u b → u (a+1) = u (b+1) → a = b)
    (g : Fin d → Fin d → ℕ) :
    ∑ i ∈ Finset.range (2*d), g (u i) (u (i+1)) =
      ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2), g pq.1 pq.2 := by
  have hinjOn : Set.InjOn (fun i => (u i, u (i+1))) (Finset.range (2*d) : Set ℕ) := by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hinj a b ha hb (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2
  have himg : (Finset.range (2*d)).image (fun i => (u i, u (i+1))) =
      Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, _, rfl⟩ := hx
      simp [harc i]
    · rw [hcard, Finset.card_image_of_injOn hinjOn, Finset.card_range]
  rw [← himg, Finset.sum_image hinjOn]

theorem outsum (arc : Fin d → Fin d → Prop)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
      (Finset.univ.filter (fun j => arc j i)).card = 2) (g : Fin d → ℕ) :
    ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2), g pq.1 =
      ∑ p, 2 * g p := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter]
  have h2 := (hdeg p).1
  first
  | simp [Finset.sum_const, h2]
  | (simp only [Finset.sum_const, smul_eq_mul]; rw [h2])

theorem arccard (arc : Fin d → Fin d → Prop)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
      (Finset.univ.filter (fun j => arc j i)).card = 2) :
    (Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2)).card = 2*d := by
  rw [Finset.card_eq_sum_ones, outsum arc hdeg (fun _ => 1)]
  simp [mul_comm]

def lab (a : Fin (3*d+1)) (v : Fin d) : ℕ :=
  (if lA v = a then 1 else 0) + (if lB v = a then 1 else 0) + (if lC v = a then 1 else 0)

def I3 (X : Sym2 (Fin (3*d+1))) (v : Fin d) : ℕ :=
  (if s(lA v, lB v) = X then 1 else 0) + (if s(lB v, lC v) = X then 1 else 0)

def bt (X : Sym2 (Fin (3*d+1))) (u : ℕ → Fin d) (i : ℕ) : ℕ :=
  if s(lC (u i), lA (u (i+1))) = X then 1 else 0

theorem cntF2 (u : ℕ → Fin d) (r : Fin d) (a : Fin (3*d+1)) (i : ℕ) :
    (pF u r i).countP (fun pr => decide (pr.1 = a)) =
      (if u i = r then 2 * (if lC r = a then 1 else 0) + 2 * (if lE d = a then 1 else 0)
        else lab a (u i)) + (fun _ => 0) i := by
  by_cases h : u i = r <;> simp [pF, lab, h, List.countP_cons] <;> (try split_ifs) <;> omega

theorem cntG2 (u : ℕ → Fin d) (r : Fin d) (a : Fin (3*d+1)) (i : ℕ) :
    (pG u r i).countP (fun pr => decide (pr.1 = a)) =
      (if u i = r then 2 * (if lA r = a then 1 else 0) + 2 * (if lB r = a then 1 else 0)
        else lab a (u i)) + (fun _ => 0) (i - 1) := by
  by_cases h : u i = r <;> simp [pG, lab, h, List.countP_cons] <;> (try split_ifs) <;> omega

theorem cntF3 (u : ℕ → Fin d) (r : Fin d) (X : Sym2 (Fin (3*d+1))) (i : ℕ) :
    (pF u r i).countP (fun pr => decide (s(pr.1, pr.2) = X)) =
      (if u i = r then 2 * (if s(lC r, lE d) = X then 1 else 0) +
          (if s(lE d, lE d) = X then 1 else 0)
        else I3 X (u i)) + bt X u i := by
  by_cases h : u i = r <;> simp [pF, I3, bt, h, List.countP_cons, Sym2.eq_swap] <;>
    (try split_ifs) <;> omega

theorem cntG3 (u : ℕ → Fin d) (r : Fin d) (X : Sym2 (Fin (3*d+1))) (i : ℕ) (hi : 1 ≤ i) :
    (pG u r i).countP (fun pr => decide (s(pr.1, pr.2) = X)) =
      (if u i = r then 2 * (if s(lA r, lB r) = X then 1 else 0) +
          (if s(lB r, lB r) = X then 1 else 0)
        else I3 X (u i)) + bt X u (i - 1) := by
  have hi' : i - 1 + 1 = i := Nat.sub_add_cancel hi
  by_cases h : u i = r <;> simp [pG, I3, bt, h, hi', List.countP_cons, Sym2.eq_swap] <;>
    (try split_ifs) <;> omega

theorem rootvisit (arc : Fin d → Fin d → Prop) (u : ℕ → Fin d) (r : Fin d)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
      (Finset.univ.filter (fun j => arc j i)).card = 2)
    (harc : ∀ j, arc (u j) (u (j+1)))
    (hinj : ∀ a b, a < 2*d → b < 2*d → u a = u b → u (a+1) = u (b+1) → a = b)
    (hu0 : u 0 = r) :
    ∃ k, 0 < k ∧ k < 2*d ∧ u k = r ∧ ∀ i, 0 < i → i < 2*d → i ≠ k → u i ≠ r := by
  have hd : 0 < d := by have := r.isLt; omega
  have h1 := arcsum arc u (arccard arc hdeg) harc hinj (fun p _ => if p = r then 1 else 0)
  rw [outsum arc hdeg (fun p => if p = r then 1 else 0)] at h1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
  rw [← Finset.card_filter] at h1
  set S := (Finset.range (2*d)).filter (fun i => u i = r) with hS
  have h0 : 0 ∈ S := by simp [hS, hu0]; omega
  have hcard1 : (S.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, h1]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hcard1
  have hkS : k ∈ S.erase 0 := by rw [hk]; exact Finset.mem_singleton_self k
  simp only [Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_range] at hkS
  refine ⟨k, by omega, hkS.2.1, hkS.2.2, ?_⟩
  intro i hi1 hi2 hik hui
  have : i ∈ S.erase 0 := by
    simp only [Finset.mem_erase, hS, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hi2, hui⟩
  rw [hk, Finset.mem_singleton] at this
  exact hik this

theorem ev2 (a : Fin (3*d+1)) (r : Fin d) :
    2 * (if lC r = a then 1 else 0) + 2 * (if lE d = a then 1 else 0) +
      (2 * (if lA r = a then 1 else 0) + 2 * (if lB r = a then 1 else 0)) +
      ∑ p, 2 * (if p = r then 0 else lab a p) = 2 := by
  have hs : ∑ p, (if p = r then 0 else lab a p) + lab a r = ∑ p, lab a p := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add (Finset.univ) (lab a) (Finset.mem_univ r)]
    simp only [if_true, add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    simp [Finset.ne_of_mem_erase hx]
  have htot : ∑ p, lab a p + (if lE d = a then 1 else 0) = 1 := by
    by_cases ha : a.val < 3*d
    · have hp : a.val / 3 < d := by omega
      rw [Finset.sum_eq_single ⟨a.val / 3, hp⟩]
      · simp only [lab, lA, lB, lC, lE, Fin.ext_iff]
        split_ifs <;> omega
      · intro b _ hb
        have hb' : b.val ≠ a.val / 3 := fun h => hb (Fin.ext h)
        simp only [lab, lA, lB, lC, Fin.ext_iff]
        split_ifs <;> omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp only [lE, Fin.ext_iff]; split_ifs <;> omega
      · intro b _
        have := b.isLt
        simp only [lab, lA, lB, lC, Fin.ext_iff]
        split_ifs <;> omega
  rw [← Finset.mul_sum]
  simp only [lab] at hs htot ⊢
  omega

def I4 (X : Sym2 (Fin (3*d+1))) (r : Fin d) (p : Fin d) : ℕ :=
  (if s(lA p, lB p) = X then 1 else 0) +
    (if p = r then (if s(lE d, lC p) = X then 1 else 0) else (if s(lB p, lC p) = X then 1 else 0))

theorem int_of (r : Fin d) (a b : Fin (3*d+1)) (p : Fin d)
    (h : ((a.val = 3*p.val ∧ b.val = 3*p.val+1) ∨
          (b.val = 3*p.val+2 ∧ ((p.val ≠ r.val ∧ a.val = 3*p.val+1) ∨ (p.val = r.val ∧ a.val = 3*d)))) ∨
        ((b.val = 3*p.val ∧ a.val = 3*p.val+1) ∨
          (a.val = 3*p.val+2 ∧ ((p.val ≠ r.val ∧ b.val = 3*p.val+1) ∨ (p.val = r.val ∧ b.val = 3*d))))) :
    (∃ i : Fin d, (a.val = 3*i.val ∧ b.val = 3*i.val+1) ∨
          (b.val = 3*i.val+2 ∧ ((i ≠ r ∧ a.val = 3*i.val+1) ∨ (i = r ∧ a.val = 3*d)))) ∨
        (∃ i : Fin d, (b.val = 3*i.val ∧ a.val = 3*i.val+1) ∨
          (a.val = 3*i.val+2 ∧ ((i ≠ r ∧ b.val = 3*i.val+1) ∨ (i = r ∧ b.val = 3*d)))) := by
  rcases h with h | h
  · left; refine ⟨p, ?_⟩; simpa only [Fin.ext_iff, ne_eq] using h
  · right; refine ⟨p, ?_⟩; simpa only [Fin.ext_iff, ne_eq] using h

set_option maxHeartbeats 1000000 in
theorem ev3 (arc : Fin d → Fin d → Prop) (r : Fin d) (a b : Fin (3*d+1)) (hab : a ≠ b) :
    2 * (if s(lC r, lE d) = s(a,b) then 1 else 0) + (if s(lE d, lE d) = s(a,b) then 1 else 0) +
      (2 * (if s(lA r, lB r) = s(a,b) then 1 else 0) + (if s(lB r, lB r) = s(a,b) then 1 else 0)) +
      ∑ p, 2 * (if p = r then 0 else I3 s(a,b) p) +
      ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2),
        (if s(lC pq.1, lA pq.2) = s(a,b) then 1 else 0) =
    (if (∃ i : Fin d, (a.val = 3*i.val ∧ b.val = 3*i.val+1) ∨
          (b.val = 3*i.val+2 ∧ ((i ≠ r ∧ a.val = 3*i.val+1) ∨ (i = r ∧ a.val = 3*d)))) ∨
        (∃ i : Fin d, (b.val = 3*i.val ∧ a.val = 3*i.val+1) ∨
          (a.val = 3*i.val+2 ∧ ((i ≠ r ∧ b.val = 3*i.val+1) ∨ (i = r ∧ b.val = 3*d))))
      then 2 else
      if (∃ i j : Fin d, arc i j ∧ a.val = 3*i.val+2 ∧ b.val = 3*j.val) ∨
          (∃ i j : Fin d, arc i j ∧ b.val = 3*i.val+2 ∧ a.val = 3*j.val) then 1 else 0) := by
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have hEE : (if s(lE d, lE d) = s(a,b) then 1 else 0) = 0 := by
    rw [if_neg]; intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
  have hBB : (if s(lB r, lB r) = s(a,b) then 1 else 0) = 0 := by
    rw [if_neg]; intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
  have hsum : ∑ p, (if p = r then 0 else I3 s(a,b) p) + (if s(lC r, lE d) = s(a,b) then 1 else 0) +
      (if s(lA r, lB r) = s(a,b) then 1 else 0) = ∑ p, I4 s(a,b) r p := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r),
      ← Finset.sum_erase_add (Finset.univ) (I4 s(a,b) r) (Finset.mem_univ r)]
    have h1 : ∑ x ∈ Finset.univ.erase r, (if x = r then 0 else I3 s(a,b) x) =
        ∑ x ∈ Finset.univ.erase r, I4 s(a,b) r x := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.ne_of_mem_erase hx
      simp [I4, I3, hx']
    rw [h1]
    simp only [I4, if_true, Sym2.eq_swap (a := lE d)]
    omega
  rw [hEE, hBB]
  rw [show ∑ p, 2 * (if p = r then 0 else I3 s(a,b) p) =
    2 * ∑ p, (if p = r then 0 else I3 s(a,b) p) from (Finset.mul_sum _ _ _).symm]
  by_cases hint : (∃ i : Fin d, (a.val = 3*i.val ∧ b.val = 3*i.val+1) ∨
          (b.val = 3*i.val+2 ∧ ((i ≠ r ∧ a.val = 3*i.val+1) ∨ (i = r ∧ a.val = 3*d)))) ∨
        (∃ i : Fin d, (b.val = 3*i.val ∧ a.val = 3*i.val+1) ∨
          (a.val = 3*i.val+2 ∧ ((i ≠ r ∧ b.val = 3*i.val+1) ∨ (i = r ∧ b.val = 3*d))))
  · rw [if_pos hint]
    obtain ⟨i, hi⟩ : ∃ i : Fin d, ((a.val = 3*i.val ∧ b.val = 3*i.val+1) ∨
          (b.val = 3*i.val+2 ∧ ((i.val ≠ r.val ∧ a.val = 3*i.val+1) ∨ (i.val = r.val ∧ a.val = 3*d)))) ∨
        ((b.val = 3*i.val ∧ a.val = 3*i.val+1) ∨
          (a.val = 3*i.val+2 ∧ ((i.val ≠ r.val ∧ b.val = 3*i.val+1) ∨ (i.val = r.val ∧ b.val = 3*d)))) := by
      rcases hint with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine ⟨i, Or.inl ?_⟩; simpa only [Fin.ext_iff, ne_eq] using hi
      · refine ⟨i, Or.inr ?_⟩; simpa only [Fin.ext_iff, ne_eq] using hi
    have hi1 := i.isLt
    have hr1 := r.isLt
    have hI : ∑ p, I4 s(a,b) r p = 1 := by
      rw [Finset.sum_eq_single i]
      · simp only [I4, Sym2.eq_iff, Fin.ext_iff, lA, lB, lC, lE]
        split_ifs <;> omega
      · intro p _ hp
        have hp' : p.val ≠ i.val := fun h => hp (Fin.ext h)
        have := p.isLt
        simp only [I4, Sym2.eq_iff, Fin.ext_iff, lA, lB, lC, lE]
        split_ifs <;> omega
      · intro h; exact absurd (Finset.mem_univ _) h
    have hE : ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2),
        (if s(lC pq.1, lA pq.2) = s(a,b) then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro pq _
      have := pq.1.isLt
      have := pq.2.isLt
      simp only [Sym2.eq_iff, Fin.ext_iff, lA, lC]
      split_ifs <;> omega
    omega
  · rw [if_neg hint]
    have hI : ∑ p, I4 s(a,b) r p = 0 := by
      apply Finset.sum_eq_zero
      intro p _
      by_contra hne
      apply hint
      simp only [I4] at hne
      by_cases h1 : s(lA p, lB p) = s(a,b)
      · rw [Sym2.eq_iff] at h1; simp only [lA, lB, Fin.ext_iff] at h1
        rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨p, Or.inl ⟨h1.symm, h2.symm⟩⟩
        · exact Or.inr ⟨p, Or.inl ⟨h1.symm, h2.symm⟩⟩
      · by_cases hpr : p = r
        · by_cases h2 : s(lE d, lC p) = s(a,b)
          · rw [Sym2.eq_iff] at h2; simp only [lE, lC, Fin.ext_iff] at h2
            rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact Or.inl ⟨p, Or.inr ⟨h3.symm, Or.inr ⟨hpr, h2.symm⟩⟩⟩
            · exact Or.inr ⟨p, Or.inr ⟨h3.symm, Or.inr ⟨hpr, h2.symm⟩⟩⟩
          · rw [if_neg h1, if_pos hpr, if_neg h2] at hne; exact absurd rfl hne
        · by_cases h2 : s(lB p, lC p) = s(a,b)
          · rw [Sym2.eq_iff] at h2; simp only [lB, lC, Fin.ext_iff] at h2
            rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact Or.inl ⟨p, Or.inr ⟨h3.symm, Or.inl ⟨hpr, h2.symm⟩⟩⟩
            · exact Or.inr ⟨p, Or.inr ⟨h3.symm, Or.inl ⟨hpr, h2.symm⟩⟩⟩
          · rw [if_neg h1, if_neg hpr, if_neg h2] at hne; exact absurd rfl hne
    by_cases hext : (∃ i j : Fin d, arc i j ∧ a.val = 3*i.val+2 ∧ b.val = 3*j.val) ∨
          (∃ i j : Fin d, arc i j ∧ b.val = 3*i.val+2 ∧ a.val = 3*j.val)
    · rw [if_pos hext]
      have hE : ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2),
          (if s(lC pq.1, lA pq.2) = s(a,b) then 1 else 0) = 1 := by
        obtain ⟨p, q, hpq, h1, h2⟩ : ∃ p q : Fin d, arc p q ∧
            ((a.val = 3*p.val+2 ∧ b.val = 3*q.val) ∨ (b.val = 3*p.val+2 ∧ a.val = 3*q.val)) ∧ True := by
          rcases hext with ⟨p, q, h, h1, h2⟩ | ⟨p, q, h, h1, h2⟩
          · exact ⟨p, q, h, Or.inl ⟨h1, h2⟩, trivial⟩
          · exact ⟨p, q, h, Or.inr ⟨h1, h2⟩, trivial⟩
        rw [Finset.sum_eq_single (p, q)]
        · simp only [Sym2.eq_iff, Fin.ext_iff, lA, lC]
          split_ifs <;> omega
        · intro pq _ hne
          have hne' : pq.1.val ≠ p.val ∨ pq.2.val ≠ q.val := by
            by_contra hc
            push_neg at hc
            exact hne (Prod.ext (Fin.ext hc.1) (Fin.ext hc.2))
          simp only [Sym2.eq_iff, Fin.ext_iff, lA, lC]
          split_ifs <;> omega
        · intro h; exact absurd (by simp [hpq]) h
      omega
    · rw [if_neg hext]
      have hE : ∑ pq ∈ Finset.univ.filter (fun pq : Fin d × Fin d => arc pq.1 pq.2),
          (if s(lC pq.1, lA pq.2) = s(a,b) then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro pq hpq
        have harc : arc pq.1 pq.2 := (Finset.mem_filter.1 hpq).2
        by_contra hne
        apply hext
        simp only [Sym2.eq_iff, Fin.ext_iff, lA, lC] at hne
        split_ifs at hne with hc
        · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨pq.1, pq.2, harc, by omega, by omega⟩
          · exact Or.inr ⟨pq.1, pq.2, harc, by omega, by omega⟩
        · exact absurd rfl hne
      omega

theorem layout_word (d : ℕ) (root : Fin d) (arc : Fin d → Fin d → Prop)
    (hconn : ∀ i j, Relation.ReflTransGen arc i j)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
      (Finset.univ.filter (fun j => arc j i)).card = 2) :
    ∃ word : Fin (2*(3*d+1)) → Fin (3*d+1),
      (∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) ∧
      ∀ a b : Fin (3*d+1), a ≠ b →
        (Finset.univ.filter (fun x : Fin (2*(3*d+1)) => ∃ y : Fin (2*(3*d+1)),
          y.val = (x.val+1) % (2*(3*d+1)) ∧
          ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card =
        (if (∃ i : Fin d, (a.val = 3*i.val ∧ b.val = 3*i.val+1) ∨
            (b.val = 3*i.val+2 ∧ ((i ≠ root ∧ a.val = 3*i.val+1) ∨ (i = root ∧ a.val = 3*d)))) ∨
          (∃ i : Fin d, (b.val = 3*i.val ∧ a.val = 3*i.val+1) ∨
            (a.val = 3*i.val+2 ∧ ((i ≠ root ∧ b.val = 3*i.val+1) ∨ (i = root ∧ b.val = 3*d))))
        then 2 else
        if (∃ i j : Fin d, arc i j ∧ a.val = 3*i.val+2 ∧ b.val = 3*j.val) ∨
            (∃ i j : Fin d, arc i j ∧ b.val = 3*i.val+2 ∧ a.val = 3*j.val) then 1 else 0) := by
  obtain ⟨u, hu0, hper, harc, hinj⟩ := circuit d root arc hconn hdeg
  have hcard := arccard arc hdeg
  obtain ⟨k, hk0, hkN, huk, hne⟩ := rootvisit arc u root hdeg harc hinj hu0
  have huN : u (2*d) = root := by have := hper 0; rw [zero_add] at this; rw [this, hu0]
  obtain ⟨hF1, hF2⟩ := FL_ch u root k hu0 (fun i h1 h2 => hne i h1 (by omega) (by omega)) k hk0 le_rfl
  obtain ⟨hG1, hG2⟩ := GL_ch u root (2*d) k huN (fun i h1 h2 => hne i (by omega) h2 (by omega))
    (2*d-k) (by omega) le_rfl
  rw [huk] at hF1
  rw [show 2*d - (2*d - k) = k by omega, huk] at hG1
  have hch := Ch_append _ _ _ _ _ hF1 hG1
  set P := (List.range k).flatMap (pF u root) ++
    (List.range (2*d-k)).flatMap (fun t => pG u root (2*d - t)) with hP
  have hlen : P.length = 2*(3*d+1) := by rw [hP, List.length_append, hF2, hG2]; omega
  have hPpos : 0 < P.length := by omega
  refine ⟨fun x => (P[x.val]'(by have := x.2; omega)).1, ?_, ?_⟩
  · intro a
    have h1 := card_filter_get' (fun pr : Fin (3*d+1) × Fin (3*d+1) => pr.1 = a) P _ hlen
    rw [h1, hP, List.countP_append, countP_flatMap_range, countP_flatMap_range]
    rw [sumsplit u root (2*d) k hk0 hkN hu0 huN huk hne
      (fun i => (pF u root i).countP (fun pr => decide (pr.1 = a)))
      (fun i => (pG u root i).countP (fun pr => decide (pr.1 = a)))
      (lab a) (fun _ => 0) _ _ (fun i _ => cntF2 u root a i) (fun i _ _ => cntG2 u root a i)]
    simp only [Finset.sum_const_zero, add_zero]
    have h2 := arcsum arc u hcard harc hinj (fun p _ => if p = root then 0 else lab a p)
    rw [h2, outsum arc hdeg (fun p => if p = root then 0 else lab a p)]
    exact ev2 a root
  · intro a b hab
    have hidx : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length), i = j → P[i] = P[j] := by
      intro i j hi hj h; subst h; rfl
    rw [Finset.filter_congr (q := fun x : Fin (2*(3*d+1)) =>
      s((P[x.val]'(by have := x.2; omega)).1, (P[x.val]'(by have := x.2; omega)).2) = s(a,b)) ?_]
    · have h1 := card_filter_get' (fun pr : Fin (3*d+1) × Fin (3*d+1) => s(pr.1, pr.2) = s(a,b))
        P _ hlen
      rw [h1, hP, List.countP_append, countP_flatMap_range, countP_flatMap_range]
      rw [sumsplit u root (2*d) k hk0 hkN hu0 huN huk hne
        (fun i => (pF u root i).countP (fun pr => decide (s(pr.1, pr.2) = s(a,b))))
        (fun i => (pG u root i).countP (fun pr => decide (s(pr.1, pr.2) = s(a,b))))
        (I3 s(a,b)) (bt s(a,b) u) _ _ (fun i _ => cntF3 u root s(a,b) i)
        (fun i hi _ => cntG3 u root s(a,b) i (by omega))]
      have h2 := arcsum arc u hcard harc hinj (fun p _ => if p = root then 0 else I3 s(a,b) p)
      have h3 := arcsum arc u hcard harc hinj
        (fun p q => if s(lC p, lA q) = s(a,b) then 1 else 0)
      rw [h2, outsum arc hdeg (fun p => if p = root then 0 else I3 s(a,b) p)]
      rw [show ∑ i ∈ Finset.range (2*d), bt s(a,b) u i =
        ∑ i ∈ Finset.range (2*d), (fun p q => if s(lC p, lA q) = s(a,b) then 1 else 0)
          (u i) (u (i+1)) from rfl, h3]
      exact ev3 arc root a b hab
    · intro x _
      have hx := x.2
      have hcyc := Ch_cyc P _ hch hPpos x.val (by omega)
      rw [Sym2.eq_iff]
      constructor
      · rintro ⟨y, hy, h⟩
        simp only at h
        have e : (P[y.val]'(by have := y.2; omega)).1 = (P[x.val]'(by omega)).2 := by
          rw [hcyc, hidx y.val ((x.val+1) % P.length) _ _ (by rw [hy, hlen])]
        rw [e] at h; exact h
      · intro h
        refine ⟨⟨(x.val+1) % (2*(3*d+1)), Nat.mod_lt _ (by omega)⟩, rfl, ?_⟩
        have e : (P[(x.val+1) % (2*(3*d+1))]'(by
            have := Nat.mod_lt (x.val+1) (show 0 < 2*(3*d+1) by omega); omega)).1 =
            (P[x.val]'(by omega)).2 := by
          rw [hcyc, hidx ((x.val+1) % (2*(3*d+1))) ((x.val+1) % P.length) _ _ (by rw [hlen])]
        simp only
        rw [e]; exact h

end L

end PEqualNP.Outside.L_lib_1922

theorem PEqualNP.Outside.L_lib_1922 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (d : Nat) (root : Fin d) (arc : Fin d → Fin d → Prop),
  (∀ i, ¬ arc i i) → (∀ i j, Relation.ReflTransGen arc i j) →
  (∀ i, (Finset.univ.filter (fun j => arc i j)).card = 2 ∧
    (Finset.univ.filter (fun j => arc j i)).card = 2) →
  let m := 3*d+1
  let n := 2*m
  let h := m+1
  let internal := fun a b : Nat => ∃ i : Fin d,
    (a = 3*i.val ∧ b = 3*i.val+1) ∨
    (b = 3*i.val+2 ∧ ((i ≠ root ∧ a = 3*i.val+1) ∨ (i = root ∧ a = 3*d)))
  let outlinks := fun a b : Nat => ∃ i j : Fin d,
    arc i j ∧ a = 3*i.val+2 ∧ b = 3*j.val
  let follows := fun x y : Fin n => y.val = (x.val+1) % n
  let layout := fun word : Fin n → Fin m =>
    (∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) ∧
    ∀ a b : Fin m, a ≠ b →
      (Finset.univ.filter (fun x => ∃ y, follows x y ∧
        ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card =
      (if internal a.val b.val ∨ internal b.val a.val then 2 else
        if outlinks a.val b.val ∨ outlinks b.val a.val then 1 else 0)
  let tours := (Finset.univ.filter (fun σ : Equiv.Perm (Fin d) =>
    (∀ i : Fin d, i.val = 0 → σ i = root) ∧
    ∀ i j : Fin d, j.val = (i.val+1) % d → arc (σ i) (σ j))).card
  (∃ word, layout word) ∧ ∀ word, layout word →
    let Col := Finset (Fin n)
    let good := fun π : Equiv.Perm (Fin n) => ∀ i, word (π i) = word i
    let works := fun P : Fin h → Col =>
      (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
      ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
        let A := U.image (fun i => π i)
        let B := U.image (fun i => ρ i)
        A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
          (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
    (Finset.univ.filter works).card = h.factorial * 2^(2*d+2) * tours) := by
  intro d root arc hloop hconn hdeg m n h internal outlinks follows layout tours
  refine ⟨?_, ?_⟩
  · obtain ⟨word, h1, h2⟩ := PEqualNP.Outside.L_lib_1922.layout_word d root arc hconn hdeg
    refine ⟨word, ?_, ?_⟩
    · intro a; convert h1 a
    · intro a b hab
      convert h2 a b hab
  · classical
    intro word hl
    obtain ⟨hw0, hlay0⟩ := hl
    have hw : ∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2 := by
      intro a; convert hw0 a
    have hlay : ∀ a b : Fin (3*d+1), a ≠ b →
        (Finset.univ.filter (fun x : Fin (2*(3*d+1)) => ∃ y : Fin (2*(3*d+1)),
          y.val = (x.val+1) % (2*(3*d+1)) ∧
          ((word x = a ∧ word y = b) ∨ (word x = b ∧ word y = a)))).card =
        (if PEqualNP.Outside.L_lib_1922.Intl root a.val b.val ∨
            PEqualNP.Outside.L_lib_1922.Intl root b.val a.val then 2 else
          if PEqualNP.Outside.L_lib_1922.Extl arc a.val b.val ∨
            PEqualNP.Outside.L_lib_1922.Extl arc b.val a.val then 1 else 0) := by
      intro a b hab
      convert hlay0 a b hab
      all_goals exact Iff.rfl
    have key := PEqualNP.Outside.L_lib_1922.count_main root arc word hw hlay
    intro Col good works
    convert key
