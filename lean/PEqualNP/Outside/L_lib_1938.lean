import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1938

open scoped Classical
open Finset

noncomputable section

private def difference {α : Type*} (A B : Finset α) : Finset α :=
  (A \ B) ∪ (B \ A)

private lemma mem_difference {α : Type*} {A B : Finset α} {x : α} :
    x ∈ difference A B ↔ (x ∈ A ↔ x ∈ B) → False := by
  unfold difference
  simp only [mem_union, mem_sdiff]
  tauto

private lemma difference_parity {α : Type*} (A B C : Finset α) :
    (A ∩ C).card % 2 ≠ (B ∩ C).card % 2 ↔
      (difference A B ∩ C).card % 2 = 1 := by
  have e : difference A B ∩ C = difference (A ∩ C) (B ∩ C) := by
    ext x
    simp only [mem_inter, mem_difference]
    tauto
  rw [e]
  generalize A ∩ C = a
  generalize B ∩ C = b
  have ha : (a \ b).card + (a ∩ b).card = a.card := card_sdiff_add_card_inter a b
  have hb : (b \ a).card + (a ∩ b).card = b.card := by
    rw [inter_comm]
    exact card_sdiff_add_card_inter b a
  have hd : Disjoint (a \ b) (b \ a) := by
    rw [Finset.disjoint_left]
    simp only [mem_sdiff]
    tauto
  rw [difference, card_union_of_disjoint hd]
  omega

private lemma inter_pair_parity {α : Type*} (D : Finset α) {x y : α} (hne : x ≠ y) :
    (D ∩ {x,y}).card % 2 = 1 ↔ (x ∈ D ↔ y ∈ D) → False := by
  by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
  · have e : D ∩ {x,y} = {x,y} := by ext z; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    simp [e, card_pair hne, hx, hy]
  · have e : D ∩ {x,y} = {x} := by ext z; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    simp [e, hx, hy]
  · have e : D ∩ {x,y} = {y} := by ext z; simp only [mem_inter, mem_insert, mem_singleton]; aesop
    simp [e, hx, hy]
  · have e : D ∩ {x,y} = ∅ := by ext z; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty]; aesop
    simp [e, hx, hy]

private lemma inter_singleton_parity {α : Type*} (D : Finset α) (x : α) :
    (D ∩ {x}).card % 2 = 1 ↔ x ∈ D := by
  by_cases hx : x ∈ D
  · have e : D ∩ {x} = {x} := by ext z; simp only [mem_inter, mem_singleton]; aesop
    simp [e, hx]
  · have e : D ∩ {x} = ∅ := by ext z; simp only [mem_inter, mem_singleton, notMem_empty]; aesop
    simp [e, hx]

private lemma fiber_pair {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (x : α) :
    ∃ y, y ≠ x ∧ ∀ z, word z = word x ↔ z = x ∨ z = y := by
  let F := univ.filter (fun z => word z = word x)
  have hx : x ∈ F := by simp [F]
  have hc : (F.erase x).card = 1 := by rw [card_erase_of_mem hx, hw] 
  obtain ⟨y, hy⟩ := card_eq_one.mp hc
  have hmem : y ∈ F.erase x := by rw [hy]; simp
  refine ⟨y, (mem_erase.mp hmem).1, fun z => ?_⟩
  have hF : F = {x,y} := by rw [← insert_erase hx, hy]
  have hz : z ∈ F ↔ word z = word x := by simp [F]
  rw [← hz, hF]
  simp

private noncomputable def mate {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) : α → α :=
  fun x => (fiber_pair word hw x).choose

private lemma mate_spec {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (x : α) :
    mate word hw x ≠ x ∧ ∀ z, word z = word x ↔ z = x ∨ z = mate word hw x :=
  (fiber_pair word hw x).choose_spec

private lemma mate_word {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) (x : α) :
    word (mate word hw x) = word x :=
  ((mate_spec word hw x).2 _).2 (Or.inr rfl)

private lemma mate_invol {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2) :
    Function.Involutive (mate word hw) := by
  intro x
  exact (or_iff_right fun e => (mate_spec word hw x).1 e.symm).mp
    (((mate_spec word hw (mate word hw x)).2 x).mp (mate_word word hw x).symm) |>.symm

private lemma inter_image {α β : Type*} (word : α → β) (a : β) [Fintype α]
    (U : Finset α) (p : Equiv.Perm α) (hp : ∀ x, word (p x) = word x) :
    U.image p ∩ (univ.filter (fun x => word x = a)) =
      (U ∩ univ.filter (fun x => word x = a)).image p := by
  ext x
  simp only [mem_image, mem_inter, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    exact ⟨y, ⟨hy, (hp y).symm.trans hx⟩, rfl⟩
  · rintro ⟨y, ⟨hy, ha⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, (hp y).trans ha⟩

private lemma agreement_on_fiber {α β : Type*} [Fintype α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (U : Finset α) (p q : Equiv.Perm α)
    (hp : ∀ x, word (p x) = word x) (hq : ∀ x, word (q x) = word x)
    {x y : α} (hxy : word x = word y) :
    x ∈ difference (U.image p) (U.image q) ↔ y ∈ difference (U.image p) (U.image q) := by
  by_cases e : x = y
  · rw [e]
  have hf : (univ.filter (fun z => word z = word x)) = {x,y} := by
    have hy := ((mate_spec word hw x).2 y).mp hxy.symm
    rcases hy with hy | hy
    · exact (e hy.symm).elim
    subst y
    ext z
    simpa using (mate_spec word hw x).2 z
  have hc : (U.image p ∩ {x,y}).card = (U.image q ∩ {x,y}).card := by
    rw [← hf, inter_image word _ U p hp, inter_image word _ U q hq,
      card_image_of_injective _ p.injective, card_image_of_injective _ q.injective]
  by_contra hn
  have hd := (inter_pair_parity _ e).2 (fun he => hn he)
  exact (difference_parity _ _ _).2 hd (congrArg (fun k : Nat => k % 2) hc)




private def readsOnce {α ι : Type*} [Fintype ι] (P : ι → Finset α) : Prop :=
  ∀ x, (univ.filter (fun j => x ∈ P j)).card ≤ 1

private lemma once_iff {α ι : Type*} [Fintype ι] (P : ι → Finset α) :
    readsOnce P ↔ ∀ x i j, x ∈ P i → x ∈ P j → i = j := by
  simp [readsOnce, Finset.card_le_one]
  tauto

private def separates {α β ι : Type*} [Fintype ι] (word : α → β)
    (P : ι → Finset α) : Prop :=
  ∀ (U : Finset α) (p q : Equiv.Perm α),
    (∀ x, word (p x) = word x) → (∀ x, word (q x) = word x) →
    U.image p ≠ U.image q → 2 ≤ (univ.filter (fun j =>
      (U.image p ∩ P j).card % 2 ≠ (U.image q ∩ P j).card % 2)).card

private def marks {α ι : Type*} [Fintype α] (P : ι → Finset α) : Finset α :=
  univ.filter fun x => ∃ j, P j = {x}

private lemma mem_marks {α ι : Type*} [Fintype α] (P : ι → Finset α) (x : α) :
    x ∈ marks P ↔ ∃ j, P j = {x} := by simp [marks]

private def links {α β ι : Type*} (word : α → β) (P : ι → Finset α) (x y : α) : Prop :=
  word x = word y ∨ ∃ j, x ∈ P j ∧ y ∈ P j

private def accessible {α β ι : Type*} [Fintype α] (word : α → β)
    (P : ι → Finset α) (x : α) : Prop :=
  ∃ a ∈ marks P, Relation.ReflTransGen (links word P) a x

private lemma accessible_step {α β ι : Type*} [Fintype α] (word : α → β)
    (P : ι → Finset α) {x y : α} (e : links word P x y) :
    accessible word P x ↔ accessible word P y := by
  have es : links word P y x := by
    rcases e with h | ⟨j, hx, hy⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨j, hy, hx⟩
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, h.tail e⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, ha, h.tail es⟩

private lemma separates_cover {α β ι : Type*} [Fintype α] [Fintype ι]
    (word : α → β) (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (P : ι → Finset α) (hs : separates word P) (ho : readsOnce P) :
    ∀ x, ∃ j, x ∈ P j := by
  intro x
  by_contra! hx
  obtain ⟨y, hy, hword⟩ := fiber_pair word hw x
  have he : word y = word x := (hword y).2 (Or.inr rfl)
  have hgood : ∀ z, word (Equiv.swap x y z) = word z := by
    intro z
    by_cases hz : z = x
    · subst z
      simpa using he
    by_cases hz' : z = y
    · subst z
      simpa using he.symm
    rw [Equiv.swap_apply_of_ne_of_ne hz hz']
  have h := hs {x} (Equiv.refl _) (Equiv.swap x y) (fun _ => rfl) hgood
  simp only [image_singleton, Equiv.refl_apply, Equiv.swap_apply_left] at h
  have hh := h (by simpa using hy.symm)
  have hsub : (univ.filter (fun j => (({x} : Finset α) ∩ P j).card % 2 ≠
        (({y} : Finset α) ∩ P j).card % 2)) ⊆ univ.filter (fun j => y ∈ P j) := by
    intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    by_contra hyj
    have h₁ : ({x} : Finset α) ∩ P j = ∅ := by simp [singleton_inter_of_notMem (hx j)]
    have h₂ : ({y} : Finset α) ∩ P j = ∅ := by simp [singleton_inter_of_notMem hyj]
    exact hj.2 (by rw [h₁, h₂])
  have := (card_le_card hsub).trans (ho y)
  omega

private lemma card_parity_on_parts {α ι : Type*} [Fintype ι] (P : ι → Finset α)
    (ho : readsOnce P) (hc : ∀ x, ∃ j, x ∈ P j) (D : Finset α) :
    D.card % 2 = (univ.filter fun j => (D ∩ P j).card % 2 = 1).card % 2 := by
  have hdis : ((univ : Finset ι) : Set ι).PairwiseDisjoint (fun j => D ∩ P j) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hi hj
    exact hij ((once_iff P).1 ho x i j (mem_inter.mp hi).2 (mem_inter.mp hj).2)
  have he : (univ.biUnion fun j => D ∩ P j) = D := by
    ext x
    simp only [mem_biUnion, mem_univ, mem_inter, true_and]
    constructor
    · rintro ⟨j, hx, hj⟩
      exact hx
    · intro hx
      obtain ⟨j, hj⟩ := hc x
      exact ⟨j, hx, hj⟩
  have hsum (t : Finset ι) : (∑ j ∈ t, (D ∩ P j).card) % 2 =
      (t.filter fun j => (D ∩ P j).card % 2 = 1).card % 2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [sum_insert hj]
      by_cases hp : (D ∩ P j).card % 2 = 1
      · rw [filter_insert, if_pos hp, card_insert_of_notMem (by simp [hj])]
        omega
      · rw [filter_insert, if_neg hp]
        omega
  calc
    D.card % 2 = (∑ j, (D ∩ P j).card) % 2 := by rw [← card_biUnion hdis, he]
    _ = _ := hsum univ

private lemma separates_iff_accessible {α β ι : Type*} [Fintype α] [Fintype ι]
    [LinearOrder α] (word : α → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (P : ι → Finset α) (ho : readsOnce P) (hc : ∀ x, ∃ j, x ∈ P j)
    (hsmall : ∀ j, (P j).card ≤ 2) :
    separates word P ↔ ∀ x, accessible word P x := by
  letI : DecidableEq α := fun a b => Classical.propDecidable (a = b)
  constructor
  · intro hs x
    by_contra hx
    let f := mate word hw
    have hfi : Function.Involutive f := mate_invol word hw
    have hfn (z : α) : f z ≠ z := (mate_spec word hw z).1
    have hfw (z : α) : word (f z) = word z := mate_word word hw z
    have hR (z : α) : accessible word P (f z) ↔ accessible word P z :=
      accessible_step word P (Or.inl (hfw z))
    let U := univ.filter fun z => ¬ accessible word P z ∧ z < f z
    let p : Equiv.Perm α := hfi.toPerm f
    have hA (z : α) : z ∈ U.image (Equiv.refl α) ↔
        ¬ accessible word P z ∧ z < f z := by simp [U]
    have hB (z : α) : z ∈ U.image p ↔ ¬ accessible word P z ∧ f z < z := by
      simp only [mem_image, U, mem_filter, mem_univ, true_and]
      change (∃ y, (¬ accessible word P y ∧ y < f y) ∧ f y = z) ↔ _
      constructor
      · rintro ⟨y, ⟨hy, hlt⟩, rfl⟩
        exact ⟨fun hz => hy ((hR y).1 hz), by simpa only [hfi y] using hlt⟩
      · rintro ⟨hz, hlt⟩
        exact ⟨f z, ⟨fun hy => hz ((hR z).1 hy), by simpa only [hfi z] using hlt⟩, hfi z⟩
    have hD (z : α) : z ∈ difference (U.image (Equiv.refl α)) (U.image p) ↔
        ¬ accessible word P z := by
      rw [mem_difference, hA, hB]
      have := lt_or_gt_of_ne (hfn z)
      have hn := lt_asymm (a := f z) (b := z)
      tauto
    have hne : U.image (Equiv.refl α) ≠ U.image p := by
      intro e
      exact (mem_difference.mp ((hD x).2 hx)) (e ▸ Iff.rfl)
    have h := hs U (Equiv.refl α) p (fun _ => rfl) hfw hne
    have hempty : (univ.filter (fun j =>
        (U.image (Equiv.refl α) ∩ P j).card % 2 ≠ (U.image p ∩ P j).card % 2)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hp := (difference_parity _ _ _).1 (mem_filter.mp hj).2
      have hcj := hsmall j
      rcases Nat.eq_zero_or_pos (P j).card with hzero | hpos
      · rw [card_eq_zero.mp hzero, inter_empty] at hp
        simp at hp
      by_cases hone : (P j).card = 1
      · obtain ⟨z, hz⟩ := card_eq_one.mp hone
        rw [hz, inter_singleton_parity, hD] at hp
        exact hp ⟨z, (mem_marks P z).mpr ⟨j, hz⟩, .refl⟩
      · obtain ⟨z, t, hzt, he⟩ := card_eq_two.mp (show (P j).card = 2 by omega)
        rw [he, inter_pair_parity _ hzt, hD, hD] at hp
        exact hp (not_congr (accessible_step word P (Or.inr ⟨j, by simp [he], by simp [he]⟩)))
    rw [hempty, card_empty] at h
    omega
  · intro hreach U p q hp hq hne
    let A := U.image p
    let B := U.image q
    let D := difference A B
    have hfilter : (univ.filter fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2) =
        (univ.filter fun j => (D ∩ P j).card % 2 = 1) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, D, difference_parity]
    change 2 ≤ (univ.filter fun j => (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2).card
    rw [hfilter]
    have heven : D.card % 2 = 0 := by
      have hcA : A.card = U.card := card_image_of_injective _ p.injective
      have hcB : B.card = U.card := card_image_of_injective _ q.injective
      have h := difference_parity A B (univ : Finset α)
      simp only [inter_univ] at h
      apply Nat.mod_two_eq_zero_or_one _ |>.resolve_right
      intro he
      exact h.mpr he (by rw [hcA, hcB])
    have he := (card_parity_on_parts P ho hc D).symm.trans heven
    suffices hn : (univ.filter fun j => (D ∩ P j).card % 2 = 1).Nonempty by
      have := card_pos.mpr hn
      omega
    by_contra hnone
    have hno (j : ι) : (D ∩ P j).card % 2 ≠ 1 := by
      intro hj
      exact hnone ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have hstep (x y : α) (h : links word P x y) : x ∈ D ↔ y ∈ D := by
      rcases h with h | ⟨j, hx, hy⟩
      · exact agreement_on_fiber word hw U p q hp hq h
      by_cases e : x = y
      · rw [e]
      have hsub : ({x,y} : Finset α) ⊆ P j := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hEq := eq_of_subset_of_card_le hsub (by simpa [card_pair e] using hsmall j)
      by_contra hn
      exact hno j (by rw [← hEq, inter_pair_parity _ e]; exact hn)
    have hpath (a x : α) (path : Relation.ReflTransGen (links word P) a x) :
        a ∈ D ↔ x ∈ D := by
      induction path with
      | refl => rfl
      | tail _ h ih => exact ih.trans (hstep _ _ h)
    apply hne
    ext x
    apply Classical.byContradiction
    intro hx
    have hxD : x ∈ D := mem_difference.mpr hx
    obtain ⟨a, ha, path⟩ := hreach x
    obtain ⟨j, hj⟩ := (mem_marks P a).mp ha
    exact hno j (by rw [hj, inter_singleton_parity]; exact (hpath a x path).mpr hxD)


private def next {n : Nat} (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

private def prev {n : Nat} (x : Fin n) : Fin n :=
  ⟨if x.val = 0 then n - 1 else x.val - 1, by split <;> omega⟩

private lemma next_val {n : Nat} (x : Fin n) :
    (next x).val = if x.val + 1 < n then x.val + 1 else 0 := by
  change (x.val + 1) % n = _
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · have e : x.val + 1 = n := by omega
    simp [e]

private lemma next_prev {n : Nat} (x : Fin n) : next (prev x) = x := by
  apply Fin.ext
  rw [next_val]
  change (if (if x.val = 0 then n - 1 else x.val - 1) + 1 < n then
      (if x.val = 0 then n - 1 else x.val - 1) + 1 else 0) = _
  split <;> split at * <;> omega

private lemma prev_next {n : Nat} (x : Fin n) : prev (next x) = x := by
  apply Fin.ext
  change (if (next x).val = 0 then n - 1 else (next x).val - 1) = _
  rw [next_val]
  split <;> split at * <;> omega

private lemma next_ne {n : Nat} (hn : 2 ≤ n) (x : Fin n) : next x ≠ x := by
  intro e
  have hh := congrArg Fin.val e
  rw [next_val] at hh
  split at hh <;> omega

private def cycGap {n : Nat} (a x : Fin n) : Nat := (x.val + n - a.val) % n

private lemma cycGap_val {n : Nat} (a x : Fin n) :
    cycGap a x = if a.val ≤ x.val then x.val - a.val else x.val + n - a.val := by
  unfold cycGap
  split
  · have e : x.val + n - a.val = (x.val - a.val) + n := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycGap_zero {n : Nat} (a x : Fin n) : cycGap a x = 0 ↔ a = x := by
  rw [cycGap_val]
  constructor
  · intro h
    apply Fin.ext
    split at h <;> omega
  · rintro rfl
    simp

private lemma cycGap_prev {n : Nat} (a x : Fin n) (e : a ≠ x) :
    cycGap a (prev x) + 1 = cycGap a x := by
  rw [cycGap_val, cycGap_val]
  have hne : a.val ≠ x.val := fun h => e (Fin.ext h)
  change (if a.val ≤ (if x.val = 0 then n - 1 else x.val - 1) then
      (if x.val = 0 then n - 1 else x.val - 1) - a.val else
      (if x.val = 0 then n - 1 else x.val - 1) + n - a.val) + 1 =
      if a.val ≤ x.val then x.val - a.val else x.val + n - a.val
  by_cases hz : x.val = 0 <;> simp only [hz, if_true, if_false] <;>
    split <;> split <;> omega

private def spacing {n : Nat} (S : Finset (Fin n)) (hs : S.Nonempty) (x : Fin n) : Nat :=
  (S.image fun a => cycGap a x).min' (hs.image _)

private lemma spacing_spec {n : Nat} (S : Finset (Fin n)) (hs : S.Nonempty) (x : Fin n) :
    (∃ a ∈ S, cycGap a x = spacing S hs x) ∧
      ∀ b ∈ S, spacing S hs x ≤ cycGap b x := by
  refine ⟨?_, fun b hb => min'_le _ _ (mem_image_of_mem _ hb)⟩
  exact mem_image.mp (min'_mem _ _)

private lemma spacing_zero {n : Nat} {S : Finset (Fin n)} (hs : S.Nonempty) (x : Fin n) :
    spacing S hs x = 0 ↔ x ∈ S := by
  obtain ⟨⟨a, ha, e⟩, hb⟩ := spacing_spec S hs x
  constructor
  · intro h
    rwa [(cycGap_zero a x).mp (e.trans h)] at ha
  · intro h
    have hh := hb x h
    rw [(cycGap_zero x x).2 rfl] at hh
    omega

private lemma spacing_prev {n : Nat} {S : Finset (Fin n)} (hs : S.Nonempty)
    {x : Fin n} (hx : x ∉ S) : spacing S hs (prev x) + 1 = spacing S hs x := by
  obtain ⟨⟨a, ha, ea⟩, hax⟩ := spacing_spec S hs x
  obtain ⟨⟨b, hb, eb⟩, hbp⟩ := spacing_spec S hs (prev x)
  have ha' := cycGap_prev a x (fun e => hx (e ▸ ha))
  have hb' := cycGap_prev b x (fun e => hx (e ▸ hb))
  have := hax b hb
  have := hbp a ha
  omega

private def startsOf {n : Nat} (S : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun x => ∃ a ∈ S, cycGap a x % 2 = 1 ∧ ∀ b ∈ S, cycGap a x ≤ cycGap b x

private lemma mem_starts {n : Nat} {S : Finset (Fin n)} (hs : S.Nonempty) (x : Fin n) :
    x ∈ startsOf S ↔ spacing S hs x % 2 = 1 := by
  obtain ⟨⟨a, ha, ea⟩, hle⟩ := spacing_spec S hs x
  simp only [startsOf, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨b, hb, ho, hm⟩
    have h₁ := hle b hb
    have h₂ := hm a ha
    omega
  · intro ho
    exact ⟨a, ha, ea ▸ ho, fun b hb => ea ▸ hle b hb⟩

private def indices {n : Nat} (S : Finset (Fin n)) : Finset (Fin n) := S ∪ startsOf S

private def part {n : Nat} (S : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  if x ∈ S then {x} else {x, next x}

private def evenGaps {n : Nat} (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ startsOf S, next x ∉ S

private lemma canonical_partition {n : Nat} (hn : 2 ≤ n)
    {S : Finset (Fin n)} (hs : S.Nonempty) (hg : evenGaps S) :
    ∀ x, ∃! i : {i // i ∈ indices S}, x ∈ part S i.val := by
  intro x
  have start_not_mark (i : Fin n) (hi : i ∈ startsOf S) : i ∉ S := by
    intro h
    have h₁ := (mem_starts hs i).mp hi
    rw [(spacing_zero hs i).mpr h] at h₁
    contradiction
  have characterize (i : Fin n) (hi : i ∈ indices S) :
      x ∈ part S i ↔
        (i = x ∧ (x ∈ S ∨ x ∈ startsOf S)) ∨
          (i = prev x ∧ prev x ∈ startsOf S) := by
    rcases mem_union.mp hi with hi' | hi'
    · rw [part, if_pos hi', mem_singleton]
      constructor
      · rintro rfl
        exact Or.inl ⟨rfl, Or.inl hi'⟩
      · rintro (⟨rfl, _⟩ | ⟨e, he⟩)
        · rfl
        · exact (start_not_mark i (e.symm ▸ he) hi').elim
    · rw [part, if_neg (start_not_mark i hi'), mem_insert, mem_singleton]
      constructor
      · rintro (rfl | e)
        · exact Or.inl ⟨rfl, Or.inr hi'⟩
        · have e' : i = prev x := by rw [e, prev_next]
          exact Or.inr ⟨e', e' ▸ hi'⟩
      · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (next_prev x).symm
  have excl : (x ∈ S ∨ x ∈ startsOf S) → prev x ∉ startsOf S := by
    rintro (hx | hx) hp
    · exact hg _ hp (by rwa [next_prev])
    · have he := spacing_prev hs (start_not_mark x hx)
      have hx' := (mem_starts hs x).mp hx
      have hp' := (mem_starts hs _).mp hp
      omega
  by_cases hx : x ∈ S ∨ x ∈ startsOf S
  · refine ⟨⟨x, mem_union.mpr hx⟩, (characterize x (mem_union.mpr hx)).mpr (Or.inl ⟨rfl, hx⟩), ?_⟩
    rintro ⟨j, hj⟩ hjx
    apply Subtype.ext
    rcases (characterize j hj).mp hjx with ⟨e, _⟩ | ⟨_, he⟩
    · exact e
    · exact (excl hx he).elim
  · have hxS : x ∉ S := fun h => hx (Or.inl h)
    have hxs : spacing S hs x % 2 ≠ 1 := fun h => hx (Or.inr ((mem_starts hs x).mpr h))
    have he := spacing_prev hs hxS
    have hp : prev x ∈ startsOf S := (mem_starts hs _).2 (by omega)
    refine ⟨⟨prev x, mem_union.mpr (Or.inr hp)⟩,
      (characterize _ (mem_union.mpr (Or.inr hp))).mpr (Or.inr ⟨rfl, hp⟩), ?_⟩
    rintro ⟨j, hj⟩ hjx
    apply Subtype.ext
    rcases (characterize j hj).mp hjx with ⟨_, he⟩ | ⟨e, _⟩
    · exact (hx he).elim
    · exact e

private def legal {n h : Nat} (P : Fin h → Finset (Fin n)) : Prop :=
  ∀ j, (P j).card ≤ 1 ∨ ∃ x, P j = {x,next x}

private lemma legal_small {n h : Nat} {P : Fin h → Finset (Fin n)}
    (hl : legal P) (j : Fin h) : (P j).card ≤ 2 := by
  rcases hl j with h | ⟨x, hx⟩
  · omega
  · rw [hx]
    exact card_insert_le _ _ |>.trans (by simp)

private lemma forced_parts {n h : Nat} (hn : 2 ≤ n) (P : Fin h → Finset (Fin n))
    (hl : legal P) (ho : readsOnce P) (hc : ∀ x, ∃ j, x ∈ P j)
    (hs : (marks P).Nonempty) :
    ∀ x ∈ startsOf (marks P), ∃ j, P j = {x,next x} := by
  let S := marks P
  let d := spacing S hs
  have main (k : Nat) : ∀ x, d x = k →
      (x ∈ S → ∃ j, P j = {x}) ∧
      (x ∉ S → ∃ j, P j = if k % 2 = 1 then {x,next x} else {prev x,x}) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hk
      refine ⟨fun hx => (mem_marks P x).mp hx, fun hx => ?_⟩
      have e : d (prev x) + 1 = k := (spacing_prev hs hx).trans hk
      have hp := ih (d (prev x)) (by omega) (prev x) rfl
      by_cases odd : k % 2 = 1
      · rw [if_pos odd]
        obtain ⟨j, hj⟩ := hc x
        rcases hl j with hsmall | ⟨a, ha⟩
        · have he := eq_of_subset_of_card_le (singleton_subset_iff.mpr hj) (by simpa)
          exact (hx ((mem_marks P x).mpr ⟨j, he.symm⟩)).elim
        have hj' : a = x ∨ a = prev x := by
          have hmem : x ∈ ({a,next a} : Finset (Fin n)) := ha ▸ hj
          rcases mem_insert.mp hmem with h | h
          · exact Or.inl h.symm
          · rw [mem_singleton] at h
            exact Or.inr (by rw [h, prev_next])
        rcases hj' with rfl | rfl
        · exact ⟨j, ha⟩
        exfalso
        have hjp : prev x ∈ P j := by simp [ha]
        by_cases hm : prev x ∈ S
        · obtain ⟨i, hi⟩ := hp.1 hm
          have hij := (once_iff P).mp ho (prev x) i j (by simp [hi]) hjp
          have he : x = prev x := by simpa [← hij, hi] using hj
          exact hx (he.symm ▸ hm)
        · obtain ⟨i, hi⟩ := hp.2 hm
          rw [if_neg (by omega)] at hi
          have hij := (once_iff P).mp ho (prev x) i j (by simp [hi]) hjp
          have hx' : x ∈ ({prev (prev x), prev x} : Finset (Fin n)) := by
            simpa [← hij, hi] using hj
          simp only [mem_insert, mem_singleton] at hx'
          have e' : d (prev (prev x)) + 1 = d (prev x) := spacing_prev hs hm
          rcases hx' with he | he
          · have eq := congrArg d he
            omega
          · have eq := congrArg d he
            omega
      · rw [if_neg odd]
        have hm : prev x ∉ S := by
          intro hh
          have hzero : d (prev x) = 0 := (spacing_zero hs _).mpr hh
          omega
        obtain ⟨i, hi⟩ := hp.2 hm
        rw [if_pos (by omega), next_prev] at hi
        exact ⟨i, hi⟩
  intro x hx
  have odd : d x % 2 = 1 := (mem_starts hs x).mp hx
  have hnS : x ∉ S := by
    intro h
    have hzero : d x = 0 := (spacing_zero hs x).mpr h
    omega
  simpa only [if_pos odd] using (main (d x) x rfl).2 hnS


private def enumerates {n h : Nat} (S : Finset (Fin n)) (P : Fin h → Finset (Fin n)) : Prop :=
  (∀ j, P j = ∅ ∨ ∃ i : {i // i ∈ indices S}, P j = part S i.val) ∧
    (∀ i : {i // i ∈ indices S}, ∃! j, P j = part S i.val)

private lemma part_self {n : Nat} (S : Finset (Fin n)) (i : Fin n) : i ∈ part S i := by
  by_cases h : i ∈ S <;> simp [part, h]

private lemma part_inj {n : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hs : S.Nonempty) (hg : evenGaps S) :
    Function.Injective (fun i : {i // i ∈ indices S} => part S i.val) := by
  intro i j e
  obtain ⟨k, _, hk⟩ := canonical_partition hn hs hg i.val
  have hj : i.val ∈ part S j.val := by
    rw [← show part S i.val = part S j.val from e]
    exact part_self S i.val
  exact (hk i (part_self S i.val)).trans (hk j hj).symm

private lemma enum_marks {n h : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    {P : Fin h → Finset (Fin n)} (he : enumerates S P) : marks P = S := by
  ext x
  rw [mem_marks]
  constructor
  · rintro ⟨j, hj⟩
    rcases he.1 j with he' | ⟨i, hi⟩
    · rw [hj] at he'
      simp at he'
    rw [hj, part] at hi
    split at hi
    · have e : x = i.val := singleton_injective hi
      rwa [e]
    · have hh := congrArg Finset.card hi
      simp [card_pair (next_ne hn i.val).symm] at hh
  · intro hx
    obtain ⟨j, hj, _⟩ := he.2 ⟨x, mem_union.mpr (Or.inl hx)⟩
    exact ⟨j, by simpa [part, hx] using hj⟩

private lemma enum_schedule {n h : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hs : S.Nonempty) (hg : evenGaps S) {P : Fin h → Finset (Fin n)}
    (he : enumerates S P) : legal P ∧ readsOnce P ∧ ∀ x, ∃ j, x ∈ P j := by
  constructor
  · intro j
    rcases he.1 j with e | ⟨i, e⟩
    · simp [e]
    rw [e, part]
    split
    · simp
    · exact Or.inr ⟨i.val, rfl⟩
  · constructor
    · apply (once_iff P).mpr
      intro x j k hj hk
      rcases he.1 j with e | ⟨i, ei⟩
      · simp [e] at hj
      rcases he.1 k with e | ⟨l, el⟩
      · simp [e] at hk
      obtain ⟨b, _, hb⟩ := canonical_partition hn hs hg x
      have hi : x ∈ part S i.val := by rw [← ei]; exact hj
      have hl : x ∈ part S l.val := by rw [← el]; exact hk
      have e : i = l := (hb i hi).trans (hb l hl).symm
      obtain ⟨r, _, hr⟩ := he.2 i
      exact (hr j ei).trans (hr k (e.symm ▸ el)).symm
    · intro x
      obtain ⟨i, hi, _⟩ := canonical_partition hn hs hg x
      obtain ⟨j, hj, _⟩ := he.2 i
      exact ⟨j, hj.symm ▸ hi⟩

private lemma forced_enumeration {n h : Nat} (hn : 2 ≤ n) (P : Fin h → Finset (Fin n))
    (hl : legal P) (ho : readsOnce P) (hc : ∀ x, ∃ j, x ∈ P j)
    (hs : (marks P).Nonempty) :
    evenGaps (marks P) ∧ enumerates (marks P) P := by
  have hf := forced_parts hn P hl ho hc hs
  have hg : evenGaps (marks P) := by
    intro x hx hy
    obtain ⟨j, hj⟩ := hf x hx
    obtain ⟨k, hk⟩ := (mem_marks P _).mp hy
    have e := (once_iff P).mp ho (next x) j k (by simp [hj]) (by simp [hk])
    have hh := hj.symm.trans (e ▸ hk)
    have hc' := congrArg Finset.card hh
    simp [card_pair (next_ne hn x).symm] at hc'
  refine ⟨hg, ?_⟩
  have hv (i : {i // i ∈ indices (marks P)}) : ∃! j, P j = part (marks P) i.val := by
    have he : ∃ j, P j = part (marks P) i.val := by
      rcases mem_union.mp i.property with hm | ht
      · simpa [part, hm] using (mem_marks P _).mp hm
      · by_cases hm : i.val ∈ marks P
        · simpa [part, hm] using (mem_marks P _).mp hm
        · simpa [part, hm] using hf i.val ht
    obtain ⟨j, hj⟩ := he
    refine ⟨j, hj, fun k hk => (once_iff P).mp ho i.val k j ?_ ?_⟩
    · rw [hk]
      exact part_self _ _
    · rw [hj]
      exact part_self _ _
  refine ⟨fun j => ?_, hv⟩
  by_cases h : (P j).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨i, hi, _⟩ := canonical_partition hn hs hg x
    obtain ⟨k, hk, _⟩ := hv i
    have e := (once_iff P).mp ho x j k hx (hk.symm ▸ hi)
    exact Or.inr ⟨i, e.symm ▸ hk⟩
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

private def cyclicLinks {n : Nat} {β : Type*} (word : Fin n → β) (S : Finset (Fin n))
    (x y : Fin n) : Prop :=
  word x = word y ∨ (x ∈ startsOf S ∧ y = next x) ∨ (y ∈ startsOf S ∧ x = next y)

private def admissible {n : Nat} {β : Type*} (word : Fin n → β) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ evenGaps S ∧
    ∀ x, ∃ a ∈ S, Relation.ReflTransGen (cyclicLinks word S) a x

private lemma enum_reach {n h : Nat} {β : Type*} (word : Fin n → β)
    {S : Finset (Fin n)} {P : Fin h → Finset (Fin n)} (hn : 2 ≤ n)
    (hs : S.Nonempty) (he : enumerates S P) :
    (∀ x, accessible word P x) ↔ ∀ x, ∃ a ∈ S, Relation.ReflTransGen (cyclicLinks word S) a x := by
  have hnm (i : Fin n) (ht : i ∈ startsOf S) : i ∉ S := by
    intro hi
    have hp := (mem_starts hs i).mp ht
    rw [(spacing_zero hs i).mpr hi] at hp
    omega
  have hlinks (x y : Fin n) : links word P x y ↔ cyclicLinks word S x y := by
    constructor
    · rintro (h | ⟨j, hx, hy⟩)
      · exact Or.inl h
      rcases he.1 j with e | ⟨i, e⟩
      · simp [e] at hx
      rw [e, part] at hx hy
      by_cases hi : i.val ∈ S
      · simp only [if_pos hi, mem_singleton] at hx hy
        exact Or.inl (by rw [hx, hy])
      · simp only [if_neg hi] at hx hy
        have hi' := (mem_union.mp i.property).resolve_left hi
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact Or.inl (by rw [hx, hy])
        · exact Or.inr (Or.inl ⟨hx.symm ▸ hi', by rw [hx, hy]⟩)
        · exact Or.inr (Or.inr ⟨hy.symm ▸ hi', by rw [hx, hy]⟩)
        · exact Or.inl (by rw [hx, hy])
    · rintro (h | ⟨hx, rfl⟩ | ⟨hy, rfl⟩)
      · exact Or.inl h
      · obtain ⟨j, hj, _⟩ := he.2 ⟨x, mem_union.mpr (Or.inr hx)⟩
        exact Or.inr ⟨j, by simp [hj, part, hnm x hx], by simp [hj, part, hnm x hx]⟩
      · obtain ⟨j, hj, _⟩ := he.2 ⟨y, mem_union.mpr (Or.inr hy)⟩
        exact Or.inr ⟨j, by simp [hj, part, hnm y hy], by simp [hj, part, hnm y hy]⟩
  unfold accessible
  rw [enum_marks hn he]
  constructor
  · intro h x
    obtain ⟨a, ha, hp⟩ := h x
    exact ⟨a, ha, Relation.ReflTransGen.mono (fun z t => (hlinks z t).mp) a x hp⟩
  · intro h x
    obtain ⟨a, ha, hp⟩ := h x
    exact ⟨a, ha, Relation.ReflTransGen.mono (fun z t => (hlinks z t).mpr) a x hp⟩

private def accepted {n h : Nat} {β : Type*} (word : Fin n → β)
    (P : Fin h → Finset (Fin n)) : Prop := (legal P ∧ separates word P) ∧ readsOnce P

private lemma accepted_enum {n h : Nat} {β : Type*} (hn : 2 ≤ n) (word : Fin n → β)
    (hw : ∀ a, (univ.filter (fun x => word x = a)).card = 2)
    (P : Fin h → Finset (Fin n)) :
    accepted word P ↔ admissible word (marks P) ∧ enumerates (marks P) P := by
  constructor
  · rintro ⟨⟨hl, hp⟩, ho⟩
    have hc := separates_cover word hw P hp ho
    have ha := (separates_iff_accessible word hw P ho hc (legal_small hl)).mp hp
    have hns : 0 < n := by omega
    obtain ⟨a, ha', _⟩ := ha ⟨0, hns⟩
    have hs : (marks P).Nonempty := ⟨a, ha'⟩
    obtain ⟨hg, he⟩ := forced_enumeration hn P hl ho hc hs
    exact ⟨⟨hs, hg, (enum_reach word hn hs he).mp ha⟩, he⟩
  · rintro ⟨⟨hs, hg, ha⟩, he⟩
    obtain ⟨hl, ho, hc⟩ := enum_schedule hn hs hg he
    have hp := (separates_iff_accessible word hw P ho hc (legal_small hl)).mpr
      ((enum_reach word hn hs he).mpr ha)
    exact ⟨⟨hl, hp⟩, ho⟩


private lemma count_indices {m : Nat} (hn : 2 ≤ 2*m) {S : Finset (Fin (2*m))}
    (hs : S.Nonempty) (hg : evenGaps S) :
    (indices S).card = m + S.card / 2 ∧ S.card % 2 = 0 := by
  have hd : Disjoint S (startsOf S) := by
    rw [Finset.disjoint_left]
    intro i hi ht
    have hx := (mem_starts hs i).mp ht
    rw [(spacing_zero hs i).mpr hi] at hx
    omega
  have hdis : ((indices S : Finset (Fin (2*m))) : Set (Fin (2*m))).PairwiseDisjoint (part S) := by
    intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hix hjx
    obtain ⟨a, _, ha⟩ := canonical_partition hn hs hg x
    exact hij (congrArg Subtype.val ((ha ⟨i, hi⟩ hix).trans (ha ⟨j, hj⟩ hjx).symm))
  have hu : ((indices S).biUnion (part S)) = univ := by
    ext x
    obtain ⟨i, hi, _⟩ := canonical_partition hn hs hg x
    exact iff_of_true (mem_biUnion.mpr ⟨i.val, i.property, hi⟩) (mem_univ _)
  have hc := card_biUnion hdis
  rw [hu, card_univ, Fintype.card_fin, indices, sum_union hd] at hc
  have h₁ : (∑ i ∈ S, (part S i).card) = S.card := by
    calc
      _ = ∑ _i ∈ S, 1 := sum_congr rfl fun i hi => by simp [part, hi]
      _ = _ := by simp
  have h₂ : (∑ i ∈ startsOf S, (part S i).card) = 2 * (startsOf S).card := by
    calc
      _ = ∑ _i ∈ startsOf S, 2 := sum_congr rfl fun i hi => by
        have hnS : i ∉ S := fun e => (Finset.disjoint_left.mp hd) e hi
        simp [part, hnS, card_pair (next_ne hn i).symm]
      _ = _ := by simp [Nat.mul_comm]
  rw [h₁, h₂] at hc
  constructor
  · rw [indices, card_union_of_disjoint hd]
    omega
  · omega

private def slotOf {n h : Nat} {S : Finset (Fin n)} {P : Fin h → Finset (Fin n)}
    (he : enumerates S P) (i : {i // i ∈ indices S}) : Fin h := (he.2 i).exists.choose

private lemma slot_spec {n h : Nat} {S : Finset (Fin n)} {P : Fin h → Finset (Fin n)}
    (he : enumerates S P) (i : {i // i ∈ indices S}) : P (slotOf he i) = part S i.val :=
  (he.2 i).exists.choose_spec

private lemma slot_unique {n h : Nat} {S : Finset (Fin n)} {P : Fin h → Finset (Fin n)}
    (he : enumerates S P) (i : {i // i ∈ indices S}) {j : Fin h}
    (hj : P j = part S i.val) : j = slotOf he i := by
  obtain ⟨k, _, hk⟩ := he.2 i
  exact (hk j hj).trans (hk _ (slot_spec he i)).symm

private def slots {n h : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hs : S.Nonempty) (hg : evenGaps S) {P : Fin h → Finset (Fin n)} (he : enumerates S P) :
    {i // i ∈ indices S} ↪ Fin h :=
  ⟨slotOf he, fun {_ _} e => part_inj hn hs hg
    ((slot_spec he _).symm.trans ((congrArg P e).trans (slot_spec he _)))⟩

private def fromSlots {n h : Nat} (S : Finset (Fin n))
    (e : {i // i ∈ indices S} ↪ Fin h) (j : Fin h) : Finset (Fin n) :=
  if hj : ∃ i, e i = j then part S hj.choose.val else ∅

private lemma fromSlots_apply {n h : Nat} (S : Finset (Fin n))
    (e : {i // i ∈ indices S} ↪ Fin h) (i : {i // i ∈ indices S}) :
    fromSlots S e (e i) = part S i.val := by
  have hj : ∃ k, e k = e i := ⟨i, rfl⟩
  have he : hj.choose = i := e.injective hj.choose_spec
  simp only [fromSlots, dif_pos hj, he]

private lemma fromSlots_enum {n h : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hs : S.Nonempty) (hg : evenGaps S) (e : {i // i ∈ indices S} ↪ Fin h) :
    enumerates S (fromSlots S e) := by
  refine ⟨fun j => ?_, fun i => ⟨e i, fromSlots_apply S e i, ?_⟩⟩
  · by_cases hj : ∃ k, e k = j
    · exact Or.inr ⟨hj.choose, by simp only [fromSlots, dif_pos hj]⟩
    · exact Or.inl (by simp only [fromSlots, dif_neg hj])
  · intro j hj
    by_cases h : ∃ k, e k = j
    · have hes : h.choose = i := part_inj hn hs hg (by simpa only [fromSlots, dif_pos h] using hj)
      exact h.choose_spec.symm.trans (congrArg e hes)
    · have he : (∅ : Finset (Fin n)) = part S i.val := by simpa only [fromSlots, dif_neg h] using hj
      have hh := part_self S i.val
      simp [← he] at hh

private def scheduleEquiv {n h : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)}
    (hs : S.Nonempty) (hg : evenGaps S) :
    {P : Fin h → Finset (Fin n) // enumerates S P} ≃ ({i // i ∈ indices S} ↪ Fin h) where
  toFun P := slots hn hs hg P.property
  invFun e := ⟨fromSlots S e, fromSlots_enum hn hs hg e⟩
  left_inv P := by
    apply Subtype.ext
    funext j
    change fromSlots S (slots hn hs hg P.property) j = P.val j
    rcases P.property.1 j with hj | ⟨i, hi⟩
    · have hn' : ¬ ∃ k, slots hn hs hg P.property k = j := by
        rintro ⟨k, hk⟩
        change slotOf P.property k = j at hk
        have hh := slot_spec P.property k
        rw [hk, hj] at hh
        have hs' := part_self S k.val
        simp [← hh] at hs'
      simp only [fromSlots, dif_neg hn', hj]
    · have e := slot_unique P.property i hi
      rw [e]
      exact (fromSlots_apply S (slots hn hs hg P.property) i).trans (slot_spec P.property i).symm
  right_inv e := by
    apply DFunLike.ext
    intro i
    exact (slot_unique (fromSlots_enum hn hs hg e) i (fromSlots_apply S e i)).symm


private lemma fin_embedding_card (β : Type*) [Fintype β] (k : Nat) :
    Fintype.card (Fin k ↪ β) = (Fintype.card β).descFactorial k := by
  induction k with
  | zero =>
    rw [Nat.descFactorial_zero, Fintype.card_eq_one_iff]
    exact ⟨Function.Embedding.ofIsEmpty, fun e =>
      DFunLike.ext _ _ fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.descFactorial_succ, Fintype.card_congr (Equiv.embeddingFinSucc k β),
      Fintype.card_sigma]
    calc
      _ = ∑ _e : Fin k ↪ β, (Fintype.card β - k) := by
        apply Finset.sum_congr rfl
        intro e _
        change Fintype.card (↥(Set.range e)ᶜ) = _
        rw [Fintype.card_compl_set]
        have h : Fintype.card (Set.range e) = k := by
          calc
            _ = Fintype.card (Fin k) := Fintype.card_congr (Equiv.ofInjective e e.injective).symm
            _ = k := Fintype.card_fin _
        rw [h]
      _ = _ := by simp [ih, Nat.mul_comm]

private lemma embedding_card (α β : Type*) [Fintype α] [Fintype β] :
    Fintype.card (α ↪ β) = (Fintype.card β).descFactorial (Fintype.card α) :=
  (Fintype.card_congr ((Fintype.equivFin α).embeddingCongr (Equiv.refl β))).trans
    (fin_embedding_card β _)

private lemma count_accepted {m h : Nat} (hn : 2 ≤ 2*m) (word : Fin (2*m) → Fin m)
    (hw : ∀ a : Fin m, (@Finset.filter _ (fun x : Fin (2*m) => word x = a)
      (fun _ => Classical.propDecidable _) univ).card = 2) :
    (univ.filter (accepted (h := h) word)).card =
      ∑ S ∈ (univ : Finset (Finset (Fin (2*m)))).filter (fun S =>
        admissible word S ∧ S.card ≤ 2*(h-m)), h.descFactorial (m + S.card/2) := by
  let A := univ.filter (accepted (h := h) word)
  let T := (univ : Finset (Finset (Fin (2*m)))).filter
    (fun S => admissible word S ∧ S.card ≤ 2*(h-m))
  have hm : (A : Set (Fin h → Finset (Fin (2*m)))).MapsTo marks T := by
    intro P hP
    have hp : accepted word P := (mem_filter.mp (show P ∈ A from hP)).2
    obtain ⟨hv, he⟩ := (accepted_enum hn word hw P).mp hp
    have hc := Fintype.card_le_of_injective _ (slots hn hv.1 hv.2.1 he).injective
    rw [Fintype.card_coe, Fintype.card_fin, (count_indices hn hv.1 hv.2.1).1] at hc
    have heven := (count_indices hn hv.1 hv.2.1).2
    exact mem_filter.mpr ⟨mem_univ _, hv, by omega⟩
  change A.card = ∑ S ∈ T, h.descFactorial (m + S.card/2)
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro S hS
  have hv := (mem_filter.mp hS).2.1
  let F := A.filter fun P => marks P = S
  have hF (P : Fin h → Finset (Fin (2*m))) : P ∈ F ↔ enumerates S P := by
    simp only [F, A, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hp, he⟩
      rw [← he]
      exact ((accepted_enum hn word hw P).mp hp).2
    · intro hp
      have he := enum_marks hn hp
      exact ⟨(accepted_enum hn word hw P).mpr (by rw [he]; exact ⟨hv, hp⟩), he⟩
  let e : {P // P ∈ F} ≃ {P // enumerates S P} := Equiv.subtypeEquivRight hF
  change F.card = _
  calc
    F.card = Fintype.card {P // P ∈ F} := (Fintype.card_coe F).symm
    _ = Fintype.card ({i // i ∈ indices S} ↪ Fin h) :=
      Fintype.card_congr (e.trans (scheduleEquiv hn hv.1 hv.2.1))
    _ = _ := by rw [embedding_card, Fintype.card_coe, Fintype.card_fin,
      (count_indices hn hv.1 hv.2.1).1]


private lemma follows_next {n : Nat} (x y : Fin n) :
    y.val = (x.val + 1) % n ↔ y = next x := by
  constructor
  · intro h
    exact Fin.ext (show y.val = (next x).val from h)
  · rintro rfl
    rfl

private lemma pair_of_decEq {n : Nat} (d e : DecidableEq (Fin n)) (x y : Fin n) :
    @Insert.insert _ _ (@Finset.instInsert _ d) x {y} =
      @Insert.insert _ _ (@Finset.instInsert _ e) x {y} := by
  ext z
  simp only [Finset.mem_insert]

private lemma raw_starts {n : Nat} (S : Finset (Fin n))
    (d : DecidablePred (fun x : Fin n => ∃ a ∈ S, (x.val + n - a.val) % n % 2 = 1 ∧
      ∀ b ∈ S, (x.val + n - a.val) % n ≤ (x.val + n - b.val) % n)) :
    (@Finset.filter _ _ d Finset.univ) = startsOf S := by
  unfold startsOf
  exact congrArg (fun d' => @Finset.filter _ _ d' Finset.univ) (Subsingleton.elim _ _)

private lemma filters_eq {α : Type*} (s : Finset α) {p q : α → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    @Finset.filter _ p dp s = @Finset.filter _ q dq s := by
  ext x
  exact (@Finset.mem_filter _ p dp s x).trans
    ((and_congr Iff.rfl (h x)).trans (@Finset.mem_filter _ q dq s x).symm)

end

end PEqualNP.Outside.L_lib_1938

theorem PEqualNP.Outside.L_lib_1938 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ (m h : Nat) (word : Fin (2*m) → Fin m), 0 < m →
  (∀ a, (Finset.univ.filter (fun x => word x = a)).card = 2) →
  let n := 2*m
  let Col := Finset (Fin n)
  let follows := fun x y : Fin n => y.val = (x.val + 1) % n
  let good := fun π : Equiv.Perm (Fin n) => ∀ i, word (π i) = word i
  let works := fun P : Fin h → Col =>
    (∀ j, (P j).card ≤ 1 ∨ ∃ x y, follows x y ∧ P j = {x,y}) ∧
    ∀ (U : Col) (π ρ : Equiv.Perm (Fin n)), good π → good ρ →
      let A := U.image (fun i => π i)
      let B := U.image (fun i => ρ i)
      A ≠ B → 2 ≤ (Finset.univ.filter (fun j =>
        (A ∩ P j).card % 2 ≠ (B ∩ P j).card % 2)).card
  let once := fun P : Fin h → Col => ∀ x : Fin n,
    (Finset.univ.filter (fun j => x ∈ P j)).card ≤ 1
  let gap := fun a x : Fin n => (x.val + n - a.val) % n
  let valid := fun S : Col =>
    let starts := Finset.univ.filter (fun x : Fin n =>
      ∃ a ∈ S, gap a x % 2 = 1 ∧ ∀ b ∈ S, gap a x ≤ gap b x)
    let step := fun x y : Fin n => word x = word y ∨
      (x ∈ starts ∧ follows x y) ∨ (y ∈ starts ∧ follows y x)
    S.Nonempty ∧ (∀ x ∈ starts, ∀ y, follows x y → y ∉ S) ∧
      ∀ x : Fin n, ∃ a ∈ S, Relation.ReflTransGen step a x
  (Finset.univ.filter (fun P => works P ∧ once P)).card =
    ∑ S ∈ (Finset.univ : Finset Col).filter (fun S =>
      valid S ∧ S.card ≤ 2*(h-m)), h.descFactorial (m + S.card/2) := by
  classical
  intro m h word hm hw
  dsimp only
  open PEqualNP.Outside.L_lib_1938 Finset in
  convert count_accepted (h := h) (by omega) word hw using 1
  · apply congrArg Finset.card
    ext P
    simp only [mem_filter, mem_univ, true_and, accepted, legal, follows_next,
      exists_eq_left]
    refine and_congr (and_congr ?_ ?_) ?_
    · constructor <;> intro H j <;> rcases H j with hsmall | ⟨x, hx⟩
      · exact Or.inl hsmall
      · exact Or.inr ⟨x, hx.trans (pair_of_decEq
          (fun a b => Classical.propDecidable (a = b)) (instDecidableEqFin _) x (next x))⟩
      · exact Or.inl hsmall
      · exact Or.inr ⟨x, hx.trans (pair_of_decEq
          (fun a b => Classical.propDecidable (a = b)) (instDecidableEqFin _) x (next x)).symm⟩
    · unfold separates
      constructor <;> intro H U p q hp hq hab
      all_goals
        have e := H U p q hp hq hab
        convert e using 1
        apply congrArg Finset.card
        ext j
        simp only [mem_filter, mem_univ, true_and]
    · unfold readsOnce
      constructor <;> intro H x
      all_goals
        have e := H x
        convert e using 1
        apply congrArg Finset.card
        ext j
        simp only [mem_filter, mem_univ, true_and]
  · apply Finset.sum_congr ?_ (fun _ _ => rfl)
    apply filters_eq
    intro S
    simp only [admissible, evenGaps, cyclicLinks, raw_starts, follows_next, forall_eq] <;> rfl

