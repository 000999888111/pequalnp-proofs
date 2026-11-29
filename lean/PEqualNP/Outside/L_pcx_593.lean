import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_593_aux

open Classical

abbrev Mat (V : Type) := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}

noncomputable def cross {V : Type} [Fintype V] [DecidableEq V] (w : Mat V → ℤ) (X : Finset V) : ℤ :=
  ∑ p : Mat V, if ∀ i, i ∈ X ↔ p.val i ∉ X then w p else 0

noncomputable def push {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) (w : A → ℤ) (b : B) : ℤ :=
  ∑ a, if f a = b then w a else 0

lemma cross_push {A V : Type} [Fintype A] [Fintype V] [DecidableEq V] (f : A → Mat V) (w : A → ℤ)
    (X : Finset V) :
    cross (push f w) X = ∑ a, if ∀ i, i ∈ X ↔ (f a).val i ∉ X then w a else 0 := by
  unfold cross push
  have : ∀ p : Mat V, (if ∀ i, i ∈ X ↔ p.val i ∉ X then ∑ a, (if f a = p then w a else 0) else 0)
      = ∑ a, if f a = p then (if ∀ i, i ∈ X ↔ p.val i ∉ X then w a else 0) else 0 := by
    intro p
    split_ifs with h
    · rfl
    · simp
  refine (Finset.sum_congr rfl (fun p _ => this p)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_ite_eq]
  simp

lemma abs_push {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) (w : A → ℤ) :
    ∑ b, (push f w b).natAbs ≤ ∑ a, (w a).natAbs := by
  unfold push
  calc ∑ b, (∑ a, if f a = b then w a else 0).natAbs
      ≤ ∑ b, ∑ a, (if f a = b then w a else 0).natAbs :=
        Finset.sum_le_sum (fun b _ => Int.natAbs_sum_le _ _)
    _ = ∑ a, ∑ b, (if f a = b then w a else 0).natAbs := Finset.sum_comm
    _ = ∑ a, (w a).natAbs := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        have : ∀ b, (if f a = b then w a else 0).natAbs = if f a = b then (w a).natAbs else 0 := by
          intro b; split_ifs <;> simp
        simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma cross_lin {V : Type} [Fintype V] [DecidableEq V] (f g h : Mat V → ℤ) (X : Finset V) :
    cross (f + g - h) X = cross f X + cross g X - cross h X := by
  unfold cross
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs <;> simp

section ext
variable {V : Type} [DecidableEq V] (u v : V) (huv : u ≠ v)

abbrev W := {i : V // i ∉ ({u, v} : Finset V)}

noncomputable def extF (p : Mat (W u v)) (i : V) : V :=
  if h : i ∉ ({u, v} : Finset V) then (p.val ⟨i, h⟩).val else if i = u then v else u

include huv in
lemma extF_inv (p : Mat (W u v)) : Function.Involutive (extF u v p) := by
  intro i
  by_cases h : i ∉ ({u, v} : Finset V)
  · have h2 : (p.val ⟨i, h⟩).val ∉ ({u, v} : Finset V) := (p.val ⟨i, h⟩).property
    simp only [extF, h, h2, not_false_eq_true, dite_true]
    rw [p.property.1]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, not_and_or, not_not] at h
    rcases h with rfl | rfl
    · simp [extF, huv]
    · simp [extF, huv, Ne.symm huv]

noncomputable def ext (p : Mat (W u v)) : Mat V :=
  ⟨(extF_inv u v huv p).toPerm _, fun i => extF_inv u v huv p i, by
    intro i
    simp only [Function.Involutive.coe_toPerm]
    by_cases h : i ∉ ({u, v} : Finset V)
    · simp only [extF, h, not_false_eq_true, dite_true]
      intro he
      apply p.property.2 ⟨i, h⟩
      exact Subtype.ext he
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, not_and_or, not_not] at h
      rcases h with rfl | rfl
      · simp [extF, huv, Ne.symm huv]
      · simp [extF, huv, Ne.symm huv]⟩

lemma ext_cross (p : Mat (W u v)) (X : Finset V) :
    (∀ i, i ∈ X ↔ (ext u v huv p).val i ∉ X) ↔
      ((u ∈ X ↔ v ∉ X) ∧ ∀ j, j ∈ X.subtype (· ∉ ({u, v} : Finset V)) ↔
        p.val j ∉ X.subtype (· ∉ ({u, v} : Finset V))) := by
  have hu : (ext u v huv p).val u = v := by simp [ext, extF]
  have hv : (ext u v huv p).val v = u := by simp [ext, extF, Ne.symm huv]
  have hj : ∀ j : W u v, (ext u v huv p).val j.val = (p.val j).val := by
    intro j; simp [ext, extF, j.property]
  constructor
  · intro h
    refine ⟨by rw [h u, hu], fun j => ?_⟩
    simp only [Finset.mem_subtype]
    rw [h j.val, hj]
  · rintro ⟨h1, h2⟩ i
    by_cases h : i ∉ ({u, v} : Finset V)
    · have := h2 ⟨i, h⟩
      simp only [Finset.mem_subtype] at this
      rw [this, ← hj ⟨i, h⟩]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or, not_and_or, not_not] at h
      rcases h with rfl | rfl
      · rw [hu]; exact h1
      · rw [hv]; tauto

end ext


lemma ext_step {V : Type} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) (w' : Mat (W u v) → ℤ)
    (S' : Finset (W u v)) (t : ℤ)
    (hw : ∀ Y, cross w' Y = if Y = S' ∨ Y = S'ᶜ then t else 0) (X : Finset V) :
    cross (push (ext u v huv) w') X =
      if (u ∈ X ↔ v ∉ X) ∧ (X.subtype (· ∉ ({u, v} : Finset V)) = S' ∨
        X.subtype (· ∉ ({u, v} : Finset V)) = S'ᶜ) then t else 0 := by
  rw [cross_push]
  simp_rw [ext_cross u v huv]
  by_cases hs : (u ∈ X ↔ v ∉ X)
  · have := hw (X.subtype (· ∉ ({u, v} : Finset V)))
    unfold cross at this
    simp only [hs, true_and]
    convert this
  · simp [hs]

lemma sub_eq_iff {V : Type} [DecidableEq V] (P : V → Prop) [DecidablePred P] (X T : Finset V) :
    X.subtype P = T.subtype P ↔ ∀ i, P i → (i ∈ X ↔ i ∈ T) := by
  constructor
  · intro h i hi
    have := congrArg (fun Y => (⟨i, hi⟩ : Subtype P) ∈ Y) h
    simpa using this
  · intro h
    ext j
    simp [h j.val j.property]

lemma sub_eq_compl_iff {V : Type} [Fintype V] [DecidableEq V] (P : V → Prop) [DecidablePred P] (X T : Finset V) :
    X.subtype P = (T.subtype P)ᶜ ↔ ∀ i, P i → (i ∈ X ↔ i ∉ T) := by
  constructor
  · intro h i hi
    have := congrArg (fun Y => (⟨i, hi⟩ : Subtype P) ∈ Y) h
    simpa using this
  · intro h
    ext j
    simp [h j.val j.property]

lemma comb {V : Type} [Fintype V] [DecidableEq V] (u v1 v2 z : V) (h12 : v1 ≠ v2) (hu1 : u ≠ v1) (hu2 : u ≠ v2)
    (hzu : z ≠ u) (hz1 : z ≠ v1) (hz2 : z ≠ v2) (S X : Finset V)
    (hu : u ∈ S) (hv1 : v1 ∉ S) (hv2 : v2 ∉ S) (t : ℤ) :
    (if (u ∈ X ↔ v1 ∉ X) ∧ ((∀ i, i ∉ ({u, v1} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ∨
        (∀ i, i ∉ ({u, v1} : Finset V) → (i ∈ X ↔ i ∉ S.erase u))) then t else 0) +
    (if (u ∈ X ↔ v2 ∉ X) ∧ ((∀ i, i ∉ ({u, v2} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ∨
        (∀ i, i ∉ ({u, v2} : Finset V) → (i ∈ X ↔ i ∉ S.erase u))) then t else 0) -
    (if (v1 ∈ X ↔ v2 ∉ X) ∧ ((∀ i, i ∉ ({v1, v2} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ∨
        (∀ i, i ∉ ({v1, v2} : Finset V) → (i ∈ X ↔ i ∉ S.erase u))) then t else 0) =
    if X = S ∨ X = Sᶜ then 2 * t else 0 := by
  set R := ∀ i, i ≠ u → i ≠ v1 → i ≠ v2 → (i ∈ X ↔ i ∈ S) with hR
  set R' := ∀ i, i ≠ u → i ≠ v1 → i ≠ v2 → (i ∈ X ↔ i ∉ S) with hR'
  have nRR : ¬ (R ∧ R') := by
    rintro ⟨a, b⟩
    have := a z hzu hz1 hz2
    have := b z hzu hz1 hz2
    tauto
  have k1 : (∀ i, i ∉ ({u, v1} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ↔ R ∧ v2 ∉ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [a, b]); simpa [a] using this
      · have := h v2 (by simp [hu2.symm, h12.symm]); simpa [hu2.symm, hv2] using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi2 : i = v2
      · subst hi2; simp [hx, hv2]
      · simpa [hi.1] using hR i hi.1 hi.2 hi2
  have k1' : (∀ i, i ∉ ({u, v1} : Finset V) → (i ∈ X ↔ i ∉ S.erase u)) ↔ R' ∧ v2 ∈ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [a, b]); simpa [a] using this
      · have := h v2 (by simp [hu2.symm, h12.symm]); simpa [hu2.symm, hv2] using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi2 : i = v2
      · subst hi2; simp [hx, hv2]
      · simpa [hi.1] using hR i hi.1 hi.2 hi2
  have k2 : (∀ i, i ∉ ({u, v2} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ↔ R ∧ v1 ∉ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [a, c]); simpa [a] using this
      · have := h v1 (by simp [hu1.symm, h12]); simpa [hu1.symm, hv1] using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi1 : i = v1
      · subst hi1; simp [hx, hv1]
      · simpa [hi.1] using hR i hi.1 hi1 hi.2
  have k2' : (∀ i, i ∉ ({u, v2} : Finset V) → (i ∈ X ↔ i ∉ S.erase u)) ↔ R' ∧ v1 ∈ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [a, c]); simpa [a] using this
      · have := h v1 (by simp [hu1.symm, h12]); simpa [hu1.symm, hv1] using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi1 : i = v1
      · subst hi1; simp [hx, hv1]
      · simpa [hi.1] using hR i hi.1 hi1 hi.2
  have k3 : (∀ i, i ∉ ({v1, v2} : Finset V) → (i ∈ X ↔ i ∈ S.erase u)) ↔ R ∧ u ∉ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [b, c]); simpa [a] using this
      · have := h u (by simp [hu1, hu2]); simpa using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi0 : i = u
      · subst hi0; simp [hx]
      · simpa [hi0] using hR i hi0 hi.1 hi.2
  have k3' : (∀ i, i ∉ ({v1, v2} : Finset V) → (i ∈ X ↔ i ∉ S.erase u)) ↔ R' ∧ u ∈ X := by
    constructor
    · intro h
      refine ⟨fun i a b c => ?_, ?_⟩
      · have := h i (by simp [b, c]); simpa [a] using this
      · have := h u (by simp [hu1, hu2]); simpa using this
    · rintro ⟨hR, hx⟩ i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      by_cases hi0 : i = u
      · subst hi0; simp [hx]
      · simpa [hi0] using hR i hi0 hi.1 hi.2
  have kS : X = S ↔ R ∧ u ∈ X ∧ v1 ∉ X ∧ v2 ∉ X := by
    constructor
    · rintro rfl; exact ⟨fun i _ _ _ => Iff.rfl, hu, hv1, hv2⟩
    · rintro ⟨hR, a, b, c⟩
      ext i
      by_cases i0 : i = u
      · subst i0; simp [a, hu]
      by_cases i1 : i = v1
      · subst i1; simp [b, hv1]
      by_cases i2 : i = v2
      · subst i2; simp [c, hv2]
      exact hR i i0 i1 i2
  have kSc : X = Sᶜ ↔ R' ∧ u ∉ X ∧ v1 ∈ X ∧ v2 ∈ X := by
    constructor
    · rintro rfl; exact ⟨fun i _ _ _ => by simp, by simp [hu], by simp [hv1], by simp [hv2]⟩
    · rintro ⟨hR, a, b, c⟩
      ext i
      by_cases i0 : i = u
      · subst i0; simp [a, hu]
      by_cases i1 : i = v1
      · subst i1; simp [b, hv1]
      by_cases i2 : i = v2
      · subst i2; simp [c, hv2]
      simpa using hR i i0 i1 i2
  simp only [k1, k1', k2, k2', k3, k3', kS, kSc]
  clear_value R R'
  by_cases a : u ∈ X <;> by_cases b : v1 ∈ X <;> by_cases c : v2 ∈ X <;>
    by_cases r : R <;> by_cases r' : R' <;> simp_all <;> ring

lemma card_W {V : Type} [Fintype V] [DecidableEq V] (u v : V) (huv : u ≠ v) :
    Fintype.card (W u v) = Fintype.card V - 2 := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair huv]

theorem gen : ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 2 * (n + 1) →
    ∀ S : Finset V, S.card = n + 1 → ∃ w : Mat V → ℤ,
      (∀ X, cross w X = if X = S ∨ X = Sᶜ then (2 : ℤ) ^ n else 0) ∧
      ∑ p, (w p).natAbs ≤ 3 ^ n := by
  intro n
  induction n with
  | zero =>
    intro V _ _ hV S hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS
    have hc : ({a}ᶜ : Finset V).card = 1 := by rw [Finset.card_compl]; simp [hV]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have hab : a ≠ b := by
      intro h
      have : b ∈ ({a}ᶜ : Finset V) := by rw [hb]; simp
      simp [h] at this
    have cover : ∀ i, i = a ∨ i = b := by
      intro i
      by_cases h : i = a
      · exact Or.inl h
      · right
        have : i ∈ ({a}ᶜ : Finset V) := by simpa using h
        rw [hb] at this
        simpa using this
    have : IsEmpty (W a b) := ⟨fun ⟨i, hi⟩ => by rcases cover i with rfl | rfl <;> simp at hi⟩
    let w' : Mat (W a b) → ℤ := fun _ => 1
    have hcard : Fintype.card (Mat (W a b)) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨1, fun i => isEmptyElim i, fun i => isEmptyElim i⟩,
        fun y => Subtype.ext (Equiv.ext fun i => isEmptyElim i)⟩
    have hw' : ∀ Y, cross w' Y = if Y = ∅ ∨ Y = ∅ᶜ then 1 else 0 := by
      intro Y
      have hY : Y = ∅ := Finset.eq_empty_of_isEmpty Y
      simp [cross, w', hY]
      convert hcard
    refine ⟨push (ext a b hab) w', fun X => ?_, ?_⟩
    · rw [ext_step a b hab w' ∅ 1 hw' X]
      have hsub : X.subtype (· ∉ ({a, b} : Finset V)) = ∅ := Finset.eq_empty_of_isEmpty _
      have key : (a ∈ X ↔ b ∉ X) ↔ (X = {a} ∨ X = {a}ᶜ) := by
        constructor
        · intro h
          by_cases ha : a ∈ X
          · left; ext i
            rcases cover i with rfl | rfl
            · simp [ha]
            · simp [Ne.symm hab, h.mp ha]
          · right; ext i
            rcases cover i with rfl | rfl
            · simp [ha]
            · have : i ∈ X := by tauto
              simp [this, Ne.symm hab]
        · rintro (rfl | rfl) <;> simp [Ne.symm hab]
      simp only [hsub, true_or, and_true, pow_zero, key]
    · calc ∑ p, (push (ext a b hab) w' p).natAbs ≤ ∑ p, (w' p).natAbs := abs_push _ _
        _ = 3 ^ 0 := by simp [w', hcard]
  | succ n ih =>
    intro V _ _ hV S hS
    obtain ⟨u, hu⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hc : Sᶜ.card = n + 2 := by rw [Finset.card_compl, hV, hS]; omega
    obtain ⟨v1, hv1, v2, hv2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sᶜ.card)
    rw [Finset.mem_compl] at hv1 hv2
    have hu1 : u ≠ v1 := fun h => hv1 (h ▸ hu)
    have hu2 : u ≠ v2 := fun h => hv2 (h ▸ hu)
    have hlt : ({u, v1, v2} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hV]; exact lt_of_le_of_lt Finset.card_le_three (by omega)
    obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    obtain ⟨hzu, hz1, hz2⟩ := hz
    have get : ∀ a b : V, ∀ hab : a ≠ b, (∀ i ∈ S.erase u, i ∉ ({a, b} : Finset V)) →
        ∃ w' : Mat (W a b) → ℤ,
          (∀ Y, cross w' Y = if Y = (S.erase u).subtype (· ∉ ({a, b} : Finset V)) ∨
            Y = ((S.erase u).subtype (· ∉ ({a, b} : Finset V)))ᶜ then (2 : ℤ) ^ n else 0) ∧
          ∑ p, (w' p).natAbs ≤ 3 ^ n := by
      intro a b hab hS'
      have h1 : Fintype.card (W a b) = 2 * (n + 1) := by rw [card_W a b hab, hV]; omega
      have h2 : ((S.erase u).subtype (· ∉ ({a, b} : Finset V))).card = n + 1 := by
        rw [Finset.card_subtype, Finset.filter_true_of_mem hS', Finset.card_erase_of_mem hu, hS]
        simp
      obtain ⟨w', hw', hb'⟩ := ih (W a b) h1 _ h2
      exact ⟨w', fun Y => by convert hw' Y, hb'⟩
    obtain ⟨w1, hw1, hb1⟩ := get u v1 hu1 (by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
      refine ⟨hi.1, ?_⟩; rintro rfl; exact hv1 hi.2)
    obtain ⟨w2, hw2, hb2⟩ := get u v2 hu2 (by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
      refine ⟨hi.1, ?_⟩; rintro rfl; exact hv2 hi.2)
    obtain ⟨w3, hw3, hb3⟩ := get v1 v2 h12 (by
      intro i hi
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton, not_or] at hi ⊢
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hv1 hi.2
      · rintro rfl; exact hv2 hi.2)
    refine ⟨push (ext u v1 hu1) w1 + push (ext u v2 hu2) w2 - push (ext v1 v2 h12) w3,
      fun X => ?_, ?_⟩
    · rw [cross_lin, ext_step u v1 hu1 w1 _ _ hw1, ext_step u v2 hu2 w2 _ _ hw2,
        ext_step v1 v2 h12 w3 _ _ hw3]
      simp only [sub_eq_iff, sub_eq_compl_iff]
      have hc := comb u v1 v2 z h12 hu1 hu2 hzu hz1 hz2 S X hu hv1 hv2 ((2 : ℤ) ^ n)
      rw [pow_succ, mul_comm _ (2 : ℤ)]
      convert hc using 2
    · calc ∑ p, ((push (ext u v1 hu1) w1 + push (ext u v2 hu2) w2 -
            push (ext v1 v2 h12) w3) p).natAbs
          ≤ ∑ p, ((push (ext u v1 hu1) w1 p).natAbs + (push (ext u v2 hu2) w2 p).natAbs +
              (push (ext v1 v2 h12) w3 p).natAbs) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            simp only [Pi.add_apply, Pi.sub_apply]
            exact le_trans (Int.natAbs_sub_le _ _) (by gcongr; exact Int.natAbs_add_le _ _)
        _ = ∑ p, (push (ext u v1 hu1) w1 p).natAbs + ∑ p, (push (ext u v2 hu2) w2 p).natAbs +
              ∑ p, (push (ext v1 v2 h12) w3 p).natAbs := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ 3 ^ n + 3 ^ n + 3 ^ n := add_le_add (add_le_add (le_trans (abs_push _ _) hb1)
              (le_trans (abs_push _ _) hb2)) (le_trans (abs_push _ _) hb3)
        _ = 3 ^ (n + 1) := by ring

lemma crossing_card {V : Type} [Fintype V] [DecidableEq V] (p : Mat V) (X : Finset V)
    (h : ∀ i, i ∈ X ↔ p.val i ∉ X) : 2 * X.card = Fintype.card V := by
  have h1 : Xᶜ = X.image p.val := by
    ext i
    simp only [Finset.mem_compl, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨p.val i, (h (p.val i)).mpr (by rw [p.property.1]; exact hi), p.property.1 i⟩
    · rintro ⟨j, hj, rfl⟩
      exact (h j).mp hj
  have h2 := Finset.card_image_of_injective X p.val.injective
  have h3 := Finset.card_compl X
  have h4 := Finset.card_le_univ X
  rw [h1, h2] at h3
  omega

lemma count {V : Type} [Fintype V] [DecidableEq V] (p : Mat V) (q : ℕ) (hq : Fintype.card V = 2 * q) :
    (Finset.univ.filter (fun X : Finset V => ∀ i, i ∈ X ↔ p.val i ∉ X)).card = 2 ^ q := by
  let e := Fintype.equivFin V
  have pp := p.property.1
  set X0 := Finset.univ.filter (fun i => e i < e (p.val i)) with hX0def
  have hX0 : ∀ i, i ∈ X0 ↔ p.val i ∉ X0 := by
    intro i
    simp only [X0, Finset.mem_filter, Finset.mem_univ, true_and, pp]
    have : e i ≠ e (p.val i) := fun h => p.property.2 i (e.injective h).symm
    rw [not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this⟩
  have hc : X0.card = q := by have := crossing_card p X0 hX0; omega
  rw [← hc, ← Finset.card_powerset]
  symm
  apply Finset.card_nbij'
    (fun Y => Finset.univ.filter (fun k => (k ∈ X0 ∧ k ∉ Y) ∨ p.val k ∈ Y)) (fun X => X0 \ X)
  · intro Y hY
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_powerset, Finset.coe_filter, Finset.mem_univ, true_and] at hY ⊢
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pp]
    have a := hX0 k
    have b := @hY k
    have c := @hY (p.val k)
    tauto
  · intro X hX
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_powerset, Finset.coe_filter, Finset.mem_univ, true_and] at hX ⊢
    exact Finset.sdiff_subset
  · intro Y hY
    simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_coe,
      Finset.mem_powerset] at hY
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have a := hX0 k
    have b := @hY k
    have c := @hY (p.val k)
    tauto
  · intro X hX
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hX
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, pp]
    have a := hX0 k
    have b := hX k
    tauto

lemma partb {V : Type} [Fintype V] [DecidableEq V] (q : ℕ) (hq1 : 1 ≤ q) (hV : Fintype.card V = 2 * q)
    (S : Finset V) (hS : S.card = q) (w : Mat V → ℤ) (t : ℤ)
    (hiso : ∀ X : Finset V, X.card = q → cross w X = if X = S ∨ X = Sᶜ then t else 0) :
    (2 : ℤ) ^ (q - 1) ∣ t := by
  set A := Finset.univ.filter (fun X : Finset V => X.card = q) with hA
  have hSc : Sᶜ.card = q := by rw [Finset.card_compl, hV, hS]; omega
  have hne : S ≠ Sᶜ := by
    intro h
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hx' := hx
    rw [h, Finset.mem_compl] at hx'
    exact hx' hx
  have e1 : ∑ X ∈ A, cross w X = 2 * t := by
    rw [Finset.sum_congr rfl (fun X hX => hiso X (by simpa [A] using hX))]
    have : ∀ X, (if X = S ∨ X = Sᶜ then t else 0) =
        (if X = S then t else 0) + (if X = Sᶜ then t else 0) := by
      intro X
      by_cases h1 : X = S
      · subst h1; simp [hne]
      · by_cases h2 : X = Sᶜ <;> simp [h1, h2, Ne.symm hne]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', A, Finset.mem_filter,
      Finset.mem_univ, true_and, hS, hSc, ite_true]
    ring
  have e2 : ∑ X ∈ A, cross w X = 2 ^ q * ∑ p, w p := by
    unfold cross
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : A.filter (fun X => ∀ i, i ∈ X ↔ p.val i ∉ X) =
        Finset.univ.filter (fun X : Finset V => ∀ i, i ∈ X ↔ p.val i ∉ X) := by
      ext X
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hX
      have := crossing_card p X hX
      omega
    rw [this, count p q hV]
    push_cast
    ring
  have h2q : (2 : ℤ) ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']; congr 1; omega
  refine ⟨∑ p, w p, ?_⟩
  have : (2 : ℤ) * t = 2 * (2 ^ (q - 1) * ∑ p, w p) := by
    rw [← e1, e2, h2q]; ring
  exact mul_left_cancel₀ two_ne_zero this

end PEqualNP.Outside.L_pcx_593_aux

open PEqualNP.Outside.L_pcx_593_aux in
theorem PEqualNP.Outside.L_pcx_593 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 1 ≤ q →
  let V := Fin (2*q)
  let M := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
  let cross := fun (w : M → ℤ) (X : Finset V) =>
    Finset.univ.sum (fun p : M =>
      if ∀ i : V, i ∈ X ↔ p.val i ∉ X then w p else 0)
  ∀ S : Finset V, S.card = q →
    let isolates := fun (w : M → ℤ) (t : ℤ) =>
      ∀ X : Finset V, X.card = q → cross w X = if X = S ∨ X = Sᶜ then t else 0
    (∃ w : M → ℤ, isolates w ((2 : ℤ)^(q-1)) ∧
      Finset.univ.sum (fun p => (w p).natAbs) ≤ 3^(q-1)) ∧
    (∀ (w : M → ℤ) (t : ℤ), isolates w t → (2 : ℤ)^(q-1) ∣ t)) := by
  intro q hq V M cr S hS isolates
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw, hb⟩ := gen (q - 1) (Fin (2 * q)) (by simp; omega) S (by omega)
    refine ⟨w, fun X _ => ?_, ?_⟩
    · have := hw X
      unfold cross at this
      simp only [cr]
      convert this
    · convert hb
  · intro w t hiso
    refine partb (V := Fin (2 * q)) q hq (by simp) S hS w t (fun X hX => ?_)
    have := hiso X hX
    simp only [cr] at this
    unfold cross
    convert this
