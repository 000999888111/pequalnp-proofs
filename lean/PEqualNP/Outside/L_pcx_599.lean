import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_599_aux

namespace S588
open Classical
noncomputable def B0 (q : Nat) (hq : 0 < q) : Finset (Finset (Fin (2 * q))) :=
  Finset.univ.filter (fun S => S.card = q ∧ (⟨0, by omega⟩ : Fin (2 * q)) ∈ S)

noncomputable def Bal (q : Nat) : Finset (Finset (Fin (2 * q))) :=
  Finset.univ.filter (fun S => S.card = q)

lemma card_Bal (q : Nat) : (Bal q).card = (2 * q).choose q := by
  have hEq : Bal q = Finset.powersetCard q (Finset.univ : Finset (Fin (2 * q))) := by
    ext S; simp [Bal, Finset.mem_powersetCard]
  rw [hEq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma two_mul_card_B0 (q : Nat) (hq : 0 < q) : 2 * (B0 q hq).card = (2 * q).choose q := by
  have hU : Bal q = B0 q hq ∪ (B0 q hq).image compl := by
    ext S
    simp only [Bal, B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hcard
      by_cases hv : (⟨0, by omega⟩ : Fin (2 * q)) ∈ S
      · left; exact ⟨hcard, hv⟩
      · right
        refine ⟨Sᶜ, ⟨?_, ?_⟩, compl_compl S⟩
        · rw [Finset.card_compl, Fintype.card_fin, hcard]; omega
        · simp only [Finset.mem_compl]; exact hv
    · rintro (⟨hc, _⟩ | ⟨T, ⟨hc, _⟩, rfl⟩)
      · exact hc
      · rw [Finset.card_compl, Fintype.card_fin, hc]; omega
  have hdisj : Disjoint (B0 q hq) ((B0 q hq).image compl) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hS1 hS2
    rcases hS2 with ⟨T, ⟨_, hTv⟩, rfl⟩
    exact (Finset.mem_compl.mp hS1.2) hTv
  have hcard_img : ((B0 q hq).image compl).card = (B0 q hq).card :=
    Finset.card_image_of_injective _ compl_injective
  rw [← card_Bal q, hU, Finset.card_union_of_disjoint hdisj, hcard_img]
  omega

end S588

namespace S593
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

end S593

namespace S597
theorem dep {m n : ℕ} (A : Fin m → Fin n → ℚ) (U : Finset (Fin n)) (hU : m < U.card) :
    ∃ z : Fin n → ℚ, (∀ p, p ∉ U → z p = 0) ∧ (∀ i, ∑ p, A i p * z p = 0) ∧ ∃ p ∈ U, 0 < z p := by
  have hli : ¬ LinearIndepOn ℚ (fun q : Fin n => fun i => A i q) (U : Set (Fin n)) := by
    intro hl
    have h1 := LinearIndependent.fintype_card_le_finrank hl
    rw [Module.finrank_fin_fun] at h1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h1
    omega
  rw [linearIndepOn_finset_iff] at hli
  simp only [not_forall] at hli
  obtain ⟨g, hg, q, hqU, hq⟩ := hli
  have key : ∀ s : ℚ, ∀ i, ∑ p, A i p * (if p ∈ U then s * g p else 0) = 0 := by
    intro s i
    have h1 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero]
    rw [Fintype.sum_ite_mem]
    calc ∑ p ∈ U, A i p * (s * g p) = s * ∑ p ∈ U, g p * A i p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ = 0 := by rw [h1, mul_zero]
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · refine ⟨fun p => if p ∈ U then (-1) * g p else 0, ?_, key (-1), q, hqU, ?_⟩
    · intro p hp
      simp only [hp, ite_false]
    · simp only [hqU, ite_true]
      linarith
  · refine ⟨fun p => if p ∈ U then 1 * g p else 0, ?_, key 1, q, hqU, ?_⟩
    · intro p hp
      simp only [hp, ite_false]
    · simp only [hqU, ite_true]
      linarith

theorem cara {m n : ℕ} (A : Fin m → Fin n → ℚ) : ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k →
    ∀ x : Fin n → ℚ, (∀ p, 0 ≤ x p) → (∀ p, p ∉ U → x p = 0) →
    ∃ (U' : Finset (Fin n)) (x' : Fin n → ℚ), U' ⊆ U ∧ U'.card ≤ m ∧ (∀ p, 0 ≤ x' p) ∧
      (∀ p, p ∉ U' → x' p = 0) ∧ ∀ i, ∑ p, A i p * x' p = ∑ p, A i p * x p := by
  intro k
  induction k with
  | zero =>
    intro U hU x hx0 hxU
    exact ⟨U, x, subset_refl U, by omega, hx0, hxU, fun i => rfl⟩
  | succ k ih =>
    intro U hU x hx0 hxU
    by_cases hm : U.card ≤ m
    · exact ⟨U, x, subset_refl U, hm, hx0, hxU, fun i => rfl⟩
    · obtain ⟨z, hzU, hz0, q, hqU, hq⟩ := dep A U (by omega)
      have hne : (U.filter (fun p => 0 < z p)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hqU, hq⟩⟩
      obtain ⟨p0, hp0, hmin⟩ := (U.filter (fun p => 0 < z p)).exists_min_image (fun p => x p / z p) hne
      have hp0' := Finset.mem_filter.1 hp0
      have ht0 : 0 ≤ x p0 / z p0 := div_nonneg (hx0 p0) (le_of_lt hp0'.2)
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin n → ℚ, ∀ p, x1 p = x p - x p0 / z p0 * z p := ⟨_, fun p => rfl⟩
      have hx10 : ∀ p, 0 ≤ x1 p := by
        intro p
        rw [hx1 p]
        by_cases hpU : p ∈ U
        · by_cases hzp : 0 < z p
          · have h1 := hmin p (Finset.mem_filter.2 ⟨hpU, hzp⟩)
            have h2 := (le_div_iff₀ hzp).1 h1
            linarith
          · have h3 : z p ≤ 0 := le_of_not_gt hzp
            have h4 : x p0 / z p0 * z p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h3
            linarith [hx0 p]
        · rw [hxU p hpU, hzU p hpU]
          simp
      have hx1U : ∀ p, p ∉ U.erase p0 → x1 p = 0 := by
        intro p hp
        rw [hx1 p]
        rw [Finset.mem_erase] at hp
        by_cases hpp : p = p0
        · subst hpp
          have : z p ≠ 0 := ne_of_gt hp0'.2
          field_simp
          ring
        · have hpU : p ∉ U := fun h => hp ⟨hpp, h⟩
          rw [hxU p hpU, hzU p hpU]
          simp
      have hcard : (U.erase p0).card ≤ k := by
        rw [Finset.card_erase_of_mem hp0'.1]
        omega
      obtain ⟨U', x', hU'sub, hU'card, hx'0, hx'U, hx'eq⟩ := ih (U.erase p0) hcard x1 hx10 hx1U
      refine ⟨U', x', hU'sub.trans (Finset.erase_subset _ _), hU'card, hx'0, hx'U, fun i => ?_⟩
      rw [hx'eq i]
      have e : ∀ p, A i p * x1 p = A i p * x p - x p0 / z p0 * (A i p * z p) := by
        intro p
        rw [hx1 p]
        ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hz0 i, mul_zero, sub_zero]

theorem gens {G : Type*} [AddCommGroup G] [Finite G] {ι : Type*} [DecidableEq ι] (f : ι → G)
    (X : Finset ι) :
    ∃ Y ⊆ X, AddSubgroup.closure (f '' (Y : Set ι)) = AddSubgroup.closure (f '' (X : Set ι)) ∧
      2 ^ Y.card ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, rfl, by simp⟩
  | insert x X hxX ih =>
    obtain ⟨Y, hYX, hYcl, hYcard⟩ := ih
    have hins : ∀ Z : Finset ι, AddSubgroup.closure (f '' ((insert x Z : Finset ι) : Set ι)) =
        AddSubgroup.closure {f x} ⊔ AddSubgroup.closure (f '' (Z : Set ι)) := by
      intro Z
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, AddSubgroup.closure_union]
    by_cases hx : f x ∈ AddSubgroup.closure (f '' (X : Set ι))
    · have h1 : AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) =
          AddSubgroup.closure (f '' (X : Set ι)) := by
        rw [hins, sup_eq_right]
        exact (AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hx)
      exact ⟨Y, hYX.trans (Finset.subset_insert _ _), by rw [h1, hYcl], by rw [h1]; exact hYcard⟩
    · have hxY : x ∉ Y := fun h => hxX (hYX h)
      have hle : AddSubgroup.closure (f '' (X : Set ι)) ≤
          AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) := by
        rw [hins]
        exact le_sup_right
      have hne : AddSubgroup.closure (f '' (X : Set ι)) ≠
          AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) := by
        intro heq
        apply hx
        rw [heq]
        exact AddSubgroup.subset_closure ⟨x, by simp, rfl⟩
      have hlt : Nat.card (AddSubgroup.closure (f '' (X : Set ι))) <
          Nat.card (AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι))) := by
        by_contra hc
        exact hne (AddSubgroup.eq_of_le_of_card_ge hle (not_lt.1 hc))
      obtain ⟨c, hc⟩ := AddSubgroup.card_dvd_of_le hle
      refine ⟨insert x Y, Finset.insert_subset_insert _ hYX, by rw [hins, hins, hYcl], ?_⟩
      rw [Finset.card_insert_of_notMem hxY, pow_succ, hc]
      rw [hc] at hlt
      have hc2 : 1 < c := by
        apply Nat.lt_of_mul_lt_mul_left (a := Nat.card (AddSubgroup.closure (f '' (X : Set ι))))
        rw [mul_one]
        exact hlt
      calc 2 ^ Y.card * 2 ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) * 2 :=
            Nat.mul_le_mul_right 2 hYcard
        _ ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) * c := Nat.mul_le_mul_left _ hc2

theorem rep {G : Type*} [AddCommGroup G] {ι : Type*} [DecidableEq ι] (f : ι → G) (Y : Finset ι)
    (x : G) (hx : x ∈ AddSubgroup.closure (f '' (Y : Set ι))) :
    ∃ c : ι → ℤ, x = ∑ p ∈ Y, c p • f p := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    refine ⟨fun q => if q = p then 1 else 0, ?_⟩
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_coe] at hp
    simp [hp]
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨d, rfl⟩ := hz
    exact ⟨c + d, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  | neg y _ hy =>
    obtain ⟨c, rfl⟩ := hy
    exact ⟨-c, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]⟩

theorem resid {m n : ℕ} (D : ℕ) [NeZero D] (a : Fin m → Fin n → ℤ) (Gs : Finset (Fin n))
    (hGs : AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        (Gs : Set (Fin n))) =
      AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        ((Finset.univ : Finset (Fin n)) : Set (Fin n))))
    (z : Fin n → ℤ) :
    ∃ c : Fin n → ℤ, (∀ p, 0 ≤ c p) ∧ (∀ p, p ∈ Gs → c p ≤ (D:ℤ) - 1) ∧
      (∀ p, p ∉ Gs → c p = 0) ∧ ∀ i, (D : ℤ) ∣ ∑ p, a i p * z p - ∑ p, a i p * c p := by
  have hDpos : (0:ℤ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hmem : (fun i => ((∑ p, a i p * z p : ℤ) : ZMod D)) ∈ AddSubgroup.closure
      ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) '' (Gs : Set (Fin n))) := by
    rw [hGs]
    have : (fun i => ((∑ p, a i p * z p : ℤ) : ZMod D)) =
        ∑ p, z p • (fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) p := by
      ext i
      simp only [Finset.sum_apply, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    rw [this]
    exact AddSubgroup.sum_mem _ (fun p _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_univ p)))) _)
  obtain ⟨c, hc⟩ := rep _ Gs _ hmem
  refine ⟨fun p => if p ∈ Gs then c p % (D:ℤ) else 0, ?_, ?_, ?_, ?_⟩
  · intro p
    dsimp only
    split_ifs
    · exact Int.emod_nonneg _ (ne_of_gt hDpos)
    · exact le_refl 0
  · intro p hp
    dsimp only
    rw [ite_eq_left hp]
    have := Int.emod_lt_of_pos (c p) hDpos
    omega
  · intro p hp
    dsimp only
    rw [ite_eq_right hp]
  · intro i
    have h1 : (D:ℤ) ∣ ∑ p, a i p * z p - ∑ p ∈ Gs, c p * a i p := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrFun hc i
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, zsmul_eq_mul] at this
      push_cast at this ⊢
      rw [this, sub_self]
    have h2 : (D:ℤ) ∣ ∑ p ∈ Gs, c p * a i p -
        ∑ p, a i p * (if p ∈ Gs then c p % (D:ℤ) else 0) := by
      have e : ∑ p, a i p * (if p ∈ Gs then c p % (D:ℤ) else 0) =
          ∑ p ∈ Gs, a i p * (c p % (D:ℤ)) := by
        simp only [mul_ite, mul_zero]
        rw [Fintype.sum_ite_mem]
      rw [e, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro p _
      have : c p * a i p - a i p * (c p % (D:ℤ)) = (D:ℤ) * (c p / D * a i p) := by
        rw [Int.emod_def]
        ring
      rw [this]
      exact ⟨_, rfl⟩
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

theorem arith (m D L h N A B : ℤ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hL : 1 ≤ L) (hh : 0 ≤ h)
    (hN : N ≤ (m-1) * A + (D-1) * B) (hA : A ≤ m * L) (hB : B ≤ h * m) :
    1 + m * N ≤ m^2 * ((m+D)*L + h*D) := by
  have h1 : m * N ≤ m * ((m-1) * A + (D-1) * B) := mul_le_mul_of_nonneg_left hN (by linarith)
  have h2 : (m-1) * A ≤ (m-1) * (m * L) := mul_le_mul_of_nonneg_left hA (by linarith)
  have h3 : (D-1) * B ≤ (D-1) * (h * m) := mul_le_mul_of_nonneg_left hB (by linarith)
  have h4 : m * ((m-1) * A + (D-1) * B) ≤ m * ((m-1) * (m * L) + (D-1) * (h * m)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 1 ≤ m * L := by nlinarith
  have h5' : 1 ≤ m^2 * L := by nlinarith
  have h6 : 0 ≤ m^2 * L * D := by positivity
  have h7 : 0 ≤ m^2 * h := by positivity
  nlinarith

theorem iso_comb {m n : ℕ} (a g : Fin m → Fin n → ℤ) (D : ℤ) (hg1 : ∀ i, ∑ p, a i p * g i p = D)
    (hg2 : ∀ i j, j ≠ i → ∑ p, a j p * g i p = 0) (y : Fin m → ℤ) (j : Fin m) :
    ∑ p, a j p * ∑ i, y i * g i p = D * y j := by
  calc ∑ p, a j p * ∑ i, y i * g i p = ∑ p, ∑ i, y i * (a j p * g i p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i, ∑ p, y i * (a j p * g i p) := Finset.sum_comm
    _ = ∑ i, y i * ∑ p, a j p * g i p := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = y j * ∑ p, a j p * g j p := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          rw [hg2 i j (Ne.symm hij), mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    _ = D * y j := by rw [hg1 j, mul_comm]

set_option maxHeartbeats 4000000 in
theorem main (m n h L : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Fin m → Fin n → ℤ)
    (ha : ∀ i p, a i p = 0 ∨ a i p = 1)
    (k : ℤ) (hk0 : 0 < k) (hkc : ∀ p, ∑ i, a i p = k)
    (hsym : ∀ p p' : Fin n, ∃ (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)), π p = p' ∧
      ∀ i x, a (ρ i) (π x) = a i x)
    (g : Fin m → Fin n → ℤ)
    (hg1 : ∀ i, ∑ p, a i p * g i p = (2:ℤ)^h)
    (hg2 : ∀ i j, j ≠ i → ∑ p, a j p * g i p = 0)
    (hgL : ∀ i, ∑ p, (g i p).natAbs ≤ L) :
    ∃ S : Finset (Fin n), S.card ≤ m*(L+h+1) ∧
      ∀ r : ℕ, (m:ℤ)^2*(((m:ℤ)+(2:ℤ)^h)*(L:ℤ)+(h:ℤ)*(2:ℤ)^h) ≤ (r:ℤ) →
        (∃ z : Fin n → ℤ, ∑ p, z p = (r:ℤ) ∧ ∀ i, (n:ℤ) * ∑ p, a i p * z p = (r:ℤ) * ∑ p, a i p) →
        ∃ w : Fin n → ℤ, (∑ p, w p = (r:ℤ) ∧ ∀ i, (n:ℤ) * ∑ p, a i p * w p = (r:ℤ) * ∑ p, a i p) ∧
          (∀ p, 0 ≤ w p) ∧ ∀ p, p ∉ S → w p = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2^h := ⟨_, rfl⟩
  have hDz' : ((D:ℕ):ℤ) = (2:ℤ)^h := by rw [hD]; push_cast; rfl
  rw [← hDz']
  rw [← hDz'] at hg1
  have hDpos : 0 < D := by rw [hD]; positivity
  have : NeZero D := ⟨by omega⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    have hL0 : L = 0 := by omega
    have hz : ∀ p, g ⟨0, hm⟩ p = 0 := by
      intro p
      have := hgL ⟨0, hm⟩
      rw [hL0, Nat.le_zero, Finset.sum_eq_zero_iff] at this
      exact Int.natAbs_eq_zero.1 (this p (Finset.mem_univ p))
    have := hg1 ⟨0, hm⟩
    simp only [hz, mul_zero, Finset.sum_const_zero] at this
    have : (0:ℤ) < (D:ℤ) := by exact_mod_cast hDpos
    omega
  obtain ⟨Gs, -, hGs, hGcard⟩ :=
    gens (fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) Finset.univ
  have hGs_card : Gs.card ≤ h * m := by
    have h1 : Nat.card (AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        ((Finset.univ : Finset (Fin n)) : Set (Fin n)))) ≤ D ^ m := by
      calc _ ≤ Nat.card (Fin m → ZMod D) := AddSubgroup.card_le_card_addGroup _
        _ = D ^ m := by simp [Nat.card_eq_fintype_card, ZMod.card]
    have h2 : 2 ^ Gs.card ≤ 2 ^ (h * m) := by
      rw [pow_mul, ← hD]
      exact hGcard.trans h1
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 h2
  have hres := resid D a Gs hGs
  have hA0 : ∀ i p, (0:ℚ) ≤ (a i p : ℚ) := fun i p => by rcases ha i p with h | h <;> simp [h]
  have hA1 : ∀ i p, (a i p : ℚ) ≤ 1 := fun i p => by rcases ha i p with h | h <;> simp [h]
  have colq : ∀ x : Fin n → ℚ, ∑ i, ∑ p, (a i p : ℚ) * x p = (k:ℚ) * ∑ p, x p := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hkc p
  have colz : ∀ x : Fin n → ℤ, ∑ i, ∑ p, a i p * x p = k * ∑ p, x p := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul, hkc p]
  have hk0q : (k:ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hmq : (1:ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨U0, v, -, hU0, hv0, hvU, hveq⟩ := cara (fun i p => (a i p : ℚ)) n Finset.univ (by simp)
    (fun _ => (1:ℚ)) (fun _ => zero_le_one) (fun p hp => absurd (Finset.mem_univ p) hp)
  have hveq' : ∀ i, ∑ p, (a i p : ℚ) * v p = ∑ p, (a i p : ℚ) := by
    intro i
    have := hveq i
    simp only [mul_one] at this
    exact this
  have hvsum : ∑ p, v p = (n : ℚ) := by
    have h3 : ∑ i, ∑ p, (a i p : ℚ) * v p = ∑ i, ∑ p, (a i p : ℚ) * (fun _ => (1:ℚ)) p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hveq' i]
      simp
    rw [colq v, colq (fun _ => (1:ℚ))] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
    exact mul_left_cancel₀ hk0q h3
  obtain ⟨q, -, hq⟩ : ∃ q ∈ U0, (n:ℚ) ≤ m * v q := by
    have hsU : ∑ p ∈ U0, v p = ∑ p, v p :=
      Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => hvU p hp)
    have hne : U0.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, hvsum] at hsU
      linarith
    refine Finset.exists_le_of_sum_le (f := fun _ => (n:ℚ)) (g := fun q => (m:ℚ) * v q) hne ?_
    show ∑ i ∈ U0, (n:ℚ) ≤ ∑ i ∈ U0, (m:ℚ) * v i
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsU, hvsum]
    have : (U0.card : ℚ) ≤ m := by exact_mod_cast hU0
    exact mul_le_mul_of_nonneg_right this hnq.le
  have hcopy : ∀ p, ∃ V : Fin n → ℚ, (∀ x, 0 ≤ V x) ∧
      (∀ i, ∑ x, (a i x : ℚ) * V x = ∑ x, (a i x : ℚ)) ∧ (n:ℚ) ≤ m * V p := by
    intro p
    obtain ⟨π, ρ, hπ, hρ⟩ := hsym q p
    refine ⟨fun x => v (π.symm x), fun x => hv0 _, ?_, ?_⟩
    · intro i
      have e1 : ∑ x, (a i x : ℚ) * v (π.symm x) = ∑ y, (a i (π y) : ℚ) * v y := by
        rw [← Equiv.sum_comp π]
        simp only [Equiv.symm_apply_apply]
      have e2 : ∀ y, a i (π y) = a (ρ.symm i) y := by
        intro y
        have := hρ (ρ.symm i) y
        rwa [Equiv.apply_symm_apply] at this
      have e3 : ∑ x, (a i x : ℚ) = ∑ y, (a i (π y) : ℚ) :=
        (Equiv.sum_comp π (fun x => (a i x : ℚ))).symm
      rw [e1, e3]
      simp only [e2]
      exact hveq' (ρ.symm i)
    · have : π.symm p = q := by rw [← hπ, Equiv.symm_apply_apply]
      simp only [this]
      exact hq
  choose V hV0 hVeq hVp using hcopy
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℤ, ∀ p, R p = ((m:ℤ) - 1) * ∑ i, |g i p| := ⟨_, fun p => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℤ, ∀ p, μ p = R p + (if p ∈ Gs then (D:ℤ) - 1 else 0) :=
    ⟨_, fun p => rfl⟩
  have hmz : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hDz : (1:ℤ) ≤ D := by exact_mod_cast hDpos
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    rw [hR p]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    rw [hμ p]
    have := hR0 p
    split_ifs <;> linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ∑ p, μ p := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Finset.sum_nonneg (fun p _ => hμ0 p)
  have hNq : (N:ℚ) = ∑ p, (μ p : ℚ) := by rw [hN]; push_cast; rfl
  have hsumabs : ∑ p, ∑ i, |g i p| ≤ (m:ℤ) * L := by
    rw [Finset.sum_comm]
    have e : ∀ i, (((∑ p, (g i p).natAbs : ℕ) : ℤ)) = ∑ p, |g i p| := fun i => by
      rw [Nat.cast_sum]
      simp only [Int.natCast_natAbs]
    calc ∑ i, ∑ p, |g i p| = ∑ i, ((∑ p, (g i p).natAbs : ℕ) : ℤ) := by simp only [e]
      _ ≤ ∑ i : Fin m, (L : ℤ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast hgL i)
      _ = m * L := by simp
  have hNb : N ≤ ((m:ℤ) - 1) * (m * L) + ((D:ℤ) - 1) * (h * m) := by
    have e : N = ((m:ℤ) - 1) * ∑ p, ∑ i, |g i p| + ((D:ℤ) - 1) * Gs.card := by
      rw [hN]
      simp only [hμ, hR, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]
    have h1 : ((m:ℤ) - 1) * ∑ p, ∑ i, |g i p| ≤ ((m:ℤ) - 1) * (m * L) :=
      mul_le_mul_of_nonneg_left hsumabs (by linarith)
    have h2 : ((D:ℤ) - 1) * Gs.card ≤ ((D:ℤ) - 1) * (h * m) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hGs_card) (by linarith)
    linarith
  have hbig : (1:ℤ) + m * N ≤ (m:ℤ)^2 * ((m + D) * L + h * D) :=
    arith m D L h N _ _ hmz hDz (by exact_mod_cast hL) (by positivity) hNb le_rfl le_rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℚ, ∀ x, F x = 1 + ∑ p, (μ p : ℚ) * (m * V p x) - n * μ x :=
    ⟨_, fun x => rfl⟩
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    have h1 : (μ x : ℚ) * (m * V x x) ≤ ∑ p, (μ p : ℚ) * (m * V p x) :=
      Finset.single_le_sum (f := fun p => (μ p : ℚ) * (m * V p x))
        (fun p _ => mul_nonneg (by exact_mod_cast hμ0 p) (mul_nonneg (by positivity) (hV0 p x)))
        (Finset.mem_univ x)
    have h2 : (n:ℚ) * μ x ≤ (μ x : ℚ) * (m * V x x) := by
      have h3 := hVp x
      have h4 : (0:ℚ) ≤ μ x := by exact_mod_cast hμ0 x
      have := mul_le_mul_of_nonneg_left h3 h4
      linarith
    rw [hF x]
    linarith
  have hMF : ∀ i, ∑ x, (a i x : ℚ) * F x =
      (1 + m * N) * ∑ x, (a i x : ℚ) - n * ∑ x, (a i x : ℚ) * μ x := by
    intro i
    have e1 : ∀ x, (a i x : ℚ) * F x = (a i x : ℚ) + ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) -
        n * ((a i x : ℚ) * μ x) := by
      intro x
      rw [hF x]
      have : (a i x : ℚ) * ∑ p, (μ p : ℚ) * (m * V p x) =
          ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
      rw [← this]
      ring
    have e2 : ∑ x, ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) = m * N * ∑ x, (a i x : ℚ) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hVeq]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← hNq]
      ring
    have e3 : ∑ x, (n:ℚ) * ((a i x : ℚ) * μ x) = n * ∑ x, (a i x : ℚ) * μ x := by
      rw [Finset.mul_sum]
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, e3]
    ring
  obtain ⟨T, F', -, hT, hF'0, hF'T, hF'eq⟩ := cara (fun i p => (a i p : ℚ)) n Finset.univ (by simp)
    F hF0 (fun p hp => absurd (Finset.mem_univ p) hp)
  have hF'eq' : ∀ i, ∑ p, (a i p : ℚ) * F' p = ∑ p, (a i p : ℚ) * F p := hF'eq
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin n → ℚ, ∀ x, Φ x = n * μ x + F' x := ⟨_, fun x => rfl⟩
  have hMΦ : ∀ i, ∑ x, (a i x : ℚ) * Φ x = (1 + m * N) * ∑ x, (a i x : ℚ) := by
    intro i
    have e1 : ∀ x, (a i x : ℚ) * Φ x = n * ((a i x : ℚ) * μ x) + (a i x : ℚ) * F' x := by
      intro x
      rw [hΦ x]
      ring
    simp only [e1, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hF'eq' i, hMF i]
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n), Q = Finset.univ.filter (fun p => ∃ i, g i p ≠ 0) :=
    ⟨_, rfl⟩
  have hQcard : Q.card ≤ m * L := by
    rw [hQ]
    calc (Finset.univ.filter (fun p => ∃ i, g i p ≠ 0)).card
          = ∑ p ∈ Finset.univ.filter (fun p => ∃ i, g i p ≠ 0), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ i, g i p ≠ 0), ∑ i, (g i p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hp).2
          have : 1 ≤ (g i p).natAbs := Int.natAbs_pos.2 hi
          exact this.trans (Finset.single_le_sum (f := fun i => (g i p).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      _ ≤ ∑ p, ∑ i, (g i p).natAbs := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i, ∑ p, (g i p).natAbs := Finset.sum_comm
      _ ≤ ∑ i : Fin m, L := Finset.sum_le_sum (fun i _ => hgL i)
      _ = m * L := by simp
  have hQg : ∀ p, p ∉ Q → ∀ i, g i p = 0 := by
    intro p hp i
    by_contra hne
    exact hp (hQ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ p, i, hne⟩)
  refine ⟨Gs ∪ Q ∪ T, ?_, ?_⟩
  · calc (Gs ∪ Q ∪ T).card ≤ (Gs ∪ Q).card + T.card := Finset.card_union_le _ _
      _ ≤ Gs.card + Q.card + T.card := by have := Finset.card_union_le Gs Q; omega
      _ ≤ h * m + m * L + m := by linarith
      _ = m * (L + h + 1) := by ring
  · intro r hr hz
    obtain ⟨z, hz1, hz2⟩ := hz
    have hrN : (1:ℚ) + m * N ≤ r := by
      have h3 : (1:ℤ) + m * N ≤ r := le_trans hbig hr
      exact_mod_cast h3
    have hpos : (0:ℚ) < 1 + m * N := by
      have : (0:ℚ) ≤ N := by exact_mod_cast hN0
      have : (0:ℚ) ≤ m * N := mul_nonneg (by linarith) this
      linarith
    obtain ⟨c, hc0, hcD, hcG, hcdiv⟩ := hres (fun p => z p - R p)
    obtain ⟨Zt, hZt⟩ : ∃ Zt : Fin m → ℤ, ∀ i,
        Zt i = ∑ p, a i p * (z p - R p) - ∑ p, a i p * c p := ⟨_, fun i => rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ lam : ℚ, lam = r / (n * (1 + m * N)) := ⟨_, rfl⟩
    have hlam0 : 0 ≤ lam := by
      rw [hlam]
      exact div_nonneg (Nat.cast_nonneg r) (le_of_lt (mul_pos hnq hpos))
    have hlamn : 1 ≤ lam * n := by
      rw [hlam, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hnq hpos)]
      have := mul_le_mul_of_nonneg_right hrN hnq.le
      linarith
    obtain ⟨X', hX'⟩ : ∃ X' : Fin n → ℚ, ∀ p, X' p = lam * Φ p - R p - c p := ⟨_, fun p => rfl⟩
    have hX'0 : ∀ p, 0 ≤ X' p := by
      intro p
      have h1 : (μ p : ℚ) ≤ lam * Φ p := by
        rw [hΦ p]
        have hμq : (0:ℚ) ≤ μ p := by exact_mod_cast hμ0 p
        have := mul_nonneg (sub_nonneg.2 hlamn) hμq
        have := mul_nonneg hlam0 (hF'0 p)
        linarith
      have h2 : (R p : ℚ) + c p ≤ μ p := by
        have : R p + c p ≤ μ p := by
          rw [hμ p]
          split_ifs with hp
          · linarith [hcD p hp]
          · rw [hcG p hp]
        exact_mod_cast this
      rw [hX' p]
      linarith
    have hX'S : ∀ p, p ∉ Gs ∪ Q ∪ T → X' p = 0 := by
      intro p hp
      simp only [Finset.mem_union, not_or] at hp
      obtain ⟨⟨hpG, hpQ⟩, hpT⟩ := hp
      have hg0 := hQg p hpQ
      have hRp : R p = 0 := by rw [hR p]; simp [hg0]
      have hμp : μ p = 0 := by rw [hμ p, hRp]; simp [hpG]
      rw [hX' p, hΦ p, hμp, hF'T p hpT, hRp, hcG p hpG]
      simp
    have hMX' : ∀ i, ∑ p, (a i p : ℚ) * X' p = (Zt i : ℚ) := by
      intro i
      have e1 : ∀ p, (a i p : ℚ) * X' p =
          lam * ((a i p : ℚ) * Φ p) - (a i p : ℚ) * R p - (a i p : ℚ) * c p := by
        intro p
        rw [hX' p]
        ring
      simp only [e1, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hMΦ i, hZt i]
      have hq : (n:ℚ) * ∑ p, (a i p : ℚ) * (z p : ℚ) = (r:ℚ) * ∑ p, (a i p : ℚ) := by
        have := hz2 i
        exact_mod_cast this
      have e2 : lam * ((1 + m * N) * ∑ x, (a i x : ℚ)) = ∑ p, (a i p : ℚ) * (z p : ℚ) := by
        rw [hlam, div_mul_eq_mul_div, div_eq_iff (ne_of_gt (mul_pos hnq hpos))]
        have : (r:ℚ) * ((1 + m * N) * ∑ x, (a i x : ℚ)) =
            ((r:ℚ) * ∑ x, (a i x : ℚ)) * (1 + m * N) := by ring
        rw [this, ← hq]
        ring
      rw [e2]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
    obtain ⟨U2, X2, hU2S, hU2, hX20, hX2U, hX2eq⟩ := cara (fun i p => (a i p : ℚ))
      (Gs ∪ Q ∪ T).card (Gs ∪ Q ∪ T) le_rfl X' hX'0 hX'S
    have hX2eq' : ∀ i, ∑ p, (a i p : ℚ) * X2 p = (Zt i : ℚ) := fun i => (hX2eq i).trans (hMX' i)
    have hDq : (0:ℚ) < D := by exact_mod_cast hDpos
    obtain ⟨fl, hfl⟩ : ∃ fl : Fin n → ℤ, ∀ p, fl p = ⌊X2 p / D⌋ := ⟨_, fun p => rfl⟩
    have hfl0 : ∀ p, 0 ≤ fl p := fun p => by
      rw [hfl p]
      exact Int.floor_nonneg.2 (div_nonneg (hX20 p) hDq.le)
    have hfl1 : ∀ p, (D:ℚ) * fl p ≤ X2 p := fun p => by
      rw [hfl p]
      have := Int.floor_le (X2 p / D)
      rw [le_div_iff₀ hDq] at this
      linarith
    have hfl2 : ∀ p, X2 p < (D:ℚ) * fl p + D := fun p => by
      rw [hfl p]
      have := Int.lt_floor_add_one (X2 p / D)
      rw [div_lt_iff₀ hDq] at this
      linarith
    have hflU : ∀ p, p ∉ U2 → fl p = 0 := fun p hp => by
      rw [hfl p, hX2U p hp]
      simp
    have hdiv : ∀ i, (D:ℤ) ∣ Zt i - ∑ p, a i p * (D * fl p) := by
      intro i
      apply dvd_sub
      · rw [hZt i]
        exact hcdiv i
      · apply Finset.dvd_sum
        intro p _
        exact ⟨a i p * fl p, by ring⟩
    choose y hy using hdiv
    have hyq : ∀ i, (D:ℚ) * y i = ∑ p, (a i p : ℚ) * (X2 p - D * fl p) := by
      intro i
      have h1 := congrArg (fun x : ℤ => (x : ℚ)) (hy i)
      push_cast at h1
      rw [← h1, ← hX2eq' i, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    have hy0 : ∀ i, 0 ≤ y i := by
      intro i
      have h1 : (0:ℚ) ≤ ∑ p, (a i p : ℚ) * (X2 p - D * fl p) :=
        Finset.sum_nonneg (fun p _ => mul_nonneg (hA0 i p) (by linarith [hfl1 p]))
      rw [← hyq i] at h1
      have : (0:ℚ) ≤ y i := by
        by_contra hneg
        have := mul_neg_of_pos_of_neg hDq (lt_of_not_ge hneg)
        linarith
      exact_mod_cast this
    have hym : ∀ i, y i ≤ (m:ℤ) - 1 := by
      intro i
      have h1 : ∑ p, (a i p : ℚ) * (X2 p - D * fl p) =
          ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        rw [hX2U p hp, hflU p hp]
        simp
      have h2 : ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) < D * m := by
        rcases U2.eq_empty_or_nonempty with he | hne
        · rw [he, Finset.sum_empty]
          positivity
        · calc ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) < ∑ p ∈ U2, (D:ℚ) := by
                apply Finset.sum_lt_sum_of_nonempty hne
                intro p _
                have h7 : (a i p : ℚ) * (X2 p - D * fl p) ≤ 1 * (X2 p - D * fl p) :=
                  mul_le_mul_of_nonneg_right (hA1 i p) (by linarith [hfl1 p])
                linarith [hfl2 p]
            _ = U2.card * D := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ D * m := by
                have : (U2.card : ℚ) ≤ m := by exact_mod_cast hU2
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left this hDq.le
      rw [← h1, ← hyq i] at h2
      have h3 : (y i : ℚ) < m := lt_of_mul_lt_mul_left h2 hDq.le
      have h4 : y i < (m:ℤ) := by exact_mod_cast h3
      omega
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ p, w p = R p + c p + D * fl p + ∑ i, y i * g i p :=
      ⟨_, fun p => rfl⟩
    have hMw : ∀ j, ∑ p, a j p * w p = ∑ p, a j p * z p := by
      intro j
      have e1 : ∀ p, a j p * w p = a j p * R p + a j p * c p + a j p * (D * fl p) +
          a j p * ∑ i, y i * g i p := by
        intro p
        rw [hw p]
        ring
      simp only [e1, Finset.sum_add_distrib]
      rw [iso_comb a g (D:ℤ) hg1 hg2 y j]
      have h1 := hy j
      rw [hZt j] at h1
      have e2 : ∑ p, a j p * (z p - R p) = ∑ p, a j p * z p - ∑ p, a j p * R p := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [e2] at h1
      linarith
    refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h3 : ∑ i, ∑ p, a i p * w p = ∑ i, ∑ p, a i p * z p :=
        Finset.sum_congr rfl (fun i _ => hMw i)
      rw [colz w, colz z, hz1] at h3
      exact mul_left_cancel₀ hk0.ne' h3
    · intro i
      rw [hMw i]
      exact hz2 i
    · intro p
      rw [hw p]
      have h1 : 0 ≤ R p + ∑ i, y i * g i p := by
        rw [hR p, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_nonneg
        intro i _
        have h2 := hy0 i
        have h3 := hym i
        have h4 := neg_abs_le (g i p)
        have h5 := abs_nonneg (g i p)
        have h6 : y i * (-|g i p|) ≤ y i * g i p := mul_le_mul_of_nonneg_left h4 h2
        have h7 : y i * |g i p| ≤ ((m:ℤ) - 1) * |g i p| := mul_le_mul_of_nonneg_right h3 h5
        linarith
      have h8 : (0:ℤ) ≤ D * fl p := mul_nonneg (by positivity) (hfl0 p)
      have e : R p + c p + D * fl p + ∑ i, y i * g i p = (R p + ∑ i, y i * g i p) + c p + D * fl p := by
        ring
      rw [e]
      exact add_nonneg (add_nonneg h1 (hc0 p)) h8
    · intro p hp
      have hp' := hp
      simp only [Finset.mem_union, not_or] at hp'
      obtain ⟨⟨hpG, hpQ⟩, hpT⟩ := hp'
      have hg0 := hQg p hpQ
      have hRp : R p = 0 := by rw [hR p]; simp [hg0]
      have hpU2 : p ∉ U2 := fun h => hp (hU2S h)
      rw [hw p, hRp, hcG p hpG, hflU p hpU2]
      simp [hg0]

end S597

namespace S594
section TwoAdic

def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n

lemma popcount_zero : popcount 0 = 0 := by rw [popcount]; rfl

lemma popcount_eq (n : ℕ) (hn : 0 < n) : popcount n = n % 2 + popcount (n / 2) := by
  rw [popcount]; simp [show n ≠ 0 by omega]

lemma popcount_pos (n : ℕ) (hn : 0 < n) : 0 < popcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [popcount_eq n hn]
    by_cases hodd : n % 2 = 1
    · omega
    · have hdiv : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
      have := ih (n / 2) hlt hdiv
      omega

lemma popcount_two_mul (m : ℕ) : popcount (2 * m) = popcount m := by
  cases m with
  | zero => simp [popcount_zero]
  | succ k =>
    rw [popcount_eq (2 * (k + 1)) (by omega)]
    simp

lemma popcount_two_mul_add_one (m : ℕ) : popcount (2 * m + 1) = 1 + popcount m := by
  rw [popcount_eq (2 * m + 1) (by omega)]
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]

lemma two_pow_popcount_le (n : ℕ) : 2 ^ popcount n ≤ n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [popcount_zero]
    | succ m =>
      rw [popcount_eq (m + 1) (by omega)]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by norm_num)
      have hih := ih ((m + 1) / 2) hlt
      rw [pow_add]
      by_cases hmod : (m + 1) % 2 = 0
      · rw [hmod, pow_zero, one_mul]; omega
      · have hmod1 : (m + 1) % 2 = 1 := by omega
        rw [hmod1, pow_one]; omega

lemma fact_two_double (m : ℕ) :
    ((2 * m).factorial).factorization 2 = m + (m.factorial).factorization 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have h1 : (2 * (k + 1)).factorial = 2 * (k + 1) * (2 * k + 1) * (2 * k).factorial := by
      have : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1]
    have hne1 : 2 ≠ 0 := by norm_num
    have hne2 : k + 1 ≠ 0 := by omega
    have hne3 : 2 * k + 1 ≠ 0 := by omega
    have hne4 : (2 * k).factorial ≠ 0 := Nat.factorial_ne_zero _
    rw [Nat.factorization_mul (by positivity) hne4,
      Nat.factorization_mul (by positivity) hne3,
      Nat.factorization_mul hne1 hne2]
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h22 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
    have hodd : (2 * k + 1).factorization 2 = 0 := by
      rw [Nat.factorization_eq_zero_of_not_dvd]
      omega
    have hkfact : ((k + 1).factorial).factorization 2 =
        (k + 1).factorization 2 + (k.factorial).factorization 2 := by
      rw [Nat.factorial_succ, Nat.factorization_mul hne2 (Nat.factorial_ne_zero k)]
      simp
    omega

lemma fact_two_add_popcount (n : ℕ) : (n.factorial).factorization 2 + popcount n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [popcount_zero]
    | succ m =>
      by_cases heven : (m + 1) % 2 = 0
      · set k := (m + 1) / 2
        have hmk : m + 1 = 2 * k := by omega
        have hlt : k < m + 1 := by omega
        have hih := ih k hlt
        rw [hmk, fact_two_double k, popcount_two_mul k]
        omega
      · set k := m / 2
        have hmk : m + 1 = 2 * k + 1 := by omega
        have hlt : k < m + 1 := by omega
        have hih := ih k hlt
        rw [hmk, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
        simp only [Finsupp.coe_add, Pi.add_apply]
        have hodd : (2 * k + 1).factorization 2 = 0 := by
          rw [Nat.factorization_eq_zero_of_not_dvd]; omega
        rw [hodd, fact_two_double k, popcount_two_mul_add_one k]
        omega

lemma central_binom_two (j : ℕ) : ((2 * j).choose j).factorization 2 = popcount j := by
  have hmul : (2 * j).choose j * (j.factorial * j.factorial) = (2 * j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at h
    linarith [h]
  have hpos1 : (2 * j).choose j ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hpos2 : j.factorial * j.factorial ≠ 0 := Nat.mul_ne_zero (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero j)
  have hfac := congrArg (fun x => x.factorization 2) hmul
  rw [Nat.factorization_mul hpos1 hpos2, Nat.factorization_mul (Nat.factorial_ne_zero j) (Nat.factorial_ne_zero j)] at hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at hfac
  have h1 := fact_two_add_popcount j
  have h2 := fact_two_add_popcount (2 * j)
  rw [popcount_two_mul j] at h2
  omega

lemma fact_q_two_eq (q : ℕ) :
    (q.factorial).factorization 2 + ((2 * (q / 2)).choose (q / 2)).factorization 2 = 2 * (q / 2) := by
  rw [central_binom_two]
  have h1 := fact_two_add_popcount q
  by_cases heven : q % 2 = 0
  · have hq : q = 2 * (q / 2) := by omega
    have hp : popcount q = popcount (q / 2) := by conv_lhs => rw [hq]; exact popcount_two_mul (q / 2)
    omega
  · have hq : q = 2 * (q / 2) + 1 := by omega
    have hp : popcount q = 1 + popcount (q / 2) := by conv_lhs => rw [hq]; exact popcount_two_mul_add_one (q / 2)
    omega

lemma fact_q_two_le (q : ℕ) (hq : 1 ≤ q) : (q.factorial).factorization 2 ≤ q - 1 := by
  have h1 := fact_two_add_popcount q
  have h2 := popcount_pos q (by omega)
  omega

lemma part1_bound (j : ℕ) :
    4 ^ j ≤ (2 * j + 1) * (j + 1) * ((2 * j).choose j / 2 ^ ((2 * j).choose j).factorization 2) := by
  set c := (2 * j).choose j
  set v := c.factorization 2
  set B := c / 2 ^ v
  have hdvd : 2 ^ v ∣ c := Nat.ordProj_dvd c 2
  have hc_eq : 2 ^ v * B = c := Nat.mul_div_cancel' hdvd
  have hv_le : 2 ^ v ≤ j + 1 := by
    dsimp only [v, c]
    rw [central_binom_two j]
    exact two_pow_popcount_le j
  have hsum : 4 ^ j = ∑ i ∈ Finset.range (2 * j + 1), (2 * j).choose i := by
    rw [Nat.sum_range_choose (2 * j)]
    have : 4 ^ j = (2 ^ 2) ^ j := by norm_num
    rw [this, ← pow_mul]
  have hle_c : ∀ i, (2 * j).choose i ≤ c := fun i => by
    dsimp only [c]
    have := Nat.choose_le_middle i (2 * j)
    simpa [Nat.mul_div_cancel_left j (by norm_num : 0 < 2)] using this
  have h4j_le : 4 ^ j ≤ (2 * j + 1) * c := by
    rw [hsum]
    calc ∑ i ∈ Finset.range (2 * j + 1), (2 * j).choose i
        ≤ ∑ _i ∈ Finset.range (2 * j + 1), c := Finset.sum_le_sum (fun i _ => hle_c i)
      _ = (2 * j + 1) * c := by simp
  calc 4 ^ j ≤ (2 * j + 1) * c := h4j_le
    _ = (2 * j + 1) * (2 ^ v * B) := by rw [hc_eq]
    _ = (2 * j + 1) * 2 ^ v * B := by ring
    _ ≤ (2 * j + 1) * (j + 1) * B := Nat.mul_le_mul_right B (Nat.mul_le_mul_left (2 * j + 1) hv_le)

lemma choose_ratio_step (q k : ℕ) (hk : k < q) :
    (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) =
      (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) := by
  have h1 : (2 * q).choose (2 * (k + 1)) * ((2 * (k + 1)).factorial * (2 * q - 2 * (k + 1)).factorial) =
      (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * (k + 1) ≤ 2 * q by omega); linarith
  have h2 : (2 * q).choose (2 * k) * ((2 * k).factorial * (2 * q - 2 * k).factorial) =
      (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * k ≤ 2 * q by omega); linarith
  have h3 : q.choose (k + 1) * ((k + 1).factorial * (q - (k + 1)).factorial) =
      q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ q by omega); linarith
  have h4 : q.choose k * (k.factorial * (q - k).factorial) =
      q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ q by omega); linarith
  have hf1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [this, Nat.factorial_succ, Nat.factorial_succ]; ring
  have hf2 : (2 * q - 2 * k).factorial = (2 * q - 2 * k) * (2 * q - 2 * k - 1) * (2 * q - 2 * (k + 1)).factorial := by
    have ha : (2 * q - 2 * k).factorial = (2 * q - 2 * k) * (2 * q - 2 * k - 1).factorial := by
      have h1' : 2 * q - 2 * k = (2 * q - 2 * k - 1) + 1 := by omega
      conv_lhs => rw [h1', Nat.factorial_succ]
      rw [← h1']
    have hb : (2 * q - 2 * k - 1).factorial = (2 * q - 2 * k - 1) * (2 * q - 2 * (k + 1)).factorial := by
      have h2' : 2 * q - 2 * k - 1 = (2 * q - 2 * (k + 1)) + 1 := by omega
      conv_lhs => rw [h2', Nat.factorial_succ]
      rw [← h2']
    rw [ha, hb, mul_assoc]
  have hf3 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
  have hf4 : (q - k).factorial = (q - k) * (q - (k + 1)).factorial := by
    have ha : q - k = (q - (k + 1)) + 1 := by omega
    conv_lhs => rw [ha, Nat.factorial_succ]
    rw [← ha]
  set D := (2 * k).factorial * (2 * q - 2 * (k + 1)).factorial * k.factorial * (q - (k + 1)).factorial
  have hDpos : 0 < D := by positivity
  have hmul : (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) * (2 * (k + 1) * (q - k) * D) =
      (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) * (2 * (k + 1) * (q - k) * D) := by
    have hL : (2 * k + 1) * ((2 * q).choose (2 * (k + 1)) * q.choose k) * (2 * (k + 1) * (q - k) * D) =
        ((2 * q).choose (2 * (k + 1)) * ((2 * (k + 1)).factorial * (2 * q - 2 * (k + 1)).factorial)) *
        (q.choose k * (k.factorial * (q - k).factorial)) := by
      rw [hf1, hf4]; dsimp only [D]; ring
    have hR : (2 * q - 2 * k - 1) * ((2 * q).choose (2 * k) * q.choose (k + 1)) * (2 * (k + 1) * (q - k) * D) =
        ((2 * q).choose (2 * k) * ((2 * k).factorial * (2 * q - 2 * k).factorial)) *
        (q.choose (k + 1) * ((k + 1).factorial * (q - (k + 1)).factorial)) := by
      have h2qk : 2 * q - 2 * k = 2 * (q - k) := by omega
      rw [hf2, h2qk, hf3]; dsimp only [D]; ring
    rw [hL, hR, h1, h2, h3, h4]
  have hpos : 0 < 2 * (k + 1) * (q - k) * D := by
    have : 0 < q - k := by omega
    positivity
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

lemma choose_ratio_max (q k : ℕ) (hk : k ≤ q) :
    (2 * q).choose (2 * k) * q.choose (q / 2) ≤
      (2 * q).choose (2 * (q / 2)) * q.choose k := by
  by_cases hle : k ≤ q / 2
  · have hinc : ∀ m, m ≤ q / 2 → (2 * q).choose (2 * m) * q.choose (q / 2) ≤
        (2 * q).choose (2 * (q / 2)) * q.choose m := by
      intro m hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
      induction d generalizing m with
      | zero => simp at hd; subst hd; exact le_refl _
      | succ d ih =>
        have hstep := choose_ratio_step q m (by omega)
        have hcmp : 2 * m + 1 ≤ 2 * q - 2 * m - 1 := by omega
        have hle1 : (2 * q).choose (2 * m) * q.choose (m + 1) ≤
            (2 * q).choose (2 * (m + 1)) * q.choose m := by
          have : (2 * m + 1) * ((2 * q).choose (2 * m) * q.choose (m + 1)) ≤
              (2 * q - 2 * m - 1) * ((2 * q).choose (2 * m) * q.choose (m + 1)) :=
            Nat.mul_le_mul_right _ hcmp
          rw [← hstep] at this
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hih := ih (m + 1) (by omega) (by omega)
        have hpos : 0 < q.choose (m + 1) := Nat.choose_pos (by omega)
        have hmul : (2 * q).choose (2 * m) * q.choose (q / 2) * q.choose (m + 1) ≤
            (2 * q).choose (2 * (q / 2)) * q.choose m * q.choose (m + 1) := by
          calc (2 * q).choose (2 * m) * q.choose (q / 2) * q.choose (m + 1)
              = ((2 * q).choose (2 * m) * q.choose (m + 1)) * q.choose (q / 2) := by ring
            _ ≤ ((2 * q).choose (2 * (m + 1)) * q.choose m) * q.choose (q / 2) := Nat.mul_le_mul_right _ hle1
            _ = ((2 * q).choose (2 * (m + 1)) * q.choose (q / 2)) * q.choose m := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2)) * q.choose (m + 1)) * q.choose m := Nat.mul_le_mul_right _ hih
            _ = (2 * q).choose (2 * (q / 2)) * q.choose m * q.choose (m + 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
    exact hinc k hle
  · have hdec : ∀ m, q / 2 ≤ m → m ≤ q →
        (2 * q).choose (2 * m) * q.choose (q / 2) ≤ (2 * q).choose (2 * (q / 2)) * q.choose m := by
      intro m hge hm
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hge
      induction d generalizing m with
      | zero => simp at hd; subst hd; exact le_refl _
      | succ d ih =>
        have hk1 : q / 2 + d < q := by omega
        have hstep := choose_ratio_step q (q / 2 + d) hk1
        have hcmp : 2 * q - 2 * (q / 2 + d) - 1 ≤ 2 * (q / 2 + d) + 1 := by omega
        have hle1 : (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d) ≤
            (2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1) := by
          have : (2 * (q / 2 + d) + 1) * ((2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d)) ≤
              (2 * (q / 2 + d) + 1) * ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1)) := by
            rw [hstep]
            exact Nat.mul_le_mul_right _ hcmp
          exact Nat.le_of_mul_le_mul_left this (by omega)
        have hih := ih (q / 2 + d) (by omega) (by omega) rfl
        have hpos : 0 < q.choose (q / 2 + d) := Nat.choose_pos (by omega)
        have hkeq : m = q / 2 + d + 1 := by omega
        rw [hkeq]
        have hmul : (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2) * q.choose (q / 2 + d) ≤
            (2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d + 1) * q.choose (q / 2 + d) := by
          calc (2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2) * q.choose (q / 2 + d)
              = ((2 * q).choose (2 * (q / 2 + d + 1)) * q.choose (q / 2 + d)) * q.choose (q / 2) := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2 + d + 1)) * q.choose (q / 2) :=
                Nat.mul_le_mul_right _ hle1
            _ = ((2 * q).choose (2 * (q / 2 + d)) * q.choose (q / 2)) * q.choose (q / 2 + d + 1) := by ring
            _ ≤ ((2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d)) * q.choose (q / 2 + d + 1) :=
                Nat.mul_le_mul_right _ hih
            _ = (2 * q).choose (2 * (q / 2)) * q.choose (q / 2 + d + 1) * q.choose (q / 2 + d) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
    exact hdec k (by omega) hk

lemma middle_transversal_identity (q : ℕ) :
    (2 * q).choose q * q.choose (q / 2) * 2 ^ (2 * (q / 2)) =
      2 ^ q * (2 * q).choose (2 * (q / 2)) * (2 * (q / 2)).choose (q / 2) := by
  set j := q / 2
  have h1 : (2 * q).choose q * (q.factorial * q.factorial) = (2 * q).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)
    have hsub : 2 * q - q = q := by omega
    rw [hsub] at h; linarith [h]
  have h2 : q.choose j * (j.factorial * (q - j).factorial) = q.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ q by omega); linarith
  have h3 : (2 * q).choose (2 * j) * ((2 * j).factorial * (2 * q - 2 * j).factorial) = (2 * q).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * q by omega); linarith
  have h4 : (2 * j).choose j * (j.factorial * j.factorial) = (2 * j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    have hsub : 2 * j - j = j := by omega
    rw [hsub] at h; linarith [h]
  by_cases heven : q % 2 = 0
  · have hq : q = 2 * j := by omega
    rw [hq]
    ring
  · have hq : q = 2 * j + 1 := by omega
    have hsub1 : q - j = j + 1 := by omega
    have hsub2 : 2 * q - 2 * j = 2 * j + 2 := by omega
    rw [hsub1] at h2
    rw [hsub2] at h3
    have hf1 : (2 * j + 2).factorial = 2 * (j + 1) * q.factorial := by
      have : 2 * j + 2 = q + 1 := by omega
      rw [this, Nat.factorial_succ]; rw [hq]; ring
    have hf2 : (j + 1).factorial = (j + 1) * j.factorial := Nat.factorial_succ j
    have hpow : 2 ^ q = 2 * 2 ^ (2 * j) := by rw [hq, pow_succ']
    set D := q.factorial * j.factorial * (j + 1).factorial * (2 * j).factorial * j.factorial
    have hDpos : 0 < D := by positivity
    have hL : (2 * q).choose q * q.choose j * 2 ^ (2 * j) * D =
        2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by
      calc (2 * q).choose q * q.choose j * 2 ^ (2 * j) * D
          = 2 ^ (2 * j) * (2 * j).factorial * j.factorial *
            ((2 * q).choose q * (q.factorial * (q.choose j * (j.factorial * (j + 1).factorial)))) := by
              dsimp only [D]; ring
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial *
            ((2 * q).choose q * (q.factorial * q.factorial)) := by rw [h2]
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by rw [h1]
    have hR : 2 ^ q * (2 * q).choose (2 * j) * (2 * j).choose j * D =
        2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by
      calc 2 ^ q * (2 * q).choose (2 * j) * (2 * j).choose j * D
          = 2 ^ (2 * j) * j.factorial *
            ((2 * q).choose (2 * j) * ((2 * j).factorial * (2 * (j + 1) * q.factorial))) *
            ((2 * j).choose j * (j.factorial * j.factorial)) := by
              rw [hpow]; dsimp only [D]; rw [hf2]; ring
        _ = 2 ^ (2 * j) * j.factorial *
            ((2 * q).choose (2 * j) * ((2 * j).factorial * (2 * j + 2).factorial)) *
            ((2 * j).choose j * (j.factorial * j.factorial)) := by rw [← hf1]
        _ = 2 ^ (2 * j) * j.factorial * (2 * q).factorial * (2 * j).factorial := by rw [h3, h4]
        _ = 2 ^ (2 * j) * (2 * j).factorial * j.factorial * (2 * q).factorial := by ring
    exact Nat.eq_of_mul_eq_mul_right hDpos (hL.trans hR.symm)

end TwoAdic

section Pairings

def IsPairing {V : Type*} (σ : V → V) : Prop :=
  (∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v)

abbrev Pairing (V : Type*) := {σ : V → V // IsPairing σ}

def Respects {V : Type*} (σ : V → V) (X : Finset V) : Prop :=
  ∀ v ∈ X, σ v ∈ X

def IsTransversal {V : Type*} (σ : V → V) (S : Finset V) : Prop :=
  ∀ v, v ∈ S ↔ σ v ∉ S

instance instDecidableIsPairing {V : Type*} [Fintype V] [DecidableEq V] (σ : V → V) :
    Decidable (IsPairing σ) :=
  inferInstanceAs (Decidable ((∀ v, σ (σ v) = v) ∧ (∀ v, σ v ≠ v)))

instance instDecidableRespects {V : Type*} [DecidableEq V] (σ : V → V) (X : Finset V) :
    Decidable (Respects σ X) :=
  inferInstanceAs (Decidable (∀ v ∈ X, σ v ∈ X))

instance instDecidableIsTransversal {V : Type*} [Fintype V] [DecidableEq V] (σ : V → V) (S : Finset V) :
    Decidable (IsTransversal σ S) :=
  inferInstanceAs (Decidable (∀ v, v ∈ S ↔ σ v ∉ S))

lemma isPairing_inj {V : Type*} {σ : V → V} (hσ : IsPairing σ) : Function.Injective σ :=
  Function.LeftInverse.injective hσ.1

lemma respects_inter {V : Type*} [DecidableEq V] {σ : V → V} {X Y : Finset V}
    (hX : Respects σ X) (hY : Respects σ Y) : Respects σ (X ∩ Y) := by
  intro v hv
  rw [Finset.mem_inter] at hv ⊢
  exact ⟨hX v hv.1, hY v hv.2⟩

lemma respects_union {V : Type*} [DecidableEq V] {σ : V → V} {X Y : Finset V}
    (hX : Respects σ X) (hY : Respects σ Y) : Respects σ (X ∪ Y) := by
  intro v hv
  rw [Finset.mem_union] at hv ⊢
  rcases hv with h | h
  · exact Or.inl (hX v h)
  · exact Or.inr (hY v h)

lemma respects_compl {V : Type*} [Fintype V] [DecidableEq V] {σ : V → V} (hσ : IsPairing σ)
    {X : Finset V} (hX : Respects σ X) : Respects σ (Finset.univ \ X) := by
  intro v hv
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hmem
  have h1 := hX (σ v) hmem
  rw [hσ.1 v] at h1
  exact hv.2 h1

lemma exists_local_pairing {V : Type*} [DecidableEq V] (s : Finset V) (heven : s.card % 2 = 0) :
    ∃ σ : V → V, (∀ v, σ (σ v) = v) ∧ (∀ v ∈ s, σ v ∈ s ∧ σ v ≠ v) ∧ (∀ v, v ∉ s → σ v = v) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : s = ∅
    · subst hs
      exact ⟨id, fun _ => rfl, fun _ h => by simp at h, fun _ _ => rfl⟩
    · have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      have hge2 : 2 ≤ s.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have hpos2 : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
      have hab : b ≠ a := (Finset.mem_erase.mp hb).1
      have hbs : b ∈ s := Finset.mem_of_mem_erase hb
      set s' := (s.erase a).erase b
      have hs'card : s'.card = n - 2 := by
        rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
      obtain ⟨σ', hinv', hin', hout'⟩ := ih (n - 2) (by omega) s' (by omega) hs'card
      let σ : V → V := fun v => if v = a then b else if v = b then a else σ' v
      have ha_ns' : a ∉ s' := by simp [s']
      have hb_ns' : b ∉ s' := by simp [s']
      refine ⟨σ, ?_, ?_, ?_⟩
      · intro v
        dsimp only [σ]
        by_cases hva : v = a
        · subst hva; simp [hab, hab.symm]
        · by_cases hvb : v = b
          · subst hvb; simp [hab, hab.symm]
          · simp only [hva, hvb, ↓reduceIte]
            by_cases hvs' : v ∈ s'
            · have h1 := (hin' v hvs').1
              have hne1 : σ' v ≠ a := fun h => ha_ns' (h ▸ h1)
              have hne2 : σ' v ≠ b := fun h => hb_ns' (h ▸ h1)
              simp [hne1, hne2, hinv' v]
            · rw [hout' v hvs']; simp [hva, hvb, hout' v hvs']
      · intro v hv
        dsimp only [σ]
        by_cases hva : v = a
        · subst hva; simp [hbs, hab]
        · by_cases hvb : v = b
          · subst hvb; simp [ha, hab, hab.symm]
          · simp only [hva, hvb, ↓reduceIte]
            have hvs' : v ∈ s' := Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
            obtain ⟨h1, h2⟩ := hin' v hvs'
            exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1), h2⟩
      · intro v hv
        dsimp only [σ]
        have hva : v ≠ a := fun h => hv (h ▸ ha)
        have hvb : v ≠ b := fun h => hv (h ▸ hbs)
        have hvs' : v ∉ s' := fun h => hv (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
        simp [hva, hvb, hout' v hvs']

lemma exists_orbit_decomp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) :
    ∃ e : Fin q × Bool ≃ V, ∀ (i : Fin q) (b : Bool), σ.1 (e (i, b)) = e (i, !b) := by
  have haux : ∀ (m : ℕ) (s : Finset V), s.card = 2 * m → Respects σ.1 s →
      ∃ f : Fin m × Bool → V,
        Function.Injective f ∧
        (∀ x, f x ∈ s) ∧
        (∀ v ∈ s, ∃ x, f x = v) ∧
        (∀ i b, σ.1 (f (i, b)) = f (i, !b)) := by
    intro m
    induction m with
    | zero =>
      intro s hs _
      have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse
      exact ⟨fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1, fun x => Fin.elim0 x.1,
        fun _ h => by simp at h, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro s hs hresp
      have hpos : 0 < s.card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      have hsa : σ.1 a ∈ s := hresp a ha
      have hne : σ.1 a ≠ a := σ.2.2 a
      set s' := (s.erase a).erase (σ.1 a)
      have hs'card : s'.card = 2 * m := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hsa⟩), Finset.card_erase_of_mem ha]
        omega
      have hs'resp : Respects σ.1 s' := by
        intro v hv
        simp only [s', Finset.mem_erase] at hv ⊢
        refine ⟨?_, ?_, hresp v hv.2.2⟩
        · intro heq; exact hv.2.1 (isPairing_inj σ.2 heq)
        · intro heq; rw [← σ.2.1 a] at heq; exact hv.1 (isPairing_inj σ.2 heq)
      obtain ⟨f', hinj', hmem', hsurj', hact'⟩ := ih s' hs'card hs'resp
      let f : Fin (m + 1) × Bool → V := fun x =>
        if h : x.1.val < m then f' (⟨x.1.val, h⟩, x.2) else if x.2 then σ.1 a else a
      refine ⟨f, ?_, ?_, ?_, ?_⟩
      · intro ⟨i1, b1⟩ ⟨i2, b2⟩ heq
        dsimp only [f] at heq
        by_cases h1 : i1.val < m <;> by_cases h2 : i2.val < m
        · simp only [h1, h2, ↓reduceDIte] at heq
          have h := hinj' heq
          have hi : i1 = i2 := Fin.ext (congrArg (fun p : Fin m × Bool => p.1.val) h)
          have hb : b1 = b2 := congrArg Prod.snd h
          exact Prod.ext hi hb
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem := hmem' (⟨i1.val, h1⟩, b1)
          rw [heq] at hmem
          cases b2 <;> simp [s'] at hmem
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hmem := hmem' (⟨i2.val, h2⟩, b2)
          rw [← heq] at hmem
          cases b1 <;> simp [s'] at hmem
        · simp only [h1, h2, ↓reduceDIte] at heq
          have hi : i1 = i2 := Fin.ext (by omega)
          have hb : b1 = b2 := by
            cases b1 <;> cases b2 <;> simp_all [hne, hne.symm]
          exact Prod.ext hi hb
      · intro ⟨i, b⟩
        dsimp only [f]
        by_cases h : i.val < m
        · simp only [h, ↓reduceDIte]
          exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hmem' (⟨i.val, h⟩, b)))
        · simp only [h, ↓reduceDIte]
          cases b <;> simp [ha, hsa]
      · intro v hv
        by_cases hva : v = a
        · exact ⟨(⟨m, by omega⟩, false), by simp [f, hva]⟩
        · by_cases hvsa : v = σ.1 a
          · exact ⟨(⟨m, by omega⟩, true), by simp [f, hvsa]⟩
          · have hvs' : v ∈ s' := Finset.mem_erase.mpr ⟨hvsa, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
            obtain ⟨⟨i', b'⟩, hf'⟩ := hsurj' v hvs'
            exact ⟨(⟨i'.val, by omega⟩, b'), by simp [f, i'.isLt, hf']⟩
      · intro i b
        dsimp only [f]
        by_cases h : i.val < m
        · simp only [h, ↓reduceDIte]; exact hact' ⟨i.val, h⟩ b
        · simp only [h, ↓reduceDIte]
          cases b <;> simp [σ.2.1]
  obtain ⟨f, hinj, _, hsurj, hact⟩ := haux q Finset.univ (by simp [hcard]) (fun _ _ => Finset.mem_univ _)
  have hbij : Function.Bijective f := ⟨hinj, fun v => hsurj v (Finset.mem_univ v)⟩
  exact ⟨Equiv.ofBijective f hbij, fun i b => hact i b⟩

lemma respects_card_even {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (X : Finset V) (hX : Respects σ.1 X) :
    X.card % 2 = 0 := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
  have hXeq : X = (I ×ˢ (Finset.univ : Finset Bool)).image e := by
    ext v
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, I, Finset.mem_filter, true_and]
    constructor
    · intro hv
      refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
      rcases h : e.symm v with ⟨i, b⟩
      have hv' : e (i, b) ∈ X := by
        have : e (e.symm v) = v := e.apply_symm_apply v
        rw [h] at this; rw [this]; exact hv
      cases b with
      | false => exact hv'
      | true =>
        have h1 := hX _ hv'
        rw [he i true] at h1
        exact h1
    · rintro ⟨⟨i, b⟩, hi, rfl⟩
      cases b with
      | false => exact hi
      | true =>
        have h1 := hX _ hi
        rw [he i false] at h1
        exact h1
  rw [hXeq, Finset.card_image_of_injective _ e.injective, Finset.card_product]
  simp

lemma card_respects_layer {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (k : ℕ) :
    (Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * k)).card = q.choose k := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_card : ∀ I, (mkSet I).card = 2 * I.card := by
    intro I
    dsimp only [mkSet]
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]
    simp [mul_comm]
  have hmk_resp : ∀ I, Respects σ.1 (mkSet I) := by
    intro I v hv
    simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
    rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
    exact ⟨(i, !b), hi, (he i b).symm⟩
  have hmk_inj : Function.Injective mkSet := by
    intro I1 I2 heq
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * k) =
      (Finset.powersetCard k (Finset.univ : Finset (Fin q))).image mkSet := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hR, hC⟩
      let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
      have hXI : mkSet I = X := by
        ext v
        simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨⟨i, b⟩, hi, rfl⟩
          cases b with
          | false => exact hi
          | true => simpa [he i false] using hR _ hi
        · intro hv
          refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : e (i, b) ∈ X := by
            have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
          cases b with
          | false => exact hv'
          | true => simpa [he i true] using hR _ hv'
      refine ⟨I, ?_, hXI⟩
      have := hmk_card I; rw [hXI, hC] at this; omega
    · rintro ⟨I, hIc, rfl⟩
      exact ⟨hmk_resp I, by rw [hmk_card I, hIc]⟩
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma card_transversal_cuts {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) :
    (Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S)).card = 2 ^ q := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkCut : (Fin q → Bool) → Finset V := fun c => Finset.univ.image (fun i : Fin q => e (i, c i))
  have hmk_tr : ∀ c, IsTransversal σ.1 (mkCut c) := by
    intro c v
    rcases h : e.symm v with ⟨i, b⟩
    have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
    subst hv
    rw [he i b]
    simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨i', rfl, hcb⟩ ⟨i'', rfl, hcb'⟩
      rw [hcb] at hcb'; cases b <;> simp at hcb'
    · intro hnot
      refine ⟨i, rfl, ?_⟩
      cases hb : b <;> cases hc : c i <;> simp_all
  have hmk_inj : Function.Injective mkCut := by
    intro c1 c2 heq
    funext i
    have hmem : e (i, c1 i) ∈ mkCut c2 := by rw [← heq]; simp [mkCut]
    simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨i', rfl, hcb⟩
    exact hcb.symm
  have hEq : Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S) =
      Finset.univ.image mkCut := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro htr
      let c : Fin q → Bool := fun i => decide (e (i, true) ∈ S)
      refine ⟨c, ?_⟩
      ext v
      rcases h : e.symm v with ⟨i, b⟩
      have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
      subst hv
      simp only [mkCut, Finset.mem_image, Finset.mem_univ, true_and, e.injective.eq_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨i', hi', hcb⟩
        subst hi'
        dsimp only [c] at hcb
        by_cases h1 : e (i', true) ∈ S
        · simp only [h1, decide_true] at hcb; rw [← hcb]; exact h1
        · simp only [h1, decide_false] at hcb
          rw [← hcb]
          have h2 := (htr (e (i', false))).mpr
          rw [he i' false] at h2
          exact h2 h1
      · intro hvS
        refine ⟨i, rfl, ?_⟩
        dsimp only [c]
        cases b with
        | true => simp [hvS]
        | false =>
          have h1 := (htr (e (i, false))).mp hvS
          rw [he i false] at h1
          simp only [Bool.not_false] at h1
          simp [h1]
    · rintro ⟨c, rfl⟩
      exact hmk_tr c
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_pi]
  simp

lemma transversal_card_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (S : Finset V) (htr : IsTransversal σ.1 S) :
    S.card = q := by
  have hdisj : Disjoint S (S.image σ.1) := by
    rw [Finset.disjoint_left]
    intro v hv hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
    exact (htr u).mp hu hv
  have hunion : S ∪ S.image σ.1 = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    by_cases hv : v ∈ S
    · exact Or.inl hv
    · right
      refine ⟨σ.1 v, ?_, σ.2.1 v⟩
      by_contra hnot
      have := (htr (σ.1 v)).mpr
      rw [σ.2.1 v] at this
      exact hnot (this hv)
  have hsum : S.card + (S.image σ.1).card = 2 * q := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  rw [Finset.card_image_of_injective _ (isPairing_inj σ.2)] at hsum
  omega

lemma card_transversal_pairings {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (S : Finset V) (hS : S.card = q) :
    (Finset.univ.filter (fun σ : Pairing V => IsTransversal σ.1 S)).card = q.factorial := by
  have hSc : (Finset.univ \ S).card = q := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hS]; omega
  let e1 : ↥S ≃ Fin q := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)
  let e2 : ↥(Finset.univ \ S) ≃ Fin q := Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hSc)
  let mkP : (↥S ≃ ↥(Finset.univ \ S)) → Pairing V := fun f =>
    ⟨fun v => if h : v ∈ S then (f ⟨v, h⟩).val else (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val,
      by
        refine ⟨?_, ?_⟩
        · intro v
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte]
            have hns : (f ⟨v, hv⟩).val ∉ S := (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
            simp [hns]
          · simp only [hv, ↓reduceDIte]
            have hin : (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∈ S :=
              (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
            simp [hin]
        · intro v heq
          by_cases hv : v ∈ S
          · simp only [hv, ↓reduceDIte] at heq
            have hns : (f ⟨v, hv⟩).val ∉ S := (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
            rw [heq] at hns
            exact hns hv
          · simp only [hv, ↓reduceDIte] at heq
            have hin : (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∈ S :=
              (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
            rw [heq] at hin
            exact hv hin⟩
  have hmk_tr : ∀ f, IsTransversal (mkP f).1 S := by
    intro f v
    dsimp only [mkP]
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceDIte, true_iff]
      exact (Finset.mem_sdiff.mp (f ⟨v, hv⟩).2).2
    · simp only [hv, ↓reduceDIte, false_iff, not_not]
      exact (f.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2
  have hmk_inj : Function.Injective mkP := by
    intro f1 f2 heq
    ext ⟨v, hv⟩
    have h1 := congrFun (congrArg Subtype.val heq) v
    simpa [mkP, hv] using h1
  have hEq : Finset.univ.filter (fun σ : Pairing V => IsTransversal σ.1 S) =
      Finset.univ.image mkP := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro htr
      let toF : ↥S → ↥(Finset.univ \ S) := fun x =>
        ⟨σ.1 x.val, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (htr x.val).mp x.2⟩⟩
      let invF : ↥(Finset.univ \ S) → ↥S := fun y =>
        ⟨σ.1 y.val, by
          by_contra hnot
          have h1 := (htr (σ.1 y.val)).mpr
          rw [σ.2.1 y.val] at h1
          exact hnot (h1 (Finset.mem_sdiff.mp y.2).2)⟩
      let f : ↥S ≃ ↥(Finset.univ \ S) :=
        ⟨toF, invF, fun x => Subtype.ext (σ.2.1 x.val), fun y => Subtype.ext (σ.2.1 y.val)⟩
      refine ⟨f, Subtype.ext ?_⟩
      funext v
      dsimp only [mkP, f, toF, invF]
      by_cases hv : v ∈ S <;> simp [hv]
    · rintro ⟨f, rfl⟩
      exact hmk_tr f
  rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_univ]
  have heq_card : Fintype.card (↥S ≃ ↥(Finset.univ \ S)) = Fintype.card (Equiv.Perm (Fin q)) :=
    Fintype.card_congr ⟨fun f => e1.symm.trans (f.trans e2), fun p => e1.trans (p.trans e2.symm),
      fun f => by ext x; simp, fun p => by ext x; simp⟩
  rw [heq_card, Fintype.card_perm, Fintype.card_fin]

lemma pairing_walsh_single {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (S : Finset V) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => Respects σ.1 X),
        ((-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card)) =
      if IsTransversal σ.1 S then (2 : ℤ) ^ q else 0 := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_inj : Function.Injective mkSet := by
    intro I1 I2 heq
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X) =
      (Finset.univ : Finset (Finset (Fin q))).image mkSet := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hR
      let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
      refine ⟨I, ?_⟩
      ext v
      simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      constructor
      · rintro ⟨⟨i, b⟩, hi, rfl⟩
        cases b with
        | false => exact hi
        | true => simpa [he i false] using hR _ hi
      · intro hv
        refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
        rcases h : e.symm v with ⟨i, b⟩
        have hv' : e (i, b) ∈ X := by
          have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
        cases b with
        | false => exact hv'
        | true => simpa [he i true] using hR _ hv'
    · rintro ⟨I, rfl⟩ v hv
      simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
      rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
      exact ⟨(i, !b), hi, (he i b).symm⟩
  rw [hEq, Finset.sum_image (fun _ _ _ _ h => hmk_inj h)]
  let g : Fin q → ℤ := fun i =>
    (-1 : ℤ) ^ (1 + (if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0))
  have hterm : ∀ I : Finset (Fin q),
      (-1 : ℤ) ^ ((mkSet I).card / 2 + (mkSet I ∩ S).card) = ∏ i ∈ I, g i := by
    intro I
    have hcardI : (mkSet I).card / 2 = I.card := by
      dsimp only [mkSet]
      rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]
      simp
    have hinter : (mkSet I ∩ S).card =
        ∑ i ∈ I, ((if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) := by
      have hbi : mkSet I ∩ S = I.biUnion (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ S) := by
        ext v
        simp only [Finset.mem_inter, mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
          Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨i, b⟩, hi, rfl⟩, hvS⟩
          refine ⟨i, hi, ?_, hvS⟩
          cases b <;> simp
        · rintro ⟨i, hi, hpair, hvS⟩
          rcases hpair with rfl | rfl
          · exact ⟨⟨(i, false), hi, rfl⟩, hvS⟩
          · exact ⟨⟨(i, true), hi, rfl⟩, hvS⟩
      have hdisj : (I : Set (Fin q)).PairwiseDisjoint
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ S) := by
        intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.1 with rfl | rfl <;> rcases h2.1 with h | h <;>
          exact hne (congrArg Prod.fst (e.injective h))
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hne01 : e (i, false) ≠ e (i, true) := fun h => by
        have := congrArg Prod.snd (e.injective h); cases this
      by_cases h0 : e (i, false) ∈ S <;> by_cases h1 : e (i, true) ∈ S
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, false), e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair hne01]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, false)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd hv h1
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = {e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · exact absurd hv h0
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ S = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hv⟩
          · exact h0 hv
          · exact h1 hv
        rw [this]; simp [h0, h1]
    rw [hcardI, hinter]
    have hsum_eq : I.card + ∑ i ∈ I, ((if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) =
        ∑ i ∈ I, (1 + (if e (i, false) ∈ S then 1 else 0) + (if e (i, true) ∈ S then 1 else 0)) := by
      have hcard_sum : I.card = ∑ _i ∈ I, 1 := by simp
      rw [hcard_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => by omega)
    rw [hsum_eq, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have hprod : ∑ I : Finset (Fin q), ∏ i ∈ I, g i = ∏ i : Fin q, (1 + g i) := by
    have h := Finset.prod_add g (fun _ : Fin q => (1 : ℤ)) Finset.univ
    have h1 : ∏ i : Fin q, (g i + 1) = ∏ i : Fin q, (1 + g i) :=
      Finset.prod_congr rfl (fun i _ => add_comm _ _)
    simpa [Finset.powerset_univ, h1] using h.symm
  rw [hprod]
  by_cases htr : IsTransversal σ.1 S
  · simp only [htr, ↓reduceIte]
    have heach : ∀ i : Fin q, 1 + g i = 2 := by
      intro i
      dsimp only [g]
      have hiff := htr (e (i, false))
      rw [he i false] at hiff
      by_cases h0 : e (i, false) ∈ S
      · have h1 : e (i, true) ∉ S := hiff.mp h0
        simp [h0, h1]
      · have h1 : e (i, true) ∈ S := by by_contra hnot; exact h0 (hiff.mpr hnot)
        simp [h0, h1]
    simp [heach]
  · simp only [htr, ↓reduceIte]
    have hex : ∃ i : Fin q, 1 + g i = 0 := by
      by_contra hall
      push_neg at hall
      apply htr
      intro v
      rcases h : e.symm v with ⟨i, b⟩
      have hv : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
      subst hv
      rw [he i b]
      have hne0 := hall i
      dsimp only [g] at hne0
      cases b <;> by_cases h0 : e (i, false) ∈ S <;> by_cases h1 : e (i, true) ∈ S <;> simp_all
    rcases hex with ⟨i0, hi0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i0) hi0

end Pairings
section LayerUniformAndWalsh

def layerCount {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (X : Finset V) : ℤ :=
  ∑ σ : Pairing V, if Respects σ.1 X then w σ else 0

def transCount {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (S : Finset V) : ℤ :=
  ∑ σ : Pairing V, if IsTransversal σ.1 S then w σ else 0

lemma layerCount_compl {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (X : Finset V) :
    layerCount w (Finset.univ \ X) = layerCount w X := by
  dsimp only [layerCount]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have hiff : Respects σ.1 (Finset.univ \ X) ↔ Respects σ.1 X := by
    refine ⟨fun h => ?_, respects_compl σ.2⟩
    have h1 := respects_compl σ.2 h
    have heq : Finset.univ \ (Finset.univ \ X) = X := by
      ext v; simp
    rwa [heq] at h1
  simp [hiff]

lemma double_count_layer {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (k : ℕ) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), layerCount w X =
      (q.choose k : ℤ) * ∑ σ : Pairing V, w σ := by
  dsimp only [layerCount]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  have hcard_eq : (Finset.univ.filter (fun X : Finset V => X.card = 2 * k ∧ Respects σ.1 X)).card = q.choose k := by
    rw [← card_respects_layer hcard σ k]
    congr 1; ext X; simp [and_comm]
  rw [hcard_eq, nsmul_eq_mul]

lemma double_count_trans {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), transCount w S =
      (2 : ℤ) ^ q * ∑ σ : Pairing V, w σ := by
  dsimp only [transCount]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  have hEq : Finset.univ.filter (fun S : Finset V => S.card = q ∧ IsTransversal σ.1 S) =
      Finset.univ.filter (fun S : Finset V => IsTransversal σ.1 S) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨transversal_card_eq hcard σ S h, h⟩⟩
  rw [hEq, card_transversal_cuts hcard σ, nsmul_eq_mul]
  norm_cast

lemma signed_walsh {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (S : Finset V) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
        layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
      (2 : ℤ) ^ q * transCount w S := by
  have hL : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
      layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
      ∑ σ : Pairing V, w σ *
        ∑ X ∈ Finset.univ.filter (fun X : Finset V => Respects σ.1 X),
          (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) := by
    dsimp only [layerCount]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    have hsplit : ∀ X : Finset V,
        (if Respects σ.1 X then w σ else 0) * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
        if Respects σ.1 X then w σ * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) else 0 := by
      intro X; split_ifs <;> simp
    simp_rw [hsplit]
    rw [← Finset.sum_filter, Finset.filter_filter, ← Finset.mul_sum]
    congr 2; ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨respects_card_even hcard σ X h, h⟩⟩
  rw [hL]
  simp_rw [pairing_walsh_single hcard]
  dsimp only [transCount]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> ring

lemma walsh_orthogonality {V : Type*} [Fintype V] [DecidableEq V] (X Y : Finset V) :
    ∑ S : Finset V, (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) =
      if X = Y then (2 : ℤ) ^ (Fintype.card V) else 0 := by
  let g : V → ℤ := fun v => (-1 : ℤ) ^ ((if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
  have hterm : ∀ S : Finset V, (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) = ∏ v ∈ S, g v := by
    intro S
    have h1 : (X ∩ S).card = ∑ v ∈ S, if v ∈ X then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    have h2 : (Y ∩ S).card = ∑ v ∈ S, if v ∈ Y then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    rw [h1, h2, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [hterm]
  have hprod : ∑ S : Finset V, ∏ v ∈ S, g v = ∏ v : V, (1 + g v) := by
    have h := Finset.prod_add g (fun _ : V => (1 : ℤ)) Finset.univ
    have h1 : ∏ v : V, (g v + 1) = ∏ v : V, (1 + g v) :=
      Finset.prod_congr rfl (fun v _ => add_comm _ _)
    simpa [Finset.powerset_univ, h1] using h.symm
  rw [hprod]
  by_cases hXY : X = Y
  · subst hXY
    simp only [↓reduceIte]
    have heach : ∀ v : V, 1 + g v = 2 := by
      intro v; dsimp only [g]; by_cases hv : v ∈ X <;> simp [hv]
    simp [heach]
  · simp only [hXY, ↓reduceIte]
    have hex : ∃ v : V, 1 + g v = 0 := by
      have hne : ∃ v : V, ¬ (v ∈ X ↔ v ∈ Y) := by
        by_contra hall; push_neg at hall; apply hXY; ext v; exact hall v
      rcases hne with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      dsimp only [g]
      by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp_all
    rcases hex with ⟨v0, hv0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v0) hv0

lemma inverse_walsh {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (Y : Finset V) (hY : Y.card % 2 = 0) :
    (2 : ℤ) ^ q * layerCount w Y =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
        transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
  have hfull : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
      (2 : ℤ) ^ (2 * q) * layerCount w Y := by
    have h1 : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
        ∑ S : Finset V, (∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card)) * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← signed_walsh hcard w S]
    rw [h1]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have heach : ∀ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
        ∑ S : Finset V, layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) *
          (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
        if X = Y then (2 : ℤ) ^ (2 * q) * layerCount w Y else 0 := by
      intro X _
      have hfac : ∀ S : Finset V,
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
          (layerCount w X * (-1 : ℤ) ^ (X.card / 2 + Y.card / 2)) * (-1 : ℤ) ^ ((X ∩ S).card + (Y ∩ S).card) := by
        intro S
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        congr 2; ring
      simp_rw [hfac]
      rw [← Finset.mul_sum, walsh_orthogonality X Y, hcard]
      by_cases hXY : X = Y
      · subst hXY
        simp only [↓reduceIte]
        have hsq : (-1 : ℤ) ^ (X.card / 2 + X.card / 2) = 1 := by
          rw [show X.card / 2 + X.card / 2 = 2 * (X.card / 2) by ring, pow_mul]; norm_num
        rw [hsq]; ring
      · simp [hXY]
    rw [Finset.sum_congr rfl heach]
    simp [Finset.mem_filter, hY]
  have hzero : ∀ S : Finset V, S.card ≠ q → transCount w S = 0 := by
    intro S hSq
    dsimp only [transCount]
    refine Finset.sum_eq_zero (fun σ _ => ?_)
    have hnt : ¬ IsTransversal σ.1 S := fun h => hSq (transversal_card_eq hcard σ S h)
    simp [hnt]
  have hfilt : ∑ S : Finset V, (2 : ℤ) ^ q * transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) =
      (2 : ℤ) ^ q * ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
        transCount w S * (-1 : ℤ) ^ (Y.card / 2 + (Y ∩ S).card) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.filter_subset (fun S : Finset V => S.card = q) Finset.univ)]
    · refine Finset.sum_congr rfl (fun S _ => by ring)
    · intro S _ hS
      have hne : S.card ≠ q := by simpa using hS
      simp [hzero S hne]
  rw [hfilt] at hfull
  have hpow : (2 : ℤ) ^ (2 * q) = (2 : ℤ) ^ q * (2 : ℤ) ^ q := by
    rw [← pow_add, show q + q = 2 * q by ring]
  rw [hpow, mul_assoc] at hfull
  have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
  exact mul_left_cancel₀ hne hfull.symm

lemma card_superset_respects {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (σ : Pairing V) (j : ℕ) (hj : j ≤ q)
    (Y : Finset V) (hY : Y.card % 2 = 0) (hYle : Y.card ≤ q) (hYk : Y.card / 2 ≤ q - j) :
    ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) =
      ∑ t ∈ Finset.range (Y.card / 2 + 1),
        ((q - Y.card).choose (q - j - t) : ℤ) *
          ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  let mkSet : Finset (Fin q) → Finset V := fun I => (I ×ˢ (Finset.univ : Finset Bool)).image e
  have hmk_card : ∀ I, (mkSet I).card = 2 * I.card := fun I => by
    dsimp only [mkSet]; rw [Finset.card_image_of_injective _ e.injective, Finset.card_product]; simp [mul_comm]
  have hmk_inj : Function.Injective mkSet := fun I1 I2 heq => by
    ext i
    have hmem : e (i, false) ∈ mkSet I1 ↔ e (i, false) ∈ mkSet I2 := by rw [heq]
    simpa [mkSet, e.injective.eq_iff] using hmem
  have hmk_resp : ∀ I, Respects σ.1 (mkSet I) := fun I v hv => by
    simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv ⊢
    rcases hv with ⟨⟨i, b⟩, hi, rfl⟩; exact ⟨(i, !b), hi, (he i b).symm⟩
  let A : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Y ∨ e (i, true) ∈ Y)
  let C : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Y ∧ e (i, true) ∈ Y)
  have hCA : C ⊆ A := fun i hi => by
    simp only [C, A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact Or.inl hi.1
  have hY_sum : A.card + C.card = Y.card := by
    have h1 : Y.card = ∑ i : Fin q, ((if e (i, false) ∈ Y then 1 else 0) + (if e (i, true) ∈ Y then 1 else 0)) := by
      have hbi : Y = (Finset.univ : Finset (Fin q)).biUnion
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ Y) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hv
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
          exact ⟨i, by cases b <;> simp [hv'], hv⟩
        · rintro ⟨_, _, hv⟩; exact hv
      have hdisj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
          (fun i => ({e (i, false), e (i, true)} : Finset V) ∩ Y) := by
        intro i1 _ i2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1.1 with rfl | rfl <;> rcases h2.1 with h | h <;>
          exact hne (congrArg Prod.fst (e.injective h))
      rw [hbi, Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hne01 : e (i, false) ≠ e (i, true) := fun h => by
        have := congrArg Prod.snd (e.injective h); cases this
      by_cases h0 : e (i, false) ∈ Y <;> by_cases h1 : e (i, true) ∈ Y
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, false), e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
        rw [this, Finset.card_pair hne01]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, false)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · rfl
            · exact absurd hv h1
          · rintro rfl; exact ⟨Or.inl rfl, h0⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = {e (i, true)} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hv⟩
            · exact absurd hv h0
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, h1⟩
        rw [this]; simp [h0, h1]
      · have : ({e (i, false), e (i, true)} : Finset V) ∩ Y = ∅ := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl | rfl, hv⟩
          · exact h0 hv
          · exact h1 hv
        rw [this]; simp [h0, h1]
    rw [h1]
    have hA : A.card = ∑ i : Fin q, if (e (i, false) ∈ Y ∨ e (i, true) ∈ Y) then 1 else 0 := by
      dsimp only [A]; rw [Finset.card_filter]
    have hC : C.card = ∑ i : Fin q, if (e (i, false) ∈ Y ∧ e (i, true) ∈ Y) then 1 else 0 := by
      dsimp only [C]; rw [Finset.card_filter]
    rw [hA, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h0 : e (i, false) ∈ Y <;> by_cases h1 : e (i, true) ∈ Y <;> simp [h0, h1]
  have hLHS : (Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card =
      (q - A.card).choose (q - j) := by
    have hEq : Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X) =
        (Finset.powersetCard (q - j) (Finset.univ \ A)).image (fun D => mkSet (Finset.univ \ D)) := by
      ext X
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hR, hXc, hYX⟩
        let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ X)
        have hXI : mkSet I = X := by
          ext v
          simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          constructor
          · rintro ⟨⟨i, b⟩, hi, rfl⟩
            cases b with
            | false => exact hi
            | true => simpa [he i false] using hR _ hi
          · intro hv
            refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
            rcases h : e.symm v with ⟨i, b⟩
            have hv' : e (i, b) ∈ X := by
              have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
            cases b with
            | false => exact hv'
            | true => simpa [he i true] using hR _ hv'
        have hIc : I.card = j := by have := hmk_card I; rw [hXI, hXc] at this; omega
        have hAI : A ⊆ I := by
          intro i hi
          simp only [A, I, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases hi with h0 | h1
          · exact hYX h0
          · simpa [he i true] using hR _ (hYX h1)
        refine ⟨Finset.univ \ I, ⟨?_, ?_⟩, ?_⟩
        · intro i hi
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi ⊢
          exact fun hA => hi (hAI hA)
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIc]
        · have : Finset.univ \ (Finset.univ \ I) = I := by ext i; simp
          rw [this, hXI]
      · rintro ⟨D, ⟨hDA, hDc⟩, rfl⟩
        refine ⟨hmk_resp _, ?_, ?_⟩
        · rw [hmk_card, Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin, hDc]
          omega
        · intro v hvY
          rcases h : e.symm v with ⟨i, b⟩
          have hv' : v = e (i, b) := by have := e.apply_symm_apply v; rw [h] at this; exact this.symm
          subst hv'
          have hiA : i ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
            cases b <;> simp [hvY]
          have hiD : i ∉ D := fun h => (Finset.mem_sdiff.mp (hDA h)).2 hiA
          simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, and_true]
          exact ⟨(i, b), hiD, rfl⟩
    have hinjD : Function.Injective (fun D : Finset (Fin q) => mkSet (Finset.univ \ D)) := by
      intro D1 D2 heq
      have h1 := hmk_inj heq
      ext i
      have : i ∈ Finset.univ \ D1 ↔ i ∈ Finset.univ \ D2 := by rw [h1]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at this
      exact not_iff_not.mp this
    rw [hEq, Finset.card_image_of_injective _ hinjD, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hZcard : ∀ t : ℕ,
      (Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card = C.card.choose t := by
    intro t
    have hEq : Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y) =
        (Finset.powersetCard t C).image mkSet := by
      ext Z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hR, hZc, hZY⟩
        let I : Finset (Fin q) := Finset.univ.filter (fun i => e (i, false) ∈ Z)
        have hZI : mkSet I = Z := by
          ext v
          simp only [mkSet, I, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
            true_and, and_true]
          constructor
          · rintro ⟨⟨i, b⟩, hi, rfl⟩
            cases b with
            | false => exact hi
            | true => simpa [he i false] using hR _ hi
          · intro hv
            refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
            rcases h : e.symm v with ⟨i, b⟩
            have hv' : e (i, b) ∈ Z := by
              have := e.apply_symm_apply v; rw [h] at this; rw [this]; exact hv
            cases b with
            | false => exact hv'
            | true => simpa [he i true] using hR _ hv'
        have hIc : I.card = t := by have := hmk_card I; rw [hZI, hZc] at this; omega
        have hIC : I ⊆ C := by
          intro i hi
          simp only [I, C, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact ⟨hZY hi, hZY (by simpa [he i false] using hR _ hi)⟩
        exact ⟨I, ⟨hIC, hIc⟩, hZI⟩
      · rintro ⟨I, ⟨hIC, hIc⟩, rfl⟩
        refine ⟨hmk_resp I, by rw [hmk_card I, hIc], ?_⟩
        intro v hv
        simp only [mkSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hv
        rcases hv with ⟨⟨i, b⟩, hi, rfl⟩
        have hCmem := (Finset.mem_filter.mp (hIC hi)).2
        cases b <;> simp [hCmem]
    rw [hEq, Finset.card_image_of_injective _ hmk_inj, Finset.card_powersetCard]
  rw [hLHS]
  simp_rw [hZcard]
  norm_cast
  have hqA : q - A.card = (q - Y.card) + C.card := by
    have hAle : A.card ≤ q := by
      have := Finset.card_le_univ A; simp at this; exact this
    omega
  rw [hqA, Nat.add_choose_eq]
  have hCle : C.card ≤ Y.card / 2 := by
    have hle : C.card ≤ A.card := Finset.card_le_card hCA
    omega
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (q - Y.card).choose a * C.card.choose b)]
  have hcomm : ∑ k ∈ Finset.range (q - j + 1), (q - Y.card).choose k * C.card.choose (q - j - k) =
      ∑ t ∈ Finset.range (q - j + 1), (q - Y.card).choose (q - j - t) * C.card.choose t := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have hlt : t < q - j + 1 := Finset.mem_range.mp ht
    have hsub : q - j - (q - j - t) = t := by omega
    simp [hsub]
  rw [hcomm]
  rw [← Finset.sum_subset (Finset.range_mono (by omega : Y.card / 2 + 1 ≤ q - j + 1))]
  intro t ht hnot
  have ht1 : Y.card / 2 < t := by simp only [Finset.mem_range] at ht hnot; omega
  rw [Nat.choose_eq_zero_of_lt (by omega : C.card < t), mul_zero]

lemma layer_uniform_of_middle {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (b : ℤ)
    (hmid : ∀ X : Finset V, X.card = 2 * (q / 2) → layerCount w X = b) :
    ∀ k : ℕ, ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
  set j := q / 2
  have hlow : ∀ k : ℕ, k ≤ j → ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkj
      by_cases hkeq : k = j
      · subst hkeq; exact ⟨b, hmid⟩
      · have hklt : k < j := by omega
        have hprev : ∀ t < k, ∃ c : ℤ, ∀ Z : Finset V, Z.card = 2 * t → layerCount w Z = c :=
          fun t ht => ih t ht (by omega)
        choose prevC hprevC using hprev
        have hcoeff_pos : 0 < (q - 2 * k).choose (q - j - k) := Nat.choose_pos (by omega)
        have hYeq : ∀ Y : Finset V, Y.card = 2 * k →
            ((q - 2 * k).choose (q - j - k) : ℤ) * layerCount w Y =
              ((2 * q - 2 * k).choose (2 * j - 2 * k) : ℤ) * b -
              ∑ t ∈ Finset.range k,
                ((q - 2 * k).choose (q - j - t) : ℤ) * (((2 * k).choose (2 * t) : ℤ) *
                  if h : t < k then prevC t h else 0) := by
          intro Y hYc
          have hL1 : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
              ((2 * q - 2 * k).choose (2 * j - 2 * k) : ℤ) * b := by
            have hcongr : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
                ∑ _X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), b :=
              Finset.sum_congr rfl (fun X hX => hmid X (Finset.mem_filter.mp hX).2.1)
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hbij : Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X) =
                (Finset.powersetCard (2 * j - 2 * k) (Finset.univ \ Y)).image (fun D => Y ∪ D) := by
              ext X
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_powersetCard]
              constructor
              · rintro ⟨hXc, hYX⟩
                refine ⟨X \ Y, ⟨fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩, ?_⟩,
                  Finset.union_sdiff_of_subset hYX⟩
                rw [Finset.card_sdiff_of_subset hYX, hXc, hYc]
              · rintro ⟨D, ⟨hDY, hDc⟩, rfl⟩
                have hdisj : Disjoint Y D := by
                  rw [Finset.disjoint_right]; intro v hvD; exact (Finset.mem_sdiff.mp (hDY hvD)).2
                refine ⟨?_, Finset.subset_union_left⟩
                rw [Finset.card_union_of_disjoint hdisj, hYc, hDc]; omega
            have hinj : Set.InjOn (fun D : Finset V => Y ∪ D)
                (Finset.powersetCard (2 * j - 2 * k) (Finset.univ \ Y) : Set (Finset V)) := by
              intro D1 hD1 D2 hD2 heq
              have hdisj1 : Disjoint Y D1 := by
                rw [Finset.disjoint_right]; intro v hv; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD1).1 hv)).2
              have hdisj2 : Disjoint Y D2 := by
                rw [Finset.disjoint_right]; intro v hv; exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hD2).1 hv)).2
              dsimp only at heq
              calc D1 = (Y ∪ D1) \ Y := (Finset.union_sdiff_cancel_left hdisj1).symm
                _ = (Y ∪ D2) \ Y := by rw [heq]
                _ = D2 := Finset.union_sdiff_cancel_left hdisj2
            rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
              Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, hcard, hYc]
          have hL2 : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
              ∑ t ∈ Finset.range (k + 1),
                ((q - 2 * k).choose (q - j - t) : ℤ) *
                  ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z := by
            have hswap : ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * j ∧ Y ⊆ X), layerCount w X =
                ∑ σ : Pairing V, w σ *
                  ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) := by
              dsimp only [layerCount]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun σ _ => ?_)
              rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
              congr 1; congr 1; congr 1; ext X; simp [and_comm, and_left_comm]
            rw [hswap]
            have hcard_each : ∀ σ : Pairing V,
                ((Finset.univ.filter (fun X : Finset V => Respects σ.1 X ∧ X.card = 2 * j ∧ Y ⊆ X)).card : ℤ) =
                ∑ t ∈ Finset.range (k + 1),
                  ((q - 2 * k).choose (q - j - t) : ℤ) *
                    ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
              intro σ
              have h1 := card_superset_respects hcard σ j (by omega) Y (by omega) (by omega) (by omega)
              simpa [hYc] using h1
            simp_rw [hcard_each, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t _ => ?_)
            have hpull : ∑ σ : Pairing V, w σ * (((q - 2 * k).choose (q - j - t) : ℤ) *
                ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ)) =
                ((q - 2 * k).choose (q - j - t) : ℤ) *
                ∑ σ : Pairing V, w σ *
                  ((Finset.univ.filter (fun Z : Finset V => Respects σ.1 Z ∧ Z.card = 2 * t ∧ Z ⊆ Y)).card : ℤ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun σ _ => by ring)
            rw [hpull, ← Finset.mul_sum]
            congr 1
            dsimp only [layerCount]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun σ _ => ?_)
            rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
            congr 1; congr 1; congr 1; ext Z; simp [and_comm, and_left_comm]
          rw [Finset.sum_range_succ] at hL2
          have htop : Finset.univ.filter (fun Z : Finset V => Z.card = 2 * k ∧ Z ⊆ Y) = {Y} := by
            ext Z
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨hZc, hZY⟩ => Finset.eq_of_subset_of_card_le hZY (by rw [hYc, hZc]),
              fun h => by rw [h]; exact ⟨hYc, subset_refl Y⟩⟩
          rw [htop, Finset.sum_singleton] at hL2
          have hlow_sum : ∑ t ∈ Finset.range k, ((q - 2 * k).choose (q - j - t) : ℤ) *
              ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z =
              ∑ t ∈ Finset.range k, ((q - 2 * k).choose (q - j - t) : ℤ) *
                (((2 * k).choose (2 * t) : ℤ) * if h : t < k then prevC t h else 0) := by
            refine Finset.sum_congr rfl (fun t ht => ?_)
            have htk : t < k := Finset.mem_range.mp ht
            simp only [htk, ↓reduceDIte]
            congr 1
            have hcongr : ∑ Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), layerCount w Z =
                ∑ _Z ∈ Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y), prevC t htk :=
              Finset.sum_congr rfl (fun Z hZ => hprevC t htk Z (Finset.mem_filter.mp hZ).2.1)
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hEq : Finset.univ.filter (fun Z : Finset V => Z.card = 2 * t ∧ Z ⊆ Y) =
                Finset.powersetCard (2 * t) Y := by
              ext Z; simp [Finset.mem_powersetCard, and_comm]
            rw [hEq, Finset.card_powersetCard, hYc]
          rw [hlow_sum] at hL2
          linarith [hL1, hL2]
        by_cases hex : ∃ Y0 : Finset V, Y0.card = 2 * k
        · rcases hex with ⟨Y0, hY0⟩
          refine ⟨layerCount w Y0, fun Y hYc => ?_⟩
          have h1 := hYeq Y hYc
          have h2 := hYeq Y0 hY0
          have hne : ((q - 2 * k).choose (q - j - k) : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hcoeff_pos
          exact mul_left_cancel₀ hne (h1.trans h2.symm)
        · exact ⟨0, fun Y hYc => absurd ⟨Y, hYc⟩ hex⟩
  intro k
  by_cases hkj : k ≤ j
  · exact hlow k hkj
  · by_cases hkq : k ≤ q
    · have hsub_le : q - k ≤ j := by omega
      obtain ⟨c, hc⟩ := hlow (q - k) hsub_le
      refine ⟨c, fun Y hYc => ?_⟩
      rw [← layerCount_compl]
      apply hc
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y), Finset.card_univ, hcard, hYc]
      omega
    · refine ⟨0, fun Y hYc => ?_⟩
      have hle : Y.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ Y
      omega

lemma sum_sign_inter_eq_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    (a b : ℕ) (S1 S2 : Finset V) (hS1 : S1.card = a) (hS2 : S2.card = a) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = b), (-1 : ℤ) ^ (X ∩ S1).card =
      ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = b), (-1 : ℤ) ^ (X ∩ S2).card := by
  have h1c : (Finset.univ \ S1).card = (Finset.univ \ S2).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S1), Finset.card_sdiff_of_subset (Finset.subset_univ S2),
      hS1, hS2]
  let e1 : ↥S1 ≃ ↥S2 := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hS1, hS2])
  let e2 : ↥(Finset.univ \ S1) ≃ ↥(Finset.univ \ S2) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, h1c])
  let π : Equiv.Perm V :=
    { toFun := fun v => if h : v ∈ S1 then (e1 ⟨v, h⟩).val
        else (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
      invFun := fun v => if h : v ∈ S2 then (e1.symm ⟨v, h⟩).val
        else (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩⟩).val
      left_inv := fun v => by
        by_cases hv : v ∈ S1
        · simp only [hv, ↓reduceDIte, (e1 ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
        · simp only [hv, ↓reduceDIte]
          have hns : (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∉ S2 :=
            (Finset.mem_sdiff.mp (e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2).2
          simp only [hns, ↓reduceDIte]
          have hsub : (⟨(e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩⟩ : ↥(Finset.univ \ S2)) =
              e2 ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩ := Subtype.ext rfl
          rw [hsub, Equiv.symm_apply_apply]
      right_inv := fun v => by
        by_cases hv : v ∈ S2
        · simp only [hv, ↓reduceDIte, (e1.symm ⟨v, hv⟩).2, Subtype.coe_eta, Equiv.apply_symm_apply]
        · simp only [hv, ↓reduceDIte]
          have hns : (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val ∉ S1 :=
            (Finset.mem_sdiff.mp (e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).2).2
          simp only [hns, ↓reduceDIte]
          have hsub : (⟨(e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩).val,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hns⟩⟩ : ↥(Finset.univ \ S1)) =
              e2.symm ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩ := Subtype.ext rfl
          rw [hsub, Equiv.apply_symm_apply] }
  have hπS : S1.image π = S2 := by
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩; simp [π, hu]
    · intro hv
      refine ⟨(e1.symm ⟨v, hv⟩).val, (e1.symm ⟨v, hv⟩).2, ?_⟩
      simp [π, (e1.symm ⟨v, hv⟩).2]
  refine Finset.sum_bij (fun X _ => X.image π) ?_ ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    rw [Finset.card_image_of_injective _ π.injective, hX]
  · intro X1 _ X2 _ heq
    ext v
    have : π v ∈ X1.image π ↔ π v ∈ X2.image π := by rw [heq]
    simpa [Finset.mem_image, π.injective.eq_iff] using this
  · intro Y hY
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
    refine ⟨Y.image π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Finset.card_image_of_injective _ π.symm.injective, hY]⟩, ?_⟩
    ext v; simp [Finset.mem_image]
  · intro X _
    congr 1
    have hinter : X.image π ∩ S2 = (X ∩ S1).image π := by
      rw [← hπS, Finset.image_inter _ _ π.injective]
    rw [hinter, Finset.card_image_of_injective _ π.injective]

lemma trans_uniform_of_layer_uniform {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ)
    (hunif : ∀ k : ℕ, ∃ c : ℤ, ∀ X : Finset V, X.card = 2 * k → layerCount w X = c) :
    ∃ T : ℤ, ∀ S : Finset V, S.card = q → transCount w S = T := by
  choose c hc using hunif
  have hS_eq : ∀ S1 S2 : Finset V, S1.card = q → S2.card = q → transCount w S1 = transCount w S2 := by
    intro S1 S2 hS1 hS2
    have h1 := signed_walsh hcard w S1
    have h2 := signed_walsh hcard w S2
    have hpart : ∀ S : Finset V,
        ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card % 2 = 0),
          layerCount w X * (-1 : ℤ) ^ (X.card / 2 + (X ∩ S).card) =
        ∑ k ∈ Finset.range (q + 1),
          (c k * (-1 : ℤ) ^ k) *
            ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S).card := by
      intro S
      have hbi : Finset.univ.filter (fun X : Finset V => X.card % 2 = 0) =
          (Finset.range (q + 1)).biUnion (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hev
          have hle : X.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ X
          exact ⟨X.card / 2, by omega, by omega⟩
        · rintro ⟨k, _, hXc⟩; omega
      have hdisj : (Finset.range (q + 1) : Set ℕ).PairwiseDisjoint
          (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
        intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro X h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        omega
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun X hX => ?_)
      have hXc := (Finset.mem_filter.mp hX).2
      rw [hc k X hXc, hXc, Nat.mul_div_cancel_left k (by norm_num : 0 < 2), pow_add, mul_assoc]
    rw [hpart S1] at h1
    rw [hpart S2] at h2
    have hsum_eq : ∑ k ∈ Finset.range (q + 1), (c k * (-1 : ℤ) ^ k) *
          ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S1).card =
        ∑ k ∈ Finset.range (q + 1), (c k * (-1 : ℤ) ^ k) *
          ∑ X ∈ Finset.univ.filter (fun X : Finset V => X.card = 2 * k), (-1 : ℤ) ^ (X ∩ S2).card := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [sum_sign_inter_eq_of_card_eq q (2 * k) S1 S2 hS1 hS2]
    have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (h1.symm.trans (hsum_eq.trans h2))
  by_cases hex : ∃ S0 : Finset V, S0.card = q
  · rcases hex with ⟨S0, hS0⟩
    exact ⟨transCount w S0, fun S hS => hS_eq S S0 hS hS0⟩
  · exact ⟨0, fun S hS => absurd ⟨S, hS⟩ hex⟩

lemma layer_uniform_of_trans_uniform {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (hcard : Fintype.card V = 2 * q) (w : Pairing V → ℤ) (T : ℤ)
    (hunif : ∀ S : Finset V, S.card = q → transCount w S = T) :
    ∀ k : ℕ, ∃ c : ℤ, ∀ Y : Finset V, Y.card = 2 * k → layerCount w Y = c := by
  intro k
  by_cases hex : ∃ Y0 : Finset V, Y0.card = 2 * k
  · rcases hex with ⟨Y0, hY0⟩
    refine ⟨layerCount w Y0, fun Y hYc => ?_⟩
    have h1 := inverse_walsh hcard w Y (by omega)
    have h2 := inverse_walsh hcard w Y0 (by omega)
    have hsim : ∀ Z : Finset V, Z.card = 2 * k →
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q),
          transCount w S * (-1 : ℤ) ^ (Z.card / 2 + (Z ∩ S).card) =
        (T * (-1 : ℤ) ^ k) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), (-1 : ℤ) ^ (S ∩ Z).card := by
      intro Z hZc
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [hunif S (Finset.mem_filter.mp hS).2, hZc, Nat.mul_div_cancel_left k (by norm_num : 0 < 2),
        pow_add, mul_assoc, Finset.inter_comm]
    rw [hsim Y hYc] at h1
    rw [hsim Y0 hY0] at h2
    have hsum_eq := sum_sign_inter_eq_of_card_eq (2 * k) q Y Y0 hYc hY0
    have hne : (2 : ℤ) ^ q ≠ 0 := by positivity
    exact mul_left_cancel₀ hne (h1.trans (by rw [hsum_eq]; exact h2.symm))
  · exact ⟨0, fun Y hYc => absurd ⟨Y, hYc⟩ hex⟩

end LayerUniformAndWalsh
def permutePairing {V : Type*} (π : Equiv.Perm V) (σ : Pairing V) : Pairing V :=
  ⟨fun v => π (σ.1 (π.symm v)),
    ⟨fun v => by simp [σ.2.1], fun v h => σ.2.2 (π.symm v) (by
      have := congrArg π.symm h; simpa using this)⟩⟩

lemma permutePairing_inv {V : Type*} (π : Equiv.Perm V) (σ : Pairing V) :
    permutePairing π.symm (permutePairing π σ) = σ := by
  ext v; simp [permutePairing]

lemma isTransversal_permute {V : Type*} [DecidableEq V] (π : Equiv.Perm V) (σ : Pairing V) (S : Finset V) :
    IsTransversal (permutePairing π σ).1 S ↔ IsTransversal σ.1 (S.image π.symm) := by
  have hmem : ∀ x, x ∈ S.image π.symm ↔ π x ∈ S := fun x => by
    simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, Equiv.apply_symm_apply]; exact ha,
      fun h => ⟨π x, h, Equiv.symm_apply_apply π x⟩⟩
  constructor
  · intro h v
    rw [hmem v, hmem (σ.1 v)]
    simpa [permutePairing] using h (π v)
  · intro h v
    have h1 := h (π.symm v)
    rw [hmem, hmem, Equiv.apply_symm_apply] at h1
    exact h1

def matToPairing {V : Type} (p : S593.Mat V) : Pairing V :=
  ⟨p.1, ⟨p.2.1, p.2.2⟩⟩

def pairingToMat {V : Type} (σ : Pairing V) : S593.Mat V :=
  ⟨{ toFun := σ.1, invFun := σ.1, left_inv := σ.2.1, right_inv := σ.2.1 }, ⟨σ.2.1, σ.2.2⟩⟩

def equivMatPairing (V : Type) : S593.Mat V ≃ Pairing V where
  toFun := matToPairing
  invFun := pairingToMat
  left_inv p := by ext v; rfl
  right_inv σ := by ext v; rfl

lemma respects_iff_iff {V : Type*} (σ : Pairing V) (X : Finset V) :
    (∀ i : V, i ∈ X ↔ σ.1 i ∈ X) ↔ Respects σ.1 X := by
  constructor
  · intro h v hv; exact (h v).mp hv
  · intro h v; refine ⟨h v, fun hv => ?_⟩
    have h1 := h (σ.1 v) hv
    rwa [σ.2.1 v] at h1

lemma exists_cut_isolator_with_bound (q : ℕ) (hq : 1 ≤ q)
    (S0 : Finset (Fin (2 * q))) (hS0 : S0.card = q) :
    ∃ w : Pairing (Fin (2 * q)) → ℤ,
      (∀ S : Finset (Fin (2 * q)),
        transCount w S = if S = S0 ∨ S = Finset.univ \ S0 then (2 : ℤ) ^ (q - 1) else 0) ∧
      ∑ σ : Pairing (Fin (2 * q)), (w σ).natAbs ≤ 3 ^ (q - 1) := by
  have hV : Fintype.card (Fin (2 * q)) = 2 * ((q - 1) + 1) := by
    rw [Fintype.card_fin]; omega
  have hS0' : S0.card = (q - 1) + 1 := by omega
  obtain ⟨wM, hwM, hbM⟩ := S593.gen (q - 1) (Fin (2 * q)) hV S0 hS0'
  let e := equivMatPairing (Fin (2 * q))
  refine ⟨fun σ => wM (e.symm σ), fun S => ?_, ?_⟩
  · have h1 := hwM S
    have h2 : transCount (fun σ => wM (e.symm σ)) S = S593.cross wM S := by
      dsimp only [transCount, S593.cross]
      refine (Fintype.sum_equiv e.symm
        (fun σ : Pairing (Fin (2 * q)) => if IsTransversal σ.1 S then wM (e.symm σ) else 0)
        (fun p : S593.Mat (Fin (2 * q)) => if IsTransversal (e p).1 S then wM p else 0)
        (fun σ => by simp)).trans ?_
      apply Finset.sum_congr (by ext p; simp)
      intro p _
      have hiff : IsTransversal (e p).1 S ↔ (∀ i, i ∈ S ↔ p.val i ∉ S) := Iff.rfl
      split_ifs <;> tauto
    have hcompl : (S0ᶜ : Finset (Fin (2 * q))) = Finset.univ \ S0 := by ext x; simp
    rw [h2, h1, hcompl]
  · have hsum : ∑ σ : Pairing (Fin (2 * q)), (wM (e.symm σ)).natAbs = ∑ p : S593.Mat (Fin (2 * q)), (wM p).natAbs :=
      Fintype.sum_equiv e.symm (fun σ => (wM (e.symm σ)).natAbs) (fun p => (wM p).natAbs) (fun _ => rfl)
    rw [hsum]
    refine le_trans (le_of_eq ?_) hbM
    apply Finset.sum_congr (by ext p; simp)
    intro p _; rfl

lemma exists_uniform_two_pow (q : ℕ) (hq : 1 ≤ q) :
    ∃ w : Pairing (Fin (2 * q)) → ℤ,
      ∀ S : Finset (Fin (2 * q)), S.card = q → transCount w S = (2 : ℤ) ^ (q - 1) := by
  let halfCuts : Finset (Finset (Fin (2 * q))) :=
    Finset.univ.filter (fun S : Finset (Fin (2 * q)) => S.card = q ∧ (⟨0, by omega⟩ : Fin (2 * q)) ∈ S)
  choose wCut hwCut _ using fun S0 (h : S0 ∈ halfCuts) =>
    exists_cut_isolator_with_bound q hq S0 (Finset.mem_filter.mp h).2.1
  refine ⟨fun σ => ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ, fun S hS => ?_⟩
  have hlin : transCount (fun σ => ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ) S =
      ∑ S0 ∈ halfCuts.attach, transCount (wCut S0.1 S0.2) S := by
    dsimp only [transCount]
    have h1 : ∀ σ : Pairing (Fin (2 * q)),
        (if IsTransversal σ.1 S then ∑ S0 ∈ halfCuts.attach, wCut S0.1 S0.2 σ else 0) =
        ∑ S0 ∈ halfCuts.attach, if IsTransversal σ.1 S then wCut S0.1 S0.2 σ else 0 := by
      intro σ; split_ifs <;> simp
    simp_rw [h1]
    exact Finset.sum_comm
  rw [hlin]
  have heach : ∀ x ∈ halfCuts.attach,
      transCount (wCut x.1 x.2) S = if S = x.1 ∨ S = Finset.univ \ x.1 then (2 : ℤ) ^ (q - 1) else 0 :=
    fun x _ => hwCut x.1 x.2 S
  rw [Finset.sum_congr rfl heach]
  let z0 : Fin (2 * q) := ⟨0, by omega⟩
  let Srep : Finset (Fin (2 * q)) := if z0 ∈ S then S else Finset.univ \ S
  have hSrep_mem : Srep ∈ halfCuts := by
    dsimp only [Srep, halfCuts]
    by_cases hz : z0 ∈ S
    · simp [hz, hS, z0]
    · simp only [hz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      refine ⟨?_, hz⟩
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]; omega
  have huniq : ∀ x : {S0 // S0 ∈ halfCuts}, (S = x.1 ∨ S = Finset.univ \ x.1) ↔ x = ⟨Srep, hSrep_mem⟩ := by
    intro x
    have hx0 : z0 ∈ x.1 := (Finset.mem_filter.mp x.2).2.2
    constructor
    · rintro (rfl | rfl)
      · apply Subtype.ext; dsimp only [Srep]; simp [hx0]
      · apply Subtype.ext; dsimp only [Srep]
        have hnz : z0 ∉ Finset.univ \ x.1 := by simp [hx0]
        simp only [hnz, ↓reduceIte]
        ext v; simp
    · rintro rfl
      dsimp only [Srep]
      by_cases hz : z0 ∈ S
      · left; simp [hz]
      · right; simp only [hz, ↓reduceIte]; ext v; simp
  simp_rw [huniq]
  simp

lemma isTransversal_compl {V : Type*} [Fintype V] [DecidableEq V] (σ : Pairing V) (S : Finset V) :
    IsTransversal σ.1 Sᶜ ↔ IsTransversal σ.1 S := by
  dsimp only [IsTransversal]
  constructor <;> intro h v <;> have hv := h v <;> simp only [Finset.mem_compl] at hv ⊢ <;> tauto

lemma isTransversal_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V] (σ : Pairing V) (S : Finset V) :
    IsTransversal σ.1 (Finset.univ \ S) ↔ IsTransversal σ.1 S := by
  have h : Finset.univ \ S = Sᶜ := by ext v; simp
  rw [h, isTransversal_compl]

lemma transCount_sdiff_univ {V : Type*} [Fintype V] [DecidableEq V] (w : Pairing V → ℤ) (S : Finset V) :
    transCount w (Finset.univ \ S) = transCount w S := by
  dsimp only [transCount]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp [isTransversal_sdiff_univ]

lemma card_B0_transversal (q : ℕ) (hq : 1 ≤ q) (σ : Pairing (Fin (2 * q))) :
    ((S588.B0 q (by omega)).filter (fun S => IsTransversal σ.1 S)).card = 2 ^ (q - 1) := by
  classical
  have hcard : Fintype.card (Fin (2 * q)) = 2 * q := Fintype.card_fin (2 * q)
  set T0 := (S588.B0 q (by omega)).filter (fun S => IsTransversal σ.1 S)
  set Tall := Finset.univ.filter (fun S : Finset (Fin (2 * q)) => IsTransversal σ.1 S)
  have hU : Tall = T0 ∪ T0.image compl := by
    ext S
    simp only [Tall, T0, S588.B0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro htr
      have hc : S.card = q := transversal_card_eq hcard σ S htr
      by_cases hv : (⟨0, by omega⟩ : Fin (2 * q)) ∈ S
      · left; exact ⟨⟨hc, hv⟩, htr⟩
      · right
        refine ⟨Sᶜ, ⟨⟨?_, ?_⟩, (isTransversal_compl σ S).mpr htr⟩, compl_compl S⟩
        · rw [Finset.card_compl, Fintype.card_fin, hc]; omega
        · simp only [Finset.mem_compl]; exact hv
    · rintro (⟨_, htr⟩ | ⟨T, ⟨_, htr⟩, rfl⟩)
      · exact htr
      · exact (isTransversal_compl σ T).mpr htr
  have hdisj : Disjoint T0 (T0.image compl) := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [T0, S588.B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hS1 hS2
    rcases hS2 with ⟨T, ⟨⟨_, hTv⟩, _⟩, rfl⟩
    exact (Finset.mem_compl.mp hS1.1.2) hTv
  have hcard_img : (T0.image compl).card = T0.card :=
    Finset.card_image_of_injective _ compl_injective
  have h2 : 2 * T0.card = 2 ^ q := by
    rw [← card_transversal_cuts hcard σ]
    change 2 * T0.card = Tall.card
    rw [hU, Finset.card_union_of_disjoint hdisj, hcard_img]
    omega
  have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
    conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  omega

lemma exists_perm_pairing (q : ℕ) (σ σ' : Pairing (Fin (2 * q))) :
    ∃ τ : Equiv.Perm (Fin (2 * q)), permutePairing τ σ = σ' := by
  have hcard : Fintype.card (Fin (2 * q)) = 2 * q := Fintype.card_fin (2 * q)
  obtain ⟨e, he⟩ := exists_orbit_decomp hcard σ
  obtain ⟨e', he'⟩ := exists_orbit_decomp hcard σ'
  refine ⟨e.symm.trans e', ?_⟩
  ext v
  rcases h : e'.symm v with ⟨i, b⟩
  have hv : v = e' (i, b) := by
    have := e'.apply_symm_apply v; rw [h] at this; exact this.symm
  subst hv
  dsimp only [permutePairing, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  rw [e'.symm_apply_apply, he i b, e.symm_apply_apply, he' i b]

noncomputable def actB0 (q : ℕ) (hq : 0 < q) (τ : Equiv.Perm (Fin (2 * q)))
    (S : {X // X ∈ S588.B0 q hq}) : {X // X ∈ S588.B0 q hq} := by
  classical
  let z0 : Fin (2 * q) := ⟨0, by omega⟩
  let Y := S.1.image τ
  refine ⟨if z0 ∈ Y then Y else Yᶜ, ?_⟩
  have hS := (Finset.mem_filter.mp S.2).2
  have hYcard : Y.card = q := by
    dsimp only [Y]; rw [Finset.card_image_of_injective _ τ.injective, hS.1]
  simp only [S588.B0, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hz : z0 ∈ Y
  · simp [hz, hYcard, z0]
  · simp only [hz, ↓reduceIte, Finset.mem_compl]
    refine ⟨?_, hz⟩
    rw [Finset.card_compl, Fintype.card_fin, hYcard]; omega

lemma actB0_eq_or_compl (q : ℕ) (hq : 0 < q) (τ : Equiv.Perm (Fin (2 * q)))
    (S : {X // X ∈ S588.B0 q hq}) :
    (actB0 q hq τ S).1 = S.1.image τ ∨ (actB0 q hq τ S).1 = (S.1.image τ)ᶜ := by
  dsimp only [actB0]
  split_ifs with h
  · left; rfl
  · right; rfl

lemma image_compl_perm {V : Type*} [Fintype V] [DecidableEq V] (τ : Equiv.Perm V) (A : Finset V) :
    Aᶜ.image τ = (A.image τ)ᶜ := by
  ext x
  simp only [Finset.mem_image, Finset.mem_compl]
  constructor
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact ha (τ.injective hba ▸ hb)
  · intro hx
    refine ⟨τ.symm x, ?_, τ.apply_symm_apply x⟩
    intro ha
    exact hx ⟨τ.symm x, ha, τ.apply_symm_apply x⟩

lemma image_symm_image {V : Type*} [DecidableEq V] (τ : Equiv.Perm V) (A : Finset V) :
    (A.image τ).image τ.symm = A := by
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨b, ⟨a, ha, hab⟩, hbx⟩ => by rw [← hbx, ← hab, τ.symm_apply_apply]; exact ha,
    fun hx => ⟨τ x, ⟨x, hx, rfl⟩, τ.symm_apply_apply x⟩⟩

lemma actB0_symm_apply (q : ℕ) (hq : 0 < q) (τ : Equiv.Perm (Fin (2 * q)))
    (S : {X // X ∈ S588.B0 q hq}) :
    actB0 q hq τ.symm (actB0 q hq τ S) = S := by
  classical
  apply Subtype.ext
  have h1 := actB0_eq_or_compl q hq τ.symm (actB0 q hq τ S)
  have h2 := actB0_eq_or_compl q hq τ S
  have hor : (actB0 q hq τ.symm (actB0 q hq τ S)).1 = S.1 ∨
      (actB0 q hq τ.symm (actB0 q hq τ S)).1 = S.1ᶜ := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · left; rw [h1, h2, image_symm_image]
    · right; rw [h1, h2, image_compl_perm, image_symm_image]
    · right; rw [h1, h2, image_symm_image]
    · left; rw [h1, h2, image_compl_perm, image_symm_image, compl_compl]
  rcases hor with h | h
  · exact h
  · have hz1 : (⟨0, by omega⟩ : Fin (2 * q)) ∈ (actB0 q hq τ.symm (actB0 q hq τ S)).1 :=
      (Finset.mem_filter.mp (actB0 q hq τ.symm (actB0 q hq τ S)).2).2.2
    have hz2 : (⟨0, by omega⟩ : Fin (2 * q)) ∈ S.1 :=
      (Finset.mem_filter.mp S.2).2.2
    rw [h, Finset.mem_compl] at hz1
    exact absurd hz2 hz1

lemma isTransversal_actB0 (q : ℕ) (hq : 0 < q) (τ : Equiv.Perm (Fin (2 * q)))
    (σ : Pairing (Fin (2 * q))) (S : {X // X ∈ S588.B0 q hq}) :
    IsTransversal (permutePairing τ σ).1 (actB0 q hq τ S).1 ↔ IsTransversal σ.1 S.1 := by
  classical
  rw [isTransversal_permute]
  rcases actB0_eq_or_compl q hq τ S with h | h
  · rw [h, image_symm_image]
  · rw [h, image_compl_perm, image_symm_image, isTransversal_compl]

lemma two_mul_sum_even_choose (q : ℕ) (hq : 1 ≤ q) :
    2 * ∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k) = 2 ^ (2 * q) := by
  classical
  let V := Fin (2 * q)
  have hcard : Fintype.card V = 2 * q := Fintype.card_fin (2 * q)
  let Ev := Finset.univ.filter (fun X : Finset V => X.card % 2 = 0)
  let Od := Finset.univ.filter (fun X : Finset V => ¬(X.card % 2 = 0))
  have hbi : Ev = (Finset.range (q + 1)).biUnion (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
    ext X
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hev
      have hle : X.card ≤ 2 * q := by rw [← hcard]; exact Finset.card_le_univ X
      exact ⟨X.card / 2, by omega, by omega⟩
    · rintro ⟨k, _, hXc⟩; omega
  have hdisj : (Finset.range (q + 1) : Set ℕ).PairwiseDisjoint
      (fun k => Finset.univ.filter (fun X : Finset V => X.card = 2 * k)) := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro X h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    omega
  have hEv_sum : Ev.card = ∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k) := by
    rw [hbi, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : Finset.univ.filter (fun X : Finset V => X.card = 2 * k) =
        Finset.powersetCard (2 * k) (Finset.univ : Finset V) := by
      ext X; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, hcard]
  let z0 : V := ⟨0, by omega⟩
  let flip : Finset V → Finset V := fun X => if z0 ∈ X then X.erase z0 else insert z0 X
  have hflip_inv : ∀ X : Finset V, flip (flip X) = X := by
    intro X; dsimp only [flip]
    by_cases hz : z0 ∈ X
    · have hnz : z0 ∉ X.erase z0 := by simp
      simp [hz, hnz, Finset.insert_erase hz]
    · have hz' : z0 ∈ insert z0 X := Finset.mem_insert_self z0 X
      simp [hz, hz', Finset.erase_insert hz]
  have hflip_card : ∀ X : Finset V, (flip X).card % 2 = 0 ↔ ¬(X.card % 2 = 0) := by
    intro X; dsimp only [flip]
    by_cases hz : z0 ∈ X
    · have hpos : 0 < X.card := Finset.card_pos.mpr ⟨z0, hz⟩
      have hc : (X.erase z0).card = X.card - 1 := Finset.card_erase_of_mem hz
      simp only [hz, ↓reduceIte, hc]
      omega
    · have hc : (insert z0 X).card = X.card + 1 := Finset.card_insert_of_notMem hz
      simp only [hz, ↓reduceIte, hc]
      omega
  have hEv_Od : Ev.card = Od.card := by
    refine Finset.card_bij (fun X _ => flip X) ?_ ?_ ?_
    · intro X hX
      simp only [Ev, Od, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
      intro h; exact ((hflip_card X).mp h) hX
    · intro X1 _ X2 _ heq
      have := congrArg flip heq
      rwa [hflip_inv, hflip_inv] at this
    · intro Y hY
      simp only [Ev, Od, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
      refine ⟨flip Y, ?_, hflip_inv Y⟩
      rw [hflip_card]
      exact hY
  have htot : Ev.card + Od.card = 2 ^ (2 * q) := by
    have hunion : Ev ∪ Od = (Finset.univ : Finset (Finset V)) := by
      ext X; simp only [Ev, Od, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdisjEO : Disjoint Ev Od := by
      rw [Finset.disjoint_left]; intro X h1 h2
      simp only [Ev, Od, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisjEO, hunion, Finset.card_univ, Fintype.card_finset, hcard]
  omega

lemma pow_mul_choose_le (q : ℕ) (hq : 1 ≤ q) :
    2 ^ (q - 1) * q.choose (q / 2) ≤ (2 * q).choose (2 * (q / 2)) := by
  set j := q / 2
  have hsum_le : ∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k) * q.choose j ≤
      ∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * j) * q.choose k :=
    Finset.sum_le_sum (fun k hk => choose_ratio_max q k (by simp at hk; omega))
  rw [← Finset.sum_mul, ← Finset.mul_sum, Nat.sum_range_choose q] at hsum_le
  have h2 := Nat.mul_le_mul_left 2 hsum_le
  have hpow : 2 ^ (2 * q) = 2 * 2 ^ q * 2 ^ (q - 1) := by
    have : 2 * q = 1 + q + (q - 1) := by omega
    rw [this, pow_add, pow_add, pow_one]
  have hL : 2 * ((∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k)) * q.choose j) =
      (2 * 2 ^ q) * (2 ^ (q - 1) * q.choose j) := by
    calc 2 * ((∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k)) * q.choose j)
        = (2 * ∑ k ∈ Finset.range (q + 1), (2 * q).choose (2 * k)) * q.choose j := by ring
      _ = 2 ^ (2 * q) * q.choose j := by rw [two_mul_sum_even_choose q hq]
      _ = (2 * 2 ^ q * 2 ^ (q - 1)) * q.choose j := by rw [hpow]
      _ = (2 * 2 ^ q) * (2 ^ (q - 1) * q.choose j) := by ring
  have hR : 2 * ((2 * q).choose (2 * j) * 2 ^ q) = (2 * 2 ^ q) * (2 * q).choose (2 * j) := by ring
  rw [hL, hR] at h2
  have hpos : 0 < 2 * 2 ^ q := by positivity
  exact Nat.le_of_mul_le_mul_left h2 hpos

lemma le_two_mul_three_pow (k : ℕ) : k + 1 ≤ 2 * 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 0 < 3 ^ k := by positivity
    calc k + 1 + 1 ≤ 2 * 3 ^ k + 1 := by omega
      _ ≤ 2 * 3 ^ k + 4 * 3 ^ k := by omega
      _ = 2 * 3 ^ (k + 1) := by rw [pow_succ']; ring

lemma le_three_pow (k : ℕ) : k ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpos : 0 < 3 ^ k := by positivity
    calc k + 1 ≤ 3 ^ k + 1 := by omega
      _ ≤ 3 ^ k + 2 * 3 ^ k := by omega
      _ = 3 ^ (k + 1) := by rw [pow_succ']; ring

lemma choose_two_mul_le_two_pow (q : ℕ) : (2 * q).choose q ≤ 2 ^ (2 * q) := by
  have h1 : (2 * q).choose q = (Finset.powersetCard q (Finset.univ : Finset (Fin (2 * q)))).card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.powersetCard q (Finset.univ : Finset (Fin (2 * q)))).card ≤
      (Finset.univ : Finset (Finset (Fin (2 * q)))).card :=
    Finset.card_le_univ _
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h2
  omega

lemma support_card_bound (q m : ℕ) (hq : 2 ≤ q) (hm : 2 * m = (2 * q).choose q) :
    m * (3 ^ (q - 1) + (q - 1) + 1) ≤ 12 ^ q := by
  have hch : (2 * q).choose q ≤ 4 ^ q := by
    calc (2 * q).choose q ≤ 2 ^ (2 * q) := choose_two_mul_le_two_pow q
      _ = (2 ^ 2) ^ q := by rw [pow_mul]
      _ = 4 ^ q := by norm_num
  have hm_le : m ≤ 4 ^ q := by omega
  have hq_le : 3 ^ (q - 1) + (q - 1) + 1 ≤ 3 ^ q := by
    have h1 := le_two_mul_three_pow (q - 1)
    have hpow : 3 ^ q = 3 * 3 ^ (q - 1) := by
      conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
    omega
  calc m * (3 ^ (q - 1) + (q - 1) + 1)
      ≤ 4 ^ q * 3 ^ q := Nat.mul_le_mul hm_le hq_le
    _ = (4 * 3) ^ q := by rw [← mul_pow]
    _ = 12 ^ q := by norm_num

lemma threshold_bound (q m : ℕ) (hq : 2 ≤ q) (hm : 2 * m = (2 * q).choose q) :
    m ^ 2 * ((m + 2 ^ (q - 1)) * 3 ^ (q - 1) + (q - 1) * 2 ^ (q - 1)) ≤ 2 ^ (q - 1) * 96 ^ q := by
  set k := q - 1
  have hqk : q = k + 1 := by omega
  have hch : (2 * q).choose q ≤ 4 * 4 ^ k := by
    calc (2 * q).choose q ≤ 2 ^ (2 * q) := choose_two_mul_le_two_pow q
      _ = (2 ^ 2) ^ q := by rw [pow_mul]
      _ = 4 ^ (k + 1) := by rw [hqk]; norm_num
      _ = 4 * 4 ^ k := by rw [pow_succ']
  have hm_le : m ≤ 2 * 4 ^ k := by omega
  have h2_le_4 : 2 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have hk_le_3 : k ≤ 3 ^ k := le_three_pow k
  have hinner : (m + 2 ^ k) * 3 ^ k + k * 2 ^ k ≤ 4 * (4 ^ k * 3 ^ k) := by
    have h1 : (m + 2 ^ k) * 3 ^ k ≤ (2 * 4 ^ k + 4 ^ k) * 3 ^ k :=
      Nat.mul_le_mul_right (3 ^ k) (add_le_add hm_le h2_le_4)
    have h2 : k * 2 ^ k ≤ 3 ^ k * 4 ^ k := Nat.mul_le_mul hk_le_3 h2_le_4
    linarith
  have hm2 : m ^ 2 ≤ 4 * (4 ^ k) ^ 2 := by
    calc m ^ 2 ≤ (2 * 4 ^ k) ^ 2 := Nat.pow_le_pow_left hm_le 2
      _ = 4 * (4 ^ k) ^ 2 := by ring
  have hprod : m ^ 2 * ((m + 2 ^ k) * 3 ^ k + k * 2 ^ k) ≤ 16 * (2 ^ k * 96 ^ k) := by
    calc m ^ 2 * ((m + 2 ^ k) * 3 ^ k + k * 2 ^ k)
        ≤ (4 * (4 ^ k) ^ 2) * (4 * (4 ^ k * 3 ^ k)) := Nat.mul_le_mul hm2 hinner
      _ = 16 * ((4 ^ k) ^ 3 * 3 ^ k) := by ring
      _ = 16 * ((4 ^ 3 * 3) ^ k) := by rw [← pow_mul, mul_comm k 3, pow_mul, ← mul_pow]
      _ = 16 * ((2 * 96) ^ k) := by norm_num
      _ = 16 * (2 ^ k * 96 ^ k) := by rw [mul_pow]
  calc m ^ 2 * ((m + 2 ^ k) * 3 ^ k + k * 2 ^ k)
      ≤ 16 * (2 ^ k * 96 ^ k) := hprod
    _ ≤ 96 * (2 ^ k * 96 ^ k) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ k * (96 * 96 ^ k) := by ring
    _ = 2 ^ k * 96 ^ q := by rw [hqk, pow_succ']

set_option maxHeartbeats 4000000 in
theorem main_599 (q : Nat) (hq : 2 ≤ q) :
    let V := Fin (2*q)
    let j := q/2
    let c := (2*j).choose j
    let B := c / 2^(c.factorization 2)
    ∃ SP : Finset (Pairing V), SP.card ≤ 12^q ∧
      ∀ b : Nat, 96^q ≤ b → (B ∣ b ↔
        ∃ w : Pairing V → Nat, (∀ σ, σ ∉ SP → w σ = 0) ∧
          (∀ X : Finset V, X.card % 2 = 0 →
            b ≤ Finset.univ.sum (fun σ : Pairing V =>
              if Respects σ.1 X then w σ else 0)) ∧
          Finset.univ.sum w * q.choose j = b * (2*q).choose (2*j)) := by
  intro V j c B
  have hcardV : Fintype.card V = 2 * q := Fintype.card_fin (2 * q)
  have hq1 : 1 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hdvdc : 2 ^ (c.factorization 2) ∣ c := Nat.ordProj_dvd c 2
  have hc_eq : 2 ^ (c.factorization 2) * B = c := Nat.mul_div_cancel' hdvdc
  have hB_odd : ¬ 2 ∣ B := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hc_pos)
  have hB_pos : 0 < B := Nat.ordCompl_pos 2 (Nat.ne_of_gt hc_pos)
  let B0 := S588.B0 q hq0
  let m := B0.card
  let n := Fintype.card (Pairing V)
  have hm2 : 2 * m = (2 * q).choose q := S588.two_mul_card_B0 q hq0
  have hm_pos : 0 < m := by
    have : 0 < (2 * q).choose q := Nat.choose_pos (by omega)
    omega
  have hS0 : ∃ S0 : Finset V, S0.card = q := by
    refine ⟨Finset.univ.filter (fun x : V => x.val < q), ?_⟩
    have hEq : Finset.univ.filter (fun x : V => x.val < q) =
        (Finset.univ : Finset (Fin q)).image (fun i : Fin q => (⟨i.val, by omega⟩ : V)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨x.val, h⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
    rw [hEq, Finset.card_image_of_injective _ (fun (a b : Fin q) h => Fin.ext (congrArg (fun z : V => z.val) h)),
      Finset.card_univ, Fintype.card_fin]
  rcases hS0 with ⟨S0_init, hS0_init⟩
  have hn_pos : 0 < n := by
    have h1 := card_transversal_pairings hcardV S0_init hS0_init
    have h2 : (Finset.univ.filter (fun σ : Pairing V => IsTransversal σ.1 S0_init)).card ≤
        (Finset.univ : Finset (Pairing V)).card := Finset.card_le_univ _
    have h3 : 0 < q.factorial := Nat.factorial_pos q
    rw [Finset.card_univ] at h2
    change 0 < Fintype.card (Pairing V)
    omega
  let eRow : Fin m ≃ {S // S ∈ B0} := (Fintype.equivFinOfCardEq (Fintype.card_coe B0)).symm
  let eCol : Fin n ≃ Pairing V := (Fintype.equivFinOfCardEq rfl).symm
  let a : Fin m → Fin n → ℤ := fun i p => if IsTransversal (eCol p).1 (eRow i).1 then 1 else 0
  have ha : ∀ i p, a i p = 0 ∨ a i p = 1 := by
    intro i p; dsimp only [a]; split_ifs <;> simp
  have hrow_card : ∀ i : Fin m, (eRow i).1.card = q :=
    fun i => (Finset.mem_filter.mp (eRow i).2).2.1
  have hrow_z0 : ∀ i : Fin m, (⟨0, by omega⟩ : V) ∈ (eRow i).1 :=
    fun i => (Finset.mem_filter.mp (eRow i).2).2.2
  have hprof_eq : ∀ (w : Fin n → ℤ) (i : Fin m),
      ∑ p : Fin n, a i p * w p = transCount (fun σ => w (eCol.symm σ)) (eRow i).1 := by
    intro w i
    dsimp only [a, transCount]
    refine Fintype.sum_equiv eCol
      (fun p : Fin n => (if IsTransversal (eCol p).1 (eRow i).1 then (1 : ℤ) else 0) * w p)
      (fun σ : Pairing V => if IsTransversal σ.1 (eRow i).1 then w (eCol.symm σ) else 0)
      (fun p => ?_)
    rw [eCol.symm_apply_apply]
    split_ifs <;> ring
  have hrow_sum : ∀ i : Fin m, ∑ p : Fin n, a i p = (q.factorial : ℤ) := by
    intro i
    have h1 := hprof_eq (fun _ => 1) i
    simp only [mul_one] at h1
    rw [h1]
    dsimp only [transCount]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_transversal_pairings hcardV (eRow i).1 (hrow_card i)
  have hcol_sum : ∀ p : Fin n, ∑ i : Fin m, a i p = (2 : ℤ) ^ (q - 1) := by
    intro p
    dsimp only [a]
    have h1 : ∑ i : Fin m, (if IsTransversal (eCol p).1 (eRow i).1 then (1 : ℤ) else 0) =
        ∑ S : {S // S ∈ B0}, (if IsTransversal (eCol p).1 S.1 then (1 : ℤ) else 0) :=
      Fintype.sum_equiv eRow
        (fun i : Fin m => if IsTransversal (eCol p).1 (eRow i).1 then (1 : ℤ) else 0)
        (fun S : {S // S ∈ B0} => if IsTransversal (eCol p).1 S.1 then (1 : ℤ) else 0)
        (fun _ => rfl)
    rw [h1, Finset.univ_eq_attach, Finset.sum_attach B0 (fun S => if IsTransversal (eCol p).1 S then (1 : ℤ) else 0)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast card_B0_transversal q hq1 (eCol p)
  have hmn_eq : (m : ℤ) * (q.factorial : ℤ) = (n : ℤ) * (2 : ℤ) ^ (q - 1) := by
    have hL : ∑ i : Fin m, ∑ p : Fin n, a i p = (m : ℤ) * (q.factorial : ℤ) := by
      simp_rw [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hR : ∑ p : Fin n, ∑ i : Fin m, a i p = (n : ℤ) * (2 : ℤ) ^ (q - 1) := by
      simp_rw [hcol_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hL, ← hR, Finset.sum_comm]
  have hsym : ∀ p p' : Fin n, ∃ (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      π p = p' ∧ ∀ i x, a (ρ i) (π x) = a i x := by
    intro p p'
    obtain ⟨τ, hτ⟩ := exists_perm_pairing q (eCol p) (eCol p')
    let πP : Equiv.Perm (Pairing V) :=
      { toFun := permutePairing τ
        invFun := permutePairing τ.symm
        left_inv := permutePairing_inv τ
        right_inv := fun σ => by have := permutePairing_inv τ.symm σ; rwa [Equiv.symm_symm] at this }
    let ρB : Equiv.Perm {S // S ∈ B0} :=
      { toFun := actB0 q hq0 τ
        invFun := actB0 q hq0 τ.symm
        left_inv := actB0_symm_apply q hq0 τ
        right_inv := fun S => by have := actB0_symm_apply q hq0 τ.symm S; rwa [Equiv.symm_symm] at this }
    let π : Equiv.Perm (Fin n) := eCol.trans (πP.trans eCol.symm)
    let ρ : Equiv.Perm (Fin m) := eRow.trans (ρB.trans eRow.symm)
    refine ⟨π, ρ, ?_, fun i x => ?_⟩
    · simp only [π, πP, Equiv.trans_apply, Equiv.coe_fn_mk, hτ, eCol.symm_apply_apply]
    · simp only [a, π, ρ, πP, ρB, Equiv.trans_apply, Equiv.coe_fn_mk,
        eCol.apply_symm_apply, eRow.apply_symm_apply,
        isTransversal_actB0 q hq0 τ (eCol x) (eRow i)]
  choose wIso hwIso hbIso using fun i : Fin m =>
    exists_cut_isolator_with_bound q hq1 (eRow i).1 (hrow_card i)
  let g : Fin m → Fin n → ℤ := fun i p => wIso i (eCol p)
  have hg_prof : ∀ i j : Fin m, ∑ p : Fin n, a j p * g i p =
      if j = i then (2 : ℤ) ^ (q - 1) else 0 := by
    intro i j
    have h1 := hprof_eq (g i) j
    have h2 : (fun σ => g i (eCol.symm σ)) = wIso i := by
      ext σ; dsimp only [g]; rw [eCol.apply_symm_apply]
    rw [h1, h2, hwIso i (eRow j).1]
    have hiff : ((eRow j).1 = (eRow i).1 ∨ (eRow j).1 = Finset.univ \ (eRow i).1) ↔ j = i := by
      constructor
      · rintro (h | h)
        · exact eRow.injective (Subtype.ext h)
        · have hz1 := hrow_z0 j
          have hz2 := hrow_z0 i
          rw [h, Finset.mem_sdiff] at hz1
          exact absurd hz2 hz1.2
      · rintro rfl; left; rfl
    split_ifs <;> tauto
  have hg1 : ∀ i : Fin m, ∑ p : Fin n, a i p * g i p = (2 : ℤ) ^ (q - 1) := by
    intro i; rw [hg_prof i i]; simp
  have hg2 : ∀ i j : Fin m, j ≠ i → ∑ p : Fin n, a j p * g i p = 0 := by
    intro i j hne; rw [hg_prof i j]; simp [hne]
  have hgL : ∀ i : Fin m, ∑ p : Fin n, (g i p).natAbs ≤ 3 ^ (q - 1) := by
    intro i
    have hsum : ∑ p : Fin n, (g i p).natAbs = ∑ σ : Pairing V, (wIso i σ).natAbs :=
      Fintype.sum_equiv eCol (fun p => (wIso i (eCol p)).natAbs) (fun σ => (wIso i σ).natAbs) (fun _ => rfl)
    rw [hsum]; exact hbIso i
  obtain ⟨S_fin, hS_card, hS_design⟩ :=
    S597.main m n (q - 1) (3 ^ (q - 1)) hm_pos hn_pos a ha ((2 : ℤ) ^ (q - 1)) (by positivity) hcol_sum hsym g hg1 hg2 hgL
  let SP : Finset (Pairing V) := S_fin.map eCol.toEmbedding
  have hSP_card : SP.card ≤ 12 ^ q := by
    dsimp only [SP]
    rw [Finset.card_map]
    exact le_trans hS_card (support_card_bound q m hq hm2)
  refine ⟨SP, hSP_card, fun b hb => ⟨fun hBdiv => ?_, fun hcov => ?_⟩⟩
  · rcases hBdiv with ⟨k, rfl⟩
    set vq := (q.factorial).factorization 2
    set t0 := 2 ^ vq
    set A := q.factorial / t0
    have hdvd_q : t0 ∣ q.factorial := Nat.ordProj_dvd q.factorial 2
    have hq_eq : t0 * A = q.factorial := Nat.mul_div_cancel' hdvd_q
    have hA_odd : ¬ 2 ∣ A := Nat.not_dvd_ordCompl Nat.prime_two (Nat.factorial_ne_zero q)
    have hvq_le : vq ≤ q - 1 := fact_q_two_le q hq1
    set D := 2 ^ (q - 1 - vq)
    have hD_eq : t0 * D = 2 ^ (q - 1) := by
      dsimp only [t0, D]; rw [← pow_add, Nat.add_sub_of_le hvq_le]
    have hcop_AD : Nat.Coprime A D := by
      apply Nat.Coprime.pow_right
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hA_odd).symm
    have hbez : (1 : ℤ) = (A : ℤ) * Nat.gcdA A D + (D : ℤ) * Nat.gcdB A D := by
      have h := Nat.gcd_eq_gcd_ab A D
      rw [hcop_AD.gcd_eq_one] at h
      simpa using h
    let x : ℤ := Nat.gcdA A D
    let y : ℤ := Nat.gcdB A D
    obtain ⟨wTri, hwTri⟩ := exists_uniform_two_pow q hq1
    let wFull : Pairing V → ℤ := fun _ => 1
    have hwFull : ∀ S : Finset V, S.card = q → transCount wFull S = (q.factorial : ℤ) := by
      intro S hS
      dsimp only [transCount, wFull]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast card_transversal_pairings hcardV S hS
    let wUnit : Pairing V → ℤ := fun σ => x * wFull σ + y * wTri σ
    have hwUnit : ∀ S : Finset V, S.card = q → transCount wUnit S = (t0 : ℤ) := by
      intro S hS
      have hlin : transCount wUnit S = x * transCount wFull S + y * transCount wTri S := by
        dsimp only [transCount, wUnit]
        have h1 : ∀ σ : Pairing V, (if IsTransversal σ.1 S then x * wFull σ + y * wTri σ else 0) =
            x * (if IsTransversal σ.1 S then wFull σ else 0) +
            y * (if IsTransversal σ.1 S then wTri σ else 0) := by
          intro σ; split_ifs <;> ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      rw [hlin, hwFull S hS, hwTri S hS]
      have h1 : (q.factorial : ℤ) = (t0 : ℤ) * (A : ℤ) := by exact_mod_cast hq_eq.symm
      have h2 : (2 : ℤ) ^ (q - 1) = (t0 : ℤ) * (D : ℤ) := by exact_mod_cast hD_eq.symm
      rw [h1, h2]
      calc x * ((t0 : ℤ) * (A : ℤ)) + y * ((t0 : ℤ) * (D : ℤ))
          = (t0 : ℤ) * ((A : ℤ) * x + (D : ℤ) * y) := by ring
        _ = (t0 : ℤ) * 1 := by rw [← hbez]
        _ = (t0 : ℤ) := mul_one _
    let zP : Pairing V → ℤ := fun σ => (k : ℤ) * wUnit σ
    have hzP_trans : ∀ S : Finset V, S.card = q → transCount zP S = ((k * t0 : ℕ) : ℤ) := by
      intro S hS
      have hlin : transCount zP S = (k : ℤ) * transCount wUnit S := by
        dsimp only [transCount, zP]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun σ _ => by split_ifs <;> ring)
      rw [hlin, hwUnit S hS]; push_cast; rfl
    have hdbl_zP := double_count_trans hcardV zP
    have hcut_card : (Finset.univ.filter (fun S : Finset V => S.card = q)).card = (2 * q).choose q := by
      have : Finset.univ.filter (fun S : Finset V => S.card = q) = Finset.powersetCard q (Finset.univ : Finset V) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
    rw [Finset.sum_congr rfl (fun S hS => hzP_trans S (Finset.mem_filter.mp hS).2),
      Finset.sum_const, hcut_card, nsmul_eq_mul] at hdbl_zP
    have hzP_nonneg : 0 ≤ ∑ σ : Pairing V, zP σ := by
      have hpos : (0 : ℤ) < (2 : ℤ) ^ q := by positivity
      have hprod : 0 ≤ (2 : ℤ) ^ q * ∑ σ : Pairing V, zP σ := by
        rw [← hdbl_zP]; positivity
      exact nonneg_of_mul_nonneg_right hprod hpos
    set r : ℕ := (∑ σ : Pairing V, zP σ).toNat
    have hr_int : (r : ℤ) = ∑ σ : Pairing V, zP σ := Int.toNat_of_nonneg hzP_nonneg
    have hT_eq : (2 * q).choose q * (k * t0) = 2 ^ q * r := by
      rw [← hr_int] at hdbl_zP
      exact_mod_cast hdbl_zP
    have hct0 : c * t0 = 2 ^ (2 * j) * B := by
      have hv_sum : vq + c.factorization 2 = 2 * j := fact_q_two_eq q
      calc c * t0 = (2 ^ (c.factorization 2) * B) * 2 ^ vq := by rw [hc_eq]
        _ = (2 ^ (c.factorization 2) * 2 ^ vq) * B := by ring
        _ = 2 ^ (c.factorization 2 + vq) * B := by rw [← pow_add]
        _ = 2 ^ (2 * j) * B := by congr 2; omega
    have hratio : r * q.choose j = (B * k) * (2 * q).choose (2 * j) := by
      have hid := middle_transversal_identity q
      have hpos : 0 < 2 ^ q * 2 ^ (2 * j) := by positivity
      have hmul : (r * q.choose j) * (2 ^ q * 2 ^ (2 * j)) =
          ((B * k) * (2 * q).choose (2 * j)) * (2 ^ q * 2 ^ (2 * j)) := by
        calc (r * q.choose j) * (2 ^ q * 2 ^ (2 * j))
            = (2 ^ q * r) * q.choose j * 2 ^ (2 * j) := by ring
          _ = ((2 * q).choose q * (k * t0)) * q.choose j * 2 ^ (2 * j) := by rw [← hT_eq]
          _ = ((2 * q).choose q * q.choose j * 2 ^ (2 * j)) * (k * t0) := by ring
          _ = (2 ^ q * (2 * q).choose (2 * j) * c) * (k * t0) := by rw [hid]
          _ = 2 ^ q * (2 * q).choose (2 * j) * k * (c * t0) := by ring
          _ = 2 ^ q * (2 * q).choose (2 * j) * k * (2 ^ (2 * j) * B) := by rw [hct0]
          _ = ((B * k) * (2 * q).choose (2 * j)) * (2 ^ q * 2 ^ (2 * j)) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hm_kt0 : (m : ℤ) * ((k * t0 : ℕ) : ℤ) = (2 : ℤ) ^ (q - 1) * (r : ℤ) := by
      have h1 : 2 * (m * (k * t0)) = 2 * (2 ^ (q - 1) * r) := by
        have hpow : 2 ^ q = 2 * 2 ^ (q - 1) := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
        calc 2 * (m * (k * t0)) = (2 * m) * (k * t0) := by ring
          _ = (2 * q).choose q * (k * t0) := by rw [hm2]
          _ = 2 ^ q * r := hT_eq
          _ = 2 * (2 ^ (q - 1) * r) := by rw [hpow]; ring
      have h2 : m * (k * t0) = 2 ^ (q - 1) * r := by omega
      exact_mod_cast h2
    have hnk_eq : ∀ i : Fin m, (n : ℤ) * ((k * t0 : ℕ) : ℤ) = (r : ℤ) * ∑ p : Fin n, a i p := by
      intro i
      rw [hrow_sum i]
      have hmul : (m : ℤ) * ((n : ℤ) * ((k * t0 : ℕ) : ℤ)) = (m : ℤ) * ((r : ℤ) * (q.factorial : ℤ)) := by
        calc (m : ℤ) * ((n : ℤ) * ((k * t0 : ℕ) : ℤ))
            = (n : ℤ) * ((m : ℤ) * ((k * t0 : ℕ) : ℤ)) := by ring
          _ = (n : ℤ) * ((2 : ℤ) ^ (q - 1) * (r : ℤ)) := by rw [hm_kt0]
          _ = ((n : ℤ) * (2 : ℤ) ^ (q - 1)) * (r : ℤ) := by ring
          _ = ((m : ℤ) * (q.factorial : ℤ)) * (r : ℤ) := by rw [← hmn_eq]
          _ = (m : ℤ) * ((r : ℤ) * (q.factorial : ℤ)) := by ring
      have hm_ne : (m : ℤ) ≠ 0 := by exact_mod_cast ( Nat.ne_of_gt hm_pos )
      exact mul_left_cancel₀ hm_ne hmul
    have hr_ge : 2 ^ (q - 1) * (B * k) ≤ r := by
      have hch := pow_mul_choose_le q hq1
      have hpos : 0 < q.choose j := Nat.choose_pos (by omega)
      have hmul : (2 ^ (q - 1) * (B * k)) * q.choose j ≤ r * q.choose j := by
        calc (2 ^ (q - 1) * (B * k)) * q.choose j
            = (B * k) * (2 ^ (q - 1) * q.choose j) := by ring
          _ ≤ (B * k) * (2 * q).choose (2 * j) := Nat.mul_le_mul_left (B * k) hch
          _ = r * q.choose j := hratio.symm
      exact Nat.le_of_mul_le_mul_right hmul hpos
    have hthresh_nat : m ^ 2 * ((m + 2 ^ (q - 1)) * 3 ^ (q - 1) + (q - 1) * 2 ^ (q - 1)) ≤ r :=
      le_trans (threshold_bound q m hq hm2) (le_trans (Nat.mul_le_mul_left (2 ^ (q - 1)) hb) hr_ge)
    have hthresh : (m : ℤ) ^ 2 * (((m : ℤ) + (2 : ℤ) ^ (q - 1)) * (3 : ℤ) ^ (q - 1) + ((q - 1 : ℕ) : ℤ) * (2 : ℤ) ^ (q - 1)) ≤ (r : ℤ) := by
      exact_mod_cast hthresh_nat
    let z : Fin n → ℤ := fun p => zP (eCol p)
    have hz_unif : ∑ p : Fin n, z p = (r : ℤ) ∧ ∀ i : Fin m, (n : ℤ) * ∑ p : Fin n, a i p * z p = (r : ℤ) * ∑ p : Fin n, a i p := by
      refine ⟨?_, fun i => ?_⟩
      · have hsum : ∑ p : Fin n, z p = ∑ σ : Pairing V, zP σ :=
          Fintype.sum_equiv eCol (fun p => zP (eCol p)) (fun σ => zP σ) (fun _ => rfl)
        rw [hsum, ← hr_int]
      · have h1 := hprof_eq z i
        have h2 : (fun σ => z (eCol.symm σ)) = zP := by
          ext σ; dsimp only [z]; rw [eCol.apply_symm_apply]
        rw [h1, h2, hzP_trans (eRow i).1 (hrow_card i), hnk_eq i]
    obtain ⟨w_fin, ⟨hw_sum_fin, hw_prof_fin⟩, hw_nonneg, hw_supp⟩ := hS_design r hthresh ⟨z, hz_unif⟩
    let wP : Pairing V → ℤ := fun σ => w_fin (eCol.symm σ)
    have hwP_sum : (r : ℤ) = ∑ σ : Pairing V, wP σ := by
      have hsum : ∑ σ : Pairing V, wP σ = ∑ p : Fin n, w_fin p :=
        Fintype.sum_equiv eCol.symm (fun σ => w_fin (eCol.symm σ)) (fun p => w_fin p) (fun _ => rfl)
      rw [hsum, hw_sum_fin]
    have hwP_B0 : ∀ i : Fin m, transCount wP (eRow i).1 = ((k * t0 : ℕ) : ℤ) := by
      intro i
      have h1 := (hprof_eq w_fin i).symm
      rw [h1]
      have h2 := hw_prof_fin i
      rw [← hnk_eq i] at h2
      have hn_ne : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn_pos)
      exact mul_left_cancel₀ hn_ne h2
    have hwP_trans : ∀ S : Finset V, S.card = q → transCount wP S = ((k * t0 : ℕ) : ℤ) := by
      intro S hS
      let z0 : V := ⟨0, by omega⟩
      by_cases hz0 : z0 ∈ S
      · have hmem : S ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hz0⟩
        have := hwP_B0 (eRow.symm ⟨S, hmem⟩)
        rwa [eRow.apply_symm_apply] at this
      · have hmem : Finset.univ \ S ∈ B0 := by
          simp only [B0, S588.B0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          refine ⟨?_, hz0⟩
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcardV, hS]; omega
        have := hwP_B0 (eRow.symm ⟨Finset.univ \ S, hmem⟩)
        rw [eRow.apply_symm_apply, transCount_sdiff_univ] at this
        exact this
    have hunif_layer := layer_uniform_of_trans_uniform hcardV wP ((k * t0 : ℕ) : ℤ) hwP_trans
    have hlayer_ge : ∀ X : Finset V, X.card % 2 = 0 → ((B * k : ℕ) : ℤ) ≤ layerCount wP X := by
      intro X hXev
      set l := X.card / 2
      have hXl : X.card = 2 * l := by omega
      have hlq : l ≤ q := by
        have hle : X.card ≤ 2 * q := by rw [← hcardV]; exact Finset.card_le_univ X
        omega
      obtain ⟨cl, hcl⟩ := hunif_layer l
      have hdblL := double_count_layer hcardV wP l
      have hLcard : (Finset.univ.filter (fun Y : Finset V => Y.card = 2 * l)).card = (2 * q).choose (2 * l) := by
        have : Finset.univ.filter (fun Y : Finset V => Y.card = 2 * l) =
            Finset.powersetCard (2 * l) (Finset.univ : Finset V) := by
          ext Y; simp [Finset.mem_powersetCard]
        rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
      rw [Finset.sum_congr rfl (fun Y hY => hcl Y (Finset.mem_filter.mp hY).2),
        Finset.sum_const, hLcard, nsmul_eq_mul, ← hwP_sum] at hdblL
      rw [hcl X hXl]
      have hmax := choose_ratio_max q l hlq
      have hpos1 : (0 : ℤ) < ((2 * q).choose (2 * l) : ℤ) := by
        have : 0 < (2 * q).choose (2 * l) := Nat.choose_pos (by omega); exact_mod_cast this
      have hpos2 : (0 : ℤ) < (q.choose j : ℤ) := by
        have : 0 < q.choose j := Nat.choose_pos (by omega); exact_mod_cast this
      have hmul : ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) ≤
          cl * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) := by
        have hmaxZ : ((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ) ≤
            ((2 * q).choose (2 * j) : ℤ) * (q.choose l : ℤ) := by exact_mod_cast hmax
        have hratioZ : (r : ℤ) * (q.choose j : ℤ) = ((B * k : ℕ) : ℤ) * ((2 * q).choose (2 * j) : ℤ) := by
          exact_mod_cast hratio
        calc ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ))
            ≤ ((B * k : ℕ) : ℤ) * (((2 * q).choose (2 * j) : ℤ) * (q.choose l : ℤ)) :=
              mul_le_mul_of_nonneg_left hmaxZ (by positivity)
          _ = (((B * k : ℕ) : ℤ) * ((2 * q).choose (2 * j) : ℤ)) * (q.choose l : ℤ) := by ring
          _ = ((r : ℤ) * (q.choose j : ℤ)) * (q.choose l : ℤ) := by rw [← hratioZ]
          _ = ((q.choose l : ℤ) * (r : ℤ)) * (q.choose j : ℤ) := by ring
          _ = (((2 * q).choose (2 * l) : ℤ) * cl) * (q.choose j : ℤ) := by rw [← hdblL]
          _ = cl * (((2 * q).choose (2 * l) : ℤ) * (q.choose j : ℤ)) := by ring
      exact le_of_mul_le_mul_right hmul (mul_pos hpos1 hpos2)
    let wNat : Pairing V → ℕ := fun σ => (wP σ).toNat
    have hwNat_eq : ∀ σ : Pairing V, (wNat σ : ℤ) = wP σ :=
      fun σ => Int.toNat_of_nonneg (hw_nonneg (eCol.symm σ))
    refine ⟨wNat, ?_, ?_, ?_⟩
    · intro σ hσ
      have hnot : eCol.symm σ ∉ S_fin := by
        intro hmem
        apply hσ
        dsimp only [SP]
        rw [Finset.mem_map]
        exact ⟨eCol.symm σ, hmem, eCol.apply_symm_apply σ⟩
      have h0 : wP σ = 0 := hw_supp (eCol.symm σ) hnot
      dsimp only [wNat]; rw [h0]; rfl
    · intro X hXev
      have hle := hlayer_ge X hXev
      have heq : ((∑ σ : Pairing V, if Respects σ.1 X then wNat σ else 0 : ℕ) : ℤ) = layerCount wP X := by
        dsimp only [layerCount]
        push_cast
        refine Finset.sum_congr rfl (fun σ _ => by split_ifs <;> simp [hwNat_eq])
      rw [← heq] at hle
      exact_mod_cast hle
    · have hsum_eq : ∑ σ : Pairing V, wNat σ = r := by
        have hZ : ((∑ σ : Pairing V, wNat σ : ℕ) : ℤ) = (r : ℤ) := by
          rw [hwP_sum]
          push_cast
          exact Finset.sum_congr rfl (fun σ _ => hwNat_eq σ)
        exact_mod_cast hZ
      rw [hsum_eq]; exact hratio
  · rcases hcov with ⟨wNat, _, hFcov, hratio⟩
    let r := ∑ σ : Pairing V, wNat σ
    let wP : Pairing V → ℤ := fun σ => (wNat σ : ℤ)
    have hwP_sum : ∑ σ : Pairing V, wP σ = (r : ℤ) := by
      dsimp only [wP, r]; push_cast; rfl
    have hwP_cov : ∀ X : Finset V, X.card % 2 = 0 → (b : ℤ) ≤ layerCount wP X := by
      intro X hXev
      have h1 := hFcov X hXev
      have heq : ((∑ σ : Pairing V, if Respects σ.1 X then wNat σ else 0 : ℕ) : ℤ) = layerCount wP X := by
        dsimp only [layerCount, wP]
        push_cast
        refine Finset.sum_congr rfl (fun σ _ => by split_ifs <;> rfl)
      rw [← heq]
      exact_mod_cast h1
    let layer2j : Finset (Finset V) := Finset.univ.filter (fun X : Finset V => X.card = 2 * j)
    have hlayer_card : layer2j.card = (2 * q).choose (2 * j) := by
      have : layer2j = Finset.powersetCard (2 * j) (Finset.univ : Finset V) := by
        ext X; simp [layer2j, Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
    have hdblL := double_count_layer hcardV wP j
    rw [hwP_sum] at hdblL
    have hsum_eq : ∑ X ∈ layer2j, layerCount wP X = ∑ _X ∈ layer2j, (b : ℤ) := by
      rw [Finset.sum_const, hlayer_card, nsmul_eq_mul]
      have hrZ : (r : ℤ) * (q.choose j : ℤ) = (b : ℤ) * ((2 * q).choose (2 * j) : ℤ) := by
        exact_mod_cast hratio
      dsimp only [layer2j]
      linarith [hdblL, hrZ]
    have hw_mid : ∀ X : Finset V, X.card = 2 * j → layerCount wP X = (b : ℤ) := by
      intro X hXc
      have hXmem : X ∈ layer2j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXc⟩
      by_contra hne
      have hge : (b : ℤ) ≤ layerCount wP X := hwP_cov X (by omega)
      have hlt : (b : ℤ) < layerCount wP X := lt_of_le_of_ne hge (Ne.symm hne)
      have hstrict : ∑ _X' ∈ layer2j, (b : ℤ) < ∑ X' ∈ layer2j, layerCount wP X' :=
        Finset.sum_lt_sum (fun X' hX' => hwP_cov X' (by have := (Finset.mem_filter.mp hX').2; omega)) ⟨X, hXmem, hlt⟩
      linarith
    have hunif_layer := layer_uniform_of_middle hcardV wP (b : ℤ) hw_mid
    obtain ⟨T, hT⟩ := trans_uniform_of_layer_uniform hcardV wP hunif_layer
    have hdblT := double_count_trans hcardV wP
    have hT_nonneg : 0 ≤ T := by
      rw [← hT S0_init hS0_init]
      dsimp only [transCount, wP]
      exact Finset.sum_nonneg (fun σ _ => by split_ifs <;> positivity)
    lift T to ℕ using hT_nonneg
    have hcut_card : (Finset.univ.filter (fun S : Finset V => S.card = q)).card = (2 * q).choose q := by
      have : Finset.univ.filter (fun S : Finset V => S.card = q) = Finset.powersetCard q (Finset.univ : Finset V) := by
        ext S; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, hcardV]
    have hT_eq : (2 * q).choose q * T = 2 ^ q * r := by
      have h1 : ∑ S ∈ Finset.univ.filter (fun S : Finset V => S.card = q), transCount wP S =
          ((2 * q).choose q : ℤ) * (T : ℤ) := by
        rw [Finset.sum_congr rfl (fun S hS => hT S (Finset.mem_filter.mp hS).2),
          Finset.sum_const, hcut_card, nsmul_eq_mul]
      rw [h1, hwP_sum] at hdblT
      exact_mod_cast hdblT
    have hid := middle_transversal_identity q
    have hrel : c * T = 2 ^ (2 * j) * b := by
      have hpos : 0 < 2 ^ q * (2 * q).choose (2 * j) := by
        have : 0 < (2 * q).choose (2 * j) := Nat.choose_pos (by omega)
        positivity
      have hmul : (c * T) * (2 ^ q * (2 * q).choose (2 * j)) =
          (2 ^ (2 * j) * b) * (2 ^ q * (2 * q).choose (2 * j)) := by
        calc (c * T) * (2 ^ q * (2 * q).choose (2 * j))
            = (2 ^ q * (2 * q).choose (2 * j) * c) * T := by ring
          _ = ((2 * q).choose q * q.choose j * 2 ^ (2 * j)) * T := by rw [← hid]
          _ = ((2 * q).choose q * T) * q.choose j * 2 ^ (2 * j) := by ring
          _ = (2 ^ q * r) * q.choose j * 2 ^ (2 * j) := by rw [hT_eq]
          _ = 2 ^ q * (r * q.choose j) * 2 ^ (2 * j) := by ring
          _ = 2 ^ q * (b * (2 * q).choose (2 * j)) * 2 ^ (2 * j) := by rw [hratio]
          _ = (2 ^ (2 * j) * b) * (2 ^ q * (2 * q).choose (2 * j)) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hB_dvd_c : B ∣ c := ⟨2 ^ (c.factorization 2), by linarith [hc_eq]⟩
    have hB_dvd_prod : B ∣ 2 ^ (2 * j) * b := by
      rw [← hrel]; exact dvd_mul_of_dvd_left hB_dvd_c T
    have hcop : Nat.Coprime B (2 ^ (2 * j)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr hB_odd).symm
    exact hcop.dvd_of_dvd_mul_left hB_dvd_prod

theorem main_599_mat (q : Nat) (hq : 2 ≤ q) :
    let V := Fin (2*q)
    let M := S593.Mat V
    let j := q/2
    let c := (2*j).choose j
    let B := c / 2^(c.factorization 2)
    ∃ S : Finset M, S.card ≤ 12^q ∧
      ∀ b : Nat, 96^q ≤ b → (B ∣ b ↔
        ∃ w : M → Nat, (∀ p, p ∉ S → w p = 0) ∧
          (∀ X : Finset V, X.card % 2 = 0 →
            b ≤ Finset.univ.sum (fun p : M =>
              if ∀ i : V, i ∈ X ↔ p.val i ∈ X then w p else 0)) ∧
          Finset.univ.sum w * q.choose j = b * (2*q).choose (2*j)) := by
  intro V M j c B
  obtain ⟨SP, hSP_card, hSP⟩ := main_599 q hq
  let e := equivMatPairing V
  let S : Finset M := SP.map e.symm.toEmbedding
  have hScard : S.card ≤ 12 ^ q := by
    dsimp only [S]; rw [Finset.card_map]; exact hSP_card
  refine ⟨S, hScard, fun b hb => ?_⟩
  rw [hSP b hb]
  constructor
  · rintro ⟨wP, hwP_supp, hwP_cov, hwP_ratio⟩
    let w : M → Nat := fun p => wP (e p)
    have hsum : Finset.univ.sum w = Finset.univ.sum wP :=
      Fintype.sum_equiv e (fun p => wP (e p)) (fun σ => wP σ) (fun _ => rfl)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro p hp
      apply hwP_supp (e p)
      intro hmem
      apply hp
      dsimp only [S]
      rw [Finset.mem_map]
      exact ⟨e p, hmem, e.symm_apply_apply p⟩
    · intro X hXev
      refine le_trans (hwP_cov X hXev) ?_
      apply le_of_eq
      refine (Fintype.sum_equiv e.symm
        (fun σ : Pairing V => if Respects σ.1 X then wP σ else 0)
        (fun p : M => if Respects (e p).1 X then w p else 0)
        (fun σ => by dsimp only [w]; rw [e.apply_symm_apply])).trans ?_
      refine Finset.sum_congr rfl (fun p _ => ?_)
      have hiff := respects_iff_iff (e p) X
      have hiff' : (∀ i : V, i ∈ X ↔ p.val i ∈ X) ↔ Respects (e p).1 X := hiff
      split_ifs <;> tauto
    · dsimp only [j, c, B] at hwP_ratio ⊢
      rw [hsum]; exact hwP_ratio
  · rintro ⟨w, hw_supp, hw_cov, hw_ratio⟩
    let wP : Pairing V → Nat := fun σ => w (e.symm σ)
    have hsum : Finset.univ.sum wP = Finset.univ.sum w :=
      Fintype.sum_equiv e.symm (fun σ => w (e.symm σ)) (fun p => w p) (fun _ => rfl)
    refine ⟨wP, ?_, ?_, ?_⟩
    · intro σ hσ
      apply hw_supp (e.symm σ)
      intro hmem
      apply hσ
      dsimp only [S] at hmem
      rw [Finset.mem_map] at hmem
      rcases hmem with ⟨σ', hσ', heq⟩
      have h1 : e.symm σ' = e.symm σ := heq
      have h2 := e.symm.injective h1
      subst h2; exact hσ'
    · intro X hXev
      refine le_trans (hw_cov X hXev) ?_
      apply le_of_eq
      refine (Fintype.sum_equiv e
        (fun p : M => if ∀ i : V, i ∈ X ↔ p.val i ∈ X then w p else 0)
        (fun σ : Pairing V => if ∀ i : V, i ∈ X ↔ σ.1 i ∈ X then wP σ else 0)
        (fun p => by dsimp only [wP]; rw [e.symm_apply_apply]; rfl)).trans ?_
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      have hiff := respects_iff_iff σ X
      split_ifs <;> tauto
    · dsimp only [j, c, B] at hw_ratio ⊢
      rw [hsum]; exact hw_ratio

end S594
end PEqualNP.Outside.L_pcx_599_aux

theorem PEqualNP.Outside.L_pcx_599 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let V := Fin (2*q)
  let M := {p : Equiv.Perm V // (∀ i, p (p i) = i) ∧ ∀ i, p i ≠ i}
  let j := q/2
  let c := (2*j).choose j
  let B := c / 2^(c.factorization 2)
  ∃ S : Finset M, S.card ≤ 12^q ∧
    ∀ b : Nat, 96^q ≤ b → (B ∣ b ↔
      ∃ w : M → Nat, (∀ p, p ∉ S → w p = 0) ∧
        (∀ X : Finset V, X.card % 2 = 0 →
          b ≤ Finset.univ.sum (fun p : M =>
            if ∀ i : V, i ∈ X ↔ p.val i ∈ X then w p else 0)) ∧
        Finset.univ.sum w * q.choose j = b * (2*q).choose (2*j)) := by
  intro q hq V M j c B
  obtain ⟨S, hScard, hS⟩ := PEqualNP.Outside.L_pcx_599_aux.S594.main_599_mat q hq
  refine ⟨S, hScard, fun b hb => ?_⟩
  rw [hS b hb]
  have hsum_w : ∀ (w : M → Nat) (i1 i2 : Fintype M),
      (@Finset.univ M i1).sum w = (@Finset.univ M i2).sum w := by
    intro w i1 i2
    apply Finset.sum_congr (by ext p; simp)
    intro p _; rfl
  have hsum_ite : ∀ (w : M → Nat) (X : Finset V) (i1 i2 : Fintype M)
      (d1 d2 : ∀ p : M, Decidable (∀ i : V, i ∈ X ↔ p.val i ∈ X)),
      (@Finset.univ M i1).sum (fun p : M => @ite _ (∀ i : V, i ∈ X ↔ p.val i ∈ X) (d1 p) (w p) 0) =
      (@Finset.univ M i2).sum (fun p : M => @ite _ (∀ i : V, i ∈ X ↔ p.val i ∈ X) (d2 p) (w p) 0) := by
    intro w X i1 i2 d1 d2
    apply Finset.sum_congr (by ext p; simp)
    intro p _
    split_ifs <;> rfl
  constructor
  · rintro ⟨w, hw1, hw2, hw3⟩
    refine ⟨w, hw1, fun X hX => ?_, ?_⟩
    · refine le_trans (hw2 X hX) (le_of_eq ?_)
      exact hsum_ite w X _ _ _ _
    · dsimp only [j, c, B] at hw3 ⊢
      refine (congrArg (· * q.choose (q / 2)) (hsum_w w _ _)).trans hw3
  · rintro ⟨w, hw1, hw2, hw3⟩
    refine ⟨w, hw1, fun X hX => ?_, ?_⟩
    · refine le_trans (hw2 X hX) (le_of_eq ?_)
      exact hsum_ite w X _ _ _ _
    · dsimp only [j, c, B] at hw3 ⊢
      refine (congrArg (· * q.choose (q / 2)) (hsum_w w _ _)).trans hw3

