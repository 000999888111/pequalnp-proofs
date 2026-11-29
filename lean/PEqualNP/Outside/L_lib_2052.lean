import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2052

open Finset

def E {α : Type*} (B : α → α → Prop) [DecidableRel B] (T : Finset α) : ℕ :=
  ∑ x ∈ T, ∑ y ∈ T, if B x y then 1 else 0

theorem E_mono {α : Type*} (B : α → α → Prop) [DecidableRel B] {S T : Finset α}
    (h : S ⊆ T) : E B S ≤ E B T := by
  unfold E
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ T, (if B x y then 1 else 0) :=
        sum_le_sum fun x _ => sum_le_sum_of_subset h
    _ ≤ _ := sum_le_sum_of_subset h

theorem turan {α : Type*} [DecidableEq α] (B : α → α → Prop) [DecidableRel B]
    (hs : ∀ x y, B x y → B y x) (hi : ∀ x, ¬ B x x) (w : ℕ) :
    ∀ n (T : Finset α), T.card = n →
    (∀ I ⊆ T, (∀ x ∈ I, ∀ y ∈ I, ¬ B x y) → I.card ≤ w) →
    T.card * T.card ≤ w * E B T + w * T.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT hw
  rcases T.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  let F := T.powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ B x y)
  have hF : F.Nonempty := ⟨{x0}, by simp [F, hx0, hi]⟩
  obtain ⟨I, hIF, hImax⟩ := F.exists_max_image Finset.card hF
  simp only [F, mem_filter, mem_powerset] at hIF hImax
  obtain ⟨hIT, hIind⟩ := hIF
  have ha : I.card ≤ w := hw I hIT hIind
  have ha1 : 1 ≤ I.card := by
    have := hImax {x0} ⟨by simpa using hx0, by simp [hi]⟩
    simpa using this
  set D := T \ I with hD
  have hDc : D.card + I.card = T.card := card_sdiff_add_card_eq_card hIT
  have hnb : ∀ x ∈ D, ∃ y ∈ I, B x y := by
    intro x hx
    rw [mem_sdiff] at hx
    by_contra hc
    push Not at hc
    have := hImax (insert x I) ⟨insert_subset hx.1 hIT, by
      intro u hu v hv
      rw [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact hi _
      · exact hc v hv
      · exact fun h => hc u hu (hs _ _ h)
      · exact hIind u hu v hv⟩
    rw [card_insert_of_notMem hx.2] at this
    omega
  have ihD := ih D.card (by omega) D rfl (fun J hJ hJi => hw J (hJ.trans sdiff_subset) hJi)
  have key : E B D + 2 * D.card ≤ E B T := by
    unfold E
    have sp : ∀ x, ∑ y ∈ T, (if B x y then 1 else 0) =
        ∑ y ∈ D, (if B x y then 1 else 0) + ∑ y ∈ I, (if B x y then 1 else 0) :=
      fun x => (sum_sdiff hIT).symm
    rw [← sum_sdiff hIT]
    simp only [sp, sum_add_distrib, ← hD]
    have h1 : D.card ≤ ∑ x ∈ D, ∑ y ∈ I, (if B x y then 1 else 0) := by
      rw [card_eq_sum_ones]
      apply sum_le_sum
      intro x hx
      obtain ⟨y, hy, hb⟩ := hnb x hx
      calc 1 = (if B x y then 1 else 0) := by simp [hb]
        _ ≤ _ := single_le_sum (f := fun y => if B x y then 1 else 0) (by simp) hy
    have h2 : ∑ x ∈ D, ∑ y ∈ I, (if B x y then 1 else 0) =
        ∑ x ∈ I, ∑ y ∈ D, (if B x y then 1 else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : B x y
      · simp [h, hs _ _ h]
      · have : ¬ B y x := fun h' => h (hs _ _ h')
        simp [h, this]
    omega
  have e1 : w * E B D + 2 * w * D.card ≤ w * E B T := by nlinarith
  rw [← hDc]
  nlinarith

theorem pack {α : Type*} [DecidableEq α] (B : α → α → Prop) [DecidableRel B] (w : ℕ) :
    ∀ s, 1 ≤ s → ∀ T : Finset α,
    (∀ W ⊆ T, s * (w + 1) ≤ W.card → ∃ V ⊆ W, s + 1 ≤ V.card ∧ ∀ x ∈ V, ∀ y ∈ V, x ≠ y → B x y) →
    ∃ T' ⊆ T, T.card ≤ T'.card + (s - 1) * (w + 1) ∧
      ∀ I ⊆ T', (∀ x ∈ I, ∀ y ∈ I, ¬ B x y) → I.card ≤ w := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base =>
    intro T hT
    refine ⟨T, subset_refl _, by simp, ?_⟩
    intro I hI hind
    by_contra hc
    obtain ⟨V, hVI, hV, hVB⟩ := hT I hI (by omega)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < V.card)
    exact hind x (hVI hx) y (hVI hy) (hVB x hx y hy hxy)
  | succ s hs ih =>
    intro T hT
    by_cases hα : ∀ I ⊆ T, (∀ x ∈ I, ∀ y ∈ I, ¬ B x y) → I.card ≤ w
    · exact ⟨T, subset_refl _, by omega, hα⟩
    push Not at hα
    obtain ⟨I0, hI0T, hI0i, hI0c⟩ := hα
    obtain ⟨I, hII0, hIc⟩ := exists_subset_card_eq (show w + 1 ≤ I0.card by omega)
    have hIT := hII0.trans hI0T
    have hIi : ∀ x ∈ I, ∀ y ∈ I, ¬ B x y := fun x hx y hy => hI0i x (hII0 hx) y (hII0 hy)
    obtain ⟨T', hT'T, hc, hT'⟩ := ih (T \ I) (by
      intro W hW hWc
      have hdisj : Disjoint W I := by
        rw [disjoint_left]; intro a ha; exact (mem_sdiff.mp (hW ha)).2
      obtain ⟨V, hV, hVc, hVB⟩ := hT (W ∪ I) (union_subset (hW.trans sdiff_subset) hIT)
        (by rw [card_union_of_disjoint hdisj]; nlinarith)
      have hVI : (V ∩ I).card ≤ 1 := by
        rw [card_le_one]
        intro a ha b hb
        by_contra hab
        rw [mem_inter] at ha hb
        exact hIi a ha.2 b hb.2 (hVB a ha.1 b hb.1 hab)
      refine ⟨V \ I, ?_, ?_, fun x hx y hy => hVB x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1⟩
      · intro a ha
        rw [mem_sdiff] at ha
        rcases mem_union.mp (hV ha.1) with h | h
        · exact h
        · exact absurd h ha.2
      · have := card_sdiff_add_card_inter V I
        omega)
    refine ⟨T', hT'T.trans sdiff_subset, ?_, hT'⟩
    have := card_sdiff_add_card_eq_card hIT
    have h2 : (s + 1 - 1) * (w + 1) = (s - 1) * (w + 1) + (w + 1) := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
      simp; ring
    rw [h2]
    omega

theorem cost (q : ℕ) (Y Z : Finset (Fin q × (Fin q × Fin q × Fin q)))
    (B : Fin q → Fin q → Prop) [DecidableRel B]
    (hB : ∀ i j, B i j → i ≠ j ∧ (∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z) ∧ ∃ c, (j, c) ∈ Y ∧ (i, c) ∈ Z)
    (hY : ∀ w ∈ Y, w.2.2.2.val = (w.2.1.val * w.2.2.1.val + w.1.val) % q)
    (hp : ∀ i j : Fin q, i ≠ j →
      (∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z) ∨ (∃ c, (j, c) ∈ Y ∧ (i, c) ∈ Z)) :
    q * q + E B univ ≤ 2 * Z.card + q := by
  classical
  let R := fun i j : Fin q => i ≠ j ∧ ∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z
  let P := (univ ×ˢ univ).filter (fun p : Fin q × Fin q => R p.1 p.2)
  let f : Fin q × Fin q → Fin q × (Fin q × Fin q × Fin q) := fun p =>
    if h : R p.1 p.2 then (p.2, h.2.choose) else (p.2, (p.1, p.1, p.1))
  have hPZ : P.card ≤ Z.card := by
    apply card_le_card_of_injOn f
    · intro p hp
      have h : R p.1 p.2 := (mem_filter.mp hp).2
      simp only [f, dif_pos h]
      exact h.2.choose_spec.2
    · intro p hp p' hp' he
      have h : R p.1 p.2 := (mem_filter.mp hp).2
      have h' : R p'.1 p'.2 := (mem_filter.mp hp').2
      simp only [f, dif_pos h, dif_pos h', Prod.mk.injEq] at he
      obtain ⟨e2, ec⟩ := he
      have y1 := hY _ h.2.choose_spec.1
      have y2 := hY _ h'.2.choose_spec.1
      simp only at y1 y2
      rw [ec] at y1
      rw [y1] at y2
      have m : p.1.val ≡ p'.1.val [MOD q] := Nat.ModEq.add_left_cancel' _ y2
      have : p.1.val = p'.1.val := by
        unfold Nat.ModEq at m
        rwa [Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt p'.1.isLt] at m
      exact Prod.ext (Fin.ext this) e2
  have hP : P.card = ∑ i : Fin q, ∑ j : Fin q, if R i j then 1 else 0 := by
    rw [card_filter, sum_product]
  have pt : ∀ i j : Fin q, 1 + (if B i j then 1 else 0) ≤
      (if R i j then 1 else 0) + (if R j i then 1 else 0) + (if i = j then 1 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have : ¬ B i i := fun h => (hB i i h).1 rfl
      simp [this]
    by_cases hb : B i j
    · obtain ⟨_, h1, h2⟩ := hB i j hb
      have r1 : R i j := ⟨hij, h1⟩
      have r2 : R j i := ⟨Ne.symm hij, h2⟩
      simp [hb, r1, r2, hij]
    · rcases hp i j hij with h | h
      · have r1 : R i j := ⟨hij, h⟩
        simp [hb, r1, hij]
      · have r2 : R j i := ⟨Ne.symm hij, h⟩
        simp [hb, r2, hij]
  have hs := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin q))) =>
    sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin q))) => pt i j
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at hs
  rw [sum_comm (f := fun i j => if R j i then 1 else 0)] at hs
  unfold E
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  omega

theorem rowb (q w : ℕ) (hw : 1 ≤ w) (i : Fin q) :
    w * (univ.filter (fun j : Fin q => j ≠ i ∧ (i < j ∨ j.val % w = i.val % w))).card ≤
      w * (q - 1 - i.val) + i.val := by
  classical
  have hsub : univ.filter (fun j : Fin q => j ≠ i ∧ (i < j ∨ j.val % w = i.val % w)) ⊆
      Ioi i ∪ univ.filter (fun j : Fin q => j < i ∧ j.val % w = i.val % w) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    simp only [mem_union, mem_Ioi, mem_filter, mem_univ, true_and]
    rcases hj with ⟨h1, h2 | h2⟩
    · exact Or.inl h2
    · rcases lt_trichotomy j i with h | h | h
      · exact Or.inr ⟨h, h2⟩
      · exact absurd h h1
      · exact Or.inl h
  have hL : (univ.filter (fun j : Fin q => j < i ∧ j.val % w = i.val % w)).card ≤ i.val / w := by
    calc _ ≤ (range (i.val / w)).card := by
          apply card_le_card_of_injOn (fun j : Fin q => j.val / w)
          · intro j hj
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hj
            simp only [coe_range, Set.mem_Iio]
            obtain ⟨h1, h2⟩ := hj
            have a1 := Nat.div_add_mod j.val w
            have a2 := Nat.div_add_mod i.val w
            have h1' : j.val < i.val := h1
            have : w * (j.val / w) < w * (i.val / w) := by omega
            exact Nat.lt_of_mul_lt_mul_left this
          · intro j hj j' hj' he
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hj hj'
            have a1 := Nat.div_add_mod j.val w
            have a2 := Nat.div_add_mod j'.val w
            simp only at he
            apply Fin.ext
            rw [← a1, ← a2, he, hj.2, hj'.2]
      _ = _ := card_range _
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  rw [Fin.card_Ioi] at hc
  have := Nat.mul_div_le i.val w
  nlinarith

theorem cons (q w r : ℕ) (hw : 1 ≤ w) (hr : 1 ≤ r) (A : Finset (Fin q))
    (hA : ∀ i j : Fin q, i < j → i ∈ A) (z : Fin q) (hz : z.val = 0) :
    ∃ Y Z : Finset (Fin q × (Fin q × Fin q × Fin q)), Y.card ≤ A.card ∧
      2 * w * Z.card ≤ (w + 1) * q ^ 2 ∧
      (∀ x ∈ Y, x.2.2.2.val = (x.2.1.val * x.2.2.1.val + x.1.val) % q) ∧
      (∀ x ∈ Z, ¬ x.2.2.2.val = (x.2.1.val * x.2.2.1.val + x.1.val) % q) ∧
      (∀ i j : Fin q, i ≠ j →
        (∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z) ∨ (∃ c, (j, c) ∈ Y ∧ (i, c) ∈ Z)) ∧
      ∀ U ⊆ A, w * (r - 1) < U.card → ∃ V ⊆ U, V.card = r ∧
        ∃ f : Fin q → Fin q × Fin q × Fin q, ∀ i ∈ V, (i, f i) ∈ Y ∧
          ∀ j ∈ V, j ≠ i → (j, f i) ∈ Z := by
  classical
  let cc := fun i : Fin q => (i, z, i)
  let row := fun i : Fin q => univ.filter (fun j : Fin q => j ≠ i ∧ (i < j ∨ j.val % w = i.val % w))
  let Y := A.image (fun i => (i, cc i))
  let Z := A.biUnion (fun i => (row i).image (fun j => (j, cc i)))
  have mY : ∀ i ∈ A, (i, cc i) ∈ Y := fun i hi => mem_image.mpr ⟨i, hi, rfl⟩
  have mZ : ∀ i ∈ A, ∀ j, j ≠ i → (i < j ∨ j.val % w = i.val % w) → (j, cc i) ∈ Z := by
    intro i hi j h1 h2
    exact mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨j, by simp [row, h1, h2], rfl⟩⟩
  refine ⟨Y, Z, card_image_le, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Z.card ≤ ∑ i : Fin q, (row i).card :=
      card_biUnion_le.trans ((sum_le_sum fun i _ => card_image_le).trans
        (sum_le_sum_of_subset (subset_univ _)))
    have h2 : w * ∑ i : Fin q, (row i).card ≤ ∑ i ∈ range q, (w * (q - 1 - i) + i) := by
      rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun i => w * (q - 1 - i) + i)]
      exact sum_le_sum fun i _ => rowb q w hw i
    have h3 : ∑ i ∈ range q, (w * (q - 1 - i) + i) = (w + 1) * ∑ i ∈ range q, i := by
      rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun i => i) q]
      ring
    have h4 := sum_range_id_mul_two q
    have h5 : q * (q - 1) ≤ q ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    calc 2 * w * Z.card ≤ 2 * (w * ∑ i : Fin q, (row i).card) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ ≤ 2 * ((w + 1) * ∑ i ∈ range q, i) := by rw [← h3]; omega
      _ = (w + 1) * (q * (q - 1)) := by rw [← h4]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h5
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    simp [cc, hz, Nat.mod_eq_of_lt i.isLt]
  · intro x hx
    obtain ⟨i, _, hx⟩ := mem_biUnion.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    simp only [row, mem_filter, mem_univ, true_and] at hj
    simp only [cc, hz, mul_zero, zero_add, Nat.mod_eq_of_lt j.isLt]
    exact fun h => hj.1 (Fin.ext h).symm
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact Or.inl ⟨cc i, mY i (hA i j h), mZ i (hA i j h) j (Ne.symm hij) (Or.inl h)⟩
    · exact Or.inr ⟨cc j, mY j (hA j i h), mZ j (hA j i h) i hij (Or.inl h)⟩
  · intro U hU hUc
    obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := U) (t := range w) (f := fun i : Fin q => i.val % w) (n := r - 1)
      (fun i _ => mem_range.mpr (Nat.mod_lt _ (by omega))) (by rw [card_range]; exact hUc)
    obtain ⟨V, hV, hVc⟩ := exists_subset_card_eq
      (show r ≤ (U.filter fun x => x.val % w = y).card by omega)
    refine ⟨V, hV.trans (filter_subset _ _), hVc, cc, fun i hi => ?_⟩
    have hi' := mem_filter.mp (hV hi)
    refine ⟨mY i (hU hi'.1), fun j hj hji => mZ i (hU hi'.1) j hji (Or.inr ?_)⟩
    rw [(mem_filter.mp (hV hj)).2, hi'.2]

theorem ar1 (k r q v Z e eT : ℕ) (h1 : q*q + e ≤ 2*Z + q) (h2 : eT ≤ e) (h3 : v*v ≤ k*eT + k*v)
    (h4 : q ≤ v + r*(k+1)) (h5 : v ≤ q) : (k+1)*q^2 ≤ 2*k*Z + 2*(k+1)*(r+1)*q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = v + d := ⟨q - v, by omega⟩
  have hd : d ≤ r*(k+1) := by omega
  have a1 := Nat.mul_le_mul_left k h1
  have a2 := Nat.mul_le_mul_left k h2
  have a3 := Nat.mul_le_mul_left v hd
  have a4 := Nat.mul_le_mul_left d hd
  nlinarith

theorem ar2 (u r q v Z e eT : ℕ) (h1 : q*q + e ≤ 2*Z + q) (h2 : eT ≤ e) (h3 : v*v ≤ u*eT + u*v)
    (h4 : q ≤ v + 1 + r*(u+1)) (h5 : v + 1 ≤ q) : (u+1)*q^2 ≤ 2*u*Z + 2*(u+2)*(r+1)*q := by
  obtain ⟨d, rfl⟩ : ∃ d, q = v + d := ⟨q - v, by omega⟩
  have hd : d ≤ 1 + r*(u+1) := by omega
  have a1 := Nat.mul_le_mul_left u h1
  have a2 := Nat.mul_le_mul_left u h2
  have a3 := Nat.mul_le_mul_left v hd
  have a4 := Nat.mul_le_mul_left d hd
  nlinarith

theorem low (q w r : ℕ) (Y Z : Finset (Fin q × (Fin q × Fin q × Fin q))) (S : Finset (Fin q))
    (hY : ∀ x ∈ Y, x.2.2.2.val = (x.2.1.val * x.2.2.1.val + x.1.val) % q)
    (hp : ∀ i j : Fin q, i ≠ j →
      (∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z) ∨ (∃ c, (j, c) ∈ Y ∧ (i, c) ∈ Z))
    (hW : ∀ W ⊆ S, (r + 1) * (w + 1) ≤ W.card → ∃ V ⊆ W, V.card = r + 2 ∧
        ∃ f : Fin q → Fin q × Fin q × Fin q, ∀ i ∈ V, (i, f i) ∈ Y ∧
          ∀ j ∈ V, j ≠ i → (j, f i) ∈ Z) :
    ∃ v e eT : ℕ, q * q + e ≤ 2 * Z.card + q ∧ eT ≤ e ∧ v * v ≤ w * eT + w * v ∧
      S.card ≤ v + r * (w + 1) ∧ v ≤ S.card := by
  classical
  let B := fun i j : Fin q => i ≠ j ∧ (∃ c, (i, c) ∈ Y ∧ (j, c) ∈ Z) ∧ ∃ c, (j, c) ∈ Y ∧ (i, c) ∈ Z
  have hs : ∀ x y, B x y → B y x := fun x y h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩
  have hi : ∀ x, ¬ B x x := fun x h => h.1 rfl
  obtain ⟨T, hTS, hTc, hTa⟩ := pack B w (r + 1) (by omega) S (by
    intro W hWS hWc
    obtain ⟨V, hV, hVc, f, hf⟩ := hW W hWS hWc
    refine ⟨V, hV, by omega, fun x hx y hy hxy => ⟨hxy, ⟨f x, (hf x hx).1, (hf x hx).2 y hy (Ne.symm hxy)⟩,
      ⟨f y, (hf y hy).1, (hf y hy).2 x hx hxy⟩⟩⟩)
  refine ⟨T.card, E B univ, E B T, cost q Y Z B (fun i j h => h) hY hp, E_mono B (subset_univ _),
    turan B hs hi w _ T rfl hTa, by simpa using hTc, card_le_card hTS⟩

theorem main :
  ∀ k r q : Nat, 2 ≤ k → 2 ≤ r → k*(r-1)+1 ≤ q →
  let ctx := Fin q × Fin q × Fin q
  let row := Fin q × ctx
  let hit := fun (b : Fin q) (c : ctx) =>
    c.2.2.val = (c.1.val*c.2.1.val+b.val) % q
  let fits := fun (P N : Nat) =>
    ∃ Y Z : Finset row, Y.card ≤ P ∧ Z.card ≤ N ∧
    (∀ w ∈ Y, hit w.1 w.2) ∧ (∀ w ∈ Z, ¬ hit w.1 w.2) ∧
    (∀ i j : Fin q, i ≠ j →
      (∃ c : ctx, (i,c) ∈ Y ∧ (j,c) ∈ Z) ∨ (∃ c : ctx, (j,c) ∈ Y ∧ (i,c) ∈ Z)) ∧
    ∀ U : Finset (Fin q), U.card = k*(r-1)+1 → ∃ V : Finset (Fin q), V ⊆ U ∧ V.card = r ∧
      ∃ f : Fin q → ctx, ∀ i ∈ V, (i,f i) ∈ Y ∧
        ∀ j ∈ V, j ≠ i → (j,f i) ∈ Z
  let opt := fun (p n : Nat) => fits p n ∧ ∀ j : Nat, fits p j → n ≤ j
  let window := fun (w cost : Nat) =>
    2*w*cost ≤ (w+1)*q^2 ∧ (w+1)*q^2 ≤ 2*w*cost + 2*(k+1)*(r-1)*q
  ∃ full thin : Nat, opt q full ∧ opt (q-1) thin ∧ window k full ∧ window (k-1) thin := by
  intro k r q hk hr hq ctx row hit fits opt window
  classical
  obtain ⟨u, rfl⟩ : ∃ u, k = u + 1 := ⟨k - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have e1 : s + 2 - 1 = s + 1 := rfl
  have e2 : u + 1 - 1 = u := rfl
  have hq0 : 0 < q := by omega
  let z : Fin q := ⟨0, hq0⟩
  let m : Fin q := ⟨q - 1, by omega⟩
  have hU1 : (u + 1) * (s + 1) + 1 ≤ (s + 1) * (u + 1 + 1) := by nlinarith
  have up : ∀ A : Finset (Fin q), ∀ w, 1 ≤ w → (∀ i j : Fin q, i < j → i ∈ A) →
      (∀ U : Finset (Fin q), U.card = (u + 1) * (s + 1) + 1 →
        ∃ U' ⊆ U, U' ⊆ A ∧ w * (s + 1) < U'.card) →
      ∃ N, fits A.card N ∧ 2 * w * N ≤ (w + 1) * q ^ 2 := by
    intro A w hw hA hU
    obtain ⟨Y, Z, hYc, hZc, hY, hZ, hp, hV⟩ := cons q w (s + 2) hw (by omega) A hA z rfl
    refine ⟨Z.card, ⟨Y, Z, hYc, le_refl _, hY, hZ, hp, ?_⟩, hZc⟩
    intro U hUc
    rw [e1] at hUc
    obtain ⟨U', hU'U, hU'A, hU'c⟩ := hU U hUc
    obtain ⟨V, hV', hVc, f, hf⟩ := hV U' hU'A (by simpa using hU'c)
    exact ⟨V, hV'.trans hU'U, hVc, f, hf⟩
  obtain ⟨N1, f1, b1⟩ := up univ (u + 1) (by omega) (fun i j _ => mem_univ i)
    (fun U hU => ⟨U, subset_refl _, subset_univ _, by rw [hU]; nlinarith⟩)
  obtain ⟨N2, f2, b2⟩ := up (univ.erase m) u (by omega)
    (fun i j h => mem_erase.mpr ⟨fun he => by
        have := j.isLt; have h' : i.val < j.val := h; rw [he] at h'; simp [m] at h'; omega,
      mem_univ i⟩)
    (fun U hU => ⟨U.erase m, erase_subset _ _, erase_subset_erase _ (subset_univ _), by
      have := pred_card_le_card_erase (s := U) (a := m)
      rw [hU] at this
      rw [Nat.add_sub_cancel] at this; nlinarith⟩)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at f2
  rw [card_univ, Fintype.card_fin] at f1
  have ex1 : ∃ n, fits q n := ⟨N1, f1⟩
  have ex2 : ∃ n, fits (q - 1) n := ⟨N2, f2⟩
  refine ⟨Nat.find ex1, Nat.find ex2, ⟨Nat.find_spec ex1, fun j hj => Nat.find_min' ex1 hj⟩,
    ⟨Nat.find_spec ex2, fun j hj => Nat.find_min' ex2 hj⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have := Nat.find_min' ex1 f1
    calc 2 * (u + 1) * Nat.find ex1 ≤ 2 * (u + 1) * N1 := Nat.mul_le_mul_left _ this
      _ ≤ _ := b1
  · obtain ⟨Y, Z, hYc, hZc, hY, hZ, hp, hUV⟩ := Nat.find_spec ex1
    obtain ⟨v, e, eT, h1, h2, h3, h4, h5⟩ := low q (u + 1) s Y Z univ hY hp (by
      intro W _ hWc
      obtain ⟨U, hUW, hUc⟩ := exists_subset_card_eq (show (u + 1) * (s + 2 - 1) + 1 ≤ W.card by
        rw [e1]; omega)
      obtain ⟨V, hV, hVc, f, hf⟩ := hUV U hUc
      exact ⟨V, hV.trans hUW, hVc, f, hf⟩)
    rw [card_univ, Fintype.card_fin] at h4 h5
    have := ar1 (u + 1) s q v Z.card e eT h1 h2 h3 h4 h5
    show (u + 1 + 1) * q ^ 2 ≤ 2 * (u + 1) * Nat.find ex1 + 2 * (u + 1 + 1) * (s + 1) * q
    have := Nat.mul_le_mul_left (2 * (u + 1)) hZc
    nlinarith
  · have := Nat.find_min' ex2 f2
    rw [e2]
    calc 2 * u * Nat.find ex2 ≤ 2 * u * N2 := Nat.mul_le_mul_left _ this
      _ ≤ _ := b2
  · obtain ⟨Y, Z, hYc, hZc, hY, hZ, hp, hUV⟩ := Nat.find_spec ex2
    obtain ⟨mm, hmm⟩ : ∃ mm : Fin q, ∀ c, (mm, c) ∉ Y := by
      by_contra hc
      push Not at hc
      have : (univ : Finset (Fin q)) ⊆ Y.image Prod.fst := by
        intro i _
        obtain ⟨c, hc⟩ := hc i
        exact mem_image.mpr ⟨(i, c), hc, rfl⟩
      have := (card_le_card this).trans card_image_le
      rw [card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨v, e, eT, h1, h2, h3, h4, h5⟩ := low q u s Y Z (univ.erase mm) hY hp (by
      intro W hWS hWc
      obtain ⟨U0, hU0W, hU0c⟩ := exists_subset_card_eq (show (u + 1) * (s + 1) ≤ W.card by
        nlinarith)
      have hmU0 : mm ∉ U0 := fun h => (mem_erase.mp (hWS (hU0W h))).1 rfl
      obtain ⟨V, hV, hVc, f, hf⟩ := hUV (insert mm U0) (by
        rw [card_insert_of_notMem hmU0, hU0c, e1])
      refine ⟨V, fun x hx => ?_, hVc, f, hf⟩
      rcases mem_insert.mp (hV hx) with h | h
      · subst h; exact absurd (hf _ hx).1 (hmm _)
      · exact hU0W h)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h4 h5
    have := ar2 u s q v Z.card e eT h1 h2 h3 (by omega) (by omega)
    show (u + 1) * q ^ 2 ≤ 2 * u * Nat.find ex2 + 2 * (u + 1 + 1) * (s + 1) * q
    have := Nat.mul_le_mul_left (2 * u) hZc
    nlinarith

end PEqualNP.Outside.L_lib_2052

theorem PEqualNP.Outside.L_lib_2052 :
  ∀ k r q : Nat, 2 ≤ k → 2 ≤ r → k*(r-1)+1 ≤ q →
  let ctx := Fin q × Fin q × Fin q
  let row := Fin q × ctx
  let hit := fun (b : Fin q) (c : ctx) =>
    c.2.2.val = (c.1.val*c.2.1.val+b.val) % q
  let fits := fun (P N : Nat) =>
    ∃ Y Z : Finset row, Y.card ≤ P ∧ Z.card ≤ N ∧
    (∀ w ∈ Y, hit w.1 w.2) ∧ (∀ w ∈ Z, ¬ hit w.1 w.2) ∧
    (∀ i j : Fin q, i ≠ j →
      (∃ c : ctx, (i,c) ∈ Y ∧ (j,c) ∈ Z) ∨ (∃ c : ctx, (j,c) ∈ Y ∧ (i,c) ∈ Z)) ∧
    ∀ U : Finset (Fin q), U.card = k*(r-1)+1 → ∃ V : Finset (Fin q), V ⊆ U ∧ V.card = r ∧
      ∃ f : Fin q → ctx, ∀ i ∈ V, (i,f i) ∈ Y ∧
        ∀ j ∈ V, j ≠ i → (j,f i) ∈ Z
  let opt := fun (p n : Nat) => fits p n ∧ ∀ j : Nat, fits p j → n ≤ j
  let window := fun (w cost : Nat) =>
    2*w*cost ≤ (w+1)*q^2 ∧ (w+1)*q^2 ≤ 2*w*cost + 2*(k+1)*(r-1)*q
  ∃ full thin : Nat, opt q full ∧ opt (q-1) thin ∧ window k full ∧ window (k-1) thin :=
  PEqualNP.Outside.L_lib_2052.main
