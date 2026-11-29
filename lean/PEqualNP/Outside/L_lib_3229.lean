import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_lib_3229

open Finset

private noncomputable def select {X : Type} [Fintype X] (p : X → Prop) : Finset X := by
  classical
  exact univ.filter p

private lemma mem_select {X : Type} [Fintype X] {p : X → Prop} {x : X} :
    x ∈ select p ↔ p x := by
  classical
  simp [select]

private lemma select_card_equiv {X Y : Type} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (p : X → Prop) (q : Y → Prop) (h : ∀ x, p x ↔ q (f x)) :
    (select p).card = (select q).card :=
  Finset.card_bijective f f.bijective fun x => by simpa only [mem_select] using h x

private lemma select_card_flip {X Y : Type} [Fintype X] [Fintype Y] (p : X → Y → Prop) :
    (∑ x, (select (p x)).card) = ∑ y, (select fun x => p x y).card := by
  classical
  have hc {T : Type} [Fintype T] (q : T → Prop) :
      (select q).card = ∑ t, if q t then 1 else 0 := by
    rw [select, card_eq_sum_ones, sum_filter]
  simp_rw [hc]
  exact sum_comm

private lemma select_card_off_diag {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : X → Y → Prop) (a : Y) (h : ∀ x, p x a) :
    (∑ x, (select (p x)).card) =
      Fintype.card X + ∑ b ∈ univ.erase a, (select fun x => p x b).card := by
  classical
  rw [select_card_flip, ← sum_erase_add _ _ (mem_univ a)]
  have he : select (fun x => p x a) = univ := by
    ext x
    simp [mem_select, h]
  rw [he, ← Fintype.card, Nat.add_comm]

section

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]
variable {T : Type} [Fintype T]

private noncomputable def cell (f : (∀ i, A i) → T) (x : ∀ i, A i) :
    Finset (∀ i, A i) := select fun y => f y = f x

private noncomputable def proj (f : (∀ i, A i) → T) (x : ∀ i, A i) (i : I) :
    Finset (A i) := by
  classical
  exact (cell f x).image fun y => y i

private lemma mem_proj (f : (∀ i, A i) → T) (x : ∀ i, A i) (i : I) (b : A i) :
    b ∈ proj f x i ↔ ∃ y, f y = f x ∧ y i = b := by
  classical
  simp only [proj, mem_image, cell, mem_select]

private lemma self_proj (f : (∀ i, A i) → T) (x : ∀ i, A i) (i : I) :
    x i ∈ proj f x i := (mem_proj f x i _).2 ⟨x, rfl, rfl⟩

private lemma box_card (p : ∀ i, Finset (A i)) :
    (select fun y : ∀ i, A i => ∀ i, y i ∈ p i).card = ∏ i, (p i).card := by
  classical
  let B := select fun y : ∀ i, A i => ∀ i, y i ∈ p i
  let g : B ≃ (∀ i, p i) :=
    { toFun := fun y i => ⟨y.val i, (mem_select.1 y.property) i⟩
      invFun := fun y => ⟨fun i => (y i).val, mem_select.2 fun i => (y i).property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => funext fun _ => Subtype.ext rfl }
  change B.card = _
  rw [← Fintype.card_coe, Fintype.card_congr g, Fintype.card_pi]
  simp only [Fintype.card_coe]

private lemma cell_subset_box (f : (∀ i, A i) → T) (x : ∀ i, A i) :
    cell f x ⊆ select fun y => ∀ i, y i ∈ proj f x i := by
  intro y hy
  exact mem_select.2 fun i => (mem_proj f x i _).2
    ⟨y, (mem_select (p := fun u => f u = f x)).1 hy, rfl⟩

private lemma reciprocal_sum (f : (∀ i, A i) → T) :
    (∑ x, ((cell f x).card : ℝ)⁻¹) ≤ Fintype.card T := by
  classical
  let fiber := fun t => select fun x => f x = t
  calc
    (∑ x, ((cell f x).card : ℝ)⁻¹) =
        ∑ t, ∑ x ∈ fiber t, ((cell f x).card : ℝ)⁻¹ := by
      exact (sum_fiberwise_of_maps_to (g := f) (t := univ) (fun _ _ => mem_univ _) _).symm
    _ ≤ ∑ _t : T, (1 : ℝ) := by
      apply sum_le_sum
      intro t ht
      calc
        (∑ x ∈ fiber t, ((cell f x).card : ℝ)⁻¹) =
            ∑ _x ∈ fiber t, ((fiber t).card : ℝ)⁻¹ := by
          apply sum_congr rfl
          intro x hx
          have he := (mem_select (p := fun y => f y = t)).1 hx
          simp only [cell, fiber, he]
        _ ≤ 1 := by
          rw [sum_const, nsmul_eq_mul]
          by_cases h : (fiber t).card = 0
          · simp [h]
          · rw [mul_inv_cancel₀ (by exact_mod_cast h)]
    _ = _ := by simp

private lemma axis_dvd (f : (∀ i, A i) → T) (x₀ : ∀ i, A i) (i : I) (l : Nat)
    (hsize : ∀ x, (proj f x i).card = l)
    (hbox : ∀ x, cell f x = select fun y => ∀ j, y j ∈ proj f x j) :
    l ∣ Fintype.card (A i) := by
  classical
  let g := fun b => f (Function.update x₀ i b)
  let fiber := fun t => select fun b => g b = t
  have hpart : (∑ t : T, (fiber t).card) = Fintype.card (A i) := by
    change _ = (univ : Finset (A i)).card
    exact (card_eq_sum_card_fiberwise (f := g) (t := univ) (fun _ _ => mem_univ _)).symm
  rw [← hpart]
  apply dvd_sum
  intro t ht
  by_cases hn : (fiber t).Nonempty
  · obtain ⟨b, hb⟩ := hn
    let x := Function.update x₀ i b
    have hb' : f x = t := (mem_select (p := fun b => g b = t)).1 hb
    have he : fiber t = proj f x i := by
      ext c
      constructor
      · intro hc
        have hc' := (mem_select (p := fun b => g b = t)).1 hc
        exact (mem_proj f x i c).2 ⟨Function.update x₀ i c, hc'.trans hb'.symm, by simp⟩
      · intro hc
        apply mem_select.2
        suffices Function.update x₀ i c ∈ cell f x from
          ((mem_select (p := fun y => f y = f x)).1 this).trans hb'
        rw [hbox]
        apply mem_select.2
        intro j
        by_cases hji : j = i
        · subst j
          simpa only [Function.update_self] using hc
        · simpa only [Function.update_of_ne hji, x] using self_proj f x j
    rw [he, hsize]
  · rw [not_nonempty_iff_eq_empty.mp hn, card_empty]
    exact dvd_zero _

end

private lemma strict_product_gap {I : Type} [Fintype I] (v : ℝ) (u : I → ℝ)
    (hv : 0 < v) (hu : ∀ i, 0 < u i) (hp : 1 ≤ v * ∏ i, u i) :
    0 ≤ v - 1 + ∑ i, (u i - 1) ∧
      (v - 1 + ∑ i, (u i - 1) = 0 → v = 1 ∧ ∀ i, u i = 1) := by
  classical
  let gap := fun t : ℝ => t - 1 - Real.log t
  have hg (t : ℝ) (ht : 0 < t) : 0 ≤ gap t :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos ht)
  have hg_eq (t : ℝ) (ht : 0 < t) (h : gap t = 0) : t = 1 := by
    by_contra hn
    exact (ne_of_gt (sub_pos.mpr (Real.log_lt_sub_one_of_pos ht hn))) h
  have hl : 0 ≤ Real.log (v * ∏ i, u i) := Real.log_nonneg hp
  have he : v - 1 + ∑ i, (u i - 1) =
      gap v + (∑ i, gap (u i)) + Real.log (v * ∏ i, u i) := by
    rw [Real.log_mul hv.ne' (ne_of_gt (prod_pos fun i _ => hu i)),
      Real.log_prod (fun i _ => (hu i).ne')]
    simp only [gap, sum_sub_distrib]
    linarith
  have hs : 0 ≤ ∑ i, gap (u i) := sum_nonneg fun i _ => hg _ (hu i)
  constructor
  · rw [he]
    linarith [hg v hv]
  · intro h
    rw [he] at h
    refine ⟨hg_eq _ hv (by linarith [hg v hv]), fun i => hg_eq _ (hu i) ?_⟩
    apply le_antisymm _ (hg _ (hu i))
    have hi := single_le_sum (f := fun j => gap (u j))
      (fun j _ => hg _ (hu j)) (mem_univ i)
    linarith [hg v hv]

private lemma projection_budget {I Z T : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype T]
    {A : I → Type} [∀ i, Fintype (A i)]
    (f : Z → (∀ i, A i) → T) (x : ∀ i, A i) (i : I) (e : ℝ)
    (h : ∀ b ≠ x i, ((select fun z => b ∈ proj (f z) x i).card : ℝ) ≤ Fintype.card Z * e) :
    (∑ z, ((proj (f z) x i).card : ℝ)) ≤
      Fintype.card Z * (1 + (Fintype.card (A i) - 1) * e) := by
  classical
  have he := select_card_off_diag (fun z b => b ∈ proj (f z) x i) (x i)
    (fun z => self_proj (f z) x i)
  have hp (z : Z) : select (fun b => b ∈ proj (f z) x i) = proj (f z) x i := by
    ext b
    exact mem_select
  simp only [hp] at he
  have hr := congrArg (fun n : Nat => (n : ℝ)) he
  push_cast at hr
  change (∑ z, ((proj (f z) x i).card : ℝ)) = _ at hr
  rw [hr]
  calc
    _ ≤ (Fintype.card Z : ℝ) +
        ∑ _b ∈ univ.erase (x i), (Fintype.card Z : ℝ) * e := by
      apply add_le_add (le_refl _)
      exact sum_le_sum fun b hb => h b (mem_erase.1 hb).1
    _ = _ := by
      have hc : 1 ≤ Fintype.card (A i) := Fintype.card_pos_iff.mpr ⟨x i⟩
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ (x i))]
      change (Fintype.card Z : ℝ) + ((Fintype.card (A i) - 1 : Nat) : ℝ) *
        ((Fintype.card Z : ℝ) * e) = _
      rw [Nat.cast_sub hc, Nat.cast_one]
      change _ = (Fintype.card Z : ℝ) * (1 + ((Fintype.card (A i) : ℝ) - 1) * e)
      ring

set_option maxHeartbeats 800000 in
private lemma partition_bound {I Z T : Type} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype T]
    [Nonempty Z] [Nonempty T] {A : I → Type} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] (f : Z → (∀ i, A i) → T) (a : I → ℝ)
    (ha : ∀ i, 0 < a i)
    (havg : ∀ x i, (∑ z, ((proj (f z) x i).card : ℝ)) ≤ Fintype.card Z * a i) :
    let n := (Fintype.card (∀ i, A i) : ℝ)
    let w := (Fintype.card T : ℝ)
    n ≤ w * (∏ i, a i) ∧
      (n = w * (∏ i, a i) → ∀ i, ∃ l : Nat, l ∣ Fintype.card (A i) ∧ a i = l) := by
  classical
  dsimp only
  let X := (∀ i, A i)
  let n := (Fintype.card X : ℝ)
  let w := (Fintype.card T : ℝ)
  let k := (Fintype.card Z : ℝ)
  change n ≤ w * (∏ i, a i) ∧
    (n = w * (∏ i, a i) → ∀ i, ∃ l : Nat, l ∣ Fintype.card (A i) ∧ a i = l)
  have hn : 0 < n := by positivity
  have hw : 0 < w := by positivity
  have hap : 0 < ∏ i, a i := prod_pos fun i _ => ha i
  let c := fun (z : Z) (x : X) => ((cell (f z) x).card : ℝ)
  let p := fun (z : Z) (x : X) (i : I) => ((proj (f z) x i).card : ℝ)
  have hc z x : 0 < c z x := by
    change 0 < ((cell (f z) x).card : ℝ)
    have h : 0 < (cell (f z) x).card :=
      card_pos.mpr ⟨x, (mem_select (p := fun y => f z y = f z x)).2 rfl⟩
    exact_mod_cast h
  have hp z x i : 0 < p z x i := by
    change 0 < ((proj (f z) x i).card : ℝ)
    exact_mod_cast card_pos.mpr ⟨x i, self_proj (f z) x i⟩
  have hcp z x : c z x ≤ ∏ i, p z x i := by
    change ((cell (f z) x).card : ℝ) ≤ ∏ i, ((proj (f z) x i).card : ℝ)
    have h := card_le_card (cell_subset_box (f z) x)
    rw [box_card] at h
    exact_mod_cast h
  let v := fun zx : Z × X => n / w * (c zx.1 zx.2)⁻¹
  let u := fun (zx : Z × X) i => p zx.1 zx.2 i / a i
  have hv zx : 0 < v zx := mul_pos (div_pos hn hw) (inv_pos.mpr (hc _ _))
  have hu zx i : 0 < u zx i := div_pos (hp _ _ _) (ha i)
  have hvsum : (∑ zx, v zx) ≤ k * n := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _z : Z, n := by
        apply sum_le_sum
        intro z hz
        change (∑ x, n / w * (c z x)⁻¹) ≤ n
        rw [← mul_sum]
        have hm := mul_le_mul_of_nonneg_left (reciprocal_sum (f z)) (div_pos hn hw).le
        change n / w * (∑ x, (c z x)⁻¹) ≤ n / w * w at hm
        rwa [div_mul_cancel₀ _ hw.ne'] at hm
      _ = _ := by simp [k]
  have husum i : (∑ zx, u zx i) ≤ k * n := by
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ _x : X, k := by
        apply sum_le_sum
        intro x hx
        change (∑ z, p z x i / a i) ≤ k
        simp only [div_eq_mul_inv, ← sum_mul]
        rw [← div_eq_mul_inv, div_le_iff₀ (ha i)]
        exact havg x i
      _ = _ := by simp [n, mul_comm]
  let g := fun zx => v zx - 1 + ∑ i, (u zx i - 1)
  have hgs : (∑ zx, g zx) ≤ 0 := by
    have hcard : (∑ _zx : Z × X, (1 : ℝ)) = k * n := by
      simp [k, n, Fintype.card_prod]
    change (∑ zx, ((v zx - 1) + ∑ i, (u zx i - 1))) ≤ 0
    rw [sum_add_distrib, sum_comm (s := (univ : Finset (Z × X))) (t := (univ : Finset I)),
      sum_sub_distrib, hcard]
    refine add_nonpos (sub_nonpos.mpr hvsum) (sum_nonpos fun i _ => ?_)
    rw [sum_sub_distrib, hcard]
    exact sub_nonpos.mpr (husum i)
  have tight (hrev : w * (∏ i, a i) ≤ n) :
      n = w * (∏ i, a i) ∧
        ∀ z x, cell (f z) x = select (fun y => ∀ i, y i ∈ proj (f z) x i) ∧
          ∀ i, p z x i = a i := by
    have hprod zx : v zx * (∏ i, u zx i) =
        n * (∏ i, p zx.1 zx.2 i) / (w * (∏ i, a i) * c zx.1 zx.2) := by
      simp only [u, prod_div_distrib]
      simp only [v, div_eq_mul_inv, mul_inv_rev]
      ring
    have hgap zx := strict_product_gap (v zx) (u zx) (hv zx) (hu zx) (by
      rw [hprod, le_div_iff₀ (mul_pos (mul_pos hw hap) (hc _ _)), one_mul]
      exact mul_le_mul hrev (hcp _ _) (hc _ _).le hn.le)
    have hgz : ∀ zx, g zx = 0 := by
      intro zx
      apply le_antisymm _ (hgap zx).1
      exact (single_le_sum (f := g) (fun q _ => (hgap q).1) (mem_univ zx)).trans hgs
    have hall zx : v zx = 1 ∧ ∀ i, u zx i = 1 := (hgap zx).2 (hgz zx)
    have he z x : w * (∏ i, a i) * c z x = n * (∏ i, p z x i) := by
      have h := hprod (z, x)
      simp only [(hall (z, x)).1, (hall (z, x)).2, prod_const_one, mul_one] at h
      exact (by
        simpa only [one_mul] using (div_eq_iff (mul_pos (mul_pos hw hap) (hc z x)).ne').mp h.symm :
        n * (∏ i, p z x i) = w * (∏ i, a i) * c z x).symm
    have hlim z x : n * (∏ i, p z x i) ≤ w * (∏ i, a i) * (∏ i, p z x i) := by
      rw [← he z x]
      exact mul_le_mul_of_nonneg_left (hcp z x) (mul_pos hw hap).le
    let z₀ : Z := Classical.choice inferInstance
    let x₀ : X := Classical.choice inferInstance
    have heq : n = w * (∏ i, a i) := le_antisymm
      (le_of_mul_le_mul_right (hlim z₀ x₀) (prod_pos fun i _ => hp z₀ x₀ i)) hrev
    refine ⟨heq, fun z x => ⟨?_, ?_⟩⟩
    · apply eq_of_subset_of_card_le (cell_subset_box (f z) x)
      rw [box_card]
      have h := he z x
      rw [← heq] at h
      have hc' : c z x = ∏ i, p z x i := mul_left_cancel₀ hn.ne' h
      change ((cell (f z) x).card : ℝ) =
        ∏ i, ((proj (f z) x i).card : ℝ) at hc'
      exact_mod_cast hc'.ge
    · intro i
      have hi := (hall (z, x)).2 i
      change p z x i / a i = 1 at hi
      simpa using (div_eq_iff (ha i).ne').mp hi
  constructor
  · by_contra h
    exact h (tight (le_of_not_ge h)).1.le
  · intro h i
    have ht := (tight h.ge).2
    let z₀ : Z := Classical.choice inferInstance
    let x₀ : X := Classical.choice inferInstance
    let l := (proj (f z₀) x₀ i).card
    have hl : a i = l := ((ht z₀ x₀).2 i).symm
    refine ⟨l, axis_dvd (f z₀) x₀ i l (fun x => ?_) (fun x => (ht z₀ x).1), hl⟩
    have hx : p z₀ x i = l := ((ht z₀ x).2 i).trans hl
    change ((proj (f z₀) x i).card : ℝ) = l at hx
    exact_mod_cast hx

private lemma balanced_collision {I : Type} [Fintype I] [DecidableEq I]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {B L : I → Nat}
    (code : ∀ i, A i ≃ Fin (B i) × Fin (L i))
    (i : I) (a b : A i) (hb : b ≠ a) (e : ℚ)
    (hsize : (L i : ℚ) = 1 + ((Fintype.card (A i) : ℚ) - 1) * e) :
    let Z := ∀ j, Equiv.Perm (A j)
    ((select fun z : Z => (code i (z i a)).1 = (code i (z i b)).1).card : ℚ) =
      Fintype.card Z * e := by
  classical
  dsimp only
  let Z := ∀ j, Equiv.Perm (A j)
  let R := fun (z : Z) c => (code i (z i a)).1 = (code i (z i c)).1
  let C := fun c => (select fun z => R z c).card
  change (C b : ℚ) = Fintype.card Z * e
  have hrow (z : Z) : (select (R z)).card = L i := by
    let a₀ := (code i (z i a)).1
    have h := select_card_equiv ((z i).trans (code i)) (R z) (fun p => a₀ = p.1)
      (fun _ => Iff.rfl)
    rw [h, show select (fun p : Fin (B i) × Fin (L i) => a₀ = p.1) =
      {a₀} ×ˢ (univ : Finset (Fin (L i))) by
        ext p
        simp only [mem_select, mem_product, mem_singleton, mem_univ, and_true, eq_comm]]
    simp
  have hcol (c : A i) (hc : c ≠ a) : C c = C b := by
    let s := Equiv.swap c b
    let t : Equiv.Perm (Equiv.Perm (A i)) := s.equivCongr (Equiv.refl _)
    let F : Z ≃ Z := Equiv.piCongrRight (Function.update (fun _ => Equiv.refl _) i t)
    apply select_card_equiv F
    intro z
    have h₁ : (F z) i a = z i a := by
      change (Function.update (fun j => Equiv.refl (Equiv.Perm (A j))) i t i (z i)) a = _
      simp [t, s, Equiv.swap_apply_of_ne_of_ne hc.symm hb.symm]
    have h₂ : (F z) i b = z i c := by
      change (Function.update (fun j => Equiv.refl (Equiv.Perm (A j))) i t i (z i)) b = _
      simp [t, s]
    simp only [R, h₁, h₂]
  have he := select_card_off_diag R a (fun z => rfl)
  change (∑ z : Z, (select (R z)).card) = Fintype.card Z + ∑ c ∈ univ.erase a, C c at he
  simp only [hrow, sum_const, nsmul_eq_mul] at he
  rw [sum_const_nat (fun c hc => hcol c (mem_erase.1 hc).1), card_erase_of_mem (mem_univ a)] at he
  change Fintype.card Z * L i = Fintype.card Z + (Fintype.card (A i) - 1) * C b at he
  have hm : 1 < Fintype.card (A i) := Fintype.one_lt_card_iff.mpr ⟨b, a, hb⟩
  have hr := congrArg (fun n : Nat => (n : ℚ)) he
  push_cast [Nat.cast_sub hm.le] at hr
  have hn : (1 : ℚ) < Fintype.card (A i) := by exact_mod_cast hm
  apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_gt hn))
  have hs := congrArg (fun q : ℚ => (Fintype.card Z : ℚ) * q) hsize
  linarith only [hr, hs]

private abbrev Bits {d : Nat} (m : Fin d → Nat) (i : Fin d) := Fin (m i) → Bool

private abbrev Word {d : Nat} (m : Fin d → Nat) := Bool × ((i : Fin d) → Bits m i)

private def norm {d : Nat} {m : Fin d → Nat} (w : Word m) (i : Fin d) (j : Fin (m i)) :=
  Bool.xor (w.2 i j) w.1

private def related {d : Nat} {m : Fin d → Nat} (x y : Word m) (i : Fin d) : Prop :=
  ∃ f : Bool, x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f

private lemma bit_rule (a b c t f : Bool) :
    a ≠ Bool.xor b f → (c ≠ Bool.xor t f ↔ Bool.xor c a = Bool.xor t b) := by
  cases a <;> cases b <;> cases c <;> cases t <;> cases f <;> decide

private lemma related_iff {d : Nat} {m : Fin d → Nat} (x y : Word m) (i : Fin d) :
    related x y i ↔ norm x i = norm y i := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact funext fun j => (bit_rule _ _ _ _ _ hf).1 (h j)
  · intro h
    have hf (a b : Bool) : a ≠ Bool.xor b (!(Bool.xor a b)) := by
      cases a <;> cases b <;> decide
    exact ⟨_, hf x.1 y.1, fun j =>
      (bit_rule _ _ _ _ _ (hf x.1 y.1)).2 (congrFun h j)⟩

private lemma norm_false {d : Nat} {m : Fin d → Nat} (x : ∀ i, Bits m i) (i : Fin d) :
    norm (false, x) i = x i := by
  funext j
  simp [norm]

private def Feasible {d : Nat} (m : Fin d → Nat) (W : Nat) (e : Fin d → ℚ) : Prop :=
  ∃ K : Nat, 0 < K ∧ ∃ (send : Fin K → Word m → Fin W)
    (read : Fin K → Fin W → Word m → Fin d → Bool),
    (∀ z x y i, related x y i → read z (send z x) y i = true) ∧
    ∀ x y i, ¬ related x y i →
      ((select fun z => read z (send z x) y i = true).card : ℚ) ≤ K * e i

private lemma bits_card {d : Nat} (m : Fin d → Nat) (i : Fin d) :
    Fintype.card (Bits m i) = 2 ^ m i := by
  simp [Bits, Fintype.card_fun]

private lemma bits_product {d : Nat} (m : Fin d → Nat) :
    Fintype.card (∀ i, Bits m i) = ∏ i, (2 : Nat) ^ m i := by
  rw [Fintype.card_pi]
  exact prod_congr rfl fun i _ => bits_card m i

set_option maxHeartbeats 800000 in
private lemma normalized_lower {d W : Nat} (m : Fin d → Nat) (hW : 0 < W)
    (e : Fin d → ℚ) (he : ∀ i, 0 ≤ e i) (hf : Feasible m W e) :
    let a := fun i => 1 + ((2 : ℚ) ^ m i - 1) * e i
    (∏ i, (2 : ℚ) ^ m i) ≤ W * (∏ i, a i) ∧
      ((∏ i, (2 : ℚ) ^ m i) = W * (∏ i, a i) →
        ∀ i, ∃ r : Nat, r ≤ m i ∧ a i = (2 : ℚ) ^ r) := by
  classical
  dsimp only
  obtain ⟨K, hK, send, read, ht, hh⟩ := hf
  let X := ∀ i, Bits m i
  let f := fun (z : Fin K) (x : X) => send z (false, x)
  let a := fun i => 1 + ((2 : ℚ) ^ m i - 1) * e i
  let aR := fun i => (a i : ℝ)
  have haR i : aR i = 1 + ((Fintype.card (Bits m i) : ℝ) - 1) * (e i : ℝ) := by
    simp [aR, a, bits_card]
  have havg (x : X) (i : Fin d) :
      (∑ z, ((proj (f z) x i).card : ℝ)) ≤ Fintype.card (Fin K) * aR i := by
    rw [haR]
    apply projection_budget f
    intro b hb
    let y : X := Function.update x i b
    have hy : y i = b := Function.update_self i b x
    have hfalse : ¬ related (false, x) (false, y) i := by
      rw [related_iff, norm_false, norm_false, hy]
      exact Ne.symm hb
    have hs : select (fun z => b ∈ proj (f z) x i) ⊆
        select (fun z => read z (send z (false, x)) (false, y) i = true) := by
      intro z hz
      obtain ⟨u, hu, hu'⟩ := (mem_proj (f z) x i b).1
        ((mem_select (p := fun z => b ∈ proj (f z) x i)).1 hz)
      apply mem_select.2
      change read z (f z x) (false, y) i = true
      rw [← hu]
      apply ht
      rw [related_iff, norm_false, norm_false, hy]
      exact hu'
    have hq := le_trans (show ((select fun z => b ∈ proj (f z) x i).card : ℚ) ≤
        (select (fun z => read z (send z (false, x)) (false, y) i = true)).card by
      exact_mod_cast card_le_card hs) (hh (false, x) (false, y) i hfalse)
    simpa only [Fintype.card_fin] using (show ((select fun z => b ∈ proj (f z) x i).card : ℝ) ≤
      (K : ℝ) * (e i : ℝ) by exact_mod_cast hq)
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  haveI : Nonempty (Fin W) := ⟨⟨0, hW⟩⟩
  have hp := partition_bound f aR (fun i => by
    rw [haR]
    have hc : (1 : ℝ) ≤ (Fintype.card (Bits m i) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Bits m i))
    have hq : 0 ≤ (e i : ℝ) := by exact_mod_cast he i
    linarith [mul_nonneg (sub_nonneg.mpr hc) hq]) havg
  have hn : (Fintype.card X : ℝ) = ((∏ i, (2 : ℚ) ^ m i : ℚ) : ℝ) := by
    simp [X, bits_product]
  dsimp only at hp
  change (Fintype.card X : ℝ) ≤ (Fintype.card (Fin W) : ℝ) * (∏ i, aR i) ∧ _ at hp
  have hw : (Fintype.card (Fin W) : ℝ) * (∏ i, aR i) = ((W * (∏ i, a i) : ℚ) : ℝ) := by
    simp [aR]
  constructor
  · have hh := hp.1
    rw [hn, hw] at hh
    change (∏ i, (2 : ℚ) ^ m i) ≤ W * (∏ i, a i)
    exact_mod_cast hh
  · intro h i
    have h' : (Fintype.card X : ℝ) = (Fintype.card (Fin W) : ℝ) * (∏ i, aR i) := by
      rw [hn, hw, h]
    obtain ⟨l, hl, ha⟩ := hp.2 h' i
    rw [bits_card] at hl
    obtain ⟨r, hr, hlr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hl
    refine ⟨r, hr, ?_⟩
    rw [hlr] at ha
    change (a i : ℝ) = ((2 ^ r : Nat) : ℝ) at ha
    change a i = (2 : ℚ) ^ r
    exact_mod_cast ha

private lemma normalized_upper {d W : Nat} (m : Fin d → Nat) (e : Fin d → ℚ)
    (s : Fin d → Nat) (hs : ∀ i, s i ≤ m i) (hw : W = 2 ^ (∑ i, s i))
    (ha : ∀ i, 1 + ((2 : ℚ) ^ m i - 1) * e i = (2 : ℚ) ^ (m i - s i)) :
    Feasible m W e := by
  classical
  let B := fun i => (2 : Nat) ^ s i
  let L := fun i => (2 : Nat) ^ (m i - s i)
  let code (i : Fin d) : Bits m i ≃ Fin (B i) × Fin (L i) :=
    Fintype.equivOfCardEq (by
      rw [bits_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      simp only [B, L, ← pow_add, Nat.add_sub_of_le (hs i)])
  let enc : (∀ i, Fin (B i)) ≃ Fin W := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_pi, Fintype.card_fin, B]
    rw [prod_pow_eq_pow_sum, ← hw])
  let Z := ∀ i, Equiv.Perm (Bits m i)
  let K := Fintype.card Z
  let seeds : Fin K ≃ Z := (Fintype.equivFin Z).symm
  let bin (z : Fin K) (i : Fin d) (b : Bits m i) := (code i (seeds z i b)).1
  let send (z : Fin K) (x : Word m) := enc (fun i => bin z i (norm x i))
  let read (z : Fin K) (w : Fin W) (y : Word m) (i : Fin d) :=
    decide (enc.symm w i = bin z i (norm y i))
  have hK : 0 < K := Fintype.card_pos_iff.mpr ⟨fun _ => Equiv.refl _⟩
  refine ⟨K, hK, send, read, ?_, ?_⟩
  · intro z x y i h
    simp [read, send, (related_iff x y i).1 h]
  · intro x y i h
    have hne : norm y i ≠ norm x i := fun he => h ((related_iff x y i).2 he.symm)
    have hcount := select_card_equiv seeds
      (fun z => read z (send z x) y i = true)
      (fun z => (code i (z i (norm x i))).1 = (code i (z i (norm y i))).1)
      (fun z => by simp [read, send, bin])
    rw [hcount]
    have hsize : (L i : ℚ) = 1 + ((Fintype.card (Bits m i) : ℚ) - 1) * e i := by
      simpa [L, bits_card] using (ha i).symm
    exact (balanced_collision code i (norm x i) (norm y i) hne (e i) hsize).le

private lemma classification {d : Nat} (m : Fin d → Nat) (W : Nat) (hW : 0 < W)
    (e : Fin d → ℚ) (he : ∀ i, 0 ≤ e i) :
    let a := fun i => 1 + ((2 : ℚ) ^ m i - 1) * e i
    (Feasible m W e → (∏ i, (2 : ℚ) ^ m i) ≤ W * (∏ i, a i)) ∧
      (W * (∏ i, a i) = (∏ i, (2 : ℚ) ^ m i) →
        (Feasible m W e ↔ ∃ s : Fin d → Nat, (∀ i, s i ≤ m i) ∧
          W = 2 ^ (∑ i, s i) ∧ ∀ i, a i = (2 : ℚ) ^ (m i - s i))) := by
  classical
  dsimp only
  let a := fun i => 1 + ((2 : ℚ) ^ m i - 1) * e i
  refine ⟨fun hf => (normalized_lower m hW e he hf).1, fun h => ⟨?_, ?_⟩⟩
  · intro hf
    choose r hr hval using (normalized_lower m hW e he hf).2 h.symm
    let s := fun i => m i - r i
    have hs i : s i ≤ m i := Nat.sub_le _ _
    have ha i : a i = (2 : ℚ) ^ (m i - s i) := by
      change a i = (2 : ℚ) ^ (m i - (m i - r i))
      rw [Nat.sub_sub_self (hr i)]
      exact hval i
    have hp : (∏ i, (2 : ℚ) ^ s i) * (∏ i, a i) = ∏ i, (2 : ℚ) ^ m i := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [ha i, ← pow_add, Nat.add_sub_of_le (hs i)]
    have hpos : 0 < ∏ i, a i := prod_pos fun i _ => by rw [ha i]; positivity
    have hv : (W : ℚ) = ∏ i, (2 : ℚ) ^ s i :=
      mul_right_cancel₀ hpos.ne' (h.trans hp.symm)
    rw [prod_pow_eq_pow_sum] at hv
    exact ⟨s, hs, by exact_mod_cast hv, ha⟩
  · rintro ⟨s, hs, hw, ha⟩
    exact normalized_upper m e s hs hw ha

end PEqualNP.Outside.L_lib_3229

theorem PEqualNP.Outside.L_lib_3229 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat, 2 ≤ d → ∀ m : Fin d → Nat, (∀ i, 0 < m i) →
  let Word := Bool × ((i : Fin d) → Fin (m i) → Bool)
  let yes := fun (x y : Word) (i : Fin d) => ∃ f : Bool,
    x.1 ≠ Bool.xor y.1 f ∧ ∀ j, x.2 i j ≠ Bool.xor (y.2 i j) f
  let M := fun i : Fin d => (2 : ℚ) ^ m i
  ∀ W : Nat, 0 < W → ∀ e : Fin d → ℚ, (∀ i, 0 ≤ e i ∧ e i ≤ 1) →
    let a := fun i => 1 + (M i - 1) * e i
    let feasible := ∃ K : Nat, 0 < K ∧ ∃ (send : Fin K → Word → Fin W)
        (read : Fin K → Fin W → Word → Fin d → Bool),
      (∀ z x y i, yes x y i → read z (send z x) y i = true) ∧
      ∀ x y i, ¬ yes x y i →
        ((Finset.univ.filter (fun z => read z (send z x) y i = true)).card : ℚ) ≤ K * e i
    (feasible → (∏ i, M i) ≤ W * ∏ i, a i) ∧
      (W * (∏ i, a i) = (∏ i, M i) →
        (feasible ↔ ∃ s : Fin d → Nat, (∀ i, s i ≤ m i) ∧
          W = 2 ^ (∑ i, s i) ∧ ∀ i, a i = (2 : ℚ) ^ (m i - s i))) := by
  intro d hd m hm
  dsimp only
  intro W hW e he
  exact PEqualNP.Outside.L_lib_3229.classification m W hW e (fun i => (he i).1)
