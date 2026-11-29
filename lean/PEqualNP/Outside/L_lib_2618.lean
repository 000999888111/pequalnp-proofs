import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2618
open Finset

theorem olson {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] (d : ℕ) (v : σ → Fin d → ZMod p)
    (h : ∀ S : Finset σ, S.Nonempty → ∃ l, ∑ i ∈ S, v i l ≠ 0) : Fintype.card σ ≤ d * (p - 1) := by
  classical
  by_contra hlt
  push Not at hlt
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  let f : Fin d → MvPolynomial σ (ZMod p) := fun l => ∑ i, MvPolynomial.C (v i l) * MvPolynomial.X i ^ (p - 1)
  have hdeg : ∑ l, (f l).totalDegree < Fintype.card σ := by
    refine lt_of_le_of_lt (sum_le_sum (g := fun _ => p - 1) fun l _ => ?_) (by simpa using hlt)
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have hdiv : p ∣ Fintype.card {x : σ → ZMod p // ∀ i, MvPolynomial.eval x (f i) = 0} := by
    convert char_dvd_card_solutions_of_fintype_sum_lt p hdeg
  let z : {x : σ → ZMod p // ∀ i, MvPolynomial.eval x (f i) = 0} := ⟨fun _ => 0, fun l => by simp [f, hp1]⟩
  have hpos : 0 < Fintype.card {x : σ → ZMod p // ∀ i, MvPolynomial.eval x (f i) = 0} := Fintype.card_pos_iff.2 ⟨z⟩
  have h2 : 1 < Fintype.card {x : σ → ZMod p // ∀ i, MvPolynomial.eval x (f i) = 0} :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hdiv)
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card h2 z
  let S : Finset σ := univ.filter fun i => x.1 i ≠ 0
  have hS : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    apply hx
    apply Subtype.ext
    funext i
    by_contra hi
    have : i ∈ S := mem_filter.2 ⟨mem_univ _, hi⟩
    rw [hne] at this; simp at this
  obtain ⟨l, hl⟩ := h S hS
  apply hl
  have he := x.2 l
  simp only [f, map_sum, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X] at he
  rw [← he, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : x.1 i = 0
  · simp [hi, hp1]
  · rw [if_pos hi, ZMod.pow_card_sub_one_eq_one hi, mul_one]

abbrev Sd {k : ℕ} (p : ℕ) (t a : Fin k → ℕ) := (c : Fin k) × (Fin (t c) × Fin ((p - 1) * a c))

theorem card_side {k p : ℕ} (t a : Fin k → ℕ) (P : Fin k → Prop) [DecidablePred P] :
    Fintype.card {x : Sd p t a // P x.1} = ∑ c, if P c then t c * ((p - 1) * a c) else 0 := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : P c <;> simp [h]

theorem lower {k p d : ℕ} (hp : p.Prime) (t a b : Fin k → ℕ) (hab : ∀ c, 0 < a c ∧ 0 < b c)
    (w : Sd p t a → Sd p t b → Fin d → ZMod p)
    (hw : ∀ (I : Finset (Sd p t a)) (J : Finset (Sd p t b)), (∃ l, (∑ i ∈ I, ∑ j ∈ J, w i j l) ≠ 0) ↔
      ∃ x ∈ I, ∃ y ∈ J, x.1 = y.1 ∧ x.2.1.val ≤ y.2.1.val) :
    ∑ c, t c * max (a c) (b c) ≤ d := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have cross : ∀ x y l, x.1 ≠ y.1 → w x y l = 0 := by
    intro x y l hne
    by_contra h
    obtain ⟨x', hx', y', hy', e, _⟩ := (hw {x} {y}).1 ⟨l, by simpa using h⟩
    rw [mem_singleton] at hx' hy'
    subst hx'; subst hy'; exact hne e
  let P : Fin k → Prop := fun c => b c ≤ a c
  let σ := {x : Sd p t a // P x.1} ⊕ {y : Sd p t b // ¬ P y.1}
  let J1 : Finset (Sd p t b) := univ.filter fun y => P y.1
  let I2 : Finset (Sd p t a) := univ.filter fun x => ¬ P x.1
  let v : σ → Fin d → ZMod p := fun s l => match s with
    | .inl x => ∑ y ∈ J1, w x.1 y l
    | .inr y => ∑ x ∈ I2, w x y.1 l
  have key := olson d v (fun S hS => by
    let I1 : Finset (Sd p t a) := S.toLeft.map (Function.Embedding.subtype _)
    let J2 : Finset (Sd p t b) := S.toRight.map (Function.Embedding.subtype _)
    have mI : ∀ x ∈ I1, P x.1 := fun x hx => by
      obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact y.2
    have mJ : ∀ x ∈ J2, ¬ P x.1 := fun x hx => by
      obtain ⟨y, _, rfl⟩ := mem_map.1 hx; exact y.2
    have dI : Disjoint I1 I2 := by
      rw [disjoint_left]; intro x h1 h2
      exact (mem_filter.1 h2).2 (mI x h1)
    have dJ : Disjoint J1 J2 := by
      rw [disjoint_left]; intro x h1 h2
      exact mJ x h2 (mem_filter.1 h1).2
    have hsum : ∀ l, ∑ i ∈ I1 ∪ I2, ∑ j ∈ J1 ∪ J2, w i j l = ∑ s ∈ S, v s l := by
      intro l
      have z1 : ∑ i ∈ I1, ∑ j ∈ J2, w i j l = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
        cross _ _ _ fun e => mJ j hj (e ▸ mI i hi)
      have z2 : ∑ i ∈ I2, ∑ j ∈ J1, w i j l = 0 := sum_eq_zero fun i hi => sum_eq_zero fun j hj =>
        cross _ _ _ fun e => (mem_filter.1 hi).2 (by rw [e]; exact (mem_filter.1 hj).2)
      rw [sum_union dI, sum_congr rfl fun i _ => sum_union dJ, sum_add_distrib, z1,
        sum_congr (s₁ := I2) rfl fun i _ => sum_union dJ, sum_add_distrib, z2, add_zero, zero_add]
      have hS' : S = S.toLeft.disjSum S.toRight := toLeft_disjSum_toRight.symm
      have r : ∑ s ∈ S, v s l = ∑ s ∈ S.toLeft.disjSum S.toRight, v s l := by rw [← hS']
      rw [r, sum_disjSum]
      congr 1
      · rw [sum_map]; rfl
      · rw [sum_comm, sum_map]; rfl
    have hedge : ∃ x ∈ I1 ∪ I2, ∃ y ∈ J1 ∪ J2, x.1 = y.1 ∧ x.2.1.val ≤ y.2.1.val := by
      obtain ⟨s, hs⟩ := hS
      have pos : ∀ n, 0 < n → 0 < (p - 1) * n := fun n hn => Nat.mul_pos (by omega) hn
      rcases s with x | y
      · refine ⟨x.1, mem_union_left _ (mem_map.2 ⟨x, mem_toLeft.2 hs, rfl⟩),
          ⟨x.1.1, x.1.2.1, ⟨0, pos _ (hab _).2⟩⟩, mem_union_left _ (mem_filter.2 ⟨mem_univ _, x.2⟩), rfl, le_rfl⟩
      · refine ⟨⟨y.1.1, y.1.2.1, ⟨0, pos _ (hab _).1⟩⟩, mem_union_right _ (mem_filter.2 ⟨mem_univ _, y.2⟩),
          y.1, mem_union_right _ (mem_map.2 ⟨y, mem_toRight.2 hs, rfl⟩), rfl, le_rfl⟩
    obtain ⟨l, hl⟩ := (hw _ _).2 hedge
    exact ⟨l, by rw [← hsum]; exact hl⟩)
  have hc : Fintype.card σ = (∑ c, t c * max (a c) (b c)) * (p - 1) := by
    rw [Fintype.card_sum, card_side t a P, card_side t b (fun c => ¬ P c), ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : b c ≤ a c
    · rw [if_pos h, if_neg (fun h' => h' h), max_eq_left h]; ring
    · rw [if_neg h, if_pos h, max_eq_right (by omega)]; ring
  rw [hc] at key
  exact Nat.le_of_mul_le_mul_right key (by omega)

theorem layer_ne {k p : ℕ} (hp : p.Prime) {K : Type} [Field K] [Algebra (ZMod p) K] {q : ℕ} (bs : Module.Basis (Fin q) (ZMod p) K)
    (t a : Fin k → ℕ) (c : Fin k) (hq : a c ≤ q) (X : Finset (Sd p t a)) (i0 : ℕ)
    (hX : ∀ x ∈ X, x.1 = c ∧ x.2.1.val = i0) (hne : X.Nonempty) :
    ∑ x ∈ X, (if h : x.2.2.val / (p - 1) < q then bs ⟨x.2.2.val / (p - 1), h⟩ else 0) ≠ 0 := by
  classical
  have hp2 := hp.two_le
  haveI : Fact p.Prime := ⟨hp⟩
  have hlt : ∀ x ∈ X, x.2.2.val / (p - 1) < q := fun x hx => by
    have h1 : x.2.2.val < (p - 1) * a c := lt_of_lt_of_eq x.2.2.isLt (by rw [(hX x hx).1])
    exact lt_of_lt_of_le (Nat.div_lt_of_lt_mul h1) hq
  obtain ⟨x0, hx0⟩ := hne
  intro hz
  let n : Fin q := ⟨x0.2.2.val / (p - 1), hlt x0 hx0⟩
  have h1 := congrArg (fun z => bs.repr z n) hz
  simp only [map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply] at h1
  have h2 : ∀ x ∈ X, bs.repr (if h : x.2.2.val / (p - 1) < q then bs ⟨x.2.2.val / (p - 1), h⟩ else 0) n =
      if x.2.2.val / (p - 1) = x0.2.2.val / (p - 1) then 1 else 0 := by
    intro x hx
    rw [dif_pos (hlt x hx), Module.Basis.repr_self, Finsupp.single_apply]
    simp [n, Fin.ext_iff]
  rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h1
  let Y := X.filter fun x => x.2.2.val / (p - 1) = x0.2.2.val / (p - 1)
  change ((Y.card : ℕ) : ZMod p) = 0 at h1
  rw [ZMod.natCast_eq_zero_iff] at h1
  have hY1 : 0 < Y.card := card_pos.2 ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
  have hY2 : Y.card ≤ p - 1 := by
    have : Y.card ≤ (range (p - 1)).card := by
      refine card_le_card_of_injOn (fun x => x.2.2.val % (p - 1)) (fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ (by omega)))) ?_
      rintro ⟨cx, ix, mx⟩ hx ⟨cy, iy, my⟩ hy e
      obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hy1, hy2⟩ := mem_filter.1 (mem_coe.1 hy)
      obtain ⟨a1, a2⟩ := hX _ hx1
      obtain ⟨b1, b2⟩ := hX _ hy1
      dsimp only at a1 a2 b1 b2 hx2 hy2 e
      subst a1
      subst b1
      have : mx = my := Fin.ext (by
        rw [← Nat.div_add_mod mx.val (p - 1), ← Nat.div_add_mod my.val (p - 1), hx2, hy2, e])
      have hi : ix = iy := Fin.ext (a2.trans b2.symm)
      rw [this, hi]
    simpa using this
  have := Nat.le_of_dvd hY1 h1
  omega

theorem upper {k p d : ℕ} (hp : p.Prime) (t a b : Fin k → ℕ) (hab : ∀ c, 0 < a c ∧ 0 < b c)
    (hd : ∑ c, t c * max (a c) (b c) ≤ d) :
    ∃ w : Sd p t a → Sd p t b → Fin d → ZMod p, ∀ (I : Finset (Sd p t a)) (J : Finset (Sd p t b)),
      (∃ l, (∑ i ∈ I, ∑ j ∈ J, w i j l) ≠ 0) ↔ ∃ x ∈ I, ∃ y ∈ J, x.1 = y.1 ∧ x.2.1.val ≤ y.2.1.val := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let q : Fin k → ℕ := fun c => max (a c) (b c)
  have hq : ∀ c, q c ≠ 0 := fun c => by have := (hab c).1; dsimp only [q]; omega
  let bs : (c : Fin k) → Module.Basis (Fin (q c)) (ZMod p) (GaloisField p (q c)) := fun c =>
    Module.finBasisOfFinrankEq _ _ (GaloisField.finrank p (hq c))
  let τ := (c : Fin k) × (Fin (t c) × Fin (q c))
  have hτ : Fintype.card τ ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_sigma, Fintype.card_fin]; simpa [q] using hd
  obtain ⟨em⟩ : Nonempty (τ ↪ Fin d) := Function.Embedding.nonempty_of_card_le hτ
  let lb : (c : Fin k) → ℕ → GaloisField p (q c) := fun c n => if h : n / (p - 1) < q c then bs c ⟨n / (p - 1), h⟩ else 0
  let W : Sd p t a → Sd p t b → τ → ZMod p := fun x y s =>
    if x.1 = s.1 ∧ y.1 = s.1 ∧ x.2.1.val + (t s.1 - 1) = y.2.1.val + s.2.1.val then
      (bs s.1).repr (lb s.1 x.2.2.val * lb s.1 y.2.2.val) s.2.2 else 0
  refine ⟨fun x y l => ∑ s : τ, if em s = l then W x y s else 0, fun I J => ?_⟩
  have hsum : ∀ s : τ, ∑ i ∈ I, ∑ j ∈ J, (∑ s' : τ, if em s' = em s then W i j s' else 0) = ∑ i ∈ I, ∑ j ∈ J, W i j s := by
    intro s
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sum_eq_single s]
    · simp
    · intro s' _ hne; rw [if_neg (fun h => hne (em.injective h))]
    · simp
  constructor
  · rintro ⟨l, hl⟩
    by_contra hno
    push Not at hno
    apply hl
    refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => sum_eq_zero fun s _ => ?_
    split_ifs with h
    · dsimp only [W]
      rw [if_neg]
      rintro ⟨e1, e2, e3⟩
      have h1 := hno x hx y hy (e1.trans e2.symm)
      have h2 := s.2.1.isLt
      omega
    · rfl
  · rintro ⟨x1, hx1, y1, hy1, e, hle⟩
    let c := x1.1
    let Ic := I.filter fun x => x.1 = c
    let Jc := J.filter fun y => y.1 = c
    obtain ⟨x0, hx0, hmin⟩ := exists_min_image Ic (fun x => x.2.1.val) ⟨x1, mem_filter.2 ⟨hx1, rfl⟩⟩
    obtain ⟨y0, hy0, hmax⟩ := exists_max_image Jc (fun y => y.2.1.val) ⟨y1, mem_filter.2 ⟨hy1, e.symm⟩⟩
    obtain ⟨hx0I, hx0c⟩ := mem_filter.1 hx0
    obtain ⟨hy0J, hy0c⟩ := mem_filter.1 hy0
    have m1 := hmin x1 (mem_filter.2 ⟨hx1, rfl⟩)
    have m2 := hmax y1 (mem_filter.2 ⟨hy1, e.symm⟩)
    have hy0t : y0.2.1.val < t c := lt_of_lt_of_eq y0.2.1.isLt (by rw [hy0c])
    have hi0 : x0.2.1.val ≤ y0.2.1.val := by omega
    let X := Ic.filter fun x => x.2.1.val = x0.2.1.val
    let Y := Jc.filter fun y => y.2.1.val = y0.2.1.val
    have nX := layer_ne hp (bs c) t a c (le_max_left _ _) X x0.2.1.val (fun x hx =>
      ⟨(mem_filter.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩) ⟨x0, mem_filter.2 ⟨hx0, rfl⟩⟩
    have nY := layer_ne hp (bs c) t b c (le_max_right _ _) Y y0.2.1.val (fun x hx =>
      ⟨(mem_filter.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2⟩) ⟨y0, mem_filter.2 ⟨hy0, rfl⟩⟩
    have nXY := mul_ne_zero nX nY
    obtain ⟨r, hr⟩ : ∃ r, (bs c).repr ((∑ x ∈ X, lb c x.2.2.val) * ∑ y ∈ Y, lb c y.2.2.val) r ≠ 0 := by
      by_contra hno
      push Not at hno
      exact nXY ((bs c).repr.map_eq_zero_iff.1 (Finsupp.ext hno))
    let s : τ := ⟨c, ⟨x0.2.1.val + (t c - 1) - y0.2.1.val, by omega⟩, r⟩
    refine ⟨em s, ?_⟩
    rw [hsum s]
    have hW : ∑ i ∈ I, ∑ j ∈ J, W i j s = (bs c).repr ((∑ x ∈ X, lb c x.2.2.val) * ∑ y ∈ Y, lb c y.2.2.val) r := by
      rw [sum_mul_sum, map_sum, Finsupp.finsetSum_apply]
      have hXI : X = I.filter fun x => x.1 = c ∧ x.2.1.val = x0.2.1.val := filter_filter _ _ _
      have hYJ : Y = J.filter fun y => y.1 = c ∧ y.2.1.val = y0.2.1.val := filter_filter _ _ _
      rw [hXI, sum_filter]
      refine sum_congr rfl fun x hx => ?_
      rw [hYJ]
      by_cases hxc : x.1 = c ∧ x.2.1.val = x0.2.1.val
      · rw [if_pos hxc, map_sum, Finsupp.finsetSum_apply, sum_filter]
        refine sum_congr rfl fun y hy => ?_
        dsimp only [W, s]
        by_cases hyc : y.1 = c ∧ y.2.1.val = y0.2.1.val
        · rw [if_pos hyc, if_pos ⟨hxc.1, hyc.1, by rw [hxc.2, hyc.2]; omega⟩]
        · rw [if_neg hyc, if_neg]
          rintro ⟨_, f2, f3⟩
          exact hyc ⟨f2, by rw [hxc.2] at f3; omega⟩
      · rw [if_neg hxc]
        refine sum_eq_zero fun y hy => ?_
        dsimp only [W, s]
        rw [if_neg]
        rintro ⟨f1, f2, f3⟩
        have g1 := hmin x (mem_filter.2 ⟨hx, f1⟩)
        have g2 := hmax y (mem_filter.2 ⟨hy, f2⟩)
        exact hxc ⟨f1, by omega⟩
    rw [hW]; exact hr

end PEqualNP.Outside.L_lib_2618

theorem PEqualNP.Outside.L_lib_2618 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (k p d : Nat), Nat.Prime p → ∀ t a b : Fin k → Nat,
  (∀ c, 0 < a c ∧ 0 < b c) →
  let L := (c : Fin k) × (Fin (t c) × Fin ((p-1)*a c))
  let R := (c : Fin k) × (Fin (t c) × Fin ((p-1)*b c))
  let edge := fun (x : L) (y : R) => x.1 = y.1 ∧ x.2.1.val ≤ y.2.1.val
  (∃ w : L → R → Fin d → ZMod p, ∀ (I : Finset L) (J : Finset R),
    (∃ l : Fin d, (∑ i ∈ I, ∑ j ∈ J, w i j l) ≠ 0) ↔
      ∃ x ∈ I, ∃ y ∈ J, edge x y) ↔
      (∑ c : Fin k, t c * max (a c) (b c)) ≤ d) := by
  intro k p d hp t a b hab L R edge
  exact ⟨fun ⟨w, hw⟩ => PEqualNP.Outside.L_lib_2618.lower hp t a b hab w hw,
    fun hd => PEqualNP.Outside.L_lib_2618.upper hp t a b hab hd⟩
