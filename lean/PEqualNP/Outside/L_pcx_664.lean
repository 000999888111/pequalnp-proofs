import PEqualNP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_pcx_664
private def flip {I : Type} [DecidableEq I] (k : I) : (I → Bool) ≃ (I → Bool) where
  toFun x j := if j = k then !(x j) else x j
  invFun x j := if j = k then !(x j) else x j
  left_inv x := by funext j; by_cases h : j = k <;> simp [h]
  right_inv x := by funext j; by_cases h : j = k <;> simp [h]

private def sgn {I : Type} (x : I → Bool) (k : I) : ℤ := if x k then 1 else -1
private lemma sgn_flip {I : Type} [DecidableEq I] (k j : I) (x : I → Bool) :
    sgn (flip k x) j = if j = k then -sgn x j else sgn x j := by
  by_cases h : j = k
  · subst k; cases hj : x j <;> simp [sgn, flip, hj]
  · simp [sgn, flip, h]
private lemma orth {I : Type} [Fintype I] [DecidableEq I] (f : (I → Bool) → ℤ) (k : I)
    (h : ∀ x, f (flip k x) = -f x) : ∑ x, f x = 0 := by
  have he := (flip k).sum_comp f
  simp only [h, Finset.sum_neg_distrib] at he
  omega

private lemma pair_orth {I : Type} [Fintype I] [LinearOrder I] (i j k l : I)
    (hij : i < j) (hkl : k < l) (hne : (i,j) ≠ (k,l)) :
    ∑ x : I → Bool, sgn x i * sgn x j * (sgn x k * sgn x l) = 0 := by
  by_cases hi : i = k
  · subst k
    have hj : j ≠ l := fun e => hne (by rw [e])
    apply orth _ j
    intro x
    simp [sgn_flip, ne_of_lt hij, Ne.symm hj]
  · rcases lt_or_gt_of_ne hi with h | h
    · apply orth _ i
      intro x
      simp [sgn_flip, ne_of_gt hij, ne_of_gt h, ne_of_gt (h.trans hkl)]
    · apply orth _ k
      intro x
      simp [sgn_flip, hi, ne_of_gt (h.trans hij), ne_of_gt hkl]
private lemma square_sum {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]
    (v : U → D → ℤ) (c : D → ℤ)
    (h : ∀ i j, (∑ u, v u i * v u j) = if i = j then (Fintype.card U : ℤ) else 0) :
    ∑ u, (∑ i, c i * v u i)^2 = (Fintype.card U : ℤ) * ∑ i, c i ^ 2 := by
  calc
    _ = ∑ u, ∑ i, ∑ j, (c i * c j) * (v u i * v u j) := by
      apply Finset.sum_congr rfl; intro u _
      rw [pow_two, Fintype.sum_mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ i, ∑ j, (c i * c j) * (∑ u, v u i * v u j) := by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by simp [h, mul_ite, Finset.mul_sum, pow_two, mul_comm]

private lemma sign_square {I : Type} (x : I → Bool) (i j : I) :
    sgn x i * sgn x j * (sgn x i * sgn x j) = 1 := by
  cases h : x i <;> cases h' : x j <;> simp [sgn,h,h']

private lemma pair_square {I D : Type} [Fintype I] [LinearOrder I] [Fintype D] [DecidableEq D]
    (p : D → I × I) (hp : Function.Injective p) (hlt : ∀ d, (p d).1 < (p d).2) (c : D → ℤ) :
    ∑ x : I → Bool, (∑ d, c d * (sgn x (p d).1 * sgn x (p d).2))^2 =
      (Fintype.card (I → Bool) : ℤ) * ∑ d, c d ^ 2 := by
  apply square_sum; intro i j
  by_cases he : i = j
  · subst j; simp [sign_square]
  · simp only [if_neg he]; apply pair_orth _ _ _ _ (hlt i) (hlt j)
    simpa using fun h => he (hp h)
private lemma triangular {I D : Type} [Fintype I] [LinearOrder I] [Fintype D] [DecidableEq D]
    (p : D → I × I) (hp : Function.Injective p) (c : D → ℤ) :
    ∑ x : I → Bool, (∑ d, if (p d).1 < (p d).2 then c d * (sgn x (p d).1 * sgn x (p d).2) else 0)^2 =
      (Fintype.card (I → Bool) : ℤ) * ∑ d, if (p d).1 < (p d).2 then c d ^ 2 else 0 := by
  classical
  let T := Finset.univ.filter (fun d => (p d).1 < (p d).2)
  have cv (f : D → ℤ) : (∑ d, if (p d).1 < (p d).2 then f d else 0) = ∑ d : T, f d := by
    rw [← Finset.sum_filter]; exact (Finset.sum_attach T (fun d => f d)).symm
  simp_rw [cv]
  apply pair_square (fun d : T => p d.val) (hp.comp Subtype.val_injective)
  exact fun d => (Finset.mem_filter.mp d.property).2

private def centered {I D : Type} [LinearOrder I] [Fintype D]
    (p : D → I × I) (c : D → ℤ) (x : I → Bool) : ℤ :=
    ∑ d, c d * (sgn x (p d).1 * sgn x (p d).2 - if (p d).1 = (p d).2 then 1 else 0)

private lemma centered_bound {I D : Type} [Fintype I] [LinearOrder I] [Fintype D] [DecidableEq D]
    (p : D → I × I) (hp : Function.Injective p) (c : D → ℤ) :
    (∑ x : I → Bool, centered p c x ^ 2) ≤ 2 * (Fintype.card (I → Bool) : ℤ) * ∑ d, c d ^ 2 := by
  let rev := fun d => ((p d).2, (p d).1)
  have hr : Function.Injective rev := fun _ _ h => hp (congrArg Prod.swap h)
  let A := fun (f : D → I × I) (x : I → Bool) => ∑ d, if (f d).1 < (f d).2 then c d * (sgn x (f d).1 * sgn x (f d).2) else 0
  let L := fun (f : D → I × I) => ∑ d, if (f d).1 < (f d).2 then c d ^ 2 else 0
  have splitx (x : I → Bool) : centered p c x = A p x + A rev x := by
    unfold centered A; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro d _
    rcases lt_trichotomy (p d).1 (p d).2 with h|h|h
    · simp [rev,h,ne_of_lt h,not_lt_of_gt h]
    · simp [rev,h,sgn]; split <;> simp
    · simp [rev,h,ne_of_gt h,not_lt_of_gt h,mul_comm]
  have blocks : L p + L rev ≤ ∑ d, c d ^ 2 := by
    unfold L; rw [← Finset.sum_add_distrib]; apply Finset.sum_le_sum; intro d _
    rcases lt_trichotomy (p d).1 (p d).2 with h|h|h
    · simp [rev,h,not_lt_of_gt h]
    · simp [rev,h,sq_nonneg]
    · simp [rev,h,not_lt_of_gt h]
  calc
    _ ≤ ∑ x, (2 * (A p x)^2 + 2 * (A rev x)^2) := by
      apply Finset.sum_le_sum; intro x _; rw [splitx]; nlinarith [sq_nonneg (A p x - A rev x)]
    _ = 2 * (Fintype.card (I → Bool) : ℤ) * (L p + L rev) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, triangular p hp c, triangular rev hr c]; dsimp [L]; ring
    _ ≤ _ := by gcongr
private abbrev Seed (N q : ℕ) := Fin (q*N) → Bool
private def sketch {N q : ℕ} (a : Fin N → ℤ) (x : Seed N q) (r : Fin q) : ℤ :=
  ∑ i, a i * sgn x (finProdFinEquiv (r,i))
private def err {N q : ℕ} (a b : Fin N → ℤ) (x : Seed N q) : ℤ :=
  (∑ r, sketch a x r * sketch b x r) - q * ∑ i, a i * b i
private lemma err_bound {N q : ℕ} (a b : Fin N → ℤ) :
    ∑ x : Seed N q, err a b x ^ 2 ≤ 2 * (Fintype.card (Seed N q) : ℤ) * (q * ((∑ i, a i ^ 2) * ∑ j, b j ^ 2)) := by
  let p := fun d : Fin q × Fin N × Fin N => (finProdFinEquiv (d.1,d.2.1),finProdFinEquiv (d.1,d.2.2))
  let c := fun d : Fin q × Fin N × Fin N => a d.2.1 * b d.2.2
  have hp : Function.Injective p := by
    rintro ⟨r,i,j⟩ ⟨s,k,l⟩ h
    have he := finProdFinEquiv.injective (Prod.mk.inj h).1
    have hf := finProdFinEquiv.injective (Prod.mk.inj h).2
    simpa using And.intro (Prod.mk.inj he).1 (And.intro (Prod.mk.inj he).2 (Prod.mk.inj hf).2)
  have he (x : Seed N q) : centered p c x = err a b x := by
    simp only [centered, p, c, Fintype.sum_prod_type, Equiv.apply_eq_iff_eq, Prod.mk.injEq, true_and, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, err, sketch, Fintype.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl; intro r _; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
  have H := centered_bound p hp c
  simp_rw [he] at H
  simp only [c, Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  exact H.trans_eq (by ring)
private lemma many_good {U : Type} [Fintype U] (e : U → ℤ) (q g H : ℤ) (hq : 0 < q) (hg : 0 < g)
    (hH : 32 * H ≤ q * g^2) (hm : ∑ u, e u ^ 2 ≤ 2 * (Fintype.card U : ℤ) * (q * H)) :
    3 * Fintype.card U ≤ 4 * (Finset.univ.filter (fun u => 2 * |e u| < q*g)).card := by
  classical
  let P := fun u => 2 * |e u| < q*g
  let bad := Finset.univ.filter (fun u => ¬ P u)
  have split := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset U)) P
  have each (u) : (if ¬P u then (q*g)^2 else 0) ≤ 4 * e u ^2 := by
    by_cases h : P u
    · simp [h, sq_nonneg]
    · simp only [h, not_false_eq_true, ite_true]
      have h' : q*g ≤ 2 * |e u| := le_of_not_gt h
      have hs := mul_self_le_mul_self (le_of_lt (mul_pos hq hg)) h'
      nlinarith [sq_abs (e u)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun u _ => each u)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  change (bad.card : ℤ) * (q*g)^2 ≤ _ at hs
  have hscaled : (4 * (bad.card : ℤ)) * (q*g)^2 ≤ (Fintype.card U : ℤ) * (q*g)^2 := by
    calc
      _ ≤ 16 * (∑ u, e u ^ 2) := by linarith
      _ ≤ 16 * (2 * (Fintype.card U : ℤ) * (q * H)) := by gcongr
      _ = ((Fintype.card U : ℤ) * q) * (32*H) := by ring
      _ ≤ ((Fintype.card U : ℤ) * q) * (q*g^2) := by gcongr
      _ = _ := by ring
  have hbad : 4 * (bad.card : ℤ) ≤ Fintype.card U := le_of_mul_le_mul_right hscaled (by positivity)
  have hh : 4 * bad.card ≤ Fintype.card U := by exact_mod_cast hbad
  change _ ≤ 4 * (Finset.univ.filter P).card
  change (Finset.univ.filter P).card + bad.card = Fintype.card U at split
  omega

open Finset
private lemma price_gt_of_card_gt
    (N Δ s b : ℕ) (hb : b ≤ s * (s + 1) / 2)
    (G : Finset (Finset (Fin N)))
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v, w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (A : Finset (Fin N)) (hA : s + Δ + 1 < A.card) :
    b < 1 + A.card + (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card := by
  let P2 := A.powerset.filter (fun e => e.card = 2)
  let NE := A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
  let E := A.powerset.filter (fun e => e.card = 2 ∧ e ∈ G)
  have hP2_card : P2.card = A.card.choose 2 := by
    rw [show P2 = A.powersetCard 2 by ext e; simp [P2, Finset.mem_powersetCard]]
    exact Finset.card_powersetCard 2 A
  have hsplit_P2 : NE.card + E.card = P2.card := by
    have h1 : NE = P2.filter (fun e => e ∉ G) := by
      ext e; simp [NE, P2, and_assoc]
    have h2 : E = P2.filter (fun e => e ∈ G) := by
      ext e; simp [E, P2, and_assoc]
    rw [h1, h2, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := P2) (fun e => e ∈ G)
  have h2_P2 : 2 * P2.card = A.card * (A.card - 1) := by
    rw [hP2_card, Nat.choose_two_right]
    have heven : 2 ∣ A.card * (A.card - 1) := Nat.even_mul_pred_self A.card |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have h2_E : 2 * E.card ≤ Δ * A.card := by
    have hsum1 : 2 * E.card = ∑ e ∈ E, e.card := by
      have : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ e ∈ E, e.card = ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      have heA : e ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heA]
    have hsum3 : ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) =
        ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [Finset.card_filter]
    have hdeg_v : ∀ v ∈ A, (E.filter (fun e => v ∈ e)).card ≤ Δ := by
      intro v _
      let nbrs := (Finset.univ : Finset (Fin N)).filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)
      have hsub : E.filter (fun e => v ∈ e) ⊆ nbrs.image (fun w => ({v, w} : Finset (Fin N))) := by
        intro e he
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have hv : v ∈ e := (Finset.mem_filter.mp he).2
        have heG : e ∈ G := (Finset.mem_filter.mp heE).2.2
        have he2 : e.card = 2 := (Finset.mem_filter.mp heE).2.1
        rcases Finset.card_eq_two.mp he2 with ⟨x, y, _, rfl⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_image]
        rcases hv with hvx | hvy
        · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, ?_⟩
          · rw [hvx]; exact heG
          · rw [hvx]
        · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, ?_⟩
          · rw [hvy, Finset.pair_comm]; exact heG
          · rw [hvy, Finset.pair_comm]
      have hc1 : (E.filter (fun e => v ∈ e)).card ≤
          (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card := Finset.card_le_card hsub
      have hc2 : (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card ≤ nbrs.card :=
        Finset.card_image_le
      exact le_trans hc1 (le_trans hc2 (hΔ v))
    calc
      2 * E.card = ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by rw [hsum1, hsum2, hsum3]
      _ ≤ ∑ _v ∈ A, Δ := Finset.sum_le_sum hdeg_v
      _ = Δ * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2b : 2 * b ≤ s * (s + 1) := by
    calc
      2 * b ≤ 2 * (s * (s + 1) / 2) := Nat.mul_le_mul_left 2 hb
      _ ≤ s * (s + 1) := Nat.mul_div_le _ 2
  have hk_mul : s * (s + 1) + Δ * A.card ≤ A.card * (A.card + 1) := by
    have h1 : s ≤ A.card := by omega
    have h2 : s + 1 + Δ ≤ A.card + 1 := by omega
    nlinarith
  have h2_price : 2 * (1 + A.card + NE.card) + 2 * E.card = 2 + A.card * (A.card + 1) := by
    have hAk : 2 * A.card + A.card * (A.card - 1) = A.card * (A.card + 1) := by
      rcases A.card with _ | k
      · omega
      · simp; ring
    calc
      2 * (1 + A.card + NE.card) + 2 * E.card
          = 2 + 2 * A.card + 2 * (NE.card + E.card) := by ring
      _ = 2 + 2 * A.card + 2 * P2.card := by rw [hsplit_P2]
      _ = 2 + 2 * A.card + A.card * (A.card - 1) := by rw [h2_P2]
      _ = 2 + (2 * A.card + A.card * (A.card - 1)) := by ring
      _ = 2 + A.card * (A.card + 1) := by rw [hAk]
  change b < 1 + A.card + NE.card
  omega

private lemma cross_price_eq (N : ℕ)
    (G : Finset (Finset (Fin N)))
    (X Y : Finset (Fin N)) (hXY : Disjoint X Y) :
    let NE := fun A : Finset (Fin N) => A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
    let degX := fun v : Fin N => (X.filter (fun x => ({x, v} : Finset (Fin N)) ∈ G)).card
    (1 + (X ∪ Y).card + (NE (X ∪ Y)).card) + ∑ y ∈ Y, degX y =
      1 + X.card + Y.card + (NE X).card + (NE Y).card + X.card * Y.card := by
  intro NE degX
  have hcard : (X ∪ Y).card = X.card + Y.card := Finset.card_union_of_disjoint hXY
  let Cross := (NE (X ∪ Y)).filter (fun e => ¬ e ⊆ X ∧ ¬ e ⊆ Y)
  have hNE_disj : Disjoint (NE X) (NE Y) := by
    rw [Finset.disjoint_left]
    intro e heX heY
    have he1 : e ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp heX).1
    have he2 : e ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp heY).1
    have hcard2 : e.card = 2 := (Finset.mem_filter.mp heX).2.1
    have hempty : e = ∅ := Finset.subset_empty.mp (Finset.subset_inter he1 he2 |>.trans
      (by rw [Finset.disjoint_iff_inter_eq_empty.mp hXY]))
    rw [hempty, Finset.card_empty] at hcard2
    omega
  have hNE_part : NE (X ∪ Y) = NE X ∪ NE Y ∪ Cross := by
    ext e
    simp only [Finset.mem_union, Cross, Finset.mem_filter, NE, Finset.mem_powerset]
    constructor
    · rintro ⟨heXY, he2, heG⟩
      by_cases hx : e ⊆ X
      · exact Or.inl (Or.inl ⟨hx, he2, heG⟩)
      · by_cases hy : e ⊆ Y
        · exact Or.inl (Or.inr ⟨hy, he2, heG⟩)
        · exact Or.inr ⟨⟨heXY, he2, heG⟩, hx, hy⟩
    · rintro ((⟨hx, he2, heG⟩ | ⟨hy, he2, heG⟩) | ⟨⟨heXY, he2, heG⟩, _, _⟩)
      · exact ⟨hx.trans Finset.subset_union_left, he2, heG⟩
      · exact ⟨hy.trans Finset.subset_union_right, he2, heG⟩
      · exact ⟨heXY, he2, heG⟩
  have hDisj_XY_Cross : Disjoint (NE X ∪ NE Y) Cross := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hC := (Finset.mem_filter.mp he2).2
    rw [Finset.mem_union] at he1
    rcases he1 with h | h
    · exact hC.1 (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
    · exact hC.2 (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)
  have hNE_card : (NE (X ∪ Y)).card = (NE X).card + (NE Y).card + Cross.card := by
    rw [hNE_part, Finset.card_union_of_disjoint hDisj_XY_Cross,
      Finset.card_union_of_disjoint hNE_disj]
  let P_ne := (X ×ˢ Y).filter (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∉ G)
  let P_eq := (X ×ˢ Y).filter (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∈ G)
  have hCross_eq : Cross.card = P_ne.card := by
    refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin N))) ?_ ?_ ?_ |>.symm
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      have hpXY := Finset.mem_product.mp hp'.1
      have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hXY hpXY.1 (h ▸ hpXY.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, hp'.2⟩, ?_, ?_⟩
      · intro z hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_union_left _ hpXY.1
        · exact Finset.mem_union_right _ hpXY.2
      · exact Finset.card_pair hne
      · intro hsub
        exact Finset.disjoint_left.mp hXY (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hpXY.2
      · intro hsub
        exact Finset.disjoint_left.mp hXY hpXY.1 (hsub (Finset.mem_insert_self _ _))
    · intro p1 hp1 p2 hp2 heq
      have h1 := Finset.mem_product.mp (Finset.mem_filter.mp hp1).1
      have h2 := Finset.mem_product.mp (Finset.mem_filter.mp hp2).1
      have hp1_mem : p1.1 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hp1_mem2 : p1.2 ∈ ({p2.1, p2.2} : Finset (Fin N)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp1_mem2
      have hx : p1.1 = p2.1 := by
        rcases hp1_mem with h | h
        · exact h
        · exfalso; exact Finset.disjoint_left.mp hXY h1.1 (h ▸ h2.2)
      have hy : p1.2 = p2.2 := by
        rcases hp1_mem2 with h | h
        · exfalso; exact Finset.disjoint_left.mp hXY (h ▸ h2.1) h1.2
        · exact h
      exact Prod.ext hx hy
    · intro e he
      have he1 := Finset.mem_filter.mp he
      have heNE := Finset.mem_filter.mp he1.1
      have heXY : e ⊆ X ∪ Y := Finset.mem_powerset.mp heNE.1
      have he2 : e.card = 2 := heNE.2.1
      have heG : e ∉ G := heNE.2.2
      rcases Finset.card_eq_two.mp he2 with ⟨a, b, _, rfl⟩
      have ha : a ∈ X ∪ Y := heXY (Finset.mem_insert_self _ _)
      have hb : b ∈ X ∪ Y := heXY (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [Finset.mem_union] at ha hb
      rcases ha with haX | haY
      · have hbY : b ∈ Y := by
          rcases hb with hbX | hbY
          · exfalso; apply he1.2.1
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          · exact hbY
        exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haX, hbY⟩, heG⟩, rfl⟩
      · have hbX : b ∈ X := by
          rcases hb with hbX | hbY
          · exact hbX
          · exfalso; apply he1.2.2
            intro z hz
            rw [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
        refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbX, haY⟩, ?_⟩, ?_⟩
        · dsimp only; rw [Finset.pair_comm b a]; exact heG
        · dsimp only; rw [Finset.pair_comm b a]
  have hP_sum : P_ne.card + P_eq.card = X.card * Y.card := by
    have h1 : P_ne.card + P_eq.card = (X ×ˢ Y).card := by
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not (s := X ×ˢ Y)
        (fun p : Fin N × Fin N => ({p.1, p.2} : Finset (Fin N)) ∈ G)
    rw [h1, Finset.card_product]
  have hP_eq_deg : P_eq.card = ∑ y ∈ Y, degX y := by
    rw [Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp [degX]
    rw [Finset.card_filter]
  rw [hcard, hNE_card, hCross_eq]
  omega


private def neCount {N : ℕ} (G : Finset (Finset (Fin N))) (A : Finset (Fin N)) := (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
private def ec {N : ℕ} (G : Finset (Finset (Fin N))) (A : Finset (Fin N)) := (A.powerset.filter (fun e => e.card = 2 ∧ e ∈ G)).card
private lemma edge_budget {N Δ : ℕ} (G : Finset (Finset (Fin N)))
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (A : Finset (Fin N)) : neCount G A + ec G A = A.card.choose 2 ∧ ec G A ≤ Δ*A.card := by
  let P2 := A.powerset.filter (fun e => e.card = 2)
  let NE := A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)
  let E := A.powerset.filter (fun e => e.card = 2 ∧ e ∈ G)
  have hP2_card : P2.card = A.card.choose 2 := by
    rw [show P2 = A.powersetCard 2 by ext e; simp [P2, Finset.mem_powersetCard]]
    exact Finset.card_powersetCard 2 A
  have hsplit_P2 : NE.card + E.card = P2.card := by
    have h1 : NE = P2.filter (fun e => e ∉ G) := by
      ext e; simp [NE, P2, and_assoc]
    have h2 : E = P2.filter (fun e => e ∈ G) := by
      ext e; simp [E, P2, and_assoc]
    rw [h1, h2, add_comm]
    exact Finset.card_filter_add_card_filter_not (s := P2) (fun e => e ∈ G)
  have h2_P2 : 2 * P2.card = A.card * (A.card - 1) := by
    rw [hP2_card, Nat.choose_two_right]
    have heven : 2 ∣ A.card * (A.card - 1) := Nat.even_mul_pred_self A.card |>.two_dvd
    exact Nat.mul_div_cancel' heven
  have h2_E : 2 * E.card ≤ Δ * A.card := by
    have hsum1 : 2 * E.card = ∑ e ∈ E, e.card := by
      have : ∀ e ∈ E, e.card = 2 := fun e he => (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ e ∈ E, e.card = ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) := by
      refine Finset.sum_congr rfl ?_
      intro e he
      have heA : e ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp he).1
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr heA]
    have hsum3 : ∑ e ∈ E, ∑ v ∈ A, (if v ∈ e then 1 else 0) =
        ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro v _
      rw [Finset.card_filter]
    have hdeg_v : ∀ v ∈ A, (E.filter (fun e => v ∈ e)).card ≤ Δ := by
      intro v _
      let nbrs := (Finset.univ : Finset (Fin N)).filter (fun w => ({v, w} : Finset (Fin N)) ∈ G)
      have hsub : E.filter (fun e => v ∈ e) ⊆ nbrs.image (fun w => ({v, w} : Finset (Fin N))) := by
        intro e he
        have heE : e ∈ E := (Finset.mem_filter.mp he).1
        have hv : v ∈ e := (Finset.mem_filter.mp he).2
        have heG : e ∈ G := (Finset.mem_filter.mp heE).2.2
        have he2 : e.card = 2 := (Finset.mem_filter.mp heE).2.1
        rcases Finset.card_eq_two.mp he2 with ⟨x, y, _, rfl⟩
        rw [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [Finset.mem_image]
        rcases hv with hvx | hvy
        · refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩, ?_⟩
          · rw [hvx]; exact heG
          · rw [hvx]
        · refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, ?_⟩
          · rw [hvy, Finset.pair_comm]; exact heG
          · rw [hvy, Finset.pair_comm]
      have hc1 : (E.filter (fun e => v ∈ e)).card ≤
          (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card := Finset.card_le_card hsub
      have hc2 : (nbrs.image (fun w => ({v, w} : Finset (Fin N)))).card ≤ nbrs.card :=
        Finset.card_image_le
      exact le_trans hc1 (le_trans hc2 (hΔ v))
    calc
      2 * E.card = ∑ v ∈ A, (E.filter (fun e => v ∈ e)).card := by rw [hsum1, hsum2, hsum3]
      _ ≤ ∑ _v ∈ A, Δ := Finset.sum_le_sum hdeg_v
      _ = Δ * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hsplit_P2.trans hP2_card, by change E.card ≤ _; omega⟩

private def deg {N : ℕ} (G : Finset (Finset (Fin N))) (X : Finset (Fin N)) (v : Fin N) := (X.filter (fun x => ({x,v} : Finset (Fin N)) ∈ G)).card
private def indic {N : ℕ} (Y : Finset (Fin N)) (v : Fin N) : ℤ := if v ∈ Y then 1 else 0
private lemma deg_est {N Δ t : ℕ} (G : Finset (Finset (Fin N))) (X : Finset (Fin N)) (hx : X.card ≤ t)
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) :
    (∑ i, (deg G X i : ℤ)) ≤ (Δ*t : ℕ) ∧ (∑ i, (deg G X i : ℤ)^2) ≤ (Δ^2*t : ℕ) := by
  have hd i : deg G X i ≤ Δ := by
    apply le_trans _ (hΔ i); apply Finset.card_le_card; intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.pair_comm]; exact (Finset.mem_filter.mp hj).2⟩
  have hs : ∑ i, deg G X i ≤ Δ*t := by
    simp only [deg, Finset.card_filter]; rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _x ∈ X, Δ := Finset.sum_le_sum (fun x _ => by rw [← Finset.card_filter]; exact hΔ x)
      _ ≤ Δ*t := by simp [Nat.mul_comm]; gcongr
  constructor
  · exact_mod_cast hs
  · have hh : ∑ i, (deg G X i)^2 ≤ Δ^2*t := by
      calc
        _ ≤ ∑ i, Δ * deg G X i := Finset.sum_le_sum fun i _ => by rw [pow_two]; gcongr; exact hd i
        _ = Δ * ∑ i, deg G X i := (Finset.mul_sum ..).symm
        _ ≤ Δ*(Δ*t) := by gcongr
        _ = _ := by ring
    exact_mod_cast hh
private lemma indic_sq {N : ℕ} (Y : Finset (Fin N)) : (∑ i, indic Y i ^ 2) = (Y.card : ℤ) := by
  simp [indic,apply_ite, Finset.filter_mem_eq_inter]
private lemma dot_eq {N : ℕ} (G : Finset (Finset (Fin N))) (X Y : Finset (Fin N)) :
    (∑ i, (deg G X i : ℤ)*indic Y i) = (∑ i ∈ Y, deg G X i : ℕ) := by
  simp [indic,mul_ite,← Finset.sum_filter, Finset.filter_mem_eq_inter]
private lemma sketch_bounds {N q Δ t : ℕ} (a : Fin N → ℕ) (h : (∑ i, (a i : ℤ)) ≤ (Δ*t : ℕ)) (x : Seed N q) (r : Fin q) :
    -((Δ*t : ℕ) : ℤ) ≤ sketch (fun i => (a i : ℤ)) x r ∧ sketch (fun i => (a i : ℤ)) x r ≤ (Δ*t : ℕ) := by
  constructor
  · apply le_trans (neg_le_neg h); rw [← Finset.sum_neg_distrib]; apply Finset.sum_le_sum; intro i _; unfold sgn; split <;> simp
  · apply le_trans _ h; apply Finset.sum_le_sum; intro i _; unfold sgn; split <;> simp

private def clip (m n : ℕ) : Fin (m+1) := ⟨min n m, by omega⟩
private lemma clip_ok {m n : ℕ} (h : n ≤ m) : (clip m n).val = n := min_eq_left h
private abbrev Msg (Δ t q : ℕ) := Option (Fin (t+1) × Fin (Δ*t+1) × (Fin q → Fin (2*Δ*t+1)))
private def sendRaw {N Δ t q : ℕ} (G : Finset (Finset (Fin N))) (X : Finset (Fin N)) (x : Seed N q) : Msg Δ t q :=
  if X.card ≤ t then some (clip t X.card, clip (Δ*t) (ec G X), fun r => clip (2*Δ*t) ((sketch (fun i => (deg G X i : ℤ)) x r + (Δ*t : ℕ)).toNat)) else none
private def base {N : ℕ} (G : Finset (Finset (Fin N))) (Y : Finset (Fin N)) (k e : ℕ) : ℕ :=
  1+k+Y.card+(k.choose 2-e)+neCount G Y+k*Y.card
private def accept {N Δ t q : ℕ} (G : Finset (Finset (Fin N))) (g : ℕ) (Y : Finset (Fin N)) (x : Seed N q) (m : Msg Δ t q) (b : ℕ) : Prop :=
  m.elim False fun z => Y.card ≤ t ∧
    2*((q : ℤ) * base G Y z.1.val z.2.1.val - ∑ r, ((z.2.2 r : ℤ) - (Δ*t : ℕ)) * sketch (indic Y) x r) ≤ 2*(q : ℤ)*b+q*g
private lemma protocol_good {N Δ s g q : ℕ} (hg : 0 < g) (hq : 0 < q)
    (G : Finset (Finset (Fin N))) (X Y : Finset (Fin N)) (hd : Disjoint X Y)
    (hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ)
    (x : Seed N q) (hx : X.card ≤ s+Δ+1) (hy : Y.card ≤ s+Δ+1)
    (herr : 2 * |err (fun i => (deg G X i : ℤ)) (indic Y) x| < (q : ℤ)*g) :
    ∀ b : ℕ, (1+(X∪Y).card+neCount G (X∪Y) ≤ b → accept G g Y x (sendRaw (Δ:=Δ) (t:=s+Δ+1) G X x) b) ∧
      (b+g ≤ 1+(X∪Y).card+neCount G (X∪Y) → ¬ accept G g Y x (sendRaw (Δ:=Δ) (t:=s+Δ+1) G X x) b) := by
  let t := s+Δ+1
  let a := fun i => (deg G X i : ℤ)
  have he := edge_budget G hΔ X
  have hec : ec G X ≤ Δ*t := he.2.trans (Nat.mul_le_mul_left _ hx)
  have hs := (deg_est G X hx hΔ).1
  have hz r : ((clip (2*Δ*t) (sketch a x r + (Δ*t : ℕ)).toNat : ℕ) : ℤ) - (Δ*t : ℕ) = sketch a x r := by
    have hb := sketch_bounds (deg G X) hs x r
    change -((Δ*t : ℕ) : ℤ) ≤ sketch a x r ∧ sketch a x r ≤ (Δ*t : ℕ) at hb
    have hmul : 2*Δ*t = 2*(Δ*t) := by ring
    rw [clip_ok (by rw [hmul]; omega)]; omega
  have hbase : 1+(X∪Y).card+neCount G (X∪Y) + (∑ i ∈ Y, deg G X i) = base G Y X.card (ec G X) := by
    have hh := cross_price_eq N G X Y hd
    change 1+(X∪Y).card+neCount G (X∪Y) + (∑ i ∈ Y, deg G X i) = 1+X.card+Y.card+neCount G X+neCount G Y+X.card*Y.card at hh
    unfold base; rw [← he.1, Nat.add_sub_cancel]; exact hh
  let cost := 1+(X∪Y).card+neCount G (X∪Y)
  have hid : (q : ℤ) * base G Y X.card (ec G X) - ∑ r, sketch a x r * sketch (indic Y) x r = (q : ℤ)*cost - err a (indic Y) x := by
    unfold err; change _ = _ - (_ - _ * (∑ i, (deg G X i : ℤ)*indic Y i)); rw [dot_eq, ← hbase]; push_cast; dsimp [cost]; push_cast; ring
  have ha := abs_lt.mp (show |2*err a (indic Y) x| < (q : ℤ)*g by simpa [abs_mul] using herr)
  dsimp only [t,a] at hec hz hid
  intro b
  simp only [sendRaw, if_pos hx, accept, Option.elim_some, clip_ok hx, clip_ok hec, hz, hid, hy, true_and]
  constructor
  · intro h; have hh : (cost : ℤ) ≤ b := by exact_mod_cast h
    nlinarith [mul_nonneg (show (0:ℤ) ≤ q by positivity) (sub_nonneg.mpr hh)]
  · intro h; have hh : (b : ℤ)+g ≤ cost := by exact_mod_cast h
    nlinarith [mul_nonneg (show (0:ℤ) ≤ q by positivity) (sub_nonneg.mpr hh)]

end PEqualNP.Outside.L_pcx_664

theorem PEqualNP.Outside.L_pcx_664 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ N Δ s g : ℕ, 0 < g →
  ∀ G : Finset (Finset (Fin N)), (∀ e ∈ G, e.card = 2) →
    (∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter
      (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ) →
    let V := Fin N
    let price := fun A : Finset V => 1 + A.card +
      (A.powerset.filter (fun e => e.card = 2 ∧ e ∉ G)).card
    let t := s+Δ+1
    let q := 1 + (32*Δ^2*t^2)/(g^2)
    let seeds := 2^(N*q)
    let B := 1 + (t+1)*(Δ*t+1)*(2*Δ*t+1)^q
    ∃ (send : Finset V → Finset V → Fin seeds → Fin B)
      (readout : Finset V → Finset V → Fin seeds → Fin B → ℕ → Prop),
      ∀ S X Y : Finset V, X ⊆ S → Disjoint S Y →
        3*seeds ≤ 4*((Finset.univ : Finset (Fin seeds)).filter (fun u =>
          ∀ b : ℕ, b ≤ s*(s+1)/2 →
            (price (X ∪ Y) ≤ b → readout S Y u (send S X u) b) ∧
            (b+g ≤ price (X ∪ Y) → ¬ readout S Y u (send S X u) b))).card) := by
  classical
  intro N Δ s g hg G _ hΔ₀
  have hΔ : ∀ v : Fin N, ((Finset.univ : Finset (Fin N)).filter (fun w => ({v,w} : Finset (Fin N)) ∈ G)).card ≤ Δ := by
    intro v; convert! hΔ₀ v using 1 <;> congr!

  let t := s+Δ+1
  let q := 1 + (32*Δ^2*t^2)/(g^2)
  let U := Fin (2^(N*q))
  let B := 1+(t+1)*(Δ*t+1)*(2*Δ*t+1)^q
  let E : U ≃ PEqualNP.Outside.L_pcx_664.Seed N q := Fintype.equivOfCardEq (by simp [U,PEqualNP.Outside.L_pcx_664.Seed,Nat.mul_comm])
  let M : PEqualNP.Outside.L_pcx_664.Msg Δ t q ≃ Fin B := Fintype.equivOfCardEq (by simp [PEqualNP.Outside.L_pcx_664.Msg,B,Nat.add_comm,Nat.mul_assoc])
  refine ⟨fun _ X u => M (PEqualNP.Outside.L_pcx_664.sendRaw G X (E u)), fun _ Y u z b => PEqualNP.Outside.L_pcx_664.accept G g Y (E u) (M.symm z) b, ?_⟩
  intro S X Y hsub hd
  simp only [Equiv.symm_apply_apply]
  suffices hh : 3 * Fintype.card U ≤ 4 * (Finset.univ.filter (fun u : U => ∀ k : ℕ, k ≤ s*(s+1)/2 →
      (1+(X∪Y).card+PEqualNP.Outside.L_pcx_664.neCount G (X∪Y) ≤ k → PEqualNP.Outside.L_pcx_664.accept G g Y (E u) (PEqualNP.Outside.L_pcx_664.sendRaw (Δ:=Δ) (t:=t) G X (E u)) k) ∧
      (k+g ≤ 1+(X∪Y).card+PEqualNP.Outside.L_pcx_664.neCount G (X∪Y) → ¬ PEqualNP.Outside.L_pcx_664.accept G g Y (E u) (PEqualNP.Outside.L_pcx_664.sendRaw (Δ:=Δ) (t:=t) G X (E u)) k))).card by
    simp only [U,Fintype.card_fin,PEqualNP.Outside.L_pcx_664.neCount] at hh
    convert! hh using 1 <;> congr!
    funext T; ext x
    refine Finset.mem_filter.trans (Iff.trans ?_ Finset.mem_filter.symm)
    apply Iff.of_eq; congr!
  have dis := Finset.disjoint_of_subset_left hsub hd
  let a := fun i => (PEqualNP.Outside.L_pcx_664.deg G X i : ℤ)
  let b := PEqualNP.Outside.L_pcx_664.indic Y
  let e := fun u : U => PEqualNP.Outside.L_pcx_664.err a b (E u)
  have hq : 0 < q := by dsimp only [q]; positivity
  by_cases hxy : X.card ≤ t ∧ Y.card ≤ t
  · have hm := @PEqualNP.Outside.L_pcx_664.err_bound N q a b
    have hcard := Fintype.card_congr E
    have hs : ∑ u, e u ^ 2 = ∑ x, PEqualNP.Outside.L_pcx_664.err a b x ^ 2 := E.sum_comp (fun x : PEqualNP.Outside.L_pcx_664.Seed N q => PEqualNP.Outside.L_pcx_664.err a b x ^ 2)
    rw [← hs, ← hcard] at hm
    have hda := (PEqualNP.Outside.L_pcx_664.deg_est G X hxy.1 hΔ).2
    have hdb : (∑ i, b i ^ 2) ≤ (t : ℤ) := by rw [PEqualNP.Outside.L_pcx_664.indic_sq]; exact_mod_cast hxy.2
    have hv : (∑ i, a i^2) * (∑ i, b i^2) ≤ (Δ : ℤ)^2*(t : ℤ)^2 := by
      calc
        _ ≤ ((Δ^2*t : ℕ) : ℤ) * (t : ℤ) := by gcongr
        _ = _ := by push_cast; ring
    have hmul : 32*Δ^2*t^2 ≤ q*g^2 := by
      have hh := Nat.mod_add_div (32*Δ^2*t^2) (g^2)
      have hr := Nat.mod_lt (32*Δ^2*t^2) (show 0 < g^2 by positivity)
      dsimp [q]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (_ / _)]; omega
    have hw := PEqualNP.Outside.L_pcx_664.many_good e q g ((Δ : ℤ)^2*(t : ℤ)^2) (by exact_mod_cast hq) (by exact_mod_cast hg) (by push_cast; exact_mod_cast (show 32*(Δ^2*t^2) ≤ q*g^2 by simpa [Nat.mul_assoc] using hmul)) (hm.trans (by gcongr))
    change 3 * Fintype.card U ≤ _
    apply hw.trans; gcongr; rename_i u _
    intro hu k _
    exact PEqualNP.Outside.L_pcx_664.protocol_good hg hq G X Y dis hΔ (E u) hxy.1 hxy.2 hu k
  · have big : t < (X∪Y).card := by
      have hx := Finset.card_le_card (Finset.subset_union_left (s₂:=Y) (s₁:=X)); have hy := Finset.card_le_card (Finset.subset_union_right (s₂:=Y) (s₁:=X)); omega
    have never (u : U) (k : ℕ) : ¬PEqualNP.Outside.L_pcx_664.accept G g Y (E u) (PEqualNP.Outside.L_pcx_664.sendRaw (Δ:=Δ) (t:=t) G X (E u)) k := by
      by_cases hx : X.card ≤ t
      · have hy : ¬Y.card ≤ t := fun h => hxy ⟨hx,h⟩
        simp [PEqualNP.Outside.L_pcx_664.accept,PEqualNP.Outside.L_pcx_664.sendRaw,hx,hy]
      · simp [PEqualNP.Outside.L_pcx_664.accept,PEqualNP.Outside.L_pcx_664.sendRaw,hx]
    rw [Finset.filter_true_of_mem (by intro u _ k hk; exact ⟨fun h => False.elim ((not_le_of_gt (PEqualNP.Outside.L_pcx_664.price_gt_of_card_gt N Δ s k hk G hΔ _ big)) h), fun _ => never u k⟩)]
    simp; omega
