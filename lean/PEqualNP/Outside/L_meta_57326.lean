import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57326

open Classical

theorem keyIneq {u v x : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (u + v) ^ (Real.logb 2 (1 + x)) ≤ u ^ (Real.logb 2 (1 + x)) + x * v ^ (Real.logb 2 (1 + x)) := by
  have apos : 0 < Real.logb 2 (1 + x) := Real.logb_pos (by norm_num) (by linarith)
  have ale : Real.logb 2 (1 + x) ≤ 1 := by
    calc Real.logb 2 (1+x) ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  have two : (2:ℝ) ^ (Real.logb 2 (1 + x)) = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  generalize Real.logb 2 (1 + x) = a at apos ale two ⊢
  have hu : 0 ≤ u := hv.trans huv
  have hU : 0 ≤ u ^ a := Real.rpow_nonneg hu a
  have hV : 0 ≤ v ^ a := Real.rpow_nonneg hv a
  have VU : v ^ a ≤ u ^ a := Real.rpow_le_rpow hv huv apos.le
  have hp : 1 ≤ a⁻¹ := (one_le_inv₀ apos).mpr ale
  have pne : a⁻¹ ≠ 0 := inv_ne_zero apos.ne'
  have uU : (u ^ a) ^ a⁻¹ = u := Real.rpow_rpow_inv hu apos.ne'
  have vV : (v ^ a) ^ a⁻¹ = v := Real.rpow_rpow_inv hv apos.ne'
  have mink := Real.Lp_add_le (s := Finset.univ) (f := ![u ^ a - v ^ a, 0]) (g := ![v ^ a, v ^ a]) hp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    sub_add_cancel, zero_add, abs_zero, Real.zero_rpow pne, add_zero, one_div, inv_inv,
    abs_of_nonneg hU, abs_of_nonneg hV, abs_of_nonneg (sub_nonneg.mpr VU), uU, vV] at mink
  have e1 : ((u ^ a - v ^ a) ^ a⁻¹) ^ a = u ^ a - v ^ a := Real.rpow_inv_rpow (sub_nonneg.mpr VU) apos.ne'
  have e2 : (v + v) ^ a = (1 + x) * v ^ a := by
    rw [← two_mul, Real.mul_rpow (by norm_num) hv, two]
  rw [e1, e2] at mink
  linarith

def mass {n : ℕ} (g : Finset (Fin n) → ℕ) (X : Finset (Fin n)) : ℕ := ∑ v ∈ X.powerset, g v

noncomputable def poly {n : ℕ} (g : Finset (Fin n) → ℕ) (X : Finset (Fin n)) (x : ℝ) : ℝ :=
  ∑ v ∈ X.powerset, (g v : ℝ) * x ^ v.card

def Her {n : ℕ} (g : Finset (Fin n) → ℕ) : Prop := ∀ A B, A ⊆ B → g B ≤ g A

theorem massIns {n : ℕ} {g : Finset (Fin n) → ℕ} {X : Finset (Fin n)} {j : Fin n} (hj : j ∉ X) :
    mass g (insert j X) = mass g X + mass (fun v => g (insert j v)) X :=
  Finset.sum_powerset_insert hj _

theorem polyIns {n : ℕ} {g : Finset (Fin n) → ℕ} {X : Finset (Fin n)} {j : Fin n} (hj : j ∉ X) (x : ℝ) :
    poly g (insert j X) x = poly g X x + x * poly (fun v => g (insert j v)) X x := by
  unfold poly
  rw [Finset.sum_powerset_insert hj, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_powerset.mp hv h)), pow_succ]
  ring

theorem herIns {n : ℕ} {g : Finset (Fin n) → ℕ} (hg : Her g) (j : Fin n) : Her (fun v => g (insert j v)) :=
  fun A B h => hg _ _ (Finset.insert_subset_insert j h)

theorem polyLower {n : ℕ} (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (X : Finset (Fin n)) :
    ∀ (g : Finset (Fin n) → ℕ), Her g →
    ((mass g X : ℕ) : ℝ) ^ (Real.logb 2 (1 + x)) ≤ poly g X x := by
  have apos : 0 < Real.logb 2 (1 + x) := Real.logb_pos (by norm_num) (by linarith)
  have ale : Real.logb 2 (1 + x) ≤ 1 := by
    calc Real.logb 2 (1+x) ≤ Real.logb 2 2 := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      _ = 1 := Real.logb_self_eq_one (by norm_num)
  induction X using Finset.induction_on with
  | empty =>
    intro g _
    simp only [mass, poly, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one]
    rcases Nat.eq_zero_or_pos (g ∅) with h | h
    · rw [h]; simp [Real.zero_rpow apos.ne']
    · exact Real.rpow_le_self_of_one_le (by exact_mod_cast h) ale
  | insert j X hj ih =>
    intro g hg
    rw [massIns hj, polyIns hj]
    have h1 := ih g hg
    have h2 := ih _ (herIns hg j)
    have le : mass (fun v => g (insert j v)) X ≤ mass g X :=
      Finset.sum_le_sum (fun v _ => hg _ _ (Finset.subset_insert j v))
    push_cast
    calc _ ≤ _ := keyIneq (Nat.cast_nonneg _) (by exact_mod_cast le) hx0 hx1
      _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 hx0.le)

theorem polyCont {n : ℕ} (g : Finset (Fin n) → ℕ) (X : Finset (Fin n)) : Continuous (poly g X) := by
  unfold poly
  exact continuous_finsetSum _ (fun v _ => continuous_const.mul (continuous_pow _))

theorem intPoly {n : ℕ} (g : Finset (Fin n) → ℕ) (X : Finset (Fin n)) :
    ∫ x in (0:ℝ)..1, poly g X x = ∑ v ∈ X.powerset, (g v : ℝ) / (v.card + 1) := by
  unfold poly
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro v _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
    ring
  · intro v _
    exact (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _

theorem intCube (k : ℕ) : ∫ x in (0:ℝ)..1, (1 + x) ^ k = ((2:ℝ) ^ (k+1) - 1) / (k + 1) := by
  rw [intervalIntegral.integral_comp_add_left (fun x => x ^ k) 1, integral_pow]
  norm_num

theorem cubeBelow {n : ℕ} (k : ℕ) (X : Finset (Fin n)) (g : Finset (Fin n) → ℕ) (hg : Her g)
    (hm : 2 ^ k ≤ mass g X) (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) : (1 + x) ^ k ≤ poly g X x := by
  have apos : 0 < Real.logb 2 (1 + x) := Real.logb_pos (by norm_num) (by linarith)
  have two : (2:ℝ) ^ (Real.logb 2 (1 + x)) = 1 + x := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  calc (1 + x) ^ k = ((2:ℝ) ^ k) ^ (Real.logb 2 (1 + x)) := by
        rw [← Real.rpow_pow_comm (by norm_num), two]
    _ ≤ ((mass g X : ℕ) : ℝ) ^ (Real.logb 2 (1 + x)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) apos.le
    _ ≤ poly g X x := polyLower x hx0 hx1 X g hg

theorem linkBound {n : ℕ} (k : ℕ) (X : Finset (Fin n)) (g : Finset (Fin n) → ℕ) (hg : Her g)
    (hm : 2 ^ k ≤ mass g X) :
    ((2:ℝ) ^ (k+1) - 1) / (k+1) ≤ ∑ v ∈ X.powerset, (g v : ℝ) / (v.card + 1) := by
  rw [← intPoly, ← intCube]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
    ((by fun_prop : Continuous (fun x : ℝ => (1 + x) ^ k)).intervalIntegrable _ _)
    ((polyCont g X).intervalIntegrable _ _)
  intro x hx
  exact cubeBelow k X g hg hm x hx.1 hx.2.le

theorem linkStrict {n : ℕ} (k : ℕ) (X : Finset (Fin n)) (g : Finset (Fin n) → ℕ) (hg : Her g)
    (hm : 2 ^ k ≤ mass g X) (hlt : ∃ c ∈ Set.Icc (0:ℝ) 1, (1 + c) ^ k < poly g X c) :
    ((2:ℝ) ^ (k+1) - 1) / (k+1) < ∑ v ∈ X.powerset, (g v : ℝ) / (v.card + 1) := by
  rw [← intPoly, ← intCube]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
    (by fun_prop) (polyCont g X).continuousOn _ hlt
  intro x hx
  exact cubeBelow k X g hg hm x hx.1 hx.2

theorem k4 (k : ℕ) : (k : ℝ) + 1 ≤ 4 ^ k := by
  have : k + 1 ≤ 4 ^ k := by
    induction k with
    | zero => simp
    | succ k ihk => rw [pow_succ]; nlinarith
  exact_mod_cast this

theorem powBound (k : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 + x) ^ k ≤ 1 + k * x + 4 ^ k * x ^ 2 := by
  induction k with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero, one_mul]; nlinarith [sq_nonneg x]
  | succ k ih =>
    have h4 := k4 k
    have hx2 : x ^ 2 * x ≤ x ^ 2 := by nlinarith [sq_nonneg x]
    have h4p : (0:ℝ) ≤ 4 ^ k := by positivity
    have hm := mul_le_mul_of_nonneg_right h4 (sq_nonneg x)
    have e4 : (4:ℝ) ^ (k+1) = 4 ^ k * 4 := pow_succ (4:ℝ) k
    calc (1 + x) ^ (k+1) = (1 + x) * (1 + x) ^ k := by ring
      _ ≤ (1 + x) * (1 + k * x + 4 ^ k * x ^ 2) := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = 1 + (k + 1) * x + (k + 4 ^ k) * x ^ 2 + 4 ^ k * (x ^ 2 * x) := by ring
      _ ≤ 1 + (k + 1) * x + (k + 4 ^ k) * x ^ 2 + 4 ^ k * x ^ 2 := by nlinarith
      _ ≤ 1 + ((k + 1 : ℕ) : ℝ) * x + 4 ^ (k+1) * x ^ 2 := by
        rw [e4]; push_cast; nlinarith

theorem polyFloor {n : ℕ} (g : Finset (Fin n) → ℕ) (X : Finset (Fin n)) (x : ℝ) (hx : 0 ≤ x) :
    (g ∅ : ℝ) + x * ((X.filter (fun j => 1 ≤ g {j})).card : ℝ) ≤ poly g X x := by
  have sub : insert ∅ ((X.filter (fun j => 1 ≤ g {j})).image (fun j => ({j} : Finset (Fin n)))) ⊆ X.powerset := by
    intro v hv
    rw [Finset.mem_insert, Finset.mem_image] at hv
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · exact Finset.empty_mem_powerset _
    · exact Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hj).1)
  have nm : (∅ : Finset (Fin n)) ∉ (X.filter (fun j => 1 ≤ g {j})).image (fun j => ({j} : Finset (Fin n))) := by
    simp
  unfold poly
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => by positivity))
  rw [Finset.sum_insert nm, Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  simp only [Finset.card_empty, pow_zero, mul_one, Finset.card_singleton, pow_one]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro j hj
  have h1 := (Finset.mem_filter.mp hj).2
  have h2 : (1:ℝ) ≤ g {j} := by exact_mod_cast h1
  push_cast
  nlinarith

theorem linkCube {n : ℕ} (k : ℕ) (X : Finset (Fin n)) (g : Finset (Fin n) → ℕ) (hg : Her g)
    (hm : 2 ^ k ≤ mass g X)
    (heq : ∑ v ∈ X.powerset, (g v : ℝ) / (v.card + 1) ≤ ((2:ℝ) ^ (k+1) - 1) / (k+1)) :
    ∃ B ⊆ X, B.card = k ∧ ∀ v ⊆ X, g v = if v ⊆ B then 1 else 0 := by
  have g0 : 1 ≤ g ∅ := by
    by_contra h0
    push Not at h0
    have : mass g X = 0 :=
      Finset.sum_eq_zero (fun v _ => by have := hg ∅ v (Finset.empty_subset v); omega)
    have := Nat.one_le_two_pow (n := k)
    omega
  by_cases big : 2 ≤ g ∅ ∨ k + 1 ≤ (X.filter (fun j => 1 ≤ g {j})).card
  · exfalso
    apply absurd heq
    push Not
    apply linkStrict k X g hg hm
    have hk := k4 k
    have h4 : (0:ℝ) < 4 ^ k + 1 := by positivity
    refine ⟨1 / (4 ^ k + 1), ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_le_one h4]; linarith
    have hx0 : (0:ℝ) < 1 / (4 ^ k + 1) := by positivity
    have hx1 : 1 / ((4:ℝ) ^ k + 1) ≤ 1 := by rw [div_le_one h4]; linarith
    have hx4 : (4:ℝ) ^ k * (1 / (4 ^ k + 1)) < 1 := by
      rw [mul_one_div, div_lt_one h4]; linarith
    have hkx : ((k:ℝ) + 1) * (1 / (4 ^ k + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one h4]; linarith
    generalize 1 / ((4:ℝ) ^ k + 1) = x0 at hx0 hx1 hx4 hkx ⊢
    have pb := powBound k x0 hx0.le hx1
    have fl := polyFloor g X x0 hx0.le
    have sq : (4:ℝ) ^ k * x0 ^ 2 < x0 := by nlinarith
    rcases big with h | h
    · have : (2:ℝ) ≤ g ∅ := by exact_mod_cast h
      have : (0:ℝ) ≤ x0 * ((X.filter (fun j => 1 ≤ g {j})).card : ℝ) := by positivity
      nlinarith
    · have : (k:ℝ) + 1 ≤ (X.filter (fun j => 1 ≤ g {j})).card := by exact_mod_cast h
      have : (1:ℝ) ≤ g ∅ := by exact_mod_cast g0
      nlinarith
  push Not at big
  obtain ⟨b1, bk⟩ := big
  set B := X.filter (fun j => 1 ≤ g {j}) with hB
  have le1 : ∀ v, g v ≤ 1 := fun v => (hg ∅ v (Finset.empty_subset v)).trans (by omega)
  have inB : ∀ v ⊆ X, 1 ≤ g v → v ⊆ B := by
    intro v hv h j hj
    exact Finset.mem_filter.mpr ⟨hv hj, h.trans (hg _ _ (Finset.singleton_subset_iff.mpr hj))⟩
  have BX : B ⊆ X := Finset.filter_subset _ _
  have msum : mass g X = ∑ v ∈ B.powerset, g v := by
    unfold mass
    symm
    apply Finset.sum_subset (Finset.powerset_mono.mpr BX)
    intro v hv hnot
    by_contra h0
    exact hnot (Finset.mem_powerset.mpr (inB v (Finset.mem_powerset.mp hv) (by omega)))
  have ub : ∑ v ∈ B.powerset, g v ≤ 2 ^ B.card := by
    rw [← Finset.card_powerset]
    exact (Finset.sum_le_sum (fun v _ => le1 v)).trans (by simp)
  have kB : k ≤ B.card := (Nat.pow_le_pow_iff_right (by norm_num)).mp (hm.trans (msum ▸ ub))
  have Bk : B.card = k := by omega
  have all1 : ∀ v ∈ B.powerset, g v = 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨v, hv, hne⟩ := hc
    have lt : ∑ w ∈ B.powerset, g w < ∑ w ∈ B.powerset, 1 :=
      Finset.sum_lt_sum (fun w _ => le1 w) ⟨v, hv, by have := le1 v; omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset] at lt
    rw [Bk] at lt
    omega
  refine ⟨B, BX, Bk, ?_⟩
  intro v hv
  split_ifs with h
  · exact all1 v (Finset.mem_powerset.mpr h)
  · by_contra h0
    exact h (inB v hv (by omega))

def deg {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  mass (fun v => c (insert i v)) (Finset.univ.erase i)

noncomputable def ell {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℝ :=
  ∑ v ∈ (Finset.univ.erase i).powerset, (c (insert i v) : ℝ) / (v.card + 1)

theorem sumIns {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    ∑ v ∈ (Finset.univ.erase i).powerset, f (insert i v) = ∑ u ∈ Finset.univ.filter (fun u => i ∈ u), f u := by
  have img : (Finset.univ.erase i).powerset.image (insert i) = Finset.univ.filter (fun u => i ∈ u) := by
    ext u
    simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, _, rfl⟩
      exact Finset.mem_insert_self i v
    · intro h
      refine ⟨u.erase i, ?_, Finset.insert_erase h⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  rw [← img, Finset.sum_image]
  intro v hv w hw h
  have hv' : i ∉ v := fun h' => by simpa using (Finset.mem_powerset.mp hv) h'
  have hw' : i ∉ w := fun h' => by simpa using (Finset.mem_powerset.mp hw) h'
  rw [← Finset.erase_insert hv', ← Finset.erase_insert hw']
  exact congrArg (fun s => Finset.erase s i) h

theorem ellEq {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) :
    ell c i = ∑ u ∈ Finset.univ.filter (fun u => i ∈ u), (c u : ℝ) / u.card := by
  unfold ell
  rw [← sumIns]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' : i ∉ v := fun h' => by simpa using (Finset.mem_powerset.mp hv) h'
  rw [Finset.card_insert_of_notMem hv']
  push_cast
  rfl

theorem sumSplit {n : ℕ} (c : Finset (Fin n) → ℕ) :
    (∑ u, (c u : ℝ)) = c ∅ + ∑ i, ell c i := by
  simp only [ellEq, Finset.sum_filter]
  rw [Finset.sum_comm]
  have inner : ∀ u : Finset (Fin n), (∑ i, if i ∈ u then (c u : ℝ) / u.card else 0) =
      if u = ∅ then 0 else (c u : ℝ) := by
    intro u
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    split_ifs with h
    · simp [h]
    · have : (u.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h))
      field_simp
  simp only [inner]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext u
  simp

theorem emptyPos {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (i : Fin n) (h : 1 ≤ deg c i) : 1 ≤ c ∅ := by
  by_contra h0
  push Not at h0
  have : deg c i = 0 := by
    unfold deg mass
    exact Finset.sum_eq_zero (fun v _ => by have := hc ∅ (insert i v) (Finset.empty_subset _); omega)
  omega

theorem mainBound {n : ℕ} (k : ℕ) (hn : 0 < n) (c : Finset (Fin n) → ℕ) (hc : Her c)
    (hd : ∀ i, 2 ^ k ≤ deg c i) :
    ((k:ℝ) + 1) + n * (2 ^ (k+1) - 1) ≤ ((k:ℝ) + 1) * ∑ u, (c u : ℝ) := by
  have e1 : (1:ℝ) ≤ c ∅ := by
    exact_mod_cast emptyPos c hc ⟨0, hn⟩ ((Nat.one_le_two_pow).trans (hd ⟨0, hn⟩))
  have each : ∀ i, ((2:ℝ) ^ (k+1) - 1) / (k+1) ≤ ell c i :=
    fun i => linkBound k _ _ (herIns hc i) (hd i)
  have tot : (n:ℝ) * (((2:ℝ) ^ (k+1) - 1) / (k+1)) ≤ ∑ i, ell c i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
    simpa using this
  rw [sumSplit]
  have kp : (0:ℝ) < k + 1 := by positivity
  have : (n:ℝ) * (((2:ℝ) ^ (k+1) - 1) / (k+1)) * (k+1) = n * (2 ^ (k+1) - 1) := by
    field_simp
  nlinarith

theorem mainEq {n : ℕ} (k : ℕ) (hn : 0 < n) (c : Finset (Fin n) → ℕ) (hc : Her c)
    (hd : ∀ i, 2 ^ k ≤ deg c i)
    (he : ((k:ℝ) + 1) * ∑ u, (c u : ℝ) ≤ ((k:ℝ) + 1) + n * (2 ^ (k+1) - 1)) :
    c ∅ = 1 ∧ ∀ i, ∃ B ⊆ Finset.univ.erase i, B.card = k ∧
      ∀ v ⊆ Finset.univ.erase i, c (insert i v) = if v ⊆ B then 1 else 0 := by
  have e1 : (1:ℝ) ≤ c ∅ := by
    exact_mod_cast emptyPos c hc ⟨0, hn⟩ ((Nat.one_le_two_pow).trans (hd ⟨0, hn⟩))
  have each : ∀ i, ((2:ℝ) ^ (k+1) - 1) / (k+1) ≤ ell c i :=
    fun i => linkBound k _ _ (herIns hc i) (hd i)
  have kp : (0:ℝ) < k + 1 := by positivity
  have mul : (n:ℝ) * (((2:ℝ) ^ (k+1) - 1) / (k+1)) * (k+1) = n * (2 ^ (k+1) - 1) := by
    field_simp
  rw [sumSplit] at he
  have tot : (n:ℝ) * (((2:ℝ) ^ (k+1) - 1) / (k+1)) ≤ ∑ i, ell c i := by
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => each i)
    simpa using this
  have up : ∑ i, ell c i + (c ∅ - 1) ≤ (n:ℝ) * (((2:ℝ) ^ (k+1) - 1) / (k+1)) := by
    nlinarith
  refine ⟨?_, ?_⟩
  · have : (c ∅ : ℝ) ≤ 1 := by linarith
    have : c ∅ ≤ 1 := by exact_mod_cast this
    have : 1 ≤ c ∅ := by exact_mod_cast e1
    omega
  · intro i
    apply linkCube k _ _ (herIns hc i) (hd i)
    by_contra hlt
    push Not at hlt
    have strict : ∑ j, ((2:ℝ) ^ (k+1) - 1) / (k+1) < ∑ j, ell c j :=
      Finset.sum_lt_sum (fun j _ => each j) ⟨i, Finset.mem_univ _, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at strict
    linarith

def comp {n : ℕ} (j : Fin n) (c : Finset (Fin n) → ℕ) (u : Finset (Fin n)) : ℕ :=
  if j ∈ u then min (c u) (c (u.erase j)) else max (c u) (c (insert j u))

def pm {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) : ℕ :=
  ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))

def pot {n : ℕ} (c : Finset (Fin n) → ℕ) : ℕ := ∑ u, c u * u.card

theorem pairSum {n : ℕ} {β : Type} [AddCommMonoid β] (f : Finset (Fin n) → β) (X : Finset (Fin n))
    (j : Fin n) (hj : j ∈ X) :
    ∑ u ∈ X.powerset, f u = ∑ v ∈ (X.erase j).powerset, (f v + f (insert j v)) := by
  conv_lhs => rw [← Finset.insert_erase hj]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase j X), Finset.sum_add_distrib]

theorem univSum {n : ℕ} {β : Type} [AddCommMonoid β] (f : Finset (Fin n) → β) (j : Fin n) :
    ∑ u, f u = ∑ v ∈ (Finset.univ.erase j).powerset, (f v + f (insert j v)) := by
  rw [← pairSum f Finset.univ j (Finset.mem_univ j), Finset.powerset_univ]

theorem notIn {n : ℕ} {X : Finset (Fin n)} {j : Fin n} {v : Finset (Fin n)}
    (hv : v ∈ (X.erase j).powerset) : j ∉ v := fun h => by
  simpa using (Finset.mem_powerset.mp hv) h

theorem compTotal {n : ℕ} (j : Fin n) (c : Finset (Fin n) → ℕ) : ∑ u, comp j c u = ∑ u, c u := by
  rw [univSum _ j, univSum _ j]
  apply Finset.sum_congr rfl
  intro v hv
  have hj := notIn hv
  simp only [comp, if_neg hj, Finset.mem_insert_self, if_true, Finset.erase_insert hj]
  omega

theorem compSame {n : ℕ} (j : Fin n) (c : Finset (Fin n) → ℕ) : pm (comp j c) j = pm c j := by
  unfold pm
  apply Finset.sum_congr rfl
  intro v hv
  have hj : j ∉ v := fun h => by simpa using (Finset.mem_powerset.mp hv) h
  simp only [comp, if_neg hj, Finset.mem_insert_self, if_true, Finset.erase_insert hj]
  omega

theorem compOther {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : Finset (Fin n) → ℕ) :
    pm c i ≤ pm (comp j c) i := by
  unfold pm
  have hjX : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [pairSum _ _ j hjX, pairSum _ _ j hjX]
  apply Finset.sum_le_sum
  intro v hv
  have hj := notIn hv
  have hi : i ∉ v := fun h => by
    have := (Finset.mem_powerset.mp hv) h
    simp at this
  have hj2 : j ∉ insert i v := by
    rw [Finset.mem_insert]; rintro (h | h)
    · exact hij h.symm
    · exact hj h
  have hi2 : j ∈ insert i (insert j v) := Finset.mem_insert_of_mem (Finset.mem_insert_self j v)
  have er : (insert i (insert j v)).erase j = insert i v := by
    rw [Finset.erase_insert_of_ne hij, Finset.erase_insert hj]
  have cm : insert j (insert i v) = insert i (insert j v) := Finset.insert_comm j i v
  simp only [comp, if_neg hj, if_neg hj2, Finset.mem_insert_self, if_true, if_pos hi2, er, cm,
    Finset.erase_insert hj]
  omega

theorem potStep {n : ℕ} (j : Fin n) (c : Finset (Fin n) → ℕ) (u : Finset (Fin n)) (hu : j ∉ u)
    (hlt : c u < c (insert j u)) : pot (comp j c) < pot c := by
  unfold pot
  rw [univSum _ j, univSum _ j]
  have term : ∀ v ∈ (Finset.univ.erase j).powerset,
      comp j c v * v.card + comp j c (insert j v) * (insert j v).card ≤
      c v * v.card + c (insert j v) * (insert j v).card := by
    intro v hv
    have hj := notIn hv
    simp only [comp, if_neg hj, Finset.mem_insert_self, if_true, Finset.erase_insert hj,
      Finset.card_insert_of_notMem hj]
    rcases le_total (c v) (c (insert j v)) with h | h
    · rw [max_eq_right h, min_eq_right h]; nlinarith
    · rw [max_eq_left h, min_eq_left h]
  apply Finset.sum_lt_sum term
  refine ⟨u, Finset.mem_powerset.mpr (fun x hx => Finset.mem_erase.mpr ⟨fun h => hu (h ▸ hx), Finset.mem_univ x⟩), ?_⟩
  simp only [comp, if_neg hu, Finset.mem_insert_self, if_true, Finset.erase_insert hu,
    Finset.card_insert_of_notMem hu, max_eq_right hlt.le, min_eq_right hlt.le]
  nlinarith

theorem herOf {n : ℕ} (c : Finset (Fin n) → ℕ) (h : ∀ j u, j ∉ u → c (insert j u) ≤ c u) : Her c := by
  have key : ∀ D : Finset (Fin n), ∀ A, Disjoint A D → c (A ∪ D) ≤ c A := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro A _; simp
    | insert j D hj ih =>
      intro A hA
      have hA' : Disjoint A D := Finset.disjoint_of_subset_right (Finset.subset_insert j D) hA
      have hjA : j ∉ A := fun h => Finset.disjoint_left.mp hA h (Finset.mem_insert_self j D)
      rw [Finset.union_insert]
      exact (h j _ (by rw [Finset.mem_union]; rintro (h | h) <;> contradiction)).trans (ih A hA')
  intro A B hAB
  have := key (B \ A) A Finset.disjoint_sdiff
  rwa [Finset.union_sdiff_of_subset hAB] at this

theorem compress {n : ℕ} : ∀ N (c : Finset (Fin n) → ℕ), pot c = N → ∃ c' : Finset (Fin n) → ℕ,
    Her c' ∧ ∑ u, c' u = ∑ u, c u ∧ ∀ i, pm c i ≤ pm c' i := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro c hN
    by_cases h : ∀ j u, j ∉ u → c (insert j u) ≤ c u
    · exact ⟨c, herOf c h, rfl, fun i => le_rfl⟩
    · push Not at h
      obtain ⟨j, u, hu, hlt⟩ := h
      obtain ⟨c', h1, h2, h3⟩ := ih _ (hN ▸ potStep j c u hu hlt) (comp j c) rfl
      refine ⟨c', h1, h2.trans (compTotal j c), fun i => ?_⟩
      refine le_trans ?_ (h3 i)
      by_cases hij : i = j
      · subst hij; exact (compSame i c).ge
      · exact compOther i j hij c

theorem pmHer {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (i : Fin n) : pm c i = deg c i := by
  unfold pm deg mass
  apply Finset.sum_congr rfl
  intro v _
  exact min_eq_right (hc _ _ (Finset.subset_insert i v))

theorem structureOf {n : ℕ} (k : ℕ) (c : Finset (Fin n) → ℕ) (h0 : c ∅ = 1)
    (hB : ∀ i, ∃ B ⊆ Finset.univ.erase i, B.card = k ∧
      ∀ v ⊆ Finset.univ.erase i, c (insert i v) = if v ⊆ B then 1 else 0) :
    ∃ blocks : Finset (Finset (Fin n)), (∀ A ∈ blocks, A.card = k + 1) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧ (∀ i, ∃ A ∈ blocks, i ∈ A) ∧
      ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 1) ∧ (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 0) := by
  choose B hBX hBk hBc using hB
  have iB : ∀ i, i ∉ B i := fun i h => by simpa using hBX i h
  have cardA : ∀ i, (insert i (B i)).card = k + 1 := fun i => by
    rw [Finset.card_insert_of_notMem (iB i), hBk]
  have cA : ∀ i u, i ∈ u → c u = if u ⊆ insert i (B i) then 1 else 0 := by
    intro i u hi
    have hv : u.erase i ⊆ Finset.univ.erase i := Finset.erase_subset_erase i (Finset.subset_univ u)
    have := hBc i (u.erase i) hv
    rw [Finset.insert_erase hi] at this
    rw [this]
    by_cases h : u ⊆ insert i (B i)
    · rw [if_pos h, if_pos (Finset.subset_insert_iff.mp h)]
    · rw [if_neg h, if_neg (fun h' => h (Finset.subset_insert_iff.mpr h'))]
  have selfA : ∀ i, c (insert i (B i)) = 1 := fun i => by
    rw [cA i _ (Finset.mem_insert_self _ _), if_pos (subset_refl _)]
  have same : ∀ i j, j ∈ insert i (B i) → insert i (B i) = insert j (B j) := by
    intro i j hj
    have h1 := cA j _ hj
    rw [selfA i] at h1
    have sub : insert i (B i) ⊆ insert j (B j) := by
      by_contra hs
      rw [if_neg hs] at h1
      exact absurd h1 (by norm_num)
    exact Finset.eq_of_subset_of_card_le sub (by rw [cardA, cardA])
  refine ⟨Finset.univ.image (fun i => insert i (B i)), ?_, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    exact cardA i
  · intro X hX Y hY hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hne ((same i x hxi).trans (same j x hxj).symm)
  · intro i
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), Finset.mem_insert_self _ _⟩
  · intro u
    by_cases hu : u = ∅
    · subst hu
      exact ⟨fun _ => h0, fun h => absurd (Or.inl rfl) h⟩
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hu
      constructor
      · rintro (h | ⟨X, hX, hsub⟩)
        · exact absurd h hu
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX
          have e := same j i (hsub hi)
          rw [e] at hsub
          rw [cA i u hi, if_pos hsub]
      · intro h
        rw [cA i u hi, if_neg]
        intro hs
        exact h (Or.inr ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hs⟩)

theorem weightFacts {n t : ℕ} (blocks : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ)
    (hcard : ∀ A ∈ blocks, A.card = t) (hdis : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (hcov : ∀ i, ∃ A ∈ blocks, i ∈ A)
    (hw : ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 1) ∧ (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 0)) :
    Her c ∧ (∀ i, 2 ^ (t-1) ≤ deg c i) ∧ ∑ u, c u = 1 + blocks.card * (2 ^ t - 1) ∧
      n = t * blocks.card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B hAB
    by_cases hB : (B = ∅ ∨ ∃ X ∈ blocks, B ⊆ X)
    · have hA : A = ∅ ∨ ∃ X ∈ blocks, A ⊆ X := by
        rcases hB with h | ⟨X, hX, h⟩
        · left; subst h; exact Finset.subset_empty.mp hAB
        · right; exact ⟨X, hX, hAB.trans h⟩
      rw [(hw B).1 hB, (hw A).1 hA]
    · rw [(hw B).2 hB]
      exact Nat.zero_le _
  · intro i
    obtain ⟨X, hX, hi⟩ := hcov i
    unfold deg mass
    calc 2 ^ (t-1) = ∑ v ∈ (X.erase i).powerset, 1 := by
          simp [Finset.card_erase_of_mem hi, hcard X hX]
      _ = ∑ v ∈ (X.erase i).powerset, c (insert i v) := by
          apply Finset.sum_congr rfl
          intro v hv
          exact ((hw _).1 (Or.inr ⟨X, hX, Finset.insert_subset hi
            ((Finset.mem_powerset.mp hv).trans (Finset.erase_subset i X))⟩)).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset
          (Finset.powerset_mono.mpr (Finset.erase_subset_erase i (Finset.subset_univ X)))
  · have ind : ∀ u, c u = if (u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) then 1 else 0 := fun u => by
      split_ifs with h
      · exact (hw u).1 h
      · exact (hw u).2 h
    simp_rw [ind]
    rw [Finset.sum_boole]
    have hset : Finset.univ.filter (fun u : Finset (Fin n) => u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) =
        insert ∅ (blocks.biUnion (fun B => B.powerset.erase ∅)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_biUnion,
        Finset.mem_erase, Finset.mem_powerset]
      constructor
      · rintro (h | ⟨B, hB, h⟩)
        · exact Or.inl h
        · by_cases hu : u = ∅
          · exact Or.inl hu
          · exact Or.inr ⟨B, hB, hu, h⟩
      · rintro (h | ⟨B, hB, _, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨B, hB, h⟩
    rw [hset, Finset.card_insert_of_notMem (by simp), Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun B hB => by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset B), Finset.card_powerset, hcard B hB])]
      simp only [Finset.sum_const, smul_eq_mul, Nat.cast_id]
      ring
    · intro X hX Y hY hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hvX hvY
      obtain ⟨hv0, hvX⟩ := Finset.mem_erase.mp hvX
      obtain ⟨_, hvY⟩ := Finset.mem_erase.mp hvY
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hv0
      exact Finset.disjoint_left.mp (hdis X hX Y hY hne) (Finset.mem_powerset.mp hvX hx)
        (Finset.mem_powerset.mp hvY hx)
  · have hu : (Finset.univ : Finset (Fin n)) = blocks.biUnion id := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, id, true_iff]
      exact hcov i
    have := congrArg Finset.card hu
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at this
    · exact this.trans ((Finset.sum_const_nat (fun B hB => hcard B hB)).trans (mul_comm _ _))
    · intro X hX Y hY hne
      exact hdis X hX Y hY hne

theorem rowsOf {n : ℕ} (G : Finset (Finset (Fin n))) : ∃ (m : ℕ) (row : Fin m → Finset (Fin n)),
    m = G.card ∧ ∀ u, (Finset.univ.filter (fun k => row k = u)).card = if u ∈ G then 1 else 0 := by
  refine ⟨G.card, fun k => (G.equivFin.symm k).1, rfl, ?_⟩
  intro u
  split_ifs with hu
  · rw [Finset.card_eq_one]
    refine ⟨G.equivFin ⟨u, hu⟩, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rw [← Equiv.symm_apply_eq]
      exact Subtype.ext h
    · rintro rfl
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _ h
    exact hu (h ▸ (G.equivFin.symm k).2)

theorem partOf {n t : ℕ} (ht : 0 < t) (hdvd : t ∣ n) : ∃ blocks : Finset (Finset (Fin n)),
    (∀ A ∈ blocks, A.card = t) ∧ (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ i, ∃ A ∈ blocks, i ∈ A) := by
  obtain ⟨q, rfl⟩ := hdvd
  let blk := fun i : Fin (t * q) => Finset.univ.filter (fun j : Fin (t * q) => j.val / t = i.val / t)
  refine ⟨Finset.univ.image blk, ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    have hi : i.val / t < q := (Nat.div_lt_iff_lt_mul ht).mpr (lt_of_lt_of_eq i.isLt (mul_comm t q))
    have bnd : ∀ r < t, i.val / t * t + r < t * q := by
      intro r hr
      have : (i.val / t + 1) * t ≤ q * t := Nat.mul_le_mul_right t hi
      nlinarith
    have img : blk i = (Finset.univ : Finset (Fin t)).image
        (fun r => (⟨i.val / t * t + r.val, bnd r.val r.isLt⟩ : Fin (t * q))) := by
      ext j
      simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨⟨j.val % t, Nat.mod_lt _ ht⟩, ?_⟩
        apply Fin.ext
        simp only
        rw [← h]
        exact Nat.div_add_mod' j.val t
      · rintro ⟨r, rfl⟩
        simp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt r.isLt, zero_add]
    rw [img, Finset.card_image_of_injective]
    · simp
    · intro a b h
      have := congrArg Fin.val h
      simp only at this
      exact Fin.ext (by omega)
  · intro X hX Y hY hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hY
    rw [Finset.disjoint_left]
    intro x hxi hxj
    apply hne
    ext y
    simp only [blk, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj ⊢
    rw [← hxi, hxj]
  · intro i
    exact ⟨blk i, Finset.mem_image_of_mem _ (Finset.mem_univ i), by simp [blk]⟩

theorem decMem {n : ℕ} (i : Fin n) (x : Finset (Fin n)) :
    @decide (i ∈ x) (Classical.propDecidable (i ∈ x)) = decide (i ∈ x) :=
  decide_eq_decide.mpr Iff.rfl

noncomputable def Lst {n : ℕ} (S : Finset (Fin n)) : List (Finset (Fin n) → Bool) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
  let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
  let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
  (raw ∪ S.image neg).toList

def Circ {n : ℕ} (S : Finset (Fin n)) (p : ℕ) (Z : Finset (Finset (Fin n))) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lst S).length C ∧
    C.output < (Lst S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lst S).length + C.size,
      ∀ u ∈ Z, (C.wires ((Lst S).map (fun g => g u))).getD j false = !(@decide (i ∈ u) (Classical.propDecidable _))

def CircK {n m : ℕ} (row : Fin m → Finset (Fin n)) (S : Finset (Fin n)) (p : ℕ) (lost : Finset (Fin m)) : Prop :=
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack (Lst S).length C ∧
    C.output < (Lst S).length + C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < (Lst S).length + C.size,
      ∀ k : Fin m, k ∉ lost → (C.wires ((Lst S).map (fun g => g (row k)))).getD j false = !(@decide (i ∈ row k) (Classical.propDecidable _))

theorem circK {n m : ℕ} (row : Fin m → Finset (Fin n)) (S : Finset (Fin n)) (p : ℕ) (lost : Finset (Fin m)) :
    CircK row S p lost ↔ Circ S p ((Finset.univ.filter (fun k => k ∉ lost)).image row) := by
  constructor
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
    obtain ⟨j, hj, hv⟩ := h5 i
    refine ⟨j, hj, fun u hu => ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    exact hv k (Finset.mem_filter.mp hk).2
  · rintro ⟨C, h1, h2, h3, h4, h5⟩
    refine ⟨C, h1, h2, h3, h4, fun i => ?_⟩
    obtain ⟨j, hj, hv⟩ := h5 i
    exact ⟨j, hj, fun k hk => hv (row k) (Finset.mem_image_of_mem row (by simpa using hk))⟩

theorem posFiber {n m : ℕ} (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card) (u : Finset (Fin n)) :
    0 < c u ↔ ∃ k, row k = u := by
  rw [hc, Finset.card_pos]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩

theorem fiberSum {n m : ℕ} (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card) (T : Finset (Finset (Fin n))) :
    (Finset.univ.filter (fun k => row k ∈ T)).card = ∑ u ∈ T, c u := by
  rw [Finset.card_eq_sum_card_fiberwise (f := row) (t := T)]
  · apply Finset.sum_congr rfl
    intro u hu
    rw [hc]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h ▸ hu, h⟩
  · intro k hk
    exact (Finset.mem_filter.mp hk).2

theorem totalSum {n m : ℕ} (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card) : ∑ u, c u = m := by
  have := fiberSum row c hc Finset.univ
  rw [Finset.filter_true_of_mem (fun k _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  exact this.symm

theorem pmEq {n : ℕ} (c : Finset (Fin n) → ℕ) (j : Fin n) :
    ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)),
      min (c u) (c (u ∪ {j})) = pm c j := by
  have e : ∀ u : Finset (Fin n), u ∪ {j} = insert j u := fun u => by
    rw [Finset.union_comm, ← Finset.insert_eq]
  unfold pm
  symm
  rw [← Finset.sum_subset (s₁ := (Finset.univ.filter (fun u => 0 < c u)).filter
      (fun u => Disjoint u {j} ∧ u ∪ {j} ∈ Finset.univ.filter (fun u => 0 < c u)))]
  · apply Finset.sum_congr rfl
    intro u _
    rw [e]
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hu
    apply Finset.mem_powerset.mpr
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hu.2.1 (h ▸ hx), Finset.mem_univ x⟩
  · intro u hu hnot
    have hj : j ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right, e,
      not_and] at hnot
    by_cases h0 : 0 < c u
    · have := hnot h0 hj
      have : c (insert j u) = 0 := by omega
      rw [this, Nat.min_zero]
    · have : c u = 0 := by omega
      rw [this, Nat.zero_min]

theorem gapLower {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) (P : Finset (Fin n) → Prop) {_ : DecidablePred P}
    (hP : ∀ u, i ∉ u → P u ∨ P (insert i u)) :
    pm c i ≤ ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u := by
  have hA : ∑ u ∈ (Finset.univ.filter (fun u => 0 < c u)).filter P, c u =
      ∑ u ∈ Finset.univ.filter P, c u := by
    apply Finset.sum_subset
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.2
    · intro u hu hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hu hnot
      by_contra h0
      exact hnot (Nat.pos_of_ne_zero h0) hu
  rw [hA]
  unfold pm
  let pick := fun u : Finset (Fin n) => if P u then u else insert i u
  have le1 : ∀ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u)) ≤ c (pick u) := by
    intro u _
    simp only [pick]
    split_ifs
    · exact min_le_left _ _
    · exact min_le_right _ _
  have inj : Set.InjOn pick ((Finset.univ.erase i).powerset : Set (Finset (Fin n))) := by
    intro u hu v hv h
    have hu' : i ∉ u := notIn hu
    have hv' : i ∉ v := notIn hv
    simp only [pick] at h
    split_ifs at h with h1 h2 h2
    · exact h
    · exact absurd (h ▸ Finset.mem_insert_self i v) hu'
    · exact absurd (h.symm ▸ Finset.mem_insert_self i u) hv'
    · rw [← Finset.erase_insert hu', h, Finset.erase_insert hv']
  have sub : (Finset.univ.erase i).powerset.image pick ⊆ Finset.univ.filter P := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
    have hu' : i ∉ u := notIn hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pick]
    split_ifs with h
    · exact h
    · exact (hP u hu').resolve_left h
  calc ∑ u ∈ (Finset.univ.erase i).powerset, min (c u) (c (insert i u))
      ≤ ∑ u ∈ (Finset.univ.erase i).powerset, c (pick u) := Finset.sum_le_sum le1
    _ = ∑ w ∈ (Finset.univ.erase i).powerset.image pick, c w := (Finset.sum_image inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset sub

theorem transfer {n m : ℕ} (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card) (D : ℕ) (hD : 1 ≤ D)
    (Q : Finset (Finset (Fin n)) → Prop) :
    (∀ lost : Finset (Fin m), lost.card < D → Q ((Finset.univ.filter (fun k => k ∉ lost)).image row)) ↔
    (∀ lf : Finset (Fin n) → ℕ, (Finset.univ.filter (fun u => 0 < c u)).sum lf ≤ D - 1 →
      Q ((Finset.univ.filter (fun u => 0 < c u)).filter (fun u => lf u < c u))) := by
  constructor
  · intro h lf hsum
    let T := (Finset.univ.filter (fun u => 0 < c u)).filter (fun u => c u ≤ lf u)
    let lost := Finset.univ.filter (fun k => row k ∈ T)
    have hcard : lost.card ≤ (Finset.univ.filter (fun u => 0 < c u)).sum lf := by
      rw [fiberSum row c hc T]
      calc ∑ u ∈ T, c u ≤ ∑ u ∈ T, lf u := Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have himg : (Finset.univ.filter (fun k => k ∉ lost)).image row =
        (Finset.univ.filter (fun u => 0 < c u)).filter (fun u => lf u < c u) := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, lost, T]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hp : 0 < c (row k) := (posFiber row c hc (row k)).mpr ⟨k, rfl⟩
        exact ⟨hp, by by_contra hl; exact hk ⟨hp, by omega⟩⟩
      · rintro ⟨hp, hl⟩
        obtain ⟨k, rfl⟩ := (posFiber row c hc u).mp hp
        exact ⟨k, fun h' => by omega, rfl⟩
    have := h lost (by omega)
    rwa [himg] at this
  · intro h lost hcard
    let lf := fun u : Finset (Fin n) => if (∃ k, k ∉ lost ∧ row k = u) then 0 else c u
    let T := (Finset.univ.filter (fun u => 0 < c u)).filter (fun u => ¬ ∃ k, k ∉ lost ∧ row k = u)
    have hsum : (Finset.univ.filter (fun u => 0 < c u)).sum lf ≤ lost.card := by
      have e : (Finset.univ.filter (fun u => 0 < c u)).sum lf = ∑ u ∈ T, c u := by
        simp only [lf, T]
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      rw [e, ← fiberSum row c hc T]
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hk
      by_contra hn
      exact hk.2 ⟨k, hn, rfl⟩
    have himg : (Finset.univ.filter (fun u => 0 < c u)).filter (fun u => lf u < c u) =
        (Finset.univ.filter (fun k => k ∉ lost)).image row := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, lf]
      constructor
      · rintro ⟨hp, hl⟩
        by_contra hn
        rw [if_neg (by rintro ⟨k, hk, e⟩; exact hn ⟨k, hk, e⟩)] at hl
        omega
      · rintro ⟨k, hk, rfl⟩
        have hp : 0 < c (row k) := (posFiber row c hc (row k)).mpr ⟨k, rfl⟩
        rw [if_pos ⟨k, hk, rfl⟩]
        exact ⟨hp, hp⟩
    have := h lf (by omega)
    rwa [himg] at this

theorem keepsIff (n t m : ℕ) (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card) :
    (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : Finset (Fin n)) (p : Nat),
      let bit := fun (i : Fin n) (x : Finset (Fin n)) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : Finset (Fin n)) => !(bit i x)
      let raw : Finset (Finset (Fin n) → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ) ↔ ∀ i, 2^(t-1) ≤ pm c i := by
  have D1 : 1 ≤ 2^(t-1) := Nat.one_le_two_pow
  have hb : ∀ S : Finset (Fin n), ((({fun _ => false, fun _ => true} : Finset (Finset (Fin n) → Bool)) ∪
      Finset.univ.image (fun i u => decide (i ∈ u)) ∪ S.image (fun i u => decide (i ∉ u))).toList) = Lst S := by
    intro S
    simp only [Lst]
    congr 1
    ext f
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, decMem, decide_not]
  have crit := PEqualNP.GraphSampleDistance.criterion n n ∅ id Function.surjective_id (by simp)
    (by intro V; simp) (Finset.univ.filter (fun u => 0 < c u)) c (2^(t-1) - 1)
    (fun u hu => (Finset.mem_filter.mp hu).2)
  dsimp only at crit
  have hblk : ∀ j : Fin n, Finset.univ.filter (fun i : Fin n => id i = j) = {j} := fun j => by
    ext; simp
  simp only [hblk] at crit
  refine Iff.trans (b := ∀ lost : Finset (Fin m), lost.card < 2^(t-1) → ∀ S p,
    CircK row S p lost ↔ S = Finset.univ) Iff.rfl ?_
  refine Iff.trans (forall_congr' fun lost => imp_congr_right fun _ => forall_congr' fun S =>
    forall_congr' fun p => iff_congr (circK row S p lost) Iff.rfl) ?_
  refine Iff.trans (transfer row c hc _ D1 (fun Z => ∀ S p, Circ S p Z ↔ S = Finset.univ)) ?_
  refine Iff.trans ?_ (Iff.trans crit ?_)
  · refine forall_congr' fun lf => imp_congr_right fun _ => forall_congr' fun S =>
      forall_congr' fun p => iff_congr ?_ ?_
    · unfold Circ
      simp only [Finset.image_empty, Finset.union_empty, decMem]
      rw [hb S]
      simp only [Finset.image_image, Function.comp_def, Finset.forall_mem_image, Finset.mem_univ,
        forall_const, true_implies]
    · constructor
      · rintro rfl
        exact ⟨fun j => ⟨j, Finset.mem_univ _, rfl⟩, by simp⟩
      · rintro ⟨h, -⟩
        apply Finset.eq_univ_of_forall
        intro j
        obtain ⟨i, hi, rfl⟩ := h j
        exact hi
  · constructor
    · intro h i
      have := h.1 i
      rw [pmEq] at this
      omega
    · intro h
      refine ⟨fun j => by rw [pmEq]; have := h j; omega, ?_, ?_⟩
      · intro f hf g hg hne
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and] at hf hg
        obtain ⟨i, rfl⟩ := hf
        obtain ⟨j, rfl⟩ := hg
        have hij : i ≠ j := fun e => hne (e ▸ rfl)
        refine lt_of_lt_of_le ?_ (gapLower c i _ ?_)
        · have := h i
          omega
        · intro u hu
          by_cases hj : j ∈ u
          · left
            simp [hu, hj]
          · right
            simp [hj, Ne.symm hij]
      · intro f hf g hg
        simp only [Finset.image_empty, Finset.union_empty, Finset.mem_image, Finset.mem_univ,
          true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hf hg
        obtain ⟨i, rfl⟩ := hf
        refine lt_of_lt_of_le ?_ (gapLower c i _ ?_)
        · have := h i
          omega
        · intro u hu
          rcases hg with (rfl | rfl) | ⟨j, rfl⟩
          · left
            simp [hu]
          · right
            simp
          · by_cases hj : j ∈ u
            · right
              simp [hj]
            · left
              simp [hu, hj]

theorem boundNat {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (c : Finset (Fin n) → ℕ)
    (h : ∀ i, 2 ^ (t-1) ≤ pm c i) : t + n * (2 ^ t - 1) ≤ t * ∑ u, c u := by
  obtain ⟨c', her, hsum, hpm⟩ := compress _ c rfl
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hd : ∀ i, 2 ^ k ≤ deg c' i := fun i => by
    rw [← pmHer c' her i]; have := (h i).trans (hpm i); simpa using this
  have := mainBound k hn c' her hd
  rw [← hsum]
  have h2 : 1 ≤ 2 ^ (k+1) := Nat.one_le_two_pow
  have : (((k + 1 + n * (2 ^ (k+1) - 1) : ℕ)) : ℝ) ≤ (((k + 1) * ∑ u, c' u : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub h2]
    exact this
  exact_mod_cast this

theorem eqStruct {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (c : Finset (Fin n) → ℕ) (her : Her c)
    (h : ∀ i, 2 ^ (t-1) ≤ deg c i) (he : t * ∑ u, c u = t + n * (2 ^ t - 1)) :
    ∃ blocks : Finset (Finset (Fin n)), (∀ A ∈ blocks, A.card = t) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧ (∀ i, ∃ A ∈ blocks, i ∈ A) ∧
      ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 1) ∧ (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hd : ∀ i, 2 ^ k ≤ deg c i := fun i => by simpa using h i
  have h2 : 1 ≤ 2 ^ (k+1) := Nat.one_le_two_pow
  have hr : ((k:ℝ) + 1) * ∑ u, (c u : ℝ) ≤ ((k:ℝ) + 1) + n * (2 ^ (k+1) - 1) := by
    have : ((((k + 1) * ∑ u, c u : ℕ)) : ℝ) = (((k + 1 + n * (2 ^ (k+1) - 1) : ℕ)) : ℝ) := by
      rw [he]
    push_cast [Nat.cast_sub h2] at this
    exact this.le
  obtain ⟨h0, hB⟩ := mainEq k hn c her hd hr
  exact structureOf k c h0 hB

theorem eqDvd {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (c : Finset (Fin n) → ℕ)
    (h : ∀ i, 2 ^ (t-1) ≤ pm c i) (he : t * ∑ u, c u = t + n * (2 ^ t - 1)) : t ∣ n := by
  obtain ⟨c', her, hsum, hpm⟩ := compress _ c rfl
  have hd : ∀ i, 2 ^ (t-1) ≤ deg c' i := fun i => by
    rw [← pmHer c' her i]; exact (h i).trans (hpm i)
  obtain ⟨blocks, hcard, hdis, hcov, hw⟩ := eqStruct hn ht c' her hd (by rw [hsum]; exact he)
  obtain ⟨-, -, -, hnb⟩ := weightFacts blocks c' hcard hdis hcov hw
  exact ⟨blocks.card, hnb⟩

theorem fromBlocks {n t m : ℕ} (row : Fin m → Finset (Fin n)) (c : Finset (Fin n) → ℕ)
    (hc : ∀ u, c u = (Finset.univ.filter (fun k => row k = u)).card)
    (blocks : Finset (Finset (Fin n)))
    (hcard : ∀ A ∈ blocks, A.card = t) (hdis : ∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B)
    (hcov : ∀ i, ∃ A ∈ blocks, i ∈ A)
    (hw : ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 1) ∧ (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) → c u = 0)) :
    (∀ i, 2 ^ (t-1) ≤ pm c i) ∧ t * m = t + n * (2 ^ t - 1) := by
  obtain ⟨her, hd, hsum, hnb⟩ := weightFacts blocks c hcard hdis hcov hw
  refine ⟨fun i => by rw [pmHer c her i]; exact hd i, ?_⟩
  rw [← totalSum row c hc, hsum]
  have e : n * (2 ^ t - 1) = t * blocks.card * (2 ^ t - 1) := by rw [← hnb]
  rw [e]
  ring

noncomputable section

def dd {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : ℕ := (E.filter (fun A => i ∈ A)).card

def nb {n : ℕ} (E : Finset (Finset (Fin n))) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => j ≠ i ∧ ({i, j} : Finset (Fin n)) ∈ E)

structure Cx {n : ℕ} (E F : Finset (Finset (Fin n))) : Prop where
  e2 : ∀ A ∈ E, A.card = 2
  f3 : ∀ T ∈ F, T.card = 3
  fe : ∀ T ∈ F, ∀ A ⊆ T, A.card = 2 → A ∈ E
  dg : ∀ i, 3 ≤ dd E i + dd F i

def tight {n : ℕ} (E F : Finset (Finset (Fin n))) (i : Fin n) : Prop := dd E i = 2 ∧ dd F i = 1

def Bk {n : ℕ} (E F : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  F.filter (fun T => ∀ j ∈ T, tight E F j)

def Cv {n : ℕ} (E F : Finset (Finset (Fin n))) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ B ∈ Bk E F, i ∉ B)

section
variable {n : ℕ} {E F : Finset (Finset (Fin n))}

theorem mem_nb {i j : Fin n} : j ∈ nb E i ↔ j ≠ i ∧ ({i, j} : Finset (Fin n)) ∈ E := by
  simp [nb]

theorem nb_symm {i j : Fin n} (h : j ∈ nb E i) : i ∈ nb E j := by
  rw [mem_nb] at h ⊢
  exact ⟨Ne.symm h.1, by rw [Finset.pair_comm]; exact h.2⟩

theorem nb_card (hx : Cx E F) (i : Fin n) : (nb E i).card = dd E i := by
  have hinj : Set.InjOn (fun j => ({i, j} : Finset (Fin n))) (nb E i : Set (Fin n)) := by
    intro j hj k hk h
    simp only [Finset.mem_coe, mem_nb] at hj hk
    have : j ∈ ({i, k} : Finset (Fin n)) := by
      have h' : ({i, j} : Finset (Fin n)) = {i, k} := h
      rw [← h']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h1 | h1
    · exact absurd h1 hj.1
    · exact h1
  rw [← Finset.card_image_of_injOn hinj]
  unfold dd
  congr 1
  ext A
  simp only [Finset.mem_image, Finset.mem_filter, mem_nb]
  constructor
  · rintro ⟨j, ⟨_, hj⟩, rfl⟩
    exact ⟨hj, Finset.mem_insert_self _ _⟩
  · rintro ⟨hA, hiA⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hx.e2 A hA)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiA
    rcases hiA with rfl | rfl
    · exact ⟨y, ⟨Ne.symm hxy, hA⟩, rfl⟩
    · exact ⟨x, ⟨hxy, by rwa [Finset.pair_comm]⟩, Finset.pair_comm _ _⟩

theorem pairE (hx : Cx E F) {T : Finset (Fin n)} (hT : T ∈ F) {i j : Fin n} (hi : i ∈ T) (hj : j ∈ T)
    (hij : i ≠ j) : ({i, j} : Finset (Fin n)) ∈ E := by
  apply hx.fe T hT _ _ (Finset.card_pair hij)
  intro x hx'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl <;> assumption

theorem erase_sub_nb (hx : Cx E F) {T : Finset (Fin n)} (hT : T ∈ F) {i : Fin n} (hi : i ∈ T) :
    T.erase i ⊆ nb E i := by
  intro j hj
  rw [Finset.mem_erase] at hj
  rw [mem_nb]
  exact ⟨hj.1, pairE hx hT hi hj.2 (Ne.symm hj.1)⟩

theorem erase_card (hx : Cx E F) {T : Finset (Fin n)} (hT : T ∈ F) {i : Fin n} (hi : i ∈ T) :
    (T.erase i).card = 2 := by
  rw [Finset.card_erase_of_mem hi, hx.f3 T hT]

theorem tight_face (hx : Cx E F) {i : Fin n} (ht : tight E F i) :
    ∃ T ∈ F, i ∈ T ∧ (∀ T' ∈ F, i ∈ T' → T' = T) ∧ nb E i = T.erase i := by
  have h1 : (F.filter (fun A => i ∈ A)).card = 1 := ht.2
  obtain ⟨T, hT⟩ := Finset.card_eq_one.mp h1
  have hTm : T ∈ F.filter (fun A => i ∈ A) := hT ▸ Finset.mem_singleton_self T
  rw [Finset.mem_filter] at hTm
  refine ⟨T, hTm.1, hTm.2, fun T' hT' hiT' => ?_, ?_⟩
  · have : T' ∈ F.filter (fun A => i ∈ A) := Finset.mem_filter.mpr ⟨hT', hiT'⟩
    rw [hT] at this
    exact Finset.mem_singleton.mp this
  · symm
    apply Finset.eq_of_subset_of_card_le (erase_sub_nb hx hTm.1 hTm.2)
    rw [nb_card hx, ht.1, erase_card hx hTm.1 hTm.2]

theorem union_card4 (hx : Cx E F) {T T' : Finset (Fin n)} (hT : T ∈ F) (hT' : T' ∈ F) (hne : T ≠ T') :
    4 ≤ (T ∪ T').card := by
  by_contra h
  push Not at h
  have a := Finset.card_le_card (Finset.subset_union_left (s₁ := T) (s₂ := T'))
  have b := Finset.card_le_card (Finset.subset_union_right (s₁ := T) (s₂ := T'))
  rw [hx.f3 T hT] at a
  rw [hx.f3 T' hT'] at b
  have e1 : T = T ∪ T' := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by rw [hx.f3 T hT]; omega)
  have e2 : T' = T ∪ T' := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by rw [hx.f3 T' hT']; omega)
  exact hne (e1.trans e2.symm)

theorem two_faces_nb (hx : Cx E F) {T T' : Finset (Fin n)} (hT : T ∈ F) (hT' : T' ∈ F) (hne : T ≠ T')
    {i : Fin n} (hi : i ∈ T) (hi' : i ∈ T') : (T ∪ T').card - 1 ≤ dd E i := by
  have hsub : (T ∪ T').erase i ⊆ nb E i := by
    intro j hj
    rw [Finset.mem_erase, Finset.mem_union] at hj
    rcases hj with ⟨hji, hj | hj⟩
    · exact erase_sub_nb hx hT hi (Finset.mem_erase.mpr ⟨hji, hj⟩)
    · exact erase_sub_nb hx hT' hi' (Finset.mem_erase.mpr ⟨hji, hj⟩)
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_union_left _ hi), nb_card hx] at this
  exact this

theorem bad_dd (hx : Cx E F) {b : Fin n} (hb : ¬ tight E F b) : 3 ≤ dd E b := by
  by_cases h0 : dd F b = 0
  · have := hx.dg b; omega
  · have hpos : 0 < (F.filter (fun A => b ∈ A)).card := by
      have : dd F b ≠ 0 := h0
      unfold dd at this; omega
    obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hT
    have h2 : 2 ≤ dd E b := by
      have := Finset.card_le_card (erase_sub_nb hx hT.1 hT.2)
      rw [erase_card hx hT.1 hT.2, nb_card hx] at this
      exact this
    by_contra h3
    have hd2 : dd E b = 2 := by omega
    have hs : 1 < (F.filter (fun A => b ∈ A)).card := by
      have : dd F b ≠ 1 := fun h => hb ⟨hd2, h⟩
      unfold dd at this h0; omega
    obtain ⟨T1, h1, T2, h2', hne⟩ := Finset.one_lt_card.mp hs
    rw [Finset.mem_filter] at h1 h2'
    have := two_faces_nb hx h1.1 h2'.1 hne h1.2 h2'.2
    have := union_card4 hx h1.1 h2'.1 hne
    omega

theorem bk_sub : Bk E F ⊆ F := Finset.filter_subset _ _

theorem bk_vertex (hx : Cx E F) {B : Finset (Fin n)} (hB : B ∈ Bk E F) {j : Fin n} (hj : j ∈ B) :
    (∀ T ∈ F, j ∈ T → T = B) ∧ nb E j = B.erase j := by
  have hB' := hB
  rw [Bk, Finset.mem_filter] at hB'
  obtain ⟨T, _, _, huniq, hnb⟩ := tight_face hx (hB'.2 j hj)
  have : B = T := huniq B hB'.1 hj
  subst this
  exact ⟨huniq, hnb⟩

theorem bk_disj (hx : Cx E F) {B B' : Finset (Fin n)} (hB : B ∈ Bk E F) (hB' : B' ∈ Bk E F)
    (hne : B ≠ B') : Disjoint B B' := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact hne ((bk_vertex hx hB' hj').1 B (bk_sub hB) hj)

theorem nb_bk (hx : Cx E F) {B : Finset (Fin n)} (hB : B ∈ Bk E F) {j k : Fin n} (hj : j ∈ B)
    (hk : k ∈ nb E j) : k ∈ B := by
  rw [(bk_vertex hx hB hj).2] at hk
  exact Finset.mem_of_mem_erase hk

theorem mem_cv {i : Fin n} : i ∈ Cv E F ↔ ∀ B ∈ Bk E F, i ∉ B := by
  simp [Cv]

theorem nb_cv (hx : Cx E F) {i k : Fin n} (hi : i ∈ Cv E F) (hk : k ∈ nb E i) : k ∈ Cv E F := by
  rw [mem_cv] at hi ⊢
  intro B hB hkB
  exact hi B hB (nb_bk hx hB hkB (nb_symm hk))

theorem face_cv (hx : Cx E F) {T : Finset (Fin n)} (hT : T ∈ F) {i : Fin n} (hi : i ∈ T)
    (hiC : i ∈ Cv E F) : T ⊆ Cv E F ∧ T ∉ Bk E F := by
  refine ⟨fun j hj => ?_, fun hB => (mem_cv.mp hiC) T hB hi⟩
  by_cases hji : j = i
  · exact hji ▸ hiC
  · exact nb_cv hx hiC (erase_sub_nb hx hT hi (Finset.mem_erase.mpr ⟨hji, hj⟩))

theorem univ_split (E F : Finset (Finset (Fin n))) :
    (Finset.univ : Finset (Fin n)) = Cv E F ∪ (Bk E F).biUnion id := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, id, true_iff, mem_cv]
  by_cases h : ∀ B ∈ Bk E F, i ∉ B
  · exact Or.inl h
  · push Not at h
    exact Or.inr h

theorem split_disj : Disjoint (Cv E F) ((Bk E F).biUnion id) := by
  rw [Finset.disjoint_left]
  intro i hi hb
  obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hb
  exact (mem_cv.mp hi) B hB hiB

theorem bu_card (hx : Cx E F) : ((Bk E F).biUnion id).card = 3 * (Bk E F).card := by
  rw [Finset.card_biUnion]
  · simp only [id]
    rw [Finset.sum_const_nat (fun B hB => hx.f3 B (bk_sub hB))]
    ring
  · intro X hX Y hY hne
    exact bk_disj hx hX hY hne

theorem cv_card (hx : Cx E F) : (Cv E F).card + 3 * (Bk E F).card = n := by
  have h := congrArg Finset.card (univ_split E F)
  rw [Finset.card_union_of_disjoint split_disj, Finset.card_univ, Fintype.card_fin, bu_card hx] at h
  omega

theorem hand (E : Finset (Finset (Fin n))) : ∑ i, dd E i = ∑ A ∈ E, A.card := by
  unfold dd
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  rw [← Finset.card_filter]
  congr 1
  ext
  simp

def yv (E F : Finset (Finset (Fin n))) (i : Fin n) : ℕ := 3 * dd E i + 2 * dd F i

theorem yv_sum (hx : Cx E F) : ∑ i, yv E F i = 6 * (E.card + F.card) := by
  unfold yv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hand, hand,
    Finset.sum_const_nat (fun A hA => hx.e2 A hA), Finset.sum_const_nat (fun A hA => hx.f3 A hA)]
  ring

theorem yv_split (hx : Cx E F) :
    ∑ i, yv E F i = ∑ i ∈ Cv E F, yv E F i + 24 * (Bk E F).card := by
  rw [univ_split E F, Finset.sum_union split_disj]
  congr 1
  have : ∀ i ∈ (Bk E F).biUnion id, yv E F i = 8 := by
    intro i hi
    obtain ⟨B, hB, hiB⟩ := Finset.mem_biUnion.mp hi
    have ht := ((Finset.mem_filter.mp hB).2 i hiB)
    unfold yv
    rw [ht.1, ht.2]
  rw [Finset.sum_const_nat this, bu_card hx]
  ring

def Tt (E F : Finset (Finset (Fin n))) : Finset (Fin n) := (Cv E F).filter (fun i => tight E F i)
def Bd (E F : Finset (Finset (Fin n))) : Finset (Fin n) := (Cv E F).filter (fun i => ¬ tight E F i)
def tn (E F : Finset (Finset (Fin n))) (b : Fin n) : ℕ := ((Tt E F).filter (fun t => t ∈ nb E b)).card
def bn (E F : Finset (Finset (Fin n))) (t : Fin n) : ℕ := ((Bd E F).filter (fun b => b ∈ nb E t)).card

theorem tt_bad (hx : Cx E F) {t : Fin n} (ht : t ∈ Tt E F) : 1 ≤ bn E F t := by
  rw [Tt, Finset.mem_filter] at ht
  obtain ⟨T, hT, htT, _, hnb⟩ := tight_face hx ht.2
  by_contra h0
  have h0' : bn E F t = 0 := by omega
  unfold bn at h0'
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0'
  have hall : ∀ j ∈ T, tight E F j := by
    intro j hj
    by_cases hjt : j = t
    · exact hjt ▸ ht.2
    · have hjn : j ∈ nb E t := by rw [hnb]; exact Finset.mem_erase.mpr ⟨hjt, hj⟩
      have hjC := nb_cv hx ht.1 hjn
      by_contra hnt
      exact h0' (Finset.mem_filter.mpr ⟨hjC, hnt⟩) hjn
  exact (mem_cv.mp ht.1) T (Finset.mem_filter.mpr ⟨hT, hall⟩) htT

theorem tn_le_dd (hx : Cx E F) (b : Fin n) : tn E F b ≤ dd E b := by
  rw [← nb_card hx]
  apply Finset.card_le_card
  intro t ht
  exact (Finset.mem_filter.mp ht).2

theorem tn_le_ss (hx : Cx E F) (b : Fin n) : tn E F b ≤ 2 * dd F b := by
  have hsub : (Tt E F).filter (fun t => t ∈ nb E b) ⊆
      (F.filter (fun A => b ∈ A)).biUnion (fun T => T.erase b) := by
    intro t ht
    rw [Finset.mem_filter, Tt, Finset.mem_filter] at ht
    obtain ⟨T, hT, htT, _, hnb⟩ := tight_face hx ht.1.2
    have hbt : b ∈ nb E t := nb_symm ht.2
    rw [hnb] at hbt
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_filter.mpr ⟨hT, Finset.mem_of_mem_erase hbt⟩, Finset.mem_erase.mpr ⟨?_, htT⟩⟩
    exact Ne.symm (Finset.ne_of_mem_erase hbt)
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ T ∈ F.filter (fun A => b ∈ A), (T.erase b).card = 2 * dd F b := by
    rw [Finset.sum_const_nat (fun T hT => erase_card hx (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hT).2)]
    unfold dd; ring
  unfold tn
  omega

theorem bd_local (hx : Cx E F) {b : Fin n} (hb : b ∈ Bd E F) : 9 + tn E F b ≤ yv E F b := by
  have hnt := (Finset.mem_filter.mp hb).2
  have h3 := bad_dd hx hnt
  have h4 := tn_le_dd hx b
  have h5 := tn_le_ss hx b
  unfold yv
  omega

theorem double_count : ∑ b ∈ Bd E F, tn E F b = ∑ t ∈ Tt E F, bn E F t := by
  unfold tn bn
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : t ∈ nb E b
  · rw [if_pos h, if_pos (nb_symm h)]
  · rw [if_neg h, if_neg (fun h' => h (nb_symm h'))]

theorem cv_identity (hx : Cx E F) :
    ∑ i ∈ Cv E F, yv E F i = 9 * (Cv E F).card +
      ∑ b ∈ Bd E F, (yv E F b - (9 + tn E F b)) + ∑ t ∈ Tt E F, (bn E F t - 1) := by
  have hsplit : ∑ i ∈ Cv E F, yv E F i = ∑ b ∈ Bd E F, yv E F b + ∑ t ∈ Tt E F, yv E F t := by
    unfold Bd Tt
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hcard : (Cv E F).card = (Bd E F).card + (Tt E F).card := by
    unfold Bd Tt
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hT : ∑ t ∈ Tt E F, yv E F t = 8 * (Tt E F).card := by
    rw [Finset.sum_const_nat (m := 8)]
    · ring
    · intro t ht
      have h := (Finset.mem_filter.mp ht).2
      unfold yv; rw [h.1, h.2]
  have hB : ∑ b ∈ Bd E F, yv E F b = ∑ b ∈ Bd E F, (9 + tn E F b) + ∑ b ∈ Bd E F, (yv E F b - (9 + tn E F b)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b hb
    have := bd_local hx hb
    omega
  have hN : ∑ t ∈ Tt E F, bn E F t = (Tt E F).card + ∑ t ∈ Tt E F, (bn E F t - 1) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    have := tt_bad hx ht
    omega
  rw [hsplit, hB, hT, Finset.sum_add_distrib, double_count, hN, hcard, Finset.sum_const, smul_eq_mul]
  ring

theorem cv_lower (hx : Cx E F) : 9 * (Cv E F).card ≤ ∑ i ∈ Cv E F, yv E F i := by
  rw [cv_identity hx]
  omega

theorem cv_big (hx : Cx E F) (hne : (Cv E F).Nonempty) : 4 ≤ (Cv E F).card := by
  obtain ⟨i, hi⟩ := hne
  have hb : ∃ b ∈ Cv E F, ¬ tight E F b := by
    by_cases h : tight E F i
    · have := tt_bad hx (Finset.mem_filter.mpr ⟨hi, h⟩)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < bn E F i by omega)
      have hb' := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1)
      exact ⟨b, hb'.1, hb'.2⟩
    · exact ⟨i, hi, h⟩
  obtain ⟨b, hbC, hbt⟩ := hb
  have hsub : insert b (nb E b) ⊆ Cv E F := by
    intro j hj
    rw [Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · exact hbC
    · exact nb_cv hx hbC hj
  have hnot : b ∉ nb E b := fun h => (mem_nb.mp h).1 rfl
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, nb_card hx] at this
  have := bad_dd hx hbt
  omega

def ex (n : ℕ) : ℕ := if n % 3 = 0 then 0 else if n % 3 = 1 then 2 else 4

theorem core_main (hx : Cx E F) : 8 * n + (Cv E F).card ≤ 6 * (E.card + F.card) := by
  have h1 := yv_sum hx
  have h2 := yv_split hx
  have h3 := cv_lower hx
  have h4 := cv_card hx
  omega

theorem cv_zero_or (hx : Cx E F) : (Cv E F).card = 0 ∨ 4 ≤ (Cv E F).card := by
  rcases Nat.eq_zero_or_pos (Cv E F).card with h | h
  · exact Or.inl h
  · exact Or.inr (cv_big hx (Finset.card_pos.mp h))

theorem core_bound (hx : Cx E F) : 4 * n + ex n ≤ 3 * (E.card + F.card) := by
  have h1 := core_main hx
  have h2 := cv_card hx
  have h3 := cv_zero_or hx
  unfold ex
  split_ifs <;> omega

theorem ss_pos {T : Finset (Fin n)} (hT : T ∈ F) {i : Fin n} (hi : i ∈ T) : 1 ≤ dd F i := by
  unfold dd
  exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hi⟩⟩

theorem face_at {i : Fin n} (h : 1 ≤ dd F i) : ∃ T ∈ F, i ∈ T := by
  unfold dd at h
  obtain ⟨T, hT⟩ := Finset.card_pos.mp h
  exact ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩

theorem two_at {i : Fin n} (h : 2 ≤ dd F i) : ∃ T1 ∈ F, ∃ T2 ∈ F, T1 ≠ T2 ∧ i ∈ T1 ∧ i ∈ T2 := by
  unfold dd at h
  obtain ⟨T1, h1, T2, h2, hne⟩ := Finset.one_lt_card.mp h
  exact ⟨T1, (Finset.mem_filter.mp h1).1, T2, (Finset.mem_filter.mp h2).1, hne,
    (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

theorem uniq1 {i : Fin n} (h : dd F i ≤ 1) {T1 T2 : Finset (Fin n)} (h1 : T1 ∈ F) (hi1 : i ∈ T1)
    (h2 : T2 ∈ F) (hi2 : i ∈ T2) : T1 = T2 := by
  by_contra hne
  unfold dd at h
  have : 1 < (F.filter (fun A => i ∈ A)).card :=
    Finset.one_lt_card.mpr ⟨T1, Finset.mem_filter.mpr ⟨h1, hi1⟩, T2, Finset.mem_filter.mpr ⟨h2, hi2⟩, hne⟩
  omega

theorem ss_dd2 (hx : Cx E F) {i : Fin n} (h : 1 ≤ dd F i) : 2 ≤ dd E i := by
  obtain ⟨T, hT, hi⟩ := face_at h
  have := Finset.card_le_card (erase_sub_nb hx hT hi)
  rw [erase_card hx hT hi, nb_card hx] at this
  exact this

theorem y_ge8 (hx : Cx E F) (i : Fin n) : 8 ≤ yv E F i := by
  have h1 := hx.dg i
  unfold yv
  by_cases h : 1 ≤ dd F i
  · have := ss_dd2 hx h; omega
  · omega

theorem tight_of_y8 (hx : Cx E F) {i : Fin n} (h : yv E F i = 8) : tight E F i := by
  have h1 := hx.dg i
  unfold yv at h
  by_cases h' : 1 ≤ dd F i
  · have := ss_dd2 hx h'
    exact ⟨by omega, by omega⟩
  · omega

theorem nb_sub_cv (hx : Cx E F) {i : Fin n} (hi : i ∈ Cv E F) : nb E i ⊆ (Cv E F).erase i := by
  intro j hj
  exact Finset.mem_erase.mpr ⟨(mem_nb.mp hj).1, nb_cv hx hi hj⟩

theorem dd_le_cv (hx : Cx E F) {i : Fin n} (hi : i ∈ Cv E F) : dd E i + 1 ≤ (Cv E F).card := by
  have := Finset.card_le_card (nb_sub_cv hx hi)
  rw [nb_card hx, Finset.card_erase_of_mem hi] at this
  have : 0 < (Cv E F).card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

theorem nb_full (hx : Cx E F) {i : Fin n} (hi : i ∈ Cv E F) (h : dd E i + 1 = (Cv E F).card) :
    nb E i = (Cv E F).erase i := by
  apply Finset.eq_of_subset_of_card_le (nb_sub_cv hx hi)
  rw [nb_card hx, Finset.card_erase_of_mem hi]
  omega

theorem tight_nb_face (hx : Cx E F) {t x : Fin n} (ht : tight E F t) (hx' : x ∈ nb E t) :
    ∃ T ∈ F, t ∈ T ∧ x ∈ T := by
  obtain ⟨T, hT, htT, _, hnb⟩ := tight_face hx ht
  rw [hnb] at hx'
  exact ⟨T, hT, htT, Finset.mem_of_mem_erase hx'⟩

theorem deg_cv (hx : Cx E F) {i : Fin n} (hi : i ∈ Cv E F) :
    ((E.filter (fun A => A ⊆ Cv E F)).filter (fun A => i ∈ A)).card = dd E i := by
  unfold dd
  congr 1
  ext A
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hx.e2 A h1)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h3 hz
    have hy : ∀ a b : Fin n, a ≠ b → ({a, b} : Finset (Fin n)) ∈ E → a ∈ Cv E F → b ∈ Cv E F := by
      intro a b hab hE ha
      exact nb_cv hx ha (mem_nb.mpr ⟨Ne.symm hab, hE⟩)
    rcases h3 with rfl | rfl <;> rcases hz with rfl | rfl
    · exact hi
    · exact hy _ _ hxy h1 hi
    · exact hy _ _ (Ne.symm hxy) (by rw [Finset.pair_comm]; exact h1) hi
    · exact hi

theorem three_in_pair {u w j x y : Fin n} (hj : j = u ∨ j = w) (hx : x = u ∨ x = w) (hy : y = u ∨ y = w)
    (h1 : j ≠ x) (h2 : x ≠ y) : j = y := by
  rcases hj with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | exact absurd rfl h1 | exact absurd rfl h2

section zs
variable (hx : Cx E F) (hz : ∑ i ∈ Cv E F, yv E F i = 9 * (Cv E F).card)
include hx hz

theorem zs_terms : (∀ b ∈ Bd E F, yv E F b = 9 + tn E F b) := by
  have h := cv_identity hx
  rw [hz] at h
  have h0 : ∑ b ∈ Bd E F, (yv E F b - (9 + tn E F b)) = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at h0
  intro b hb
  have := h0 b hb
  have := bd_local hx hb
  omega

theorem zs_bad {b : Fin n} (hb : b ∈ Bd E F) :
    dd E b = 3 ∧ (dd F b = 0 ∨ (dd F b = 1 ∧ tn E F b = 2)) := by
  have h1 := zs_terms hx hz b hb
  have h2 := bad_dd hx (Finset.mem_filter.mp hb).2
  have h3 := tn_le_dd hx b
  have h4 := tn_le_ss hx b
  unfold yv at h1
  omega

theorem zs_ss {i : Fin n} (hi : i ∈ Cv E F) : dd F i ≤ 1 := by
  by_cases ht : tight E F i
  · exact ht.2.le
  · have := zs_bad hx hz (Finset.mem_filter.mpr ⟨hi, ht⟩)
    omega

theorem zs_face {T : Finset (Fin n)} (hT : T ∈ F) (hTC : T ⊆ Cv E F) :
    ∃ b ∈ T, b ∈ Bd E F ∧ ∀ j ∈ T, j ≠ b → j ∈ Tt E F := by
  have hT3 := hx.f3 T hT
  obtain ⟨i0, hi0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have hnotB := (face_cv hx hT hi0 (hTC hi0)).2
  have : ∃ b ∈ T, ¬ tight E F b := by
    by_contra h
    push Not at h
    exact hnotB (Finset.mem_filter.mpr ⟨hT, h⟩)
  obtain ⟨b, hbT, hbt⟩ := this
  have hbB : b ∈ Bd E F := Finset.mem_filter.mpr ⟨hTC hbT, hbt⟩
  have hs := ss_pos hT hbT
  obtain ⟨_, h2⟩ := zs_bad hx hz hbB
  have hs1 : dd F b = 1 ∧ tn E F b = 2 := by omega
  refine ⟨b, hbT, hbB, ?_⟩
  have hsub : (Tt E F).filter (fun t => t ∈ nb E b) ⊆ T.erase b := by
    intro t ht
    rw [Finset.mem_filter] at ht
    have htt := (Finset.mem_filter.mp ht.1).2
    obtain ⟨T', hT', htT', hbT'⟩ := tight_nb_face hx htt (nb_symm ht.2)
    have : T' = T := uniq1 hs1.1.le hT' hbT' hT hbT
    subst this
    exact Finset.mem_erase.mpr ⟨(mem_nb.mp ht.2).1, htT'⟩
  have heq : (Tt E F).filter (fun t => t ∈ nb E b) = T.erase b := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [erase_card hx hT hbT]
    have : tn E F b = 2 := hs1.2
    unfold tn at this
    omega
  intro j hj hjb
  have : j ∈ (Tt E F).filter (fun t => t ∈ nb E b) := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hjb, hj⟩
  exact (Finset.mem_filter.mp this).1

theorem zs_noT (hTt : Tt E F = ∅) :
    F.filter (fun T => T ⊆ Cv E F) = ∅ ∧ ∀ i ∈ Cv E F, dd E i = 3 := by
  have hbad : ∀ i ∈ Cv E F, i ∈ Bd E F := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨hi, fun ht => ?_⟩
    have : i ∈ Tt E F := Finset.mem_filter.mpr ⟨hi, ht⟩
    rw [hTt] at this
    exact absurd this (Finset.notMem_empty i)
  have htn : ∀ b, tn E F b = 0 := by
    intro b
    unfold tn
    rw [hTt]
    simp
  refine ⟨?_, fun i hi => (zs_bad hx hz (hbad i hi)).1⟩
  rw [Finset.filter_eq_empty_iff]
  intro T hT hTC
  have hT3 := hx.f3 T hT
  obtain ⟨i0, hi0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  have h1 := ss_pos hT hi0
  have h2 := zs_bad hx hz (hbad i0 (hTC hi0))
  have h3 := htn i0
  omega

theorem zs_tface {t : Fin n} (ht : t ∈ Tt E F) :
    ∃ T ∈ F, T ⊆ Cv E F ∧ t ∈ T ∧ ∃ b ∈ T, b ∈ Bd E F ∧ ∀ j ∈ T, j ≠ b → j ∈ Tt E F := by
  have ht' := Finset.mem_filter.mp ht
  obtain ⟨T, hT, htT, _, _⟩ := tight_face hx ht'.2
  have hTC := (face_cv hx hT htT ht'.1).1
  exact ⟨T, hT, hTC, htT, zs_face hx hz hT hTC⟩

theorem zs_four (h4 : (Cv E F).card = 4) : Tt E F = ∅ := by
  by_contra hne
  obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨T, hT, hTC, htT, b, hbT, hbB, hrest⟩ := zs_tface hx hz ht
  have hcard : (Cv E F \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hTC, h4, hx.f3 T hT]
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (Cv E F \ T).card by omega)
  rw [Finset.mem_sdiff] at hw
  have hbC := hTC hbT
  obtain ⟨hb3, _⟩ := zs_bad hx hz hbB
  have hbs : dd F b ≤ 1 := zs_ss hx hz hbC
  have hnbb := nb_full hx hbC (by omega)
  have hwb : w ∈ nb E b := by
    rw [hnbb]; exact Finset.mem_erase.mpr ⟨fun h => hw.2 (h ▸ hbT), hw.1⟩
  by_cases hwt : tight E F w
  · obtain ⟨T', hT', hwT', hbT'⟩ := tight_nb_face hx hwt (nb_symm hwb)
    have : T' = T := uniq1 hbs hT' hbT' hT hbT
    exact hw.2 (this ▸ hwT')
  · have hwB : w ∈ Bd E F := Finset.mem_filter.mpr ⟨hw.1, hwt⟩
    have hw3 := (zs_bad hx hz hwB).1
    have hnbw := nb_full hx hw.1 (by omega)
    have htw : t ∈ nb E w := by
      rw [hnbw]; exact Finset.mem_erase.mpr ⟨fun h => hw.2 (h ▸ htT), hTC htT⟩
    have htt := (Finset.mem_filter.mp ht).2
    obtain ⟨T', hT', htT', hwT'⟩ := tight_nb_face hx htt (nb_symm htw)
    have : T' = T := uniq1 htt.2.le hT' htT' hT htT
    exact hw.2 (this ▸ hwT')

theorem disj_faces {T T' : Finset (Fin n)} (hT : T ∈ F) (hT' : T' ∈ F) (hTC : T ⊆ Cv E F)
    (hne : T ≠ T') : Disjoint T T' := by
  rw [Finset.disjoint_left]
  intro j hj hj'
  exact hne (uniq1 (zs_ss hx hz (hTC hj)) hT hj hT' hj')

theorem zs_eight_one (h8 : (Cv E F).card = 8) {T : Finset (Fin n)} (hT : T ∈ F) (hTC : T ⊆ Cv E F)
    {b : Fin n} (hbT : b ∈ T) (hbB : b ∈ Bd E F) (hrest : ∀ j ∈ T, j ≠ b → j ∈ Tt E F) :
    ∀ T' ∈ F, T' ⊆ Cv E F → T' = T := by
  intro T' hT' hT'C
  by_contra hne
  obtain ⟨b', hb'T, hb'B, hrest'⟩ := zs_face hx hz hT' hT'C
  have hd := disj_faces hx hz hT hT' hTC (Ne.symm hne)
  have hU : (T ∪ T').card = 6 := by
    rw [Finset.card_union_of_disjoint hd, hx.f3 T hT, hx.f3 T' hT']
  have hUC : T ∪ T' ⊆ Cv E F := Finset.union_subset hTC hT'C
  have hD : (Cv E F \ (T ∪ T')).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUC, h8, hU]
  have hss0 : ∀ x ∈ Cv E F \ (T ∪ T'), dd F x = 0 := by
    intro x hx'
    rw [Finset.mem_sdiff, Finset.mem_union] at hx'
    by_contra h0
    obtain ⟨T'', hT'', hxT''⟩ := face_at (show 1 ≤ dd F x by omega)
    have hT''C := (face_cv hx hT'' hxT'' hx'.1).1
    have d1 := disj_faces hx hz hT hT'' hTC (fun h => hx'.2 (Or.inl (h ▸ hxT'')))
    have d2 := disj_faces hx hz hT' hT'' hT'C (fun h => hx'.2 (Or.inr (h ▸ hxT'')))
    have d3 : Disjoint (T ∪ T') T'' := Finset.disjoint_union_left.mpr ⟨d1, d2⟩
    have := Finset.card_le_card (Finset.union_subset hUC hT''C)
    rw [Finset.card_union_of_disjoint d3, hU, hx.f3 T'' hT'', h8] at this
    omega
  have hnotT : ∀ x ∈ Cv E F \ (T ∪ T'), ∀ j ∈ nb E x, ¬ tight E F j := by
    intro x hx' j hj hjt
    obtain ⟨T'', hT'', _, hxT''⟩ := tight_nb_face hx hjt (nb_symm hj)
    have := ss_pos hT'' hxT''
    have := hss0 x hx'
    omega
  obtain ⟨u, w, huw, hDuw⟩ := Finset.card_eq_two.mp hD
  have hu : u ∈ Cv E F \ (T ∪ T') := by rw [hDuw]; simp
  have hw : w ∈ Cv E F \ (T ∪ T') := by rw [hDuw]; simp
  have key : ∀ x ∈ Cv E F \ (T ∪ T'), ∀ y, y ∈ Cv E F \ (T ∪ T') → x ≠ y → b ∈ nb E x := by
    intro x hx' y hy hxy
    have hxC := (Finset.mem_sdiff.mp hx').1
    have hxt : ¬ tight E F x := fun h => by
      have := hss0 x hx'; unfold tight at h; omega
    have hx3 := (zs_bad hx hz (Finset.mem_filter.mpr ⟨hxC, hxt⟩)).1
    have hsub : nb E x ⊆ {b, b', y} := by
      intro j hj
      have hjC := nb_cv hx hxC hj
      have hjt := hnotT x hx' j hj
      have hjx := (mem_nb.mp hj).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hjT : j ∈ T
      · by_contra hc
        exact hjt (Finset.mem_filter.mp (hrest j hjT (fun h => hc (Or.inl h)))).2
      · by_cases hjT' : j ∈ T'
        · by_contra hc
          exact hjt (Finset.mem_filter.mp (hrest' j hjT' (fun h => hc (Or.inr (Or.inl h))))).2
        · have hjD : j ∈ Cv E F \ (T ∪ T') := by
            rw [Finset.mem_sdiff, Finset.mem_union]; exact ⟨hjC, by tauto⟩
          rw [hDuw] at hjD hx' hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjD hx' hy
          right; right
          exact three_in_pair hjD hx' hy hjx hxy
    have hcard : ({b, b', y} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
    have heq : nb E x = {b, b', y} := Finset.eq_of_subset_of_card_le hsub (by rw [nb_card hx]; omega)
    rw [heq]; simp
  have hbu := key u hu w hw huw
  have hbw := key w hw u hu (Ne.symm huw)
  have hbC := hTC hbT
  have hb3 := (zs_bad hx hz hbB).1
  have huT : u ∉ T := fun h => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left _ h)
  have hwT : w ∉ T := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
  have hsub : insert u (insert w (T.erase b)) ⊆ nb E b := by
    intro j hj
    simp only [Finset.mem_insert] at hj
    rcases hj with rfl | rfl | hj
    · exact nb_symm hbu
    · exact nb_symm hbw
    · exact erase_sub_nb hx hT hbT hj
  have := Finset.card_le_card hsub
  have n1 : u ∉ insert w (T.erase b) := by
    simp only [Finset.mem_insert]
    rintro (h | h)
    · exact huw h
    · exact huT (Finset.mem_of_mem_erase h)
  have n2 : w ∉ T.erase b := fun h => hwT (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, erase_card hx hT hbT, nb_card hx] at this
  omega

end zs

theorem sum_two_bound {s : Finset (Fin n)} {f : Fin n → ℕ} (hf : ∀ k, 8 ≤ f k) {i j : Fin n} (hi : i ∈ s)
    (hj : j ∈ s) (hij : i ≠ j) : f i + f j + 8 * (s.card - 2) ≤ ∑ k ∈ s, f k := by
  rw [← Finset.add_sum_erase s f hi, ← Finset.add_sum_erase (s.erase i) f (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩)]
  have : 8 * ((s.erase i).erase j).card ≤ ∑ k ∈ (s.erase i).erase j, f k := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun k _ => hf k)
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩), Finset.card_erase_of_mem hi] at this
  have e : s.card - 1 - 1 = s.card - 2 := by omega
  rw [e] at this
  omega

theorem five_case (hx : Cx E F) (h5 : (Cv E F).card = 5) (hs : ∑ i ∈ Cv E F, yv E F i = 48) :
    (F.filter (fun T => T ⊆ Cv E F) = ∅ ∧ ∃ b ∈ Cv E F, ∀ i ∈ Cv E F, dd E i = if i = b then 4 else 3) ∨
    (∃ T U : Finset (Fin n), F.filter (fun T => T ⊆ Cv E F) = {T, U} ∧ (T ∩ U).card = 1 ∧
      Cv E F = T ∪ U ∧ ∀ A, A ∈ E.filter (fun A => A ⊆ Cv E F) ↔ A.card = 2 ∧ (A ⊆ T ∨ A ⊆ U)) := by
  by_cases hA : ∀ i ∈ Cv E F, dd F i = 0
  · left
    refine ⟨?_, ?_⟩
    · rw [Finset.filter_eq_empty_iff]
      intro T hT hTC
      have hT3 := hx.f3 T hT
      obtain ⟨i0, hi0⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
      have := ss_pos hT hi0
      have := hA i0 (hTC hi0)
      omega
    · have hy : ∀ i ∈ Cv E F, yv E F i = 3 * dd E i := by
        intro i hi; unfold yv; rw [hA i hi]; ring
      have h34 : ∀ i ∈ Cv E F, dd E i = 3 + (if dd E i = 4 then 1 else 0) := by
        intro i hi
        have a := hx.dg i
        have b := dd_le_cv hx hi
        have c := hA i hi
        split_ifs with h <;> omega
      have hsum : ∑ i ∈ Cv E F, dd E i = 16 := by
        have : ∑ i ∈ Cv E F, yv E F i = 3 * ∑ i ∈ Cv E F, dd E i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hy
        omega
      rw [Finset.sum_congr rfl h34, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, h5,
        Finset.sum_boole] at hsum
      have h1 : ((Cv E F).filter (fun i => dd E i = 4)).card = 1 := by
        try simp only [Nat.cast_id] at hsum
        omega
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1
      have hbm : b ∈ (Cv E F).filter (fun i => dd E i = 4) := by rw [hb]; simp
      rw [Finset.mem_filter] at hbm
      refine ⟨b, hbm.1, fun i hi => ?_⟩
      split_ifs with hib
      · rw [hib]; exact hbm.2
      · have hn : i ∉ (Cv E F).filter (fun i => dd E i = 4) := by rw [hb]; simpa using hib
        have hd4 : dd E i ≠ 4 := fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
        have := h34 i hi
        rw [if_neg hd4] at this
        omega
  · push Not at hA
    by_cases h2 : ∃ i ∈ Cv E F, 2 ≤ dd F i
    · right
      obtain ⟨i, hiC, hi2⟩ := h2
      obtain ⟨T1, hT1, T2, hT2, hne, hi1, hi2'⟩ := two_at hi2
      have hC1 := (face_cv hx hT1 hi1 hiC).1
      have hC2 := (face_cv hx hT2 hi2' hiC).1
      have hU4 := union_card4 hx hT1 hT2 hne
      have hUC : T1 ∪ T2 ⊆ Cv E F := Finset.union_subset hC1 hC2
      have hU5 := Finset.card_le_card hUC
      have hUI := Finset.card_union_add_card_inter T1 T2
      rw [hx.f3 T1 hT1, hx.f3 T2 hT2] at hUI
      have hdi := two_faces_nb hx hT1 hT2 hne hi1 hi2'
      by_cases h4 : (T1 ∪ T2).card = 4
      · exfalso
        have hI : ((T1 ∩ T2).erase i).card = 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hi1, hi2'⟩)]; omega
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < ((T1 ∩ T2).erase i).card by omega)
        rw [Finset.mem_erase, Finset.mem_inter] at hj
        have hj2 : 2 ≤ dd F j := by
          unfold dd
          exact Finset.one_lt_card.mpr ⟨T1, Finset.mem_filter.mpr ⟨hT1, hj.2.1⟩, T2,
            Finset.mem_filter.mpr ⟨hT2, hj.2.2⟩, hne⟩
        have hdj := two_faces_nb hx hT1 hT2 hne hj.2.1 hj.2.2
        have hb := sum_two_bound (s := Cv E F) (f := yv E F) (y_ge8 hx) hiC (hC1 hj.2.1) (Ne.symm hj.1)
        have hyi : 13 ≤ yv E F i := by unfold yv; omega
        have hyj : 13 ≤ yv E F j := by unfold yv; omega
        omega
      · have h5' : (T1 ∪ T2).card = 5 := by omega
        have hCU : Cv E F = T1 ∪ T2 := (Finset.eq_of_subset_of_card_le hUC (by omega)).symm
        have hrest : ∀ j ∈ Cv E F, j ≠ i → tight E F j := by
          have hsplit := Finset.add_sum_erase (Cv E F) (yv E F) hiC
          have hle : ∀ j ∈ (Cv E F).erase i, 8 ≤ yv E F j := fun j _ => y_ge8 hx j
          have hyi : 16 ≤ yv E F i := by unfold yv; omega
          have hsum8 : ∑ j ∈ (Cv E F).erase i, yv E F j ≤ ∑ j ∈ (Cv E F).erase i, 8 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hiC, h5]
            omega
          have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hsum8)
          intro j hj hji
          exact tight_of_y8 hx (heq j (Finset.mem_erase.mpr ⟨hji, hj⟩)).symm
        have hface : ∀ T ∈ F, ∀ p ∈ T, p ∈ Cv E F → p ≠ i → T = T1 ∨ T = T2 := by
          intro T hT p hpT hpC hpi
          have hp := (hrest p hpC hpi).2
          rw [hCU, Finset.mem_union] at hpC
          rcases hpC with h | h
          · exact Or.inl (uniq1 hp.le hT hpT hT1 h)
          · exact Or.inr (uniq1 hp.le hT hpT hT2 h)
        refine ⟨T1, T2, ?_, by omega, hCU, ?_⟩
        · ext T
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hT, hTC⟩
            have hT3 := hx.f3 T hT
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (T.erase i).card by
              have := Finset.card_le_card (Finset.erase_subset i T)
              have := Finset.pred_card_le_card_erase (s := T) (a := i)
              omega)
            rw [Finset.mem_erase] at hp
            exact hface T hT p hp.2 (hTC hp.2) hp.1
          · rintro (rfl | rfl)
            · exact ⟨hT1, hC1⟩
            · exact ⟨hT2, hC2⟩
        · intro A
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hA, hAC⟩
            refine ⟨hx.e2 A hA, ?_⟩
            obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (hx.e2 A hA)
            have key : ∀ p q : Fin n, p ≠ q → ({p, q} : Finset (Fin n)) ∈ E → p ∈ Cv E F → p ≠ i →
                ({p, q} : Finset (Fin n)) ⊆ T1 ∨ ({p, q} : Finset (Fin n)) ⊆ T2 := by
              intro p q hpq hE hpC hpi
              have hq : q ∈ nb E p := mem_nb.mpr ⟨Ne.symm hpq, hE⟩
              obtain ⟨T, hT, hpT, hqT⟩ := tight_nb_face hx (hrest p hpC hpi) hq
              have hsub : ({p, q} : Finset (Fin n)) ⊆ T := by
                intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              rcases hface T hT p hpT hpC hpi with rfl | rfl
              · exact Or.inl hsub
              · exact Or.inr hsub
            have hxC : x ∈ Cv E F := hAC (by simp)
            have hyC : y ∈ Cv E F := hAC (by simp)
            by_cases hxi : x = i
            · have hyi : y ≠ i := fun h => hxy (hxi.trans h.symm)
              rw [Finset.pair_comm]
              exact key y x (Ne.symm hxy) (by rw [Finset.pair_comm]; exact hA) hyC hyi
            · exact key x y hxy hA hxC hxi
          · rintro ⟨h2, h | h⟩
            · exact ⟨hx.fe T1 hT1 A h h2, h.trans hC1⟩
            · exact ⟨hx.fe T2 hT2 A h h2, h.trans hC2⟩
    · exfalso
      push Not at h2
      have hle1 : ∀ i ∈ Cv E F, dd F i ≤ 1 := fun i hi => by have := h2 i hi; omega
      obtain ⟨i0, hi0C, hi0⟩ := hA
      obtain ⟨T, hT, hi0T⟩ := face_at (show 1 ≤ dd F i0 by omega)
      have hTC := (face_cv hx hT hi0T hi0C).1
      have hT3 := hx.f3 T hT
      have hD : (Cv E F \ T).card = 2 := by
        rw [Finset.card_sdiff_of_subset hTC, h5, hT3]
      have hss0 : ∀ x ∈ Cv E F \ T, dd F x = 0 := by
        intro x hx'
        rw [Finset.mem_sdiff] at hx'
        by_contra h0
        obtain ⟨T'', hT'', hxT''⟩ := face_at (show 1 ≤ dd F x by omega)
        have hT''C := (face_cv hx hT'' hxT'' hx'.1).1
        have hne : T ≠ T'' := fun h => hx'.2 (h ▸ hxT'')
        have hd : Disjoint T T'' := by
          rw [Finset.disjoint_left]
          intro j hj hj'
          exact hne (uniq1 (hle1 j (hTC hj)) hT hj hT'' hj')
        have := Finset.card_le_card (Finset.union_subset hTC hT''C)
        rw [Finset.card_union_of_disjoint hd, hT3, hx.f3 T'' hT'', h5] at this
        omega
      let g : Fin n → ℕ := fun i => if i ∈ T then (if tight E F i then 8 else 11) else 9
      have hg : ∀ i ∈ Cv E F, g i ≤ yv E F i := by
        intro i hi
        simp only [g]
        split_ifs with h1 h3
        · exact (y_ge8 hx i)
        · have := bad_dd hx h3
          have := ss_pos hT h1
          unfold yv; omega
        · have := hss0 i (Finset.mem_sdiff.mpr ⟨hi, h1⟩)
          have := hx.dg i
          unfold yv; omega
      have hgT : ∑ i ∈ T, g i = 24 + 3 * (T.filter (fun i => ¬ tight E F i)).card := by
        have : ∀ i ∈ T, g i = 8 + 3 * (if ¬ tight E F i then 1 else 0) := by
          intro i hi
          simp only [g, if_pos hi]
          by_cases ht : tight E F i <;> simp [ht]
        rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
          Finset.sum_const, smul_eq_mul, hT3]
        try simp only [Nat.cast_id]
        all_goals omega
      have hgD : ∑ i ∈ Cv E F \ T, g i = 18 := by
        have : ∀ i ∈ Cv E F \ T, g i = 9 := by
          intro i hi
          simp only [g, if_neg (Finset.mem_sdiff.mp hi).2]
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, hD]
      have hgC : ∑ i ∈ Cv E F, g i = ∑ i ∈ Cv E F \ T, g i + ∑ i ∈ T, g i :=
        (Finset.sum_sdiff hTC).symm
      obtain ⟨u, w, huw, hDuw⟩ := Finset.card_eq_two.mp hD
      have hu : u ∈ Cv E F \ T := by rw [hDuw]; simp
      have hw : w ∈ Cv E F \ T := by rw [hDuw]; simp
      have hnotT : ∀ x ∈ Cv E F \ T, ∀ j ∈ nb E x, ¬ tight E F j := by
        intro x hx' j hj hjt
        obtain ⟨T'', hT'', _, hxT''⟩ := tight_nb_face hx hjt (nb_symm hj)
        have := ss_pos hT'' hxT''
        have := hss0 x hx'
        omega
      obtain ⟨Q, hQdef⟩ : ∃ Q : Finset (Fin n), Q = (Cv E F \ T) ∪ T.filter (fun i => ¬ tight E F i) :=
        ⟨_, rfl⟩
      have hQ3 : Q.card ≤ (Cv E F \ T).card + (T.filter (fun i => ¬ tight E F i)).card := by
        rw [hQdef]; exact Finset.card_union_le _ _
      have hQl : ∀ x ∈ Cv E F \ T, x ∈ Q := fun x hx' => by rw [hQdef]; exact Finset.mem_union_left _ hx'
      have hQr : ∀ x ∈ T.filter (fun i => ¬ tight E F i), x ∈ Q := fun x hx' => by
        rw [hQdef]; exact Finset.mem_union_right _ hx'
      have hnbQ : ∀ x ∈ Cv E F \ T, nb E x ⊆ Q.erase x := by
        intro x hx' j hj
        refine Finset.mem_erase.mpr ⟨(mem_nb.mp hj).1, ?_⟩
        have hjC := nb_cv hx (Finset.mem_sdiff.mp hx').1 hj
        by_cases hjT : j ∈ T
        · exact hQr j (Finset.mem_filter.mpr ⟨hjT, hnotT x hx' j hj⟩)
        · exact hQl j (Finset.mem_sdiff.mpr ⟨hjC, hjT⟩)
      have hbad2 : 2 ≤ (T.filter (fun i => ¬ tight E F i)).card := by
        have h1 := Finset.card_le_card (hnbQ u hu)
        have h2' : (Q.erase u).card + 1 = Q.card := Finset.card_erase_add_one (hQl u hu)
        have h3 := hQ3
        have h4 : ¬ tight E F u := fun h => by
          have := hss0 u hu; unfold tight at h; omega
        have h5' := bad_dd hx h4
        rw [nb_card hx] at h1
        omega
      have hsum_eq : ∑ i ∈ Cv E F, g i = ∑ i ∈ Cv E F, yv E F i := by
        apply le_antisymm (Finset.sum_le_sum hg)
        omega
      have hall := (Finset.sum_eq_sum_iff_of_le hg).mp hsum_eq
      have hbad2' : (T.filter (fun i => ¬ tight E F i)).card = 2 := by omega
      have hdd3 : ∀ x ∈ Cv E F \ T, dd E x = 3 := by
        intro x hx'
        have e1 := hall x (Finset.mem_sdiff.mp hx').1
        simp only [g, if_neg (Finset.mem_sdiff.mp hx').2] at e1
        have e2 := hss0 x hx'
        unfold yv at e1; omega
      have hQ : Q.card ≤ 4 := by
        have := hQ3
        omega
      have hnbeq : ∀ x ∈ Cv E F \ T, nb E x = Q.erase x := by
        intro x hx'
        apply Finset.eq_of_subset_of_card_le (hnbQ x hx')
        rw [nb_card hx, hdd3 x hx']
        have := Finset.card_erase_add_one (s := Q) (hQl x hx')
        omega
      obtain ⟨b1, hb1⟩ := Finset.card_pos.mp (show 0 < (T.filter (fun i => ¬ tight E F i)).card by omega)
      have hb1' := Finset.mem_filter.mp hb1
      have hb1C := hTC hb1'.1
      have hb13 : dd E b1 = 3 := by
        have e1 := hall b1 hb1C
        simp only [g, if_pos hb1'.1, if_neg hb1'.2] at e1
        have e2 := ss_pos hT hb1'.1
        have e3 := hle1 b1 hb1C
        unfold yv at e1; omega
      have huT := (Finset.mem_sdiff.mp hu).2
      have hwT := (Finset.mem_sdiff.mp hw).2
      have hb1u : b1 ∈ nb E u := by
        rw [hnbeq u hu]
        exact Finset.mem_erase.mpr ⟨fun h => huT (h ▸ hb1'.1), hQr b1 hb1⟩
      have hb1w : b1 ∈ nb E w := by
        rw [hnbeq w hw]
        exact Finset.mem_erase.mpr ⟨fun h => hwT (h ▸ hb1'.1), hQr b1 hb1⟩
      have hsub : insert u (insert w (T.erase b1)) ⊆ nb E b1 := by
        intro j hj
        simp only [Finset.mem_insert] at hj
        rcases hj with rfl | rfl | hj
        · exact nb_symm hb1u
        · exact nb_symm hb1w
        · exact erase_sub_nb hx hT hb1'.1 hj
      have n1 : u ∉ insert w (T.erase b1) := by
        simp only [Finset.mem_insert]
        rintro (h | h)
        · exact huw h
        · exact huT (Finset.mem_of_mem_erase h)
      have n2 : w ∉ T.erase b1 := fun h => hwT (Finset.mem_of_mem_erase h)
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, erase_card hx hT hb1'.1,
        nb_card hx] at this
      omega

theorem core_eq (hx : Cx E F) (heq : 3 * (E.card + F.card) = 4 * n + ex n) :
    (n % 3 = 0 ∧ Cv E F = ∅) ∨
    (n % 3 = 1 ∧ (Cv E F).card = 4 ∧ F.filter (fun T => T ⊆ Cv E F) = ∅ ∧ ∀ i ∈ Cv E F, dd E i = 3) ∨
    (n % 3 = 2 ∧
      (((Cv E F).card = 8 ∧ F.filter (fun T => T ⊆ Cv E F) = ∅ ∧ ∀ i ∈ Cv E F, dd E i = 3) ∨
       ((Cv E F).card = 5 ∧ F.filter (fun T => T ⊆ Cv E F) = ∅ ∧
          ∃ b ∈ Cv E F, ∀ i ∈ Cv E F, dd E i = if i = b then 4 else 3) ∨
       ((Cv E F).card = 8 ∧ ∃ T : Finset (Fin n), F.filter (fun T => T ⊆ Cv E F) = {T} ∧ ∃ b ∈ T,
          ∀ i ∈ Cv E F, dd E i = if i ∈ T ∧ i ≠ b then 2 else 3) ∨
       (∃ T U : Finset (Fin n), F.filter (fun T => T ⊆ Cv E F) = {T, U} ∧ (T ∩ U).card = 1 ∧
          Cv E F = T ∪ U ∧ ∀ A, A ∈ E.filter (fun A => A ⊆ Cv E F) ↔ A.card = 2 ∧ (A ⊆ T ∨ A ⊆ U)))) := by
  have h1 := yv_sum hx
  have h2 := yv_split hx
  have h3 := cv_lower hx
  have h4 := cv_card hx
  have h5 := cv_zero_or hx
  have hS : ∑ i ∈ Cv E F, yv E F i = 2 * ex n + 8 * (Cv E F).card := by omega
  unfold ex at hS
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · left
    rw [if_pos hm] at hS
    exact ⟨hm, Finset.card_eq_zero.mp (by omega)⟩
  · right; left
    rw [if_neg (show ¬ (n % 3 = 0) by omega), if_pos hm] at hS
    have hc4 : (Cv E F).card = 4 := by omega
    have hz : ∑ i ∈ Cv E F, yv E F i = 9 * (Cv E F).card := by omega
    have := zs_noT hx hz (zs_four hx hz hc4)
    exact ⟨hm, hc4, this.1, this.2⟩
  · right; right
    refine ⟨hm, ?_⟩
    rw [if_neg (show ¬ (n % 3 = 0) by omega), if_neg (show ¬ (n % 3 = 1) by omega)] at hS
    have hc : (Cv E F).card = 5 ∨ (Cv E F).card = 8 := by omega
    rcases hc with hc | hc
    · rcases five_case hx hc (by omega) with h | h
      · exact Or.inr (Or.inl ⟨hc, h⟩)
      · exact Or.inr (Or.inr (Or.inr h))
    · have hz : ∑ i ∈ Cv E F, yv E F i = 9 * (Cv E F).card := by omega
      by_cases hTt : Tt E F = ∅
      · exact Or.inl ⟨hc, zs_noT hx hz hTt⟩
      · right; right; left
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.mpr hTt
        obtain ⟨T, hT, hTC, _, b, hbT, hbB, hrest⟩ := zs_tface hx hz ht
        have hone := zs_eight_one hx hz hc hT hTC hbT hbB hrest
        refine ⟨hc, T, ?_, b, hbT, ?_⟩
        · ext T'
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨h1, h2⟩; exact hone T' h1 h2
          · rintro rfl; exact ⟨hT, hTC⟩
        · intro i hi
          split_ifs with hib
          · exact (Finset.mem_filter.mp (hrest i hib.1 hib.2)).2.1
          · by_cases hit : tight E F i
            · exfalso
              obtain ⟨T', hT', hiT', _, _⟩ := tight_face hx hit
              have hT'C := (face_cv hx hT' hiT' hi).1
              have := hone T' hT' hT'C
              subst this
              by_cases hb : i = b
              · subst hb
                exact (Finset.mem_filter.mp hbB).2 hit
              · exact hib ⟨hiT', hb⟩
            · exact (zs_bad hx hz (Finset.mem_filter.mpr ⟨hi, hit⟩)).1

end

theorem degEq {n : ℕ} (c : Finset (Fin n) → ℕ) (i : Fin n) :
    deg c i = ∑ u ∈ Finset.univ.filter (fun u => i ∈ u), c u := by
  have h := sumIns (fun u => (c u : ℝ)) i
  unfold deg mass
  exact_mod_cast h

theorem ell73 {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (i : Fin n) (hd : 4 ≤ deg c i) :
    (7:ℝ) / 3 ≤ ell c i := by
  have h := linkBound 2 (Finset.univ.erase i) (fun v => c (insert i v)) (herIns hc i)
    (show 2 ^ 2 ≤ deg c i by norm_num; exact hd)
  have e : ((2:ℝ) ^ (2+1) - 1) / ((2:ℕ)+1) = 7/3 := by norm_num
  rw [e] at h
  exact h

theorem ellBig {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (i : Fin n) (hd : 8 ≤ deg c i) :
    (15:ℝ) / 4 ≤ ell c i := by
  have h := linkBound 3 (Finset.univ.erase i) (fun v => c (insert i v)) (herIns hc i)
    (show 2 ^ 3 ≤ deg c i by norm_num; exact hd)
  have e : ((2:ℝ) ^ (3+1) - 1) / ((3:ℕ)+1) = 15/4 := by norm_num
  rw [e] at h
  exact h

theorem degBig {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (u : Finset (Fin n)) (hu : 4 ≤ u.card)
    (hcu : 1 ≤ c u) (i : Fin n) (hi : i ∈ u) : 8 ≤ deg c i := by
  unfold deg mass
  have hsub : (u.erase i).powerset ⊆ (Finset.univ.erase i).powerset :=
    Finset.powerset_mono.mpr (Finset.erase_subset_erase i (Finset.subset_univ u))
  calc 8 ≤ 2 ^ (u.erase i).card := by
        rw [Finset.card_erase_of_mem hi]
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (u.card - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = ∑ v ∈ (u.erase i).powerset, 1 := by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ (u.erase i).powerset, c (insert i v) := by
        apply Finset.sum_le_sum
        intro v hv
        have hv' : insert i v ⊆ u := by
          intro x hx
          rw [Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact hi
          · exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp hv hx)
        exact hcu.trans (hc _ _ hv')
    _ ≤ ∑ v ∈ (Finset.univ.erase i).powerset, c (insert i v) := Finset.sum_le_sum_of_subset hsub

theorem ell3 {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (i : Fin n) (hd : 4 ≤ deg c i)
    (h2 : 2 ≤ c {i}) : (3:ℝ) ≤ ell c i := by
  rw [ellEq]
  have hiP : ({i} : Finset (Fin n)) ∈ Finset.univ.filter (fun u => i ∈ u) := by simp
  rw [← Finset.add_sum_erase _ _ hiP]
  rw [degEq, ← Finset.add_sum_erase _ _ hiP] at hd
  simp only [Finset.card_singleton, Nat.cast_one, div_one]
  have hnn : 0 ≤ ∑ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, (c u : ℝ) / u.card :=
    Finset.sum_nonneg (fun u _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  by_cases h3 : 3 ≤ c {i}
  · have : (3:ℝ) ≤ c {i} := by exact_mod_cast h3
    linarith
  · have hci : c {i} = 2 := by omega
    have hrest : 2 ≤ ∑ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, c u := by omega
    rw [hci]
    push_cast
    by_cases hbig : ∃ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, 3 ≤ u.card ∧ 1 ≤ c u
    · obtain ⟨u, hu, hu3, hcu⟩ := hbig
      have hiu : i ∈ u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
      have hc2 : 1 < (u.erase i).card := by rw [Finset.card_erase_of_mem hiu]; omega
      obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.mp hc2
      have hji := Finset.ne_of_mem_erase hj
      have hki := Finset.ne_of_mem_erase hk
      have hp : ∀ x, x ∈ u.erase i → ({i, x} : Finset (Fin n)) ∈
          (Finset.univ.filter (fun u => i ∈ u)).erase {i} ∧ 1 ≤ c {i, x} ∧ ({i, x} : Finset (Fin n)).card = 2 := by
        intro x hx
        have hxi := Finset.ne_of_mem_erase hx
        have hcard : ({i, x} : Finset (Fin n)).card = 2 := Finset.card_pair (Ne.symm hxi)
        refine ⟨Finset.mem_erase.mpr ⟨fun h => by rw [h] at hcard; simp at hcard, by simp⟩, ?_, hcard⟩
        apply hcu.trans (hc _ _ _)
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact hiu
        · exact Finset.mem_of_mem_erase hx
      obtain ⟨pj, cj, dj⟩ := hp j hj
      obtain ⟨pk, ck, dk⟩ := hp k hk
      have hne : ({i, j} : Finset (Fin n)) ≠ {i, k} := by
        intro h
        have : j ∈ ({i, k} : Finset (Fin n)) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h' | h'
        · exact hji h'
        · exact hjk h'
      have hsub : ({{i, j}, {i, k}} : Finset (Finset (Fin n))) ⊆ (Finset.univ.filter (fun u => i ∈ u)).erase {i} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact pj
        · exact pk
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun u => (c u : ℝ) / u.card) (fun u _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      rw [Finset.sum_pair hne, dj, dk] at hle
      have : (1:ℝ) ≤ c {i, j} := by exact_mod_cast cj
      have : (1:ℝ) ≤ c {i, k} := by exact_mod_cast ck
      push_cast at hle
      linarith
    · push Not at hbig
      have hterm : ∀ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, (c u : ℝ) / 2 ≤ (c u : ℝ) / u.card := by
        intro u hu
        by_cases h0 : c u = 0
        · simp [h0]
        · have h3' : u.card < 3 := by
            by_contra hh
            exact absurd (hbig u hu (by omega)) (by omega)
          have hiu : i ∈ u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
          have hne : u ≠ {i} := Finset.ne_of_mem_erase hu
          have h2' : u.card = 2 := by
            have hpos : 0 < u.card := Finset.card_pos.mpr ⟨i, hiu⟩
            have h1 : u.card ≠ 1 := by
              intro h1
              obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
              simp only [Finset.mem_singleton] at hiu
              exact hne (by rw [hiu])
            omega
          rw [h2']
          norm_num
      have hs := Finset.sum_le_sum hterm
      rw [← Finset.sum_div] at hs
      have : (2:ℝ) ≤ ∑ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, (c u : ℝ) := by
        exact_mod_cast hrest
      have : (1:ℝ) ≤ (∑ u ∈ (Finset.univ.filter (fun u => i ∈ u)).erase {i}, (c u : ℝ)) / 2 := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      linarith

theorem sumLow {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (hd : ∀ j, 4 ≤ deg c j) (i : Fin n)
    (B : ℝ) (hB : B ≤ ell c i) : (c ∅ : ℝ) + B + ((n:ℝ) - 1) * (7/3) ≤ ∑ u, (c u : ℝ) := by
  rw [sumSplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, (7:ℝ)/3 ≤ ∑ j ∈ Finset.univ.erase i, ell c j :=
    Finset.sum_le_sum (fun j _ => ell73 c hc j (hd j))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact i.elim0)
  push_cast [Nat.cast_sub hn] at h
  linarith

def Flat {n : ℕ} (c : Finset (Fin n) → ℕ) : Prop :=
  c ∅ = 1 ∧ (∀ u, c u ≤ 1) ∧ (∀ u : Finset (Fin n), 4 ≤ u.card → c u = 0) ∧ ∀ i, c {i} = 1

def EE {n : ℕ} (c : Finset (Fin n) → ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun u => u.card = 2 ∧ c u = 1)

def FF {n : ℕ} (c : Finset (Fin n) → ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun u => u.card = 3 ∧ c u = 1)

theorem flat_val {n : ℕ} {c : Finset (Fin n) → ℕ} (hf : Flat c) (u : Finset (Fin n)) :
    c u = (if u.card = 0 then 1 else 0) + (if u.card = 1 then 1 else 0) +
      (if u ∈ EE c then 1 else 0) + (if u ∈ FF c then 1 else 0) := by
  simp only [EE, FF, Finset.mem_filter, Finset.mem_univ, true_and]
  have hle := hf.2.1 u
  rcases Nat.lt_or_ge u.card 4 with h | h
  · obtain h0 | h1 | h2 | h3 : u.card = 0 ∨ u.card = 1 ∨ u.card = 2 ∨ u.card = 3 := by omega
    · have : u = ∅ := Finset.card_eq_zero.mp h0
      subst this
      simp [hf.1]
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp [hf.2.2.2 a]
    · have : c u = 0 ∨ c u = 1 := by omega
      rcases this with h' | h' <;> simp [h2, h']
    · have : c u = 0 ∨ c u = 1 := by omega
      rcases this with h' | h' <;> simp [h3, h']
  · have := hf.2.2.1 u h
    simp [this, show ¬ u.card = 0 by omega, show ¬ u.card = 1 by omega, show ¬ u.card = 2 by omega,
      show ¬ u.card = 3 by omega]

theorem card_filter0 {n : ℕ} : (Finset.univ.filter (fun u : Finset (Fin n) => u.card = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨∅, by ext u; simp [Finset.card_eq_zero]⟩

theorem card_filter1 {n : ℕ} : (Finset.univ.filter (fun u : Finset (Fin n) => u.card = 1)).card = n := by
  have : Finset.univ.filter (fun u : Finset (Fin n) => u.card = 1) = Finset.univ.image (fun a => {a}) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [Finset.card_eq_one]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, rfl⟩
  rw [this, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]

theorem flat_sum {n : ℕ} {c : Finset (Fin n) → ℕ} (hf : Flat c) :
    ∑ u, c u = 1 + n + (EE c).card + (FF c).card := by
  rw [Finset.sum_congr rfl (fun u _ => flat_val hf u)]
  simp only [Finset.sum_add_distrib, Finset.sum_boole]
  rw [card_filter0, card_filter1]
  have e1 : Finset.univ.filter (fun u => u ∈ EE c) = EE c := by ext; simp
  have e2 : Finset.univ.filter (fun u => u ∈ FF c) = FF c := by ext; simp
  rw [e1, e2]
  simp

theorem flat_deg {n : ℕ} {c : Finset (Fin n) → ℕ} (hf : Flat c) (i : Fin n) :
    deg c i = 1 + dd (EE c) i + dd (FF c) i := by
  rw [degEq, Finset.sum_congr rfl (fun u _ => flat_val hf u)]
  simp only [Finset.sum_add_distrib, Finset.sum_boole]
  have e0 : (Finset.univ.filter (fun u : Finset (Fin n) => i ∈ u)).filter (fun u => u.card = 0) = ∅ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hi h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    simp at hi
  have e1 : (Finset.univ.filter (fun u : Finset (Fin n) => i ∈ u)).filter (fun u => u.card = 1) = {{i}} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, h1⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.mem_singleton] at hi
      rw [hi]
    · rintro rfl
      simp
  have e2 : (Finset.univ.filter (fun u : Finset (Fin n) => i ∈ u)).filter (fun u => u ∈ EE c) = (EE c).filter (fun A => i ∈ A) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  have e3 : (Finset.univ.filter (fun u : Finset (Fin n) => i ∈ u)).filter (fun u => u ∈ FF c) = (FF c).filter (fun A => i ∈ A) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [e0, e1, e2, e3]
  unfold dd
  simp

theorem flat_cx {n : ℕ} {c : Finset (Fin n) → ℕ} (hc : Her c) (hd : ∀ i, 4 ≤ deg c i) (hf : Flat c) :
    Cx (EE c) (FF c) := by
  refine ⟨fun A hA => (Finset.mem_filter.mp hA).2.1, fun A hA => (Finset.mem_filter.mp hA).2.1, ?_, ?_⟩
  · intro T hT A hAT hA2
    have hT' := (Finset.mem_filter.mp hT).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA2, ?_⟩
    have := hc A T hAT
    have := hf.2.1 A
    omega
  · intro i
    have := hd i
    rw [flat_deg hf i] at this
    omega

theorem gen1 {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (hd : ∀ i, 4 ≤ deg c i) (h0 : c ∅ = 1)
    (hn : 0 < n) : 7 * n + 3 + ex n ≤ 3 * ∑ u, c u ∧ (3 * ∑ u, c u = 7 * n + 3 + ex n → Flat c) := by
  have hle1 : ∀ u, c u ≤ 1 := fun u => h0 ▸ hc ∅ u (Finset.empty_subset u)
  have hsing : ∀ i, c {i} = 1 := by
    intro i
    have h1 := hle1 {i}
    by_contra hne
    have hz : c {i} = 0 := by omega
    have := hd i
    rw [degEq, Finset.sum_eq_zero] at this
    · omega
    · intro u hu
      have := hc {i} u (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hu).2)
      omega
  have hex : ex n ≤ 4 := by unfold ex; split_ifs <;> omega
  by_cases hbig : ∃ u : Finset (Fin n), 4 ≤ u.card ∧ 1 ≤ c u
  · obtain ⟨u, hu4, hcu⟩ := hbig
    obtain ⟨i, hi⟩ : u.Nonempty := Finset.card_pos.mp (by omega)
    have hB := ellBig c hc i (degBig c hc u hu4 hcu i hi)
    have hs := sumLow c hc hd i _ hB
    rw [h0] at hs
    have key : 7 * n + 8 ≤ 3 * ∑ u, c u := by
      by_contra hlt
      push Not at hlt
      have : ((3 * ∑ u, c u : ℕ) : ℝ) ≤ ((7 * n + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * ∑ u, c u ≤ 7 * n + 7)
      push_cast at this hs
      linarith
    exact ⟨by omega, fun h => by omega⟩
  · push Not at hbig
    have hf : Flat c := ⟨h0, hle1, fun u hu => by have := hbig u hu; omega, hsing⟩
    have hx := flat_cx hc hd hf
    have hb := core_bound hx
    have hs := flat_sum hf
    exact ⟨by omega, fun _ => hf⟩

theorem gen {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (hd : ∀ i, 4 ≤ deg c i) (hn : 0 < n) :
    7 * n + 3 + ex n ≤ 3 * ∑ u, c u ∧ (3 * ∑ u, c u = 7 * n + 3 + ex n → Flat c) := by
  have hex : ex n ≤ 4 := by unfold ex; split_ifs <;> omega
  have hpos := emptyPos c hc ⟨0, hn⟩ (le_trans (by norm_num) (hd ⟨0, hn⟩))
  by_cases h1 : c ∅ = 1
  · exact gen1 c hc hd h1 hn
  · have h2 : 2 ≤ c ∅ := by omega
    by_cases hs : ∃ i, 2 ≤ c {i}
    · obtain ⟨i, hi⟩ := hs
      have hB := ell3 c hc i (hd i) hi
      have hs := sumLow c hc hd i _ hB
      have h2r : (2:ℝ) ≤ c ∅ := by exact_mod_cast h2
      have key : 7 * n + 8 ≤ 3 * ∑ u, c u := by
        by_contra hlt
        push Not at hlt
        have : ((3 * ∑ u, c u : ℕ) : ℝ) ≤ ((7 * n + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * ∑ u, c u ≤ 7 * n + 7)
        push_cast at this hs
        linarith
      exact ⟨by omega, fun h => by omega⟩
    · push Not at hs
      have hle : ∀ u : Finset (Fin n), u ≠ ∅ → c u ≤ 1 := by
        intro u hu
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        have := hc {j} u (Finset.singleton_subset_iff.mpr hj)
        have := hs j
        omega
      let c' : Finset (Fin n) → ℕ := fun u => if u = ∅ then 1 else c u
      have hc' : Her c' := by
        intro A B hAB
        simp only [c']
        by_cases hB : B = ∅
        · subst hB
          have : A = ∅ := Finset.subset_empty.mp hAB
          subst this
          exact le_refl _
        · rw [if_neg hB]
          by_cases hA : A = ∅
          · rw [if_pos hA]; exact hle B hB
          · rw [if_neg hA]; exact hc A B hAB
      have hd' : ∀ i, 4 ≤ deg c' i := by
        intro i
        have e : deg c' i = deg c i := by
          unfold deg mass
          apply Finset.sum_congr rfl
          intro v _
          simp only [c']
          rw [if_neg (Finset.insert_ne_empty i v)]
        rw [e]; exact hd i
      have hsum : ∑ u, c u = ∑ u, c' u + (c ∅ - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n))),
          ← Finset.add_sum_erase _ c' (Finset.mem_univ (∅ : Finset (Fin n)))]
        have : ∑ u ∈ Finset.univ.erase ∅, c' u = ∑ u ∈ Finset.univ.erase ∅, c u := by
          apply Finset.sum_congr rfl
          intro u hu
          simp only [c']
          rw [if_neg (Finset.ne_of_mem_erase hu)]
        rw [this]
        simp only [c', if_pos rfl]
        omega
      have := (gen1 c' hc' hd' (by simp [c']) hn).1
      exact ⟨by omega, fun h => by omega⟩

def Str {n : ℕ} (C : Finset (Fin n)) (blocks edges faces : Finset (Finset (Fin n))) : Prop :=
  (∀ B ∈ blocks, B.card = 3 ∧ Disjoint B C) ∧
  (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
  (∀ i : Fin n, i ∈ C ∨ ∃ B ∈ blocks, i ∈ B) ∧
  (∀ A ∈ edges, A ⊆ C ∧ A.card = 2) ∧
  (∀ T ∈ faces, T ⊆ C ∧ T.card = 3 ∧ ∀ A ⊆ T, A.card = 2 → A ∈ edges)

def cond {n : ℕ} (blocks edges faces : Finset (Finset (Fin n))) (A : Finset (Fin n)) : Prop :=
  A = ∅ ∨ A.card = 1 ∨ (∃ B ∈ blocks, A ⊆ B) ∨ A ∈ edges ∨ A ∈ faces

def Res {n : ℕ} (C : Finset (Fin n)) (edges faces : Finset (Finset (Fin n))) : Prop :=
  (n % 3 = 0 ∧ C = ∅) ∨
  (n % 3 = 1 ∧ C.card = 4 ∧ faces = ∅ ∧ ∀ i ∈ C, dd edges i = 3) ∨
  (n % 3 = 2 ∧
    ((C.card = 8 ∧ faces = ∅ ∧ ∀ i ∈ C, dd edges i = 3) ∨
     (C.card = 5 ∧ faces = ∅ ∧ ∃ b ∈ C, ∀ i ∈ C, dd edges i = if i = b then 4 else 3) ∨
     (C.card = 8 ∧ ∃ T : Finset (Fin n), faces = {T} ∧ ∃ b ∈ T,
        ∀ i ∈ C, dd edges i = if i ∈ T ∧ i ≠ b then 2 else 3) ∨
     (∃ T U : Finset (Fin n), faces = {T, U} ∧ (T ∩ U).card = 1 ∧ C = T ∪ U ∧
        ∀ A : Finset (Fin n), A ∈ edges ↔ A.card = 2 ∧ (A ⊆ T ∨ A ⊆ U))))

def Shape {n : ℕ} (c : Finset (Fin n) → ℕ) : Prop :=
  ∃ (C : Finset (Fin n)) (blocks edges faces : Finset (Finset (Fin n))),
    Str C blocks edges faces ∧ (∀ A, c A = if cond blocks edges faces A then 1 else 0) ∧ Res C edges faces

theorem pair_inj {n : ℕ} {i j k : Fin n} (hj : j ≠ i) (h : ({i, j} : Finset (Fin n)) = {i, k}) : j = k := by
  have : j ∈ ({i, k} : Finset (Fin n)) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h1 | h1
  · exact absurd h1 hj
  · exact h1

theorem pairs_through {n : ℕ} (S : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hTS : ∀ A ⊆ T, A.card = 2 → A ∈ S) {i : Fin n} (hi : i ∈ T) : T.card - 1 ≤ dd S i := by
  have hinj : Set.InjOn (fun j => ({i, j} : Finset (Fin n))) ((T.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro j hj k _ h
    exact pair_inj (Finset.ne_of_mem_erase hj) h
  have hsub : (T.erase i).image (fun j => ({i, j} : Finset (Fin n))) ⊆ S.filter (fun A => i ∈ A) := by
    intro A hA
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hA
    refine Finset.mem_filter.mpr ⟨hTS _ ?_ (Finset.card_pair (Ne.symm (Finset.ne_of_mem_erase hj))), by simp⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact Finset.mem_of_mem_erase hj
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hi] at this
  exact this

theorem pairs_exact {n : ℕ} (C : Finset (Fin n)) {i : Fin n} (hi : i ∈ C) :
    dd (C.powersetCard 2) i = C.card - 1 := by
  apply le_antisymm
  · have hsub : (C.powersetCard 2).filter (fun A => i ∈ A) ⊆ (C.erase i).image (fun j => ({i, j} : Finset (Fin n))) := by
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      obtain ⟨⟨hAC, hA2⟩, hiA⟩ := hA
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hA2
      rw [Finset.mem_image]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiA
      rcases hiA with rfl | rfl
      · exact ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hxy, hAC (by simp)⟩, rfl⟩
      · exact ⟨x, Finset.mem_erase.mpr ⟨hxy, hAC (by simp)⟩, Finset.pair_comm _ _⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_erase_of_mem hi] at this
    exact this
  · exact pairs_through _ C (fun A hA h2 => Finset.mem_powersetCard.mpr ⟨hA, h2⟩) hi

section shp
variable {n : ℕ} {c : Finset (Fin n) → ℕ} {C : Finset (Fin n)} {blocks edges faces : Finset (Finset (Fin n))}

theorem str_flat (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0) :
    Flat c := by
  obtain ⟨hB, _, _, hed, hfa⟩ := hS
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv, if_pos (show cond blocks edges faces ∅ from Or.inl rfl)]
  · intro u; rw [hv]; split_ifs <;> omega
  · intro u hu
    rw [hv, if_neg]
    unfold cond
    rintro (h | h | ⟨B, hB', hu'⟩ | h | h)
    · rw [h] at hu; simp at hu
    · omega
    · have := Finset.card_le_card hu'; rw [(hB B hB').1] at this; omega
    · have := (hed u h).2; omega
    · have := (hfa u h).2.1; omega
  · intro i; rw [hv, if_pos (show cond blocks edges faces {i} from Or.inr (Or.inl (Finset.card_singleton i)))]

theorem str_EE (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0) :
    EE c = edges ∪ blocks.biUnion (fun B => B.powersetCard 2) := by
  obtain ⟨hB, _, _, hed, hfa⟩ := hS
  ext A
  simp only [EE, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_powersetCard]
  rw [hv]
  constructor
  · rintro ⟨h2, h1⟩
    split_ifs at h1 with hc
    · rcases hc with h | h | ⟨B, hB', hu'⟩ | h | h
      · rw [h] at h2; simp at h2
      · omega
      · exact Or.inr ⟨B, hB', hu', h2⟩
      · exact Or.inl h
      · have := (hfa A h).2.1; omega
    all_goals omega
  · rintro (h | ⟨B, hB', hu', h2⟩)
    · exact ⟨(hed A h).2, if_pos (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
    · exact ⟨h2, if_pos (Or.inr (Or.inr (Or.inl ⟨B, hB', hu'⟩)))⟩

theorem str_FF (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0) :
    FF c = faces ∪ blocks := by
  obtain ⟨hB, _, _, hed, hfa⟩ := hS
  ext A
  simp only [FF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [hv]
  constructor
  · rintro ⟨h3, h1⟩
    split_ifs at h1 with hc
    · rcases hc with h | h | ⟨B, hB', hu'⟩ | h | h
      · rw [h] at h3; simp at h3
      · omega
      · have : A = B := Finset.eq_of_subset_of_card_le hu' (by rw [(hB B hB').1]; omega)
        exact Or.inr (this ▸ hB')
      · have := (hed A h).2; omega
      · exact Or.inl h
    all_goals omega
  · rintro (h | h)
    · exact ⟨(hfa A h).2.1, if_pos (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · exact ⟨(hB A h).1, if_pos (Or.inr (Or.inr (Or.inl ⟨A, h, le_refl A⟩)))⟩

theorem str_n (hS : Str C blocks edges faces) : C.card + 3 * blocks.card = n := by
  obtain ⟨hB, hBd, hcov, _, _⟩ := hS
  have hU : (Finset.univ : Finset (Fin n)) = C ∪ blocks.biUnion id := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, id, true_iff]
    exact hcov i
  have hD : Disjoint C (blocks.biUnion id) := by
    rw [Finset.disjoint_left]
    intro i hi hb
    obtain ⟨B, hB', hiB⟩ := Finset.mem_biUnion.mp hb
    exact Finset.disjoint_left.mp (hB B hB').2 hiB hi
  have h := congrArg Finset.card hU
  rw [Finset.card_union_of_disjoint hD, Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at h
  · simp only [id] at h
    rw [Finset.sum_const_nat (fun B hB' => (hB B hB').1)] at h
    omega
  · intro X hX Y hY hne
    exact hBd X hX Y hY hne

theorem str_cards (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0) :
    (EE c).card = edges.card + 3 * blocks.card ∧ (FF c).card = faces.card + blocks.card := by
  have hE := str_EE hS hv
  have hF := str_FF hS hv
  obtain ⟨hB, hBd, _, hed, hfa⟩ := hS
  constructor
  · rw [hE, Finset.card_union_of_disjoint]
    · rw [Finset.card_biUnion]
      · rw [Finset.sum_const_nat (m := 3) (fun B hB' => by rw [Finset.card_powersetCard, (hB B hB').1]; rfl)]
        ring
      · intro X hX Y hY hne
        show Disjoint (X.powersetCard 2) (Y.powersetCard 2)
        rw [Finset.disjoint_left]
        intro A hAX hAY
        rw [Finset.mem_powersetCard] at hAX hAY
        obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
        exact Finset.disjoint_left.mp (hBd X hX Y hY hne) (hAX.1 ha) (hAY.1 ha)
    · rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, hB', hAB⟩ := Finset.mem_biUnion.mp hA'
      rw [Finset.mem_powersetCard] at hAB
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      exact Finset.disjoint_left.mp (hB B hB').2 (hAB.1 ha) ((hed A hA).1 ha)
  · rw [hF, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro T hT hT'
    have h3 := (hfa T hT).2.1
    obtain ⟨a, ha⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
    exact Finset.disjoint_left.mp (hB T hT').2 ha ((hfa T hT).1 ha)

theorem str_hand (hS : Str C blocks edges faces) : 2 * edges.card = ∑ i ∈ C, dd edges i := by
  obtain ⟨_, _, _, hed, _⟩ := hS
  have h := hand edges
  rw [Finset.sum_const_nat (fun A hA => (hed A hA).2)] at h
  rw [← Finset.sum_subset (Finset.subset_univ C)] at h
  · rw [h]; ring
  · intro i _ hi
    unfold dd
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A hA hiA
    exact hi ((hed A hA).1 hiA)

theorem str_deg (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0)
    (hC : ∀ i ∈ C, 3 ≤ dd edges i + dd faces i) (i : Fin n) : 4 ≤ deg c i := by
  have hf := str_flat hS hv
  rw [flat_deg hf]
  have hE := str_EE hS hv
  have hF := str_FF hS hv
  obtain ⟨hB, _, hcov, _, _⟩ := hS
  rcases hcov i with hi | ⟨B, hB', hiB⟩
  · have h1 : dd edges i ≤ dd (EE c) i := by
      unfold dd; apply Finset.card_le_card; rw [hE]; intro A hA
      rw [Finset.mem_filter] at hA ⊢; exact ⟨Finset.mem_union_left _ hA.1, hA.2⟩
    have h2 : dd faces i ≤ dd (FF c) i := by
      unfold dd; apply Finset.card_le_card; rw [hF]; intro A hA
      rw [Finset.mem_filter] at hA ⊢; exact ⟨Finset.mem_union_left _ hA.1, hA.2⟩
    have := hC i hi
    omega
  · have h1 := pairs_through (EE c) B (fun A hA h2 => by
      rw [hE]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨B, hB', Finset.mem_powersetCard.mpr ⟨hA, h2⟩⟩)) hiB
    have h2 : 1 ≤ dd (FF c) i := by
      unfold dd
      exact Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨by rw [hF]; exact Finset.mem_union_right _ hB', hiB⟩⟩
    rw [(hB B hB').1] at h1
    omega

theorem sum_ite_eq_b {s : Finset (Fin n)} {b : Fin n} (hb : b ∈ s) :
    ∑ i ∈ s, (if i = b then 4 else 3) = 3 * s.card + 1 := by
  rw [← Finset.add_sum_erase _ _ hb, if_pos rfl]
  rw [Finset.sum_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi)), Finset.sum_const,
    Finset.card_erase_of_mem hb, smul_eq_mul]
  have : 0 < s.card := Finset.card_pos.mpr ⟨b, hb⟩
  cases h : s.card with
  | zero => omega
  | succ k => simp; ring

theorem sum_ite_T {s T : Finset (Fin n)} {b : Fin n} (hT : T ⊆ s) (hbT : b ∈ T) (hT3 : T.card = 3) :
    ∑ i ∈ s, (if i ∈ T ∧ i ≠ b then 2 else 3) + 2 = 3 * s.card := by
  have h1 : ∑ i ∈ s, ((if i ∈ T ∧ i ≠ b then 2 else 3) + (if i ∈ T ∧ i ≠ b then 1 else 0)) = ∑ i ∈ s, 3 := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul] at h1
  have h2 : s.filter (fun i => i ∈ T ∧ i ≠ b) = T.erase b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨_, h, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h', h⟩; exact ⟨hT h, h, h'⟩
  rw [h2, Finset.card_erase_of_mem hbT, hT3] at h1
  simp only [Nat.cast_id] at h1
  omega

theorem eq_of_shape (hs : Shape c) : (∀ i, 4 ≤ deg c i) ∧ 3 * ∑ u, c u = 7 * n + 3 + ex n := by
  obtain ⟨C, blocks, edges, faces, hS, hv, hR⟩ := hs
  have hf := str_flat hS hv
  have hsum := flat_sum hf
  obtain ⟨hcE, hcF⟩ := str_cards hS hv
  have hN := str_n hS
  have hH := str_hand hS
  have hfa := hS.2.2.2.2
  have hed := hS.2.2.2.1
  have hemp : faces = ∅ → ∀ i, dd faces i = 0 := by
    intro h i; rw [h]; unfold dd; simp
  have hT2 : ∀ T ∈ faces, ∀ i ∈ T, 1 ≤ dd faces i := by
    intro T hT i hi; unfold dd; exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hi⟩⟩
  unfold ex
  rcases hR with ⟨hm, hC0⟩ | ⟨hm, h4, hf0, hd3⟩ | ⟨hm, ⟨h8, hf0, hd3⟩ | ⟨h5, hf0, b, hbC, hdb⟩ |
      ⟨h8, T, hfT, b, hbT, hdT⟩ | ⟨T, U, hfTU, hI, hCTU, hedTU⟩⟩
  · refine ⟨str_deg hS hv (fun i hi => by rw [hC0] at hi; simp at hi), ?_⟩
    have he : edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
      have := (hed A hA)
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      have := this.1 ha; rw [hC0] at this; simp at this
    have hfe : faces = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro A hA
      have := (hfa A hA)
      obtain ⟨a, ha⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
      have := this.1 ha; rw [hC0] at this; simp at this
    rw [he] at hcE; rw [hfe] at hcF; rw [hC0] at hN
    simp at hcE hcF hN
    rw [if_pos hm]; omega
  · refine ⟨str_deg hS hv (fun i hi => by rw [hd3 i hi]; omega), ?_⟩
    rw [Finset.sum_congr rfl hd3, Finset.sum_const, smul_eq_mul, h4] at hH
    rw [hf0] at hcF; simp at hcF
    rw [if_neg (show ¬ n % 3 = 0 by omega), if_pos hm]; omega
  · refine ⟨str_deg hS hv (fun i hi => by rw [hd3 i hi]; omega), ?_⟩
    rw [Finset.sum_congr rfl hd3, Finset.sum_const, smul_eq_mul, h8] at hH
    rw [hf0] at hcF; simp at hcF
    rw [if_neg (show ¬ n % 3 = 0 by omega), if_neg (show ¬ n % 3 = 1 by omega)]; omega
  · refine ⟨str_deg hS hv (fun i hi => by rw [hdb i hi]; split_ifs <;> omega), ?_⟩
    rw [Finset.sum_congr rfl hdb, sum_ite_eq_b hbC, h5] at hH
    rw [hf0] at hcF; simp at hcF
    rw [if_neg (show ¬ n % 3 = 0 by omega), if_neg (show ¬ n % 3 = 1 by omega)]; omega
  · have hTf : T ∈ faces := by rw [hfT]; simp
    obtain ⟨hTC, hT3, _⟩ := hfa T hTf
    refine ⟨str_deg hS hv (fun i hi => ?_), ?_⟩
    · rw [hdT i hi]
      split_ifs with h
      · have := hT2 T hTf i h.1; omega
      · omega
    · have := sum_ite_T hTC hbT hT3
      rw [Finset.sum_congr rfl hdT] at hH
      rw [h8] at this
      rw [hfT] at hcF; simp at hcF
      rw [if_neg (show ¬ n % 3 = 0 by omega), if_neg (show ¬ n % 3 = 1 by omega)]; omega
  · have hTf : T ∈ faces := by rw [hfTU]; simp
    have hUf : U ∈ faces := by rw [hfTU]; simp
    obtain ⟨hTC, hT3, hTe⟩ := hfa T hTf
    obtain ⟨hUC, hU3, hUe⟩ := hfa U hUf
    have hne : T ≠ U := by
      intro h; rw [h, Finset.inter_self, hU3] at hI; omega
    refine ⟨str_deg hS hv (fun i hi => ?_), ?_⟩
    · rw [hCTU, Finset.mem_union] at hi
      rcases hi with hi | hi
      · have := pairs_through edges T hTe hi
        have := hT2 T hTf i hi
        omega
      · have := pairs_through edges U hUe hi
        have := hT2 U hUf i hi
        omega
    · have hE6 : edges = T.powersetCard 2 ∪ U.powersetCard 2 := by
        ext A; rw [hedTU, Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]; tauto
      have hdisj : Disjoint (T.powersetCard 2) (U.powersetCard 2) := by
        rw [Finset.disjoint_left]
        intro A hA hA'
        rw [Finset.mem_powersetCard] at hA hA'
        have := Finset.card_le_card (Finset.subset_inter hA.1 hA'.1)
        omega
      have hEc : edges.card = 6 := by
        rw [hE6, Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
          hT3, hU3]
        rfl
      have hFc : faces.card = 2 := by rw [hfTU, Finset.card_pair hne]
      have hCc : C.card = 5 := by
        have := Finset.card_union_add_card_inter T U
        rw [← hCTU] at this; omega
      rw [if_neg (show ¬ n % 3 = 0 by omega), if_neg (show ¬ n % 3 = 1 by omega)]; omega

theorem her_shape (hS : Str C blocks edges faces) (hv : ∀ A, c A = if cond blocks edges faces A then 1 else 0) :
    Her c := by
  obtain ⟨hB, _, _, hed, hfa⟩ := hS
  intro A B hAB
  rw [hv A, hv B]
  by_cases hcB : cond blocks edges faces B
  · rw [if_pos hcB]
    have : cond blocks edges faces A := by
      have hc := Finset.card_le_card hAB
      by_cases h0 : A = ∅
      · exact Or.inl h0
      by_cases h1 : A.card = 1
      · exact Or.inr (Or.inl h1)
      have hA2 : 2 ≤ A.card := by
        have : A.card ≠ 0 := fun h => h0 (Finset.card_eq_zero.mp h)
        omega
      rcases hcB with h | h | ⟨B', hB', hBB'⟩ | h | h
      · rw [h] at hAB; exact absurd (Finset.subset_empty.mp hAB) h0
      · omega
      · exact Or.inr (Or.inr (Or.inl ⟨B', hB', hAB.trans hBB'⟩))
      · have h2 := (hed B h).2
        have : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inl (this ▸ h))))
      · obtain ⟨_, h3, hp⟩ := hfa B h
        by_cases hA3 : A.card = 3
        · have : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
          exact Or.inr (Or.inr (Or.inr (Or.inr (this ▸ h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (hp A hAB (by omega)))))
    rw [if_pos this]
  · rw [if_neg hcB]; exact Nat.zero_le _

end shp

theorem edge_nb {n : ℕ} {E F : Finset (Finset (Fin n))} (hx : Cx E F) {A : Finset (Fin n)} (hA : A ∈ E)
    {x y : Fin n} (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y) : y ∈ nb E x := by
  have hsub : ({x, y} : Finset (Fin n)) ⊆ A := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have heq : ({x, y} : Finset (Fin n)) = A :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hx.e2 A hA, Finset.card_pair hxy])
  exact mem_nb.mpr ⟨Ne.symm hxy, heq ▸ hA⟩

theorem not_cv {n : ℕ} {E F : Finset (Finset (Fin n))} {x : Fin n} (h : x ∉ Cv E F) :
    ∃ B ∈ Bk E F, x ∈ B := by
  rw [mem_cv] at h
  push Not at h
  exact h

theorem shape_of_eq {n : ℕ} (c : Finset (Fin n) → ℕ) (hc : Her c) (hd : ∀ i, 4 ≤ deg c i) (hn : 0 < n)
    (heq : 3 * ∑ u, c u = 7 * n + 3 + ex n) : Shape c := by
  have hf := (gen c hc hd hn).2 heq
  have hx := flat_cx hc hd hf
  have hs := flat_sum hf
  have hce : 3 * ((EE c).card + (FF c).card) = 4 * n + ex n := by omega
  have ce := core_eq hx hce
  have hdg : ∀ i ∈ Cv (EE c) (FF c), dd ((EE c).filter (fun A => A ⊆ Cv (EE c) (FF c))) i = dd (EE c) i :=
    fun i hi => deg_cv hx hi
  refine ⟨Cv (EE c) (FF c), Bk (EE c) (FF c), (EE c).filter (fun A => A ⊆ Cv (EE c) (FF c)),
    (FF c).filter (fun T => T ⊆ Cv (EE c) (FF c)), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro B hB
    exact ⟨hx.f3 B (bk_sub hB), Finset.disjoint_left.mpr (fun j hj hjC => (mem_cv.mp hjC) B hB hj)⟩
  · intro A hA B hB hne
    exact bk_disj hx hA hB hne
  · intro i
    by_cases h : i ∈ Cv (EE c) (FF c)
    · exact Or.inl h
    · exact Or.inr (not_cv h)
  · intro A hA
    rw [Finset.mem_filter] at hA
    exact ⟨hA.2, hx.e2 A hA.1⟩
  · intro T hT
    rw [Finset.mem_filter] at hT
    exact ⟨hT.2, hx.f3 T hT.1, fun A hA h2 => Finset.mem_filter.mpr ⟨hx.fe T hT.1 A hA h2, hA.trans hT.2⟩⟩
  · intro A
    have key : cond (Bk (EE c) (FF c)) ((EE c).filter (fun A => A ⊆ Cv (EE c) (FF c)))
        ((FF c).filter (fun T => T ⊆ Cv (EE c) (FF c))) A ↔
        (A.card = 0 ∨ A.card = 1 ∨ A ∈ EE c ∨ A ∈ FF c) := by
      unfold cond
      constructor
      · rintro (h | h | ⟨B, hB, hAB⟩ | h | h)
        · left; rw [h]; rfl
        · exact Or.inr (Or.inl h)
        · have hB3 := hx.f3 B (bk_sub hB)
          have hle := Finset.card_le_card hAB
          obtain h0 | h1 | h2 | h3 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl (hx.fe B (bk_sub hB) A hAB h2)))
          · have : A = B := Finset.eq_of_subset_of_card_le hAB (by omega)
            exact Or.inr (Or.inr (Or.inr (this ▸ bk_sub hB)))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp h).1))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mp h).1))
      · rintro (h0 | h1 | hE | hF)
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr (Or.inl h1)
        · by_cases hAC : A ⊆ Cv (EE c) (FF c)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hE, hAC⟩))))
          · obtain ⟨x, hxA, hxC⟩ := Finset.not_subset.mp hAC
            obtain ⟨B, hB, hxB⟩ := not_cv hxC
            refine Or.inr (Or.inr (Or.inl ⟨B, hB, fun y hy => ?_⟩))
            by_cases hyx : y = x
            · exact hyx ▸ hxB
            · exact nb_bk hx hB hxB (edge_nb hx hE hxA hy (Ne.symm hyx))
        · by_cases hAC : A ⊆ Cv (EE c) (FF c)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hF, hAC⟩))))
          · obtain ⟨x, hxA, hxC⟩ := Finset.not_subset.mp hAC
            obtain ⟨B, hB, hxB⟩ := not_cv hxC
            have : A = B := (bk_vertex hx hB hxB).1 A hF hxA
            exact Or.inr (Or.inr (Or.inl ⟨B, hB, this ▸ le_refl A⟩))
    have hEn : A ∈ EE c → A.card = 2 := fun h => hx.e2 A h
    have hFn : A ∈ FF c → A.card = 3 := fun h => hx.f3 A h
    rw [flat_val hf A]
    by_cases h : cond (Bk (EE c) (FF c)) ((EE c).filter (fun A => A ⊆ Cv (EE c) (FF c)))
        ((FF c).filter (fun T => T ⊆ Cv (EE c) (FF c))) A
    · rw [if_pos h]
      rcases key.mp h with h0 | h1 | hE | hF
      · rw [if_pos h0, if_neg (show ¬ A.card = 1 by omega), if_neg (fun h' => by have := hEn h'; omega),
          if_neg (fun h' => by have := hFn h'; omega)]
      · rw [if_neg (show ¬ A.card = 0 by omega), if_pos h1, if_neg (fun h' => by have := hEn h'; omega),
          if_neg (fun h' => by have := hFn h'; omega)]
      · have := hEn hE
        rw [if_neg (show ¬ A.card = 0 by omega), if_neg (show ¬ A.card = 1 by omega), if_pos hE,
          if_neg (fun h' => by have := hFn h'; omega)]
      · have := hFn hF
        rw [if_neg (show ¬ A.card = 0 by omega), if_neg (show ¬ A.card = 1 by omega),
          if_neg (fun h' => by have := hEn h'; omega), if_pos hF]
    · rw [if_neg h]
      have hn' := mt key.mpr h
      push Not at hn'
      rw [if_neg hn'.1, if_neg hn'.2.1, if_neg hn'.2.2.1, if_neg hn'.2.2.2]
  · rcases ce with ⟨hm, h0⟩ | ⟨hm, h4, hf0, hd3⟩ | ⟨hm, ⟨h8, hf0, hd3⟩ | ⟨h5, hf0, b, hbC, hdb⟩ |
        ⟨h8, T, hfT, b, hbT, hdT⟩ | ⟨T, U, hfTU, hI, hCU, hedge⟩⟩
    · exact Or.inl ⟨hm, h0⟩
    · exact Or.inr (Or.inl ⟨hm, h4, hf0, fun i hi => (hdg i hi).trans (hd3 i hi)⟩)
    · exact Or.inr (Or.inr ⟨hm, Or.inl ⟨h8, hf0, fun i hi => (hdg i hi).trans (hd3 i hi)⟩⟩)
    · exact Or.inr (Or.inr ⟨hm, Or.inr (Or.inl ⟨h5, hf0, b, hbC, fun i hi => (hdg i hi).trans (hdb i hi)⟩)⟩)
    · exact Or.inr (Or.inr ⟨hm, Or.inr (Or.inr (Or.inl ⟨h8, T, hfT, b, hbT,
        fun i hi => (hdg i hi).trans (hdT i hi)⟩))⟩)
    · exact Or.inr (Or.inr ⟨hm, Or.inr (Or.inr (Or.inr ⟨T, U, hfTU, hI, hCU, hedge⟩))⟩)

def embL {n L : ℕ} (h : L ≤ n) : Fin L ↪ Fin n :=
  ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt h⟩, fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩

theorem blocks_part {n L : ℕ} (hL : L ≤ n) (hdvd : 3 ∣ L) : ∃ blocks : Finset (Finset (Fin n)),
    (∀ B ∈ blocks, B.card = 3 ∧ ∀ j ∈ B, j.val < L) ∧
    (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    (∀ i : Fin n, i.val < L → ∃ B ∈ blocks, i ∈ B) := by
  obtain ⟨blocks0, hcard, hdis, hcov⟩ := partOf (by norm_num : 0 < 3) hdvd
  refine ⟨blocks0.image (fun B => B.map (embL hL)), ?_, ?_, ?_⟩
  · intro X hX
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hX
    refine ⟨by rw [Finset.card_map, hcard B hB], fun j hj => ?_⟩
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hj
    exact k.isLt
  · intro X hX Y hY hne
    obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp hY
    have : B1 ≠ B2 := fun h => hne (h ▸ rfl)
    exact (Finset.disjoint_map (embL hL)).mpr (hdis B1 hB1 B2 hB2 this)
  · intro i hi
    obtain ⟨B, hB, hkB⟩ := hcov ⟨i.val, hi⟩
    refine ⟨B.map (embL hL), Finset.mem_image_of_mem _ hB, Finset.mem_map.mpr ⟨⟨i.val, hi⟩, hkB, ?_⟩⟩
    exact Fin.ext rfl

theorem card_tail {n L : ℕ} (hL : L ≤ n) :
    (Finset.univ.filter (fun i : Fin n => L ≤ i.val)).card = n - L := by
  have : Finset.univ.filter (fun i : Fin n => L ≤ i.val) =
      (Finset.univ : Finset (Fin (n - L))).image (fun j => (⟨L + j.val, by omega⟩ : Fin n)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨⟨i.val - L, by omega⟩, Fin.ext (by simp; omega)⟩
    · rintro ⟨j, rfl⟩
      simp
  rw [this, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro a b hab
  have := congrArg Fin.val hab
  simp only at this
  exact Fin.ext (by omega)

theorem exists_struct {n : ℕ} (hn : 3 ≤ n) : ∃ (C : Finset (Fin n)) (blocks edges faces : Finset (Finset (Fin n))),
    Str C blocks edges faces ∧ Res C edges faces := by
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  obtain ⟨L, hLn, hdvd, hLr⟩ : ∃ L, L ≤ n ∧ 3 ∣ L ∧
      ((n % 3 = 0 ∧ L = n) ∨ (n % 3 = 1 ∧ L + 4 = n) ∨ (n % 3 = 2 ∧ L + 5 = n)) := by
    rcases hmod with h | h | h
    · exact ⟨n, le_refl n, Nat.dvd_of_mod_eq_zero h, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨n - 4, by omega, Nat.dvd_of_mod_eq_zero (by omega), Or.inr (Or.inl ⟨h, by omega⟩)⟩
    · exact ⟨n - 5, by omega, Nat.dvd_of_mod_eq_zero (by omega), Or.inr (Or.inr ⟨h, by omega⟩)⟩
  obtain ⟨blocks, hbc, hbd, hbcov⟩ := blocks_part hLn hdvd
  let C := Finset.univ.filter (fun i : Fin n => L ≤ i.val)
  have hCc : C.card = n - L := card_tail hLn
  have hmemC : ∀ i, i ∈ C ↔ L ≤ i.val := fun i => by simp [C]
  have hB : ∀ B ∈ blocks, B.card = 3 ∧ Disjoint B C := by
    intro B hB'
    refine ⟨(hbc B hB').1, Finset.disjoint_left.mpr (fun j hj hjC => ?_)⟩
    have := (hbc B hB').2 j hj
    rw [hmemC] at hjC
    omega
  have hcov : ∀ i : Fin n, i ∈ C ∨ ∃ B ∈ blocks, i ∈ B := by
    intro i
    by_cases h : L ≤ i.val
    · exact Or.inl ((hmemC i).mpr h)
    · exact Or.inr (hbcov i (by omega))
  rcases hLr with ⟨hm, rfl⟩ | ⟨hm, hL4⟩ | ⟨hm, hL5⟩
  · refine ⟨C, blocks, ∅, ∅, ⟨hB, hbd, hcov, by simp, by simp⟩, Or.inl ⟨hm, ?_⟩⟩
    rw [← Finset.card_eq_zero, hCc, Nat.sub_self]
  · refine ⟨C, blocks, C.powersetCard 2, ∅, ⟨hB, hbd, hcov, fun A hA => Finset.mem_powersetCard.mp hA, by simp⟩,
      Or.inr (Or.inl ⟨hm, by omega, rfl, fun i hi => ?_⟩)⟩
    rw [pairs_exact C hi, hCc]
    omega
  · let a : Fin 5 → Fin n := fun k => ⟨L + k.val, by omega⟩
    let T : Finset (Fin n) := {a 0, a 1, a 2}
    let U : Finset (Fin n) := {a 2, a 3, a 4}
    have hav : ∀ k, (a k).val = L + k.val := fun k => rfl
    have hane : ∀ k l, k ≠ l → a k ≠ a l := by
      intro k l hkl h
      have := congrArg Fin.val h
      rw [hav, hav] at this
      exact hkl (Fin.ext (by omega))
    have hT3 : T.card = 3 := Finset.card_eq_three.mpr ⟨a 0, a 1, a 2, hane 0 1 (by decide), hane 0 2 (by decide),
      hane 1 2 (by decide), rfl⟩
    have hU3 : U.card = 3 := Finset.card_eq_three.mpr ⟨a 2, a 3, a 4, hane 2 3 (by decide), hane 2 4 (by decide),
      hane 3 4 (by decide), rfl⟩
    have hmemT : ∀ x, x ∈ T ↔ x.val = L ∨ x.val = L + 1 ∨ x.val = L + 2 := by
      intro x
      simp only [T, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hav]
      simp
    have hmemU : ∀ x, x ∈ U ↔ x.val = L + 2 ∨ x.val = L + 3 ∨ x.val = L + 4 := by
      intro x
      simp only [U, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, hav]
      simp
    have hCTU : C = T ∪ U := by
      ext x
      rw [Finset.mem_union, hmemC, hmemT, hmemU]
      have := x.isLt
      omega
    have hI : (T ∩ U).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨a 2, ?_⟩
      ext x
      rw [Finset.mem_inter, hmemT, hmemU, Finset.mem_singleton, Fin.ext_iff, hav]
      simp only [Fin.val_two]
      constructor
      · intro h; omega
      · intro h; omega
    have hTC : T ⊆ C := hCTU ▸ Finset.subset_union_left
    have hUC : U ⊆ C := hCTU ▸ Finset.subset_union_right
    refine ⟨C, blocks, T.powersetCard 2 ∪ U.powersetCard 2, {T, U}, ⟨hB, hbd, hcov, ?_, ?_⟩,
      Or.inr (Or.inr ⟨hm, Or.inr (Or.inr (Or.inr ⟨T, U, rfl, hI, hCTU, ?_⟩))⟩)⟩
    · intro A hA
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard] at hA
      rcases hA with h | h
      · exact ⟨h.1.trans hTC, h.2⟩
      · exact ⟨h.1.trans hUC, h.2⟩
    · intro X hX
      rw [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact ⟨hTC, hT3, fun A hA h2 => Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨hA, h2⟩)⟩
      · exact ⟨hUC, hU3, fun A hA h2 => Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨hA, h2⟩)⟩
    · intro A
      rw [Finset.mem_union, Finset.mem_powersetCard, Finset.mem_powersetCard]
      tauto

def cnt {n m : ℕ} (row : Fin m → Finset (Fin n)) (u : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun k => row k = u)).card

theorem exists_opt {n : ℕ} (hn : 3 ≤ n) : ∃ (m : ℕ) (row : Fin m → Finset (Fin n)),
    (∀ i, 4 ≤ pm (cnt row) i) ∧ 3 * m = 7 * n + 3 + ex n := by
  obtain ⟨C, blocks, edges, faces, hS, hR⟩ := exists_struct hn
  obtain ⟨m, row, -, hrow⟩ := rowsOf (Finset.univ.filter (fun u => cond blocks edges faces u))
  have hv : ∀ A, cnt row A = if cond blocks edges faces A then 1 else 0 := by
    intro A
    unfold cnt
    rw [hrow]
    by_cases h : cond blocks edges faces A
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), if_pos h]
    · rw [if_neg (fun h' => h (Finset.mem_filter.mp h').2), if_neg h]
  have her := her_shape hS hv
  obtain ⟨hd, hsum⟩ := eq_of_shape ⟨C, blocks, edges, faces, hS, hv, hR⟩
  refine ⟨m, row, fun i => by rw [pmHer _ her i]; exact hd i, ?_⟩
  rw [← totalSum row (cnt row) (fun u => rfl)]
  exact hsum

theorem lower_row {n k : ℕ} (hn : 0 < n) (other : Fin k → Finset (Fin n)) (h : ∀ i, 4 ≤ pm (cnt other) i) :
    7 * n + 3 + ex n ≤ 3 * k := by
  obtain ⟨c', her, hsum, hpm⟩ := compress _ (cnt other) rfl
  have hd : ∀ i, 4 ≤ deg c' i := fun i => by rw [← pmHer c' her i]; exact (h i).trans (hpm i)
  have := (gen c' her hd hn).1
  rw [hsum, totalSum other (cnt other) (fun u => rfl)] at this
  exact this

def Shape2 {n : ℕ} (c : Finset (Fin n) → ℕ) : Prop :=
  ∃ (C : Finset (Fin n)) (blocks edges faces : Finset (Finset (Fin n))),
      (∀ B ∈ blocks, B.card = 3 ∧ Disjoint B C) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin n, i ∈ C ∨ ∃ B ∈ blocks, i ∈ B) ∧
      (∀ A ∈ edges, A ⊆ C ∧ A.card = 2) ∧
      (∀ T ∈ faces, T ⊆ C ∧ T.card = 3 ∧ ∀ A ⊆ T, A.card = 2 → A ∈ edges) ∧
      (∀ A : Finset (Fin n), c A =
        if A = ∅ ∨ A.card = 1 ∨ (∃ B ∈ blocks, A ⊆ B) ∨ A ∈ edges ∨ A ∈ faces
        then 1 else 0) ∧
      ((n % 3 = 0 ∧ C = ∅) ∨
       (n % 3 = 1 ∧ C.card = 4 ∧ faces = ∅ ∧ ∀ i ∈ C, (edges.filter (fun A => i ∈ A)).card = 3) ∨
       (n % 3 = 2 ∧
         ((C.card = 8 ∧ faces = ∅ ∧ ∀ i ∈ C, (edges.filter (fun A => i ∈ A)).card = 3) ∨
          (C.card = 5 ∧ faces = ∅ ∧ ∃ b ∈ C, ∀ i ∈ C, (edges.filter (fun A => i ∈ A)).card = if i = b then 4 else 3) ∨
          (C.card = 8 ∧ ∃ T : Finset (Fin n), faces = {T} ∧ ∃ b ∈ T,
            ∀ i ∈ C, (edges.filter (fun A => i ∈ A)).card = if i ∈ T ∧ i ≠ b then 2 else 3) ∨
          (∃ T U : Finset (Fin n), faces = {T,U} ∧ (T ∩ U).card = 1 ∧ C = T ∪ U ∧
            ∀ A : Finset (Fin n), A ∈ edges ↔ A.card = 2 ∧ (A ⊆ T ∨ A ⊆ U)))))

theorem shape_iff {n : ℕ} (c : Finset (Fin n) → ℕ) : Shape c ↔ Shape2 c := by
  unfold Shape Shape2 Str cond Res dd
  constructor
  · rintro ⟨C, b, e, f, ⟨h1, h2, h3, h4, h5⟩, h6, h7⟩
    exact ⟨C, b, e, f, h1, h2, h3, h4, h5, fun A => (h6 A).trans (by split_ifs <;> rfl), h7⟩
  · rintro ⟨C, b, e, f, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨C, b, e, f, ⟨h1, h2, h3, h4, h5⟩, fun A => (h6 A).trans (by split_ifs <;> rfl), h7⟩

end

end PEqualNP.Outside.L_meta_57326

theorem PEqualNP.Outside.L_meta_57326 : ∀ n : Nat, 3 ≤ n →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 4 → ∀ (S : W) (p : Nat),
      let bit := fun (i : Fin n) (x : W) => decide (i ∈ x)
      let neg := fun (i : Fin n) (x : W) => !(bit i x)
      let raw : Finset (W → Bool) := {fun _ => false, fun _ => true} ∪ Finset.univ.image bit
      let L := (raw ∪ S.image neg).toList
      (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack L.length C ∧
        C.output < L.length+C.size ∧ C.size ≤ p ∧ ∀ i : Fin n, ∃ j < L.length+C.size,
          ∀ k : Fin m, k ∉ lost → (C.wires (L.map (fun g => g (row k)))).getD j false = neg i (row k)) ↔
        S = Finset.univ
  let counts := fun (m : Nat) (row : Fin m → W) (A : W) =>
    (Finset.univ.filter (fun k => row k = A)).card
  ∀ (m : Nat) (row : Fin m → W),
    (∀ A B : W, A ⊆ B → counts m row B ≤ counts m row A) →
    ((keeps m row ∧ (∀ (k : Nat) (other : Fin k → W), keeps k other → m ≤ k)) ↔
    ∃ (C : W) (blocks edges faces : Finset W),
      (∀ B ∈ blocks, B.card = 3 ∧ Disjoint B C) ∧
      (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin n, i ∈ C ∨ ∃ B ∈ blocks, i ∈ B) ∧
      (∀ A ∈ edges, A ⊆ C ∧ A.card = 2) ∧
      (∀ T ∈ faces, T ⊆ C ∧ T.card = 3 ∧ ∀ A ⊆ T, A.card = 2 → A ∈ edges) ∧
      (∀ A : W, counts m row A =
        if A = ∅ ∨ A.card = 1 ∨ (∃ B ∈ blocks, A ⊆ B) ∨ A ∈ edges ∨ A ∈ faces
        then 1 else 0) ∧
      let deg := fun i : Fin n => (edges.filter (fun A => i ∈ A)).card
      ((n % 3 = 0 ∧ C = ∅) ∨
       (n % 3 = 1 ∧ C.card = 4 ∧ faces = ∅ ∧ ∀ i ∈ C, deg i = 3) ∨
       (n % 3 = 2 ∧
         ((C.card = 8 ∧ faces = ∅ ∧ ∀ i ∈ C, deg i = 3) ∨
          (C.card = 5 ∧ faces = ∅ ∧ ∃ b ∈ C, ∀ i ∈ C, deg i = if i = b then 4 else 3) ∨
          (C.card = 8 ∧ ∃ T : W, faces = {T} ∧ ∃ b ∈ T,
            ∀ i ∈ C, deg i = if i ∈ T ∧ i ≠ b then 2 else 3) ∨
          (∃ T U : W, faces = {T,U} ∧ (T ∩ U).card = 1 ∧ C = T ∪ U ∧
            ∀ A : W, A ∈ edges ↔ A.card = 2 ∧ (A ⊆ T ∨ A ⊆ U)))))) := by
  intro n hn3
  dsimp only
  have hcl : ∀ (m : ℕ) (row : Fin m → Finset (Fin n)) (u : Finset (Fin n)),
      (@Finset.filter _ (fun k => row k = u) (fun k => Classical.propDecidable (row k = u)) Finset.univ).card =
      PEqualNP.Outside.L_meta_57326.cnt row u := by
    intro m row u
    unfold PEqualNP.Outside.L_meta_57326.cnt
    rw [Finset.filter_congr_decidable]
  intro m row hher
  simp only [hcl] at hher ⊢
  have her : PEqualNP.Outside.L_meta_57326.Her (PEqualNP.Outside.L_meta_57326.cnt row) := fun A B h => hher A B h
  have hn : 0 < n := by omega
  constructor
  · rintro ⟨hk, hmin⟩
    have h1 : ∀ i, 4 ≤ PEqualNP.Outside.L_meta_57326.pm (PEqualNP.Outside.L_meta_57326.cnt row) i :=
      (PEqualNP.Outside.L_meta_57326.keepsIff n 3 m row (PEqualNP.Outside.L_meta_57326.cnt row) (fun u => rfl)).mp hk
    have hd : ∀ i, 4 ≤ PEqualNP.Outside.L_meta_57326.deg (PEqualNP.Outside.L_meta_57326.cnt row) i := fun i => by
      rw [← PEqualNP.Outside.L_meta_57326.pmHer _ her i]; exact h1 i
    obtain ⟨m0, row0, hk0, hm0⟩ := PEqualNP.Outside.L_meta_57326.exists_opt hn3
    have hle : m ≤ m0 := hmin m0 row0 ((PEqualNP.Outside.L_meta_57326.keepsIff n 3 m0 row0 (PEqualNP.Outside.L_meta_57326.cnt row0) (fun u => rfl)).mpr hk0)
    have hlow := (PEqualNP.Outside.L_meta_57326.gen _ her hd hn).1
    rw [PEqualNP.Outside.L_meta_57326.totalSum row (PEqualNP.Outside.L_meta_57326.cnt row) (fun u => rfl)] at hlow
    have heq : 3 * ∑ u, PEqualNP.Outside.L_meta_57326.cnt row u = 7 * n + 3 + PEqualNP.Outside.L_meta_57326.ex n := by
      rw [PEqualNP.Outside.L_meta_57326.totalSum row (PEqualNP.Outside.L_meta_57326.cnt row) (fun u => rfl)]; omega
    have hs := (PEqualNP.Outside.L_meta_57326.shape_iff _).mp (PEqualNP.Outside.L_meta_57326.shape_of_eq _ her hd hn heq)
    unfold PEqualNP.Outside.L_meta_57326.Shape2 at hs
    convert hs
  · intro hs
    have hs2 : PEqualNP.Outside.L_meta_57326.Shape2 (PEqualNP.Outside.L_meta_57326.cnt row) := by
      unfold PEqualNP.Outside.L_meta_57326.Shape2
      convert hs
    obtain ⟨hd, hsum⟩ := PEqualNP.Outside.L_meta_57326.eq_of_shape ((PEqualNP.Outside.L_meta_57326.shape_iff _).mpr hs2)
    rw [PEqualNP.Outside.L_meta_57326.totalSum row (PEqualNP.Outside.L_meta_57326.cnt row) (fun u => rfl)] at hsum
    refine ⟨(PEqualNP.Outside.L_meta_57326.keepsIff n 3 m row (PEqualNP.Outside.L_meta_57326.cnt row) (fun u => rfl)).mpr (fun i => by rw [PEqualNP.Outside.L_meta_57326.pmHer _ her i]; exact hd i), ?_⟩
    intro k other hk
    have := PEqualNP.Outside.L_meta_57326.lower_row hn other ((PEqualNP.Outside.L_meta_57326.keepsIff n 3 k other (PEqualNP.Outside.L_meta_57326.cnt other) (fun u => rfl)).mp hk)
    omega
