import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.Helpers.GraphSampleDistance

namespace PEqualNP.Outside.L_meta_57310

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

end PEqualNP.Outside.L_meta_57310

theorem PEqualNP.Outside.L_meta_57310 : ∀ (n t : Nat), 0 < n → 0 < t →
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let W := Finset (Fin n)
  let keeps := fun (m : Nat) (row : Fin m → W) =>
    ∀ (lost : Finset (Fin m)), lost.card < 2^(t-1) → ∀ (S : W) (p : Nat),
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
  let partition := fun (blocks : Finset W) =>
    (∀ A ∈ blocks, A.card = t) ∧
    (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
    (∀ i : Fin n, ∃ A ∈ blocks, i ∈ A)
  let weight := fun (blocks : Finset W) (A : W) =>
    if A = ∅ ∨ (∃ B ∈ blocks, A ⊆ B) then 1 else 0
  (∀ (m : Nat) (row : Fin m → W), keeps m row → t+n*(2^t-1) ≤ t*m) ∧
    ((∃ (m : Nat) (row : Fin m → W), keeps m row ∧ t*m = t+n*(2^t-1)) ↔ t ∣ n) ∧
    ∀ (m : Nat) (row : Fin m → W),
      (∀ A B : W, A ⊆ B → counts m row B ≤ counts m row A) →
      ((keeps m row ∧ t*m = t+n*(2^t-1)) ↔
        ∃ blocks : Finset W, partition blocks ∧ ∀ A : W, counts m row A = weight blocks A) := by
  intro n t hn ht
  dsimp only
  have hcl : ∀ (m : ℕ) (row : Fin m → Finset (Fin n)) (u : Finset (Fin n)),
      (@Finset.filter _ (fun k => row k = u) (fun k => Classical.propDecidable (row k = u)) Finset.univ).card =
      (Finset.univ.filter (fun k => row k = u)).card := by
    intro m row u
    rw [Finset.filter_congr_decidable]
  refine ⟨?_, ?_, ?_⟩
  · intro m row hk
    have hc : ∀ u, (fun u => (Finset.univ.filter (fun k => row k = u)).card) u =
        (Finset.univ.filter (fun k => row k = u)).card := fun u => rfl
    have h1 := (PEqualNP.Outside.L_meta_57310.keepsIff n t m row _ hc).mp hk
    have := PEqualNP.Outside.L_meta_57310.boundNat hn ht _ h1
    rwa [PEqualNP.Outside.L_meta_57310.totalSum row _ hc] at this
  · constructor
    · rintro ⟨m, row, hk, he⟩
      have hc : ∀ u, (fun u => (Finset.univ.filter (fun k => row k = u)).card) u =
          (Finset.univ.filter (fun k => row k = u)).card := fun u => rfl
      have h1 := (PEqualNP.Outside.L_meta_57310.keepsIff n t m row _ hc).mp hk
      exact PEqualNP.Outside.L_meta_57310.eqDvd hn ht _ h1
        (by rw [PEqualNP.Outside.L_meta_57310.totalSum row _ hc]; exact he)
    · intro hdvd
      obtain ⟨blocks, hcard, hdis, hcov⟩ := PEqualNP.Outside.L_meta_57310.partOf ht hdvd
      obtain ⟨m, row, -, hrow⟩ := PEqualNP.Outside.L_meta_57310.rowsOf
        (Finset.univ.filter (fun u : Finset (Fin n) => u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B))
      have hc : ∀ u, (fun u => (Finset.univ.filter (fun k => row k = u)).card) u =
          (Finset.univ.filter (fun k => row k = u)).card := fun u => rfl
      have hw : ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) →
          (fun u => (Finset.univ.filter (fun k => row k = u)).card) u = 1) ∧
          (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) →
          (fun u => (Finset.univ.filter (fun k => row k = u)).card) u = 0) := by
        intro u
        simp only [hrow, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => if_pos h, fun h => if_neg h⟩
      obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_meta_57310.fromBlocks row _ hc blocks hcard hdis hcov hw
      exact ⟨m, row, (PEqualNP.Outside.L_meta_57310.keepsIff n t m row _ hc).mpr h1, h2⟩
  · intro m row hher
    have hc : ∀ u, (fun u => (Finset.univ.filter (fun k => row k = u)).card) u =
        (Finset.univ.filter (fun k => row k = u)).card := fun u => rfl
    simp only [hcl] at hher ⊢
    have her : PEqualNP.Outside.L_meta_57310.Her
        (fun u => (Finset.univ.filter (fun k => row k = u)).card) := fun A B h => hher A B h
    constructor
    · rintro ⟨hk, he⟩
      have h1 := (PEqualNP.Outside.L_meta_57310.keepsIff n t m row _ hc).mp hk
      have hd : ∀ i, 2 ^ (t-1) ≤ PEqualNP.Outside.L_meta_57310.deg
          (fun u => (Finset.univ.filter (fun k => row k = u)).card) i := fun i => by
        rw [← PEqualNP.Outside.L_meta_57310.pmHer _ her i]; exact h1 i
      obtain ⟨blocks, hcard, hdis, hcov, hw⟩ := PEqualNP.Outside.L_meta_57310.eqStruct hn ht _ her hd
        (by rw [PEqualNP.Outside.L_meta_57310.totalSum row _ hc]; exact he)
      refine ⟨blocks, ⟨hcard, hdis, hcov⟩, fun A => ?_⟩
      split_ifs with h
      · exact (hw A).1 h
      · exact (hw A).2 h
    · rintro ⟨blocks, ⟨hcard, hdis, hcov⟩, hwt⟩
      have hw : ∀ u, ((u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) →
          (fun u => (Finset.univ.filter (fun k => row k = u)).card) u = 1) ∧
          (¬(u = ∅ ∨ ∃ B ∈ blocks, u ⊆ B) →
          (fun u => (Finset.univ.filter (fun k => row k = u)).card) u = 0) := by
        intro u
        have := hwt u
        constructor
        · intro h
          rw [if_pos h] at this
          exact this
        · intro h
          rw [if_neg h] at this
          exact this
      obtain ⟨h1, h2⟩ := PEqualNP.Outside.L_meta_57310.fromBlocks row _ hc blocks hcard hdis hcov hw
      exact ⟨(PEqualNP.Outside.L_meta_57310.keepsIff n t m row _ hc).mpr h1, h2⟩
