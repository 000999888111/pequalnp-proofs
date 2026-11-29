import PEqualNP.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_2507_aux.Base

open Finset

lemma gap_for_powers (A B : ℝ) (m : ℕ) (nonnegative : 0 ≤ B) (ordered : B ≤ A) :
    (m:ℝ)*B^(m-1)*(A-B) ≤ A^m-B^m := by
  have summand (i : ℕ) (hi : i ∈ range m) : B^(m-1) ≤ A^i * B^(m-1-i) := by
    have enough : i ≤ m-1 := by have := mem_range.mp hi; omega
    calc
      B^(m-1) = B^i * B^(m-1-i) := by rw [←pow_add,show i+(m-1-i) = m-1 by omega]
      _ ≤ A^i * B^(m-1-i) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonnegative ordered _)
        (pow_nonneg nonnegative _)
  have sumBound : ∑ i ∈ range m, B^(m-1) ≤ ∑ i ∈ range m, A^i*B^(m-1-i) :=
    sum_le_sum summand
  simp only [sum_const,card_range,nsmul_eq_mul] at sumBound
  calc
    (m:ℝ)*B^(m-1)*(A-B) ≤ (∑ i ∈ range m, A^i*B^(m-1-i))*(A-B) :=
      mul_le_mul_of_nonneg_right sumBound (sub_nonneg.mpr ordered)
    _ = A^m-B^m := geom_sum₂_mul _ _ _

lemma discrete_even_growth (n : ℕ) (positive : 0<n) {A B : ℝ}
    (lower : 2 ≤ B) (gap : 1/(n:ℝ) ≤ A-B) :
    (3:ℝ) * 2^(3*n-1) ≤ A^(3*n)-B^(3*n) := by
  have nPos : (0:ℝ) < (n:ℝ) := by exact_mod_cast positive
  have difference : 0 ≤ A-B := le_trans (by positivity : 0 ≤ 1/(n:ℝ)) gap
  have base : (2:ℝ)^(3*n-1) ≤ B^(3*n-1) := pow_le_pow_left₀ (by norm_num) lower _
  have id : (3*(n:ℝ))* (1/(n:ℝ)) = 3 := by field_simp
  calc
    (3:ℝ) * 2^(3*n-1) = (3*(n:ℝ))* (2:ℝ)^(3*n-1) * (1/(n:ℝ)) := by
      linear_combination -(2:ℝ)^(3*n-1) * id
    _ ≤ (3*(n:ℝ))* B^(3*n-1) * (A-B) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left base (by positivity)
      · exact gap
      · positivity
      · positivity
    _ ≤ A^(3*n)-B^(3*n) := by
      simpa using gap_for_powers A B (3*n) (by linarith) (sub_nonneg.mp difference)

lemma sign_filter_even (n : ℕ) (positive : 0<n) (even : Even (3*n)) {A B C D E F : ℝ}
    (bLarge : 2 ≤ B) (gap : 1/(n:ℝ) ≤ A-B) (cBound : 0 ≤ C ∧ C ≤ 2) (eBound : |E| ≤ 1) :
    0 < A^(3*n)-B^(3*n)-C^(3*n)+D^(3*n)-E^(3*n)+F^(3*n) := by
  have left := discrete_even_growth n positive bLarge gap
  have Cpow := pow_le_pow_left₀ cBound.1 cBound.2 (3*n)
  have Epow : E^(3*n) ≤ 1 := by
    have absEven : |E|^(3*n) = E^(3*n) := by
      rw [←abs_pow,abs_of_nonneg (even.pow_nonneg E)]
    rw [←absEven]
    simpa using pow_le_pow_left₀ (abs_nonneg E) eBound (3*n)
  have nonD := even.pow_nonneg D
  have nonF := even.pow_nonneg F
  have twoPowers : (2:ℝ)^(3*n) = 2 * (2:ℝ)^(3*n-1) := by
    rw [←pow_succ',show 3*n-1+1=3*n by omega]
  have large : 1 < (2:ℝ)^(3*n-1) := by
    exact one_lt_pow₀ (by norm_num) (by omega : 3*n-1 ≠ 0)
  linarith

open Real

lemma sine_sixth_lower {x : ℝ} (low : 0 ≤ x) (high : x ≤ π/6) :
    (3/π)*x ≤ sin x := by
  let b : ℝ := 6*x/π
  have bLo : 0 ≤ b := by dsimp [b]; positivity
  have bHi : b ≤ 1 := by
    dsimp [b]
    exact (div_le_iff₀ pi_pos).2 (by linarith)
  have left : (0:ℝ) ∈ Set.Icc 0 π := ⟨le_rfl,pi_pos.le⟩
  have right : π/6 ∈ Set.Icc (0:ℝ) π := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have concave := strictConcaveOn_sin_Icc.concaveOn.2 left right
    (sub_nonneg.mpr bHi) bLo (show (1-b)+b=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,mul_zero,sin_pi_div_six] at concave
  have arg : b*(π/6) = x := by dsimp [b]; field_simp <;> ring
  have coeff : b*(1/2) = (3/π)*x := by dsimp [b]; ring
  rw [arg,coeff] at concave
  exact concave

noncomputable def central (x : ℝ) := 1 + 2*cos x
noncomputable def near (x : ℝ) := 1 + 2*cos (π/3-x)
noncomputable def outsideNear (x : ℝ) := 1 + 2*cos (π/3+x)
noncomputable def outer (x : ℝ) := 1 + 2*cos (2*π/3+x)
noncomputable def opposite (x : ℝ) := 1 - 2*cos x
noncomputable def inner (x : ℝ) := 1 + 2*cos (2*π/3-x)

lemma six_angle_gap (x : ℝ) : central x-near x = 2*sin (π/6-x) := by
  unfold central near
  have identity := Real.cos_sub_cos (x:=x) (y:=π/3-x)
  rw [show (x+(π/3-x))/2 = π/6 by ring,
      show (x-(π/3-x))/2 = -(π/6-x) by ring,sin_pi_div_six,sin_neg] at identity
  linarith

noncomputable def sampleAngle (n j : ℕ) : ℝ := π*(j:ℝ)/(6*(n:ℝ))

lemma sampleAngle_range {n j : ℕ} (positive : 0<n) (hi : j≤n) :
    0 ≤ sampleAngle n j ∧ sampleAngle n j ≤ π/6 := by
  have np : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
  have jn : (j:ℝ)≤(n:ℝ) := by exact_mod_cast hi
  unfold sampleAngle
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ)<6*(n:ℝ))).2
  calc
    π*(j:ℝ) ≤ π*(n:ℝ) := mul_le_mul_of_nonneg_left jn pi_pos.le
    _ = π/6*(6*(n:ℝ)) := by ring

lemma discrete_angle_gap {n j : ℕ} (positive : 0<n) (below : j<n) :
    1/(n:ℝ) ≤ central (sampleAngle n j)-near (sampleAngle n j) := by
  have np : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
  have jn : (j:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show j+1≤n by omega)
  have range := sampleAngle_range positive (le_of_lt below)
  rw [six_angle_gap]
  have small := sine_sixth_lower (x:=π/6-sampleAngle n j)
    (by linarith [range.2]) (by linarith [range.1])
  have coeff : 2 * ((3/π)*(π/6-sampleAngle n j)) = ((n:ℝ)-(j:ℝ))/(n:ℝ) := by
    unfold sampleAngle
    field_simp
    ring
  have half := mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ)≤2)
  rw [coeff] at half
  exact le_trans (div_le_div_of_nonneg_right (by linarith : (1:ℝ)≤(n:ℝ)-(j:ℝ)) np.le) half

noncomputable def evenFilter (m : ℕ) (x : ℝ) : ℝ :=
  (central x)^m - (near x)^m - (outsideNear x)^m + (outer x)^m - (opposite x)^m + (inner x)^m

noncomputable def oddFilter (m : ℕ) (x : ℝ) : ℝ :=
  (central x)^m + (near x)^m + (outsideNear x)^m + (outer x)^m + (opposite x)^m + (inner x)^m

lemma even_at_boundary (m : ℕ) : evenFilter m (π/6) = 0 := by
  have first : near (π/6) = central (π/6) := by unfold near central; rw [show π/3-π/6=π/6 by ring]
  have second : outsideNear (π/6) = inner (π/6) := by
    unfold outsideNear inner
    rw [show π/3+π/6=π/2 by ring,show 2*π/3-π/6=π/2 by ring]
  have third : outer (π/6) = opposite (π/6) := by
    unfold outer opposite
    rw [show 2*π/3+π/6=π-(π/6) by ring,cos_pi_sub]
    ring
  unfold evenFilter
  rw [first,second,third]
  ring

lemma even_inside {n j : ℕ} (positive : 0<n) (below : j<n) (even : Even (3*n)) :
    0 < evenFilter (3*n) (sampleAngle n j) := by
  have range := sampleAngle_range positive (le_of_lt below)
  have nearBound : 2 ≤ near (sampleAngle n j) := by
    unfold near
    have c := cos_le_cos_of_nonneg_of_le_pi (x:=π/3-sampleAngle n j) (y:=π/3)
      (by linarith [range.2,pi_pos]) (by linarith [pi_pos]) (by linarith [range.1])
    rw [cos_pi_div_three] at c
    linarith
  have thirdBound : 0 ≤ outsideNear (sampleAngle n j) ∧ outsideNear (sampleAngle n j) ≤ 2 := by
    unfold outsideNear
    have c1 := cos_le_cos_of_nonneg_of_le_pi (x:=π/3+sampleAngle n j) (y:=π/2)
      (by linarith [range.1,pi_pos]) (by linarith [pi_pos]) (by linarith [range.2])
    have c2 := cos_le_cos_of_nonneg_of_le_pi (x:=π/3) (y:=π/3+sampleAngle n j)
      (by linarith [pi_pos]) (by linarith [range.2,pi_pos]) (by linarith [range.1])
    rw [cos_pi_div_two] at c1
    rw [cos_pi_div_three] at c2
    constructor <;> linarith
  have oppositeBound : |opposite (sampleAngle n j)| ≤ 1 := by
    unfold opposite
    have upper := cos_le_one (sampleAngle n j)
    have lower := cos_le_cos_of_nonneg_of_le_pi (x:=sampleAngle n j) (y:=π/2)
      range.1 (by linarith [pi_pos]) (by linarith [range.2,pi_pos])
    rw [cos_pi_div_two] at lower
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact sign_filter_even n positive even nearBound (discrete_angle_gap positive below) thirdBound oppositeBound

lemma odd_everywhere {n j : ℕ} (positive : 0<n) (inside : j≤n) (odd : Odd (3*n)) :
    0 < oddFilter (3*n) (sampleAngle n j) := by
  let x := sampleAngle n j
  have range := sampleAngle_range positive inside
  have c := cos_le_cos_of_nonneg_of_le_pi (x:=x) (y:=π/3)
    range.1 (by linarith [pi_pos]) (by linarith [range.2,pi_pos])
  rw [cos_pi_div_three] at c
  have cBound : 2 ≤ central x := by unfold central; linarith
  have center : (8:ℝ) ≤ (central x)^(3*n) :=
    calc
      (8:ℝ) = (2:ℝ)^3 := by norm_num
      _ ≤ (2:ℝ)^(3*n) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (central x)^(3*n) := pow_le_pow_left₀ (by norm_num) cBound _
  have other (b : ℝ) (bound : -1 ≤ b) : -1 ≤ b^(3*n) := by
    simpa only [odd.neg_one_pow] using odd.pow_le_pow.mpr bound
  have nearB := other (near x) (by unfold near; linarith [neg_one_le_cos (π/3-x)])
  have nearC := other (outsideNear x) (by unfold outsideNear; linarith [neg_one_le_cos (π/3+x)])
  have farD := other (outer x) (by unfold outer; linarith [neg_one_le_cos (2*π/3+x)])
  have farE := other (opposite x) (by unfold opposite; linarith [cos_le_one x])
  have farF := other (inner x) (by unfold inner; linarith [neg_one_le_cos (2*π/3-x)])
  change 0 < oddFilter (3*n) x
  unfold oddFilter
  linarith


open Finset Real Complex

def direction (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def score (h : ℕ) (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, direction (moves i)

noncomputable def phase (angle : ℝ) (s : ℤ) : ℂ :=
  Complex.exp ((angle:ℂ)*Complex.I*(s:ℂ))

lemma phase_add (θ : ℝ) (a b : ℤ) : phase θ (a+b) = phase θ a * phase θ b := by
  unfold phase
  rw [Int.cast_add,mul_add,Complex.exp_add]

lemma phase_join (θ δ : ℝ) (s : ℤ) : phase (θ+δ) s = phase θ s * phase δ s := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,add_mul,Complex.exp_add]

lemma phase_sum {ι : Type} [Fintype ι] (θ : ℝ) (s : ι → ℤ) :
    phase θ (∑ i, s i) = ∏ i, phase θ (s i) := by
  unfold phase
  push_cast
  rw [mul_sum,Complex.exp_sum]

lemma three_moves (θ : ℝ) :
    (∑ m : Fin 3, phase θ (direction m)) = ((1+2*Real.cos θ:ℝ):ℂ) := by
  rw [Fin.sum_univ_three]
  have zero : direction 0 = 0 := by decide
  have plus : direction 1 = 1 := by decide
  have minus : direction 2 = -1 := by decide
  rw [zero,plus,minus]
  simp only [phase,Int.cast_zero,Int.cast_one,Int.cast_neg,mul_zero,mul_one,mul_neg,
    Complex.exp_zero, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  rw [Complex.exp_ofReal_mul_I]
  have neg : -((θ:ℂ)*Complex.I) = ((-θ:ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [neg,Complex.exp_ofReal_mul_I]
  rw [Real.cos_neg,Real.sin_neg]
  push_cast
  ring

lemma all_word_phases (h : ℕ) (θ : ℝ) :
    (∑ w : Fin h → Fin 3, phase θ (score h w)) = ((1+2*Real.cos θ:ℝ):ℂ)^h := by
  simp only [score,phase_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin h) (m : Fin 3) => phase θ (direction m))]
  simp only [three_moves,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

lemma sixthRootFilter (s r : ℤ) :
    (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (s-r)) =
      if s%6=r%6 then (6:ℂ) else 0 := by
  let x : ZMod 6 := ((s-r:ℤ):ZMod 6)
  have conversion : (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (s-r)) =
      ∑ t : ZMod 6, ZMod.stdAddChar (x*t) := by
    apply Fintype.sum_equiv (ZMod.finEquiv 6).toEquiv
    intro t
    change phase (π*(t.val:ℝ)/3) (s-r) = ZMod.stdAddChar (x*(ZMod.finEquiv 6) t)
    have coerced : (ZMod.finEquiv 6) t = (t.val:ZMod 6) := by
      apply ZMod.val_injective 6
      rw [ZMod.val_natCast_of_lt t.isLt]
      rfl
    rw [coerced]
    unfold phase
    have cast : x*(t.val:ZMod 6) = (((s-r)*(t.val:ℤ):ℤ):ZMod 6) := by simp [x]
    rw [cast,ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  rw [conversion]
  have test : x=0 ↔ s%6=r%6 := by
    dsimp [x]
    rw [Int.cast_sub, sub_eq_zero, ZMod.intCast_eq_intCast_iff']
    norm_num
  by_cases keep : x=0
  · simp [keep,test.mp keep]
  · have canceled := AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar 6 keep)
    simp only [AddChar.mulShift_apply] at canceled
    rw [if_neg (fun h => keep (test.mpr h))]
    simpa [mul_comm] using canceled

lemma filtered_eval (h : ℕ) (θ : ℝ) (r : ℤ) :
    (6:ℂ) * (∑ w : Fin h → Fin 3, if score h w % 6 = r%6 then phase θ (score h w) else 0) =
      ∑ t : Fin 6,
        phase (π*(t.val:ℝ)/3) (-r) * ((1+2*Real.cos (θ+π*(t.val:ℝ)/3):ℝ):ℂ)^h := by
  classical
  calc
    _ = ∑ w : Fin h → Fin 3,
        (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (score h w-r)) * phase θ (score h w) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro w _
      rw [sixthRootFilter]
      split_ifs <;> simp
    _ = ∑ t : Fin 6, ∑ w : Fin h → Fin 3,
        phase (π*(t.val:ℝ)/3) (-r) * phase (θ+π*(t.val:ℝ)/3) (score h w) := by
      simp only [sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro w _
      rw [sub_eq_add_neg,phase_add,phase_join]
      ring
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [←mul_sum,all_word_phases]


open Finset
open scoped ZMod

noncomputable def cyclicConv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (j : ZMod p) : ℂ :=
  ∑ t : ZMod p, a (j-t)*b t

lemma transform_conv {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) (k : ZMod p) :
    ZMod.dft (cyclicConv a b) k = ZMod.dft a k * ZMod.dft b k := by
  classical
  calc
    ZMod.dft (cyclicConv a b) k =
        ∑ t : ZMod p, ∑ j : ZMod p, ZMod.stdAddChar (-(j*k)) * (a (j-t)*b t) := by
      simp only [ZMod.dft_apply,smul_eq_mul,cyclicConv,mul_sum]
      rw [sum_comm]
    _ = ∑ t : ZMod p, ∑ i : ZMod p, ZMod.stdAddChar (-((i+t)*k)) * (a i*b t) := by
      apply sum_congr rfl
      intro t _
      symm
      apply Fintype.sum_equiv (Equiv.addRight t)
      intro i
      simp
    _ = ZMod.dft a k * ZMod.dft b k := by
      simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
      apply sum_congr rfl
      intro t _
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [add_mul,neg_add,AddChar.map_add_eq_mul]
      ring

def alternating {p : ℕ} (t : Fin p) : ℚ := (-1:ℚ)^t.val

lemma rank_from_zero {p : ℕ} (M : Matrix (Fin p) (Fin p) ℚ)
    (starts : ∀ w : Fin p → ℚ, (∀ j, (∑ t : Fin p, M j t*w t) = 0) ↔ ∀ t, w t = 0) :
    M.rank = p := by
  have kernel : LinearMap.ker M.mulVecLin = ⊥ := by
    ext w
    rw [LinearMap.mem_ker,Submodule.mem_bot]
    change (Matrix.mulVec M w = 0) ↔ w = 0
    rw [funext_iff,funext_iff]
    exact starts w
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [kernel,finrank_bot,add_zero] at dims
  change M.rank = Module.finrank ℚ (Fin p → ℚ) at dims
  simpa using dims

lemma rank_from_alternating {p : ℕ} (positive : 0<p) (M : Matrix (Fin p) (Fin p) ℚ)
    (starts : ∀ w : Fin p → ℚ, (∀ j, (∑ t : Fin p, M j t*w t) = 0) ↔
      ∃ a : ℚ, ∀ t, w t = a * alternating t) :
    M.rank = p-1 := by
  have alternateNonzero : (alternating : Fin p → ℚ) ≠ 0 := by
    intro eq
    have origin := congrFun eq ⟨0,positive⟩
    norm_num [alternating] at origin
  have kernel : LinearMap.ker M.mulVecLin = Submodule.span ℚ {alternating} := by
    ext w
    rw [LinearMap.mem_ker]
    change (Matrix.mulVec M w = 0) ↔ w ∈ Submodule.span ℚ {alternating}
    rw [funext_iff]
    change (∀ j, (∑ t : Fin p, M j t*w t) = 0) ↔ w ∈ Submodule.span ℚ {alternating}
    rw [starts,Submodule.mem_span_singleton]
    change (∃ a : ℚ, ∀ t, w t = a * alternating t) ↔ ∃ a : ℚ, a • alternating = w
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,funext fun t => (ha t).symm⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,fun _ => rfl⟩
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [kernel,finrank_span_singleton alternateNonzero] at dims
  change M.rank + 1 = Module.finrank ℚ (Fin p → ℚ) at dims
  simp at dims
  omega

open Finset Real Complex

def boundaryResidue (n : ℕ) : ℤ := 3*(n:ℤ)-3

def acceptedWord (n : ℕ) (w : Fin (3*n) → Fin 3) : Prop :=
  score (3*n) w % 6 = boundaryResidue n % 6

instance (n : ℕ) (w : Fin (3*n) → Fin 3) : Decidable (acceptedWord n w) :=
  inferInstanceAs (Decidable (score (3*n) w % 6 = boundaryResidue n % 6))

def sideIndex (n : ℕ) (w : Fin (3*n) → Fin 3) : ℤ :=
  (score (3*n) w - boundaryResidue n) / 6

noncomputable def sideBank (n : ℕ) (v : ZMod (2*n)) : ℂ := by
  classical
  exact ((univ.filter (fun w : Fin (3*n) → Fin 3 => acceptedWord n w ∧
    (sideIndex n w : ZMod (2*n)) = v)).card : ℂ)

lemma side_sum (n : ℕ) [NeZero (2*n)] (f : ZMod (2*n) → ℂ) :
    (∑ v, sideBank n v * f v) =
      ∑ w : Fin (3*n) → Fin 3, if acceptedWord n w then f (sideIndex n w) else 0 := by
  classical
  calc
    _ = ∑ v : ZMod (2*n), ∑ w : Fin (3*n) → Fin 3,
        if acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = v then f v else 0 := by
      apply sum_congr rfl
      intro v _
      rw [←sum_filter]
      simp [sideBank,sum_const,nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      by_cases chosen : acceptedWord n w
      · simp [chosen]
      · simp [chosen]

lemma side_argument (n j : ℕ) (positive : 0<n) [NeZero (2*n)] {w : Fin (3*n) → Fin 3}
    (valid : acceptedWord n w) :
    ZMod.stdAddChar ((sideIndex n w : ZMod (2*n)) * (j:ZMod (2*n))) =
      phase (sampleAngle n j) (score (3*n) w - boundaryResidue n) := by
  have index : 6 * sideIndex n w = score (3*n) w - boundaryResidue n := by
    unfold acceptedWord at valid
    unfold sideIndex
    omega
  have indexC : 6 * (sideIndex n w : ℂ) = (score (3*n) w:ℂ) - (boundaryResidue n:ℂ) := by exact_mod_cast index
  have nC : (n:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  have mapped : (sideIndex n w : ZMod (2*n)) * (j:ZMod (2*n)) =
      (((sideIndex n w)*(j:ℤ):ℤ):ZMod (2*n)) := by simp
  rw [mapped,ZMod.stdAddChar_coe]
  unfold sampleAngle phase
  push_cast
  congr 1
  rw [←indexC]
  field_simp <;> ring

lemma side_transform (n j : ℕ) (positive : 0<n) [NeZero (2*n)] :
    ZMod.dft (sideBank n) (-(j:ZMod (2*n))) =
      phase (sampleAngle n j) (-boundaryResidue n) *
        (∑ w : Fin (3*n) → Fin 3,
          if acceptedWord n w then phase (sampleAngle n j) (score (3*n) w) else 0) := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg]
  calc
    _ = ∑ v : ZMod (2*n), sideBank n v * ZMod.stdAddChar (v*(j:ZMod (2*n))) := by
      apply sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [side_sum,mul_sum]
      apply sum_congr rfl
      intro w _
      by_cases valid : acceptedWord n w
      · simp only [valid,ite_true]
        rw [side_argument n j positive valid,sub_eq_add_neg,phase_add,mul_comm]
      · simp [valid]

lemma filter_phase_parity (n : ℕ) (positive : 0<n) (j : ℕ) :
    phase (π*(j:ℝ)/3) (-boundaryResidue n) =
      if n % 2 = 0 then (-1:ℂ)^j else 1 := by
  have nonzero : 1 ≤ n := by omega
  have arg : ((π*(j:ℝ)/3:ℝ):ℂ) * Complex.I * ((-boundaryResidue n:ℤ):ℂ) =
      (((n-1)*j:ℕ):ℂ)*(-((π:ℂ)*Complex.I)) := by
    unfold boundaryResidue
    push_cast [Nat.cast_sub nonzero]
    ring
  unfold phase
  rw [arg,Complex.exp_nat_mul,Complex.exp_neg,Complex.exp_pi_mul_I,inv_neg,inv_one,pow_mul]
  by_cases parity : n % 2 = 0
  · have po : Odd (n-1) := Nat.odd_iff.mpr (by omega)
    simp [parity,po.neg_one_pow]
  · have pe : Even (n-1) := Nat.even_iff.mpr (by omega)
    simp [parity,pe.neg_one_pow]

lemma cosine_turn_four (x : ℝ) : Real.cos (x+4*π/3) = Real.cos (2*π/3-x) := by
  rw [show x+4*π/3 = (x-2*π/3)+2*π by ring,Real.cos_add_two_pi,←Real.cos_neg]
  congr 1
  ring

lemma cosine_turn_five (x : ℝ) : Real.cos (x+5*π/3) = Real.cos (π/3-x) := by
  rw [show x+5*π/3 = (x-π/3)+2*π by ring,Real.cos_add_two_pi,←Real.cos_neg]
  congr 1
  ring

lemma expand_filter (n : ℕ) (positive : 0<n) (x : ℝ) :
    (∑ t : Fin 6, phase (π*(t.val:ℝ)/3) (-boundaryResidue n) *
        ((1+2*Real.cos (x+π*(t.val:ℝ)/3):ℝ):ℂ)^(3*n)) =
      (if n%2=0 then (evenFilter (3*n) x:ℂ) else (oddFilter (3*n) x:ℂ)) := by
  have cos0 : Real.cos (x+π*(0:ℝ)/3) = Real.cos x := by ring_nf
  have cos1 : Real.cos (x+π*(1:ℝ)/3) = Real.cos (π/3+x) := by congr 1; ring
  have cos2 : Real.cos (x+π*(2:ℝ)/3) = Real.cos (2*π/3+x) := by congr 1; ring
  have cos3 : Real.cos (x+π*(3:ℝ)/3) = -Real.cos x := by
    rw [show x+π*(3:ℝ)/3=x+π by ring,Real.cos_add_pi]
  have cos4 : Real.cos (x+π*(4:ℝ)/3) = Real.cos (2*π/3-x) := by
    rw [show x+π*(4:ℝ)/3=x+4*π/3 by ring,cosine_turn_four]
  have cos5 : Real.cos (x+π*(5:ℝ)/3) = Real.cos (π/3-x) := by
    rw [show x+π*(5:ℝ)/3=x+5*π/3 by ring,cosine_turn_five]
  simp_rw [filter_phase_parity n positive]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.val_zero,Fin.val_succ]
  norm_num only [Nat.reduceAdd,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  rw [cos0,cos1,cos2,cos3,cos4,cos5]
  by_cases par : n%2=0
  · simp [evenFilter,central,near,outsideNear,outer,opposite,inner,par]
    ring
  · simp [oddFilter,central,near,outsideNear,outer,opposite,inner,par]
    ring

lemma side_nonzero_half (n j : ℕ) (positive : 0<n) (hi : j ≤ n) [NeZero (2*n)] :
    ZMod.dft (sideBank n) (-(j:ZMod (2*n))) = 0 ↔ n%2=0 ∧ j=n := by
  classical
  have filtering := filtered_eval (3*n) (sampleAngle n j) (boundaryResidue n)
  change (6:ℂ) * (∑ w : Fin (3*n) → Fin 3,
      if acceptedWord n w then phase (sampleAngle n j) (score (3*n) w) else 0) = _ at filtering
  rw [expand_filter n positive] at filtering
  have angle (eq : j=n) : sampleAngle n j = π/6 := by
    have nPos : (0:ℝ)<(n:ℝ) := by exact_mod_cast positive
    unfold sampleAngle
    rw [eq]
    field_simp
  rw [side_transform n j positive, mul_eq_zero]
  have nz : phase (sampleAngle n j) (-boundaryResidue n) ≠ 0 := Complex.exp_ne_zero _
  simp only [nz,false_or]
  constructor
  · intro vanishes
    rw [vanishes,mul_zero] at filtering
    by_cases even : n%2=0
    · refine ⟨even,?_⟩
      by_contra! neq
      have below : j<n := by omega
      have big := even_inside positive below (Nat.even_iff.mpr (by omega) : Even (3*n))
      rw [if_pos even] at filtering
      have z : evenFilter (3*n) (sampleAngle n j) = 0 := by exact_mod_cast filtering.symm
      linarith
    · have big := odd_everywhere positive hi (Nat.odd_iff.mpr (by omega) : Odd (3*n))
      rw [if_neg even] at filtering
      have z : oddFilter (3*n) (sampleAngle n j) = 0 := by exact_mod_cast filtering.symm
      linarith
  · rintro ⟨even,eq⟩
    rw [if_pos even,angle eq,even_at_boundary,Complex.ofReal_zero] at filtering
    rw [angle eq]
    exact (mul_eq_zero.mp filtering).resolve_left (by norm_num : (6:ℂ) ≠ 0)

lemma character_conjugate {p : ℕ} [NeZero p] (x : ZMod p) :
    ZMod.stdAddChar (-x) = starRingEnd ℂ (ZMod.stdAddChar x) := by
  rw [AddChar.map_neg_eq_inv,ZMod.stdAddChar_apply,←Circle.coe_inv,Circle.coe_inv_eq_conj]

lemma sideBank_real (n : ℕ) (k : ZMod (2*n)) :
    starRingEnd ℂ (sideBank n k) = sideBank n k := by
  unfold sideBank
  exact map_natCast _ _

lemma side_reversal (n : ℕ) [NeZero (2*n)] (z : ZMod (2*n)) :
    ZMod.dft (sideBank n) (-z) = starRingEnd ℂ (ZMod.dft (sideBank n) z) := by
  simp only [ZMod.dft_apply,smul_eq_mul,mul_neg,neg_neg,map_sum,map_mul,sideBank_real]
  apply sum_congr rfl
  intro j _
  rw [←character_conjugate,neg_neg]

lemma side_full_spectrum (n : ℕ) (positive : 0<n) [NeZero (2*n)] (k : ZMod (2*n)) :
    ZMod.dft (sideBank n) k = 0 ↔ n%2=0 ∧ k = (n:ZMod (2*n)) := by
  let j := k.val
  have range : j < 2*n := ZMod.val_lt k
  have jCast : (j:ZMod (2*n)) = k := by simpa [j,ZMod.cast_id] using (ZMod.natCast_val (R:=ZMod (2*n)) k)
  have eqHalf : k=(n:ZMod (2*n)) ↔ j=n := by
    constructor
    · intro h
      have v := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (show n<2*n by omega)] at v
      exact v
    · intro h
      exact jCast.symm.trans (congrArg (fun x : ℕ => (x:ZMod (2*n))) h)
  rw [eqHalf]
  by_cases upper : j ≤ n
  · have exact := side_nonzero_half n j positive upper
    rw [jCast,side_reversal] at exact
    simpa using exact
  · let r := 2*n-j
    have rSmall : r < n := by dsimp [r]; omega
    have sum : k+(r:ZMod (2*n))=0 := by
      rw [←jCast,←Nat.cast_add,show j+r = 2*n by dsimp [r]; omega,ZMod.natCast_self]
    have rEq : k = -(r:ZMod (2*n)) := eq_neg_of_add_eq_zero_left sum
    rw [rEq,side_nonzero_half n r positive (by omega)]
    simp [show r ≠ n by omega,show j ≠ n by omega]

noncomputable def correlation (n : ℕ) [NeZero (2*n)] : ZMod (2*n) → ℂ :=
  cyclicConv (sideBank n) (fun j => sideBank n (-j))

lemma transform_translate {p : ℕ} [NeZero p] (a : ZMod p → ℂ) (s k : ZMod p) :
    ZMod.dft (fun j => a (j-s)) k =
      ZMod.stdAddChar (-(s*k)) * ZMod.dft a k := by
  classical
  simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
  calc
    _ = ∑ j : ZMod p, ZMod.stdAddChar (-((j+s)*k)) * a j := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight s)
      intro j
      simp
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [add_mul,neg_add,AddChar.map_add_eq_mul]
      ring

lemma half_turn (n : ℕ) : -(n:ZMod (2*n)) = (n:ZMod (2*n)) := by
  have sum : (n:ZMod (2*n))+(n:ZMod (2*n))=0 := by
    rw [←Nat.cast_add,show n+n=2*n by omega,ZMod.natCast_self]
  exact (eq_neg_of_add_eq_zero_left sum).symm

lemma character_ne_zero {p : ℕ} [NeZero p] (k : ZMod p) : ZMod.stdAddChar k ≠ 0 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle k).coe_ne_zero

lemma correlation_spectrum (n : ℕ) (positive : 0<n) [NeZero (2*n)] (k : ZMod (2*n)) :
    ZMod.dft (correlation n) k = 0 ↔ n%2=0 ∧ k=(n:ZMod (2*n)) := by
  have same : (-k=(n:ZMod (2*n))) ↔ k=(n:ZMod (2*n)) := by
    constructor
    · intro eq
      have := congrArg Neg.neg eq
      simpa [half_turn n] using this
    · intro eq
      simp [eq,half_turn n]
  unfold correlation
  rw [transform_conv,show ZMod.dft (fun j => sideBank n (-j)) k = ZMod.dft (sideBank n) (-k) by
    rw [ZMod.dft_comp_neg],mul_eq_zero,side_full_spectrum n positive,side_full_spectrum n positive,same]
  simp

noncomputable def windingKernel (n : ℕ) [NeZero (2*n)] (d : ZMod (2*n)) : ℂ :=
  9 * correlation n ((n:ZMod (2*n))-d)

lemma winding_kernel_spectrum (n : ℕ) (positive : 0<n) [NeZero (2*n)] (k : ZMod (2*n)) :
    ZMod.dft (windingKernel n) k = 0 ↔ n%2=0 ∧ k=(n:ZMod (2*n)) := by
  have expression : windingKernel n = fun d : ZMod (2*n) =>
      (9:ℂ) * (fun z => correlation n (-z)) (d-(n:ZMod (2*n))) := by
    funext d
    unfold windingKernel
    change 9 * correlation n ((n:ZMod (2*n))-d) = 9 * correlation n (-(d-(n:ZMod (2*n))))
    rw [neg_sub]
  rw [expression,ZMod.dft_const_mul]
  change (9:ℂ) * ZMod.dft (fun d => (fun z => correlation n (-z)) (d-(n:ZMod (2*n)))) k = 0 ↔ _
  rw [transform_translate (fun z => correlation n (-z)),mul_eq_zero]
  norm_num
  simp only [character_ne_zero,false_or]
  have shift : ZMod.dft (fun j => correlation n (-j)) k = ZMod.dft (correlation n) (-k) := by
    rw [ZMod.dft_comp_neg]
  rw [shift,correlation_spectrum n positive]
  constructor <;> rintro ⟨p,q⟩
  · refine ⟨p,?_⟩
    have := congrArg Neg.neg q
    simpa [half_turn n] using this
  · exact ⟨p,by simp [q,half_turn n]⟩

lemma annihilates_iff_modes {p : ℕ} [NeZero p] (a b : ZMod p → ℂ) :
    cyclicConv a b = 0 ↔ ∀ k, ZMod.dft a k * ZMod.dft b k = 0 := by
  constructor
  · intro h k
    rw [←transform_conv,h,map_zero,Pi.zero_apply]
  · intro h
    apply (ZMod.dft : _ ≃ₗ[ℂ] _).injective
    rw [map_zero]
    funext k
    exact (transform_conv a b k).trans (h k)

lemma inverse_single_point {p : ℕ} [NeZero p] (k : ZMod p) (c : ℂ) (j : ZMod p) :
    (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).symm
      (fun t => if t=k then c else 0) j =
      (p:ℂ)⁻¹ * ZMod.stdAddChar (k*j) * c := by
  classical
  rw [ZMod.invDFT_apply]
  simp only [smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [mul_assoc]
  · intro b _ neq
    simp [neq]
  · intro absent
    exact (absent (mem_univ _)).elim

lemma kernel_character_modes {p : ℕ} [NeZero p] (kernel vec : ZMod p → ℂ) (k₀ : ZMod p)
    (zeros : ∀ k, ZMod.dft kernel k = 0 ↔ k=k₀) :
    cyclicConv kernel vec = 0 ↔ ∃ c : ℂ, ∀ j, vec j = c * ZMod.stdAddChar (k₀*j) := by
  classical
  rw [annihilates_iff_modes]
  constructor
  · intro annihilate
    let ft := ZMod.dft vec
    have only : ft = fun k => if k=k₀ then ft k₀ else 0 := by
      funext k
      by_cases eq : k=k₀
      · subst k
        simp
      · have zero := (mul_eq_zero.mp (annihilate k)).resolve_left
          (fun no => eq ((zeros k).mp no))
        simp [ft,eq,zero]
    refine ⟨(p:ℂ)⁻¹ * ft k₀,fun j => ?_⟩
    have inverse : (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).symm ft = vec :=
      (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).symm_apply_apply vec
    conv_lhs => rw [←congrFun inverse j,only,inverse_single_point]
    ring
  · rintro ⟨c,formula⟩
    let sing : ZMod p → ℂ := fun k => if k=k₀ then (p:ℂ)*c else 0
    have view : vec = (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).symm sing := by
      funext j
      rw [formula,show sing=(fun k => if k=k₀ then (p:ℂ)*c else 0) from rfl,inverse_single_point]
      have np : (p:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne p)
      field_simp <;> ring
    intro k
    rw [view,LinearEquiv.apply_symm_apply]
    by_cases isActive : k=k₀
    · simp [(zeros k).2 isActive]
    · simp [sing,isActive]

lemma kernel_without_zero {p : ℕ} [NeZero p] (kernel vec : ZMod p → ℂ)
    (zeros : ∀ k, ZMod.dft kernel k ≠ 0) :
    cyclicConv kernel vec = 0 ↔ vec = 0 := by
  rw [annihilates_iff_modes]
  constructor
  · intro all
    apply (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).injective
    rw [map_zero]
    funext k
    exact (mul_eq_zero.mp (all k)).resolve_left (zeros k)
  · rintro rfl k
    simp




abbrev Color := Fin 3
abbrev Rung := Color × Color

def step (a b : Color) : ℤ :=
  if (a.val + 1) % 3 = b.val then 1 else -1

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def potential (r : Rung) : ℤ := if step r.1 r.2 = 1 then 0 else -1

def rotation (r s : Rung) : ℤ :=
  if potential r = potential s then step r.2 s.2 else 0

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

def innerSum (h : ℕ) (shaft : ℕ → Rung) : ℤ :=
  ∑ j ∈ range h, step (shaft j).2 (shaft (j+1)).2

lemma step_bounds (a b : Color) : -1 ≤ step a b ∧ step a b ≤ 1 := by
  unfold step
  split <;> omega

lemma step_parity (a b : Color) : step a b % 2 = 1 := by
  unfold step
  split <;> decide

lemma step_color : ∀ a b : Color, a ≠ b → step a b % 3 = ((b.val : ℤ) - a.val) % 3 := by
  decide +kernel

lemma rung_transition : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    (potential r = potential s ∨ s = r.swap) ∧
    (step r.2 s.2 = rotation r s + (potential s - potential r)) := by
  unfold rungProper consecutive
  decide +kernel

lemma rotation_bounds (r s : Rung) : -1 ≤ rotation r s ∧ rotation r s ≤ 1 := by
  unfold rotation
  split
  · exact step_bounds _ _
  · omega

lemma rotation_change {r s : Rung} (h : potential r ≠ potential s) : rotation r s = 0 := by
  simp [rotation,h]

lemma potential_eq (r : Rung) : potential r = 0 ∨ potential r = -1 := by
  unfold potential
  split <;> simp

lemma difference_bound {n : ℕ} (f : ℕ → ℤ)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ) ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ) := by
  have lower : ∑ _j ∈ range n, (-1:ℤ) ≤ ∑ j ∈ range n, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).1)
  have upper : ∑ j ∈ range n, f j ≤ ∑ _j ∈ range n, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp hj)).2)
  exact ⟨by simpa using lower, by simpa using upper⟩

lemma difference_bound_with_zero {n k : ℕ} (f : ℕ → ℤ)
    (inside : k < n) (zero : f k = 0)
    (bounded : ∀ j < n, -1 ≤ f j ∧ f j ≤ 1) :
    -(n:ℤ)+1 ≤ ∑ j ∈ range n, f j ∧ ∑ j ∈ range n, f j ≤ (n:ℤ)-1 := by
  have atK : k ∈ range n := mem_range.mpr inside
  have eq := sum_erase_add (range n) f atK
  rw [zero, add_zero] at eq
  have lower : ∑ _j ∈ (range n).erase k, (-1:ℤ) ≤ ∑ j ∈ (range n).erase k, f j :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).1)
  have upper : ∑ j ∈ (range n).erase k, f j ≤ ∑ _j ∈ (range n).erase k, (1:ℤ) :=
    sum_le_sum (fun j hj => (bounded j (mem_range.mp (mem_of_mem_erase hj))).2)
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at lower
  rw [eq, sum_const, card_erase_of_mem atK, card_range] at upper
  simp only [nsmul_eq_mul, Int.mul_neg, mul_one] at lower upper
  omega

lemma changed_on_path {p : ℕ → ℤ} (h : ℕ) (diff : p 0 ≠ p h) :
    ∃ j < h, p j ≠ p (j+1) := by
  contrapose! diff
  induction h with
  | zero => rfl
  | succ h ih =>
    have early : p 0 = p h := ih (fun j hj => diff j (by omega))
    exact early.trans (diff h (by omega))

lemma telescope (p : ℕ → ℤ) (h : ℕ) :
    ∑ j ∈ range h, (p (j+1) - p j) = p h - p 0 := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ,ih]; abel

lemma innerSum_normal {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    innerSum h shaft =
      (∑ j ∈ range h, rotation (shaft j) (shaft (j+1))) + (potential (shaft h) - potential (shaft 0)) := by
  unfold innerSum
  rw [← telescope (fun j => potential (shaft j)) h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  obtain hj := mem_range.mp hj
  exact (rung_transition _ _ (proper.1 j (by omega)) (proper.1 (j+1) (by omega)) (proper.2 j hj)).2

lemma innerSum_bounds {h : ℕ} {shaft : ℕ → Rung} (proper : pathProper h shaft) :
    let loss : ℤ := if potential (shaft 0) = potential (shaft h) then 0 else 1
    let adjusted := innerSum h shaft - (potential (shaft h) - potential (shaft 0))
    (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss) := by
  dsimp
  rw [innerSum_normal proper]
  rw [Int.add_sub_cancel]
  split_ifs with same
  · simpa using difference_bound (n:=h) _ (fun j _ => rotation_bounds (shaft j) (shaft (j+1)))
  · obtain ⟨j,hj,gap⟩ := changed_on_path (p := fun i => potential (shaft i)) h same
    exact difference_bound_with_zero _ hj (rotation_change gap) (fun i _ => rotation_bounds (shaft i) (shaft (i+1)))

lemma innerSum_parity (h : ℕ) (shaft : ℕ → Rung) :
    innerSum h shaft % 2 = (h:ℤ) % 2 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    unfold innerSum at *
    rw [sum_range_succ]
    have oneStep := step_parity (shaft h).2 (shaft (h+1)).2
    omega

lemma innerSum_color {h : ℕ} {shaft : ℕ → Rung}
    (proper : ∀ j < h, consecutive (shaft j) (shaft (j+1))) :
    innerSum h shaft % 3 = (((shaft h).2.val:ℤ) - (shaft 0).2.val) % 3 := by
  induction h with
  | zero => simp [innerSum]
  | succ h ih =>
    have before := ih (fun j hj => proper j (by omega))
    unfold innerSum at before ⊢
    rw [sum_range_succ]
    have next := step_color _ _ (proper h (by omega)).2
    omega

def shiftColor (z : ℤ) (a : Color) : Color :=
  ⟨(((a.val:ℤ) + z) % 3).toNat, by omega⟩

def shiftRung (z : ℤ) (r : Rung) : Rung :=
  (shiftColor z r.1, shiftColor z r.2)

lemma shiftColor_val (z : ℤ) (a : Color) :
    ((shiftColor z a).val:ℤ) = ((a.val:ℤ) + z) % 3 := by
  unfold shiftColor
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]

lemma shiftColor_zero (a : Color) : shiftColor 0 a = a := by
  apply Fin.ext
  have v := shiftColor_val 0 a
  rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)] at v
  exact_mod_cast v

lemma shiftColor_injective (z : ℤ) : Function.Injective (shiftColor z) := by
  intro a b eq
  have aRange := a.isLt
  have bRange := b.isLt
  have A := shiftColor_val z a
  have B := shiftColor_val z b
  rw [eq] at A
  apply Fin.ext
  omega

lemma shiftRung_proper (z : ℤ) {r : Rung} (good : rungProper r) :
    rungProper (shiftRung z r) := by
  intro eq
  exact good (shiftColor_injective z eq)

lemma shiftRung_zero (r : Rung) : shiftRung 0 r = r := by
  simp [shiftRung,shiftColor_zero]

lemma shift_step (a : Color) (z d : ℤ) (delta : d = 1 ∨ d = -1) :
    shiftColor z a ≠ shiftColor (z+d) a ∧
      step (shiftColor z a) (shiftColor (z+d) a) = d := by
  have valOld := shiftColor_val z a
  have valNew := shiftColor_val (z+d) a
  have distinct : shiftColor z a ≠ shiftColor (z+d) a := by
    intro eq
    rw [eq] at valOld
    omega
  refine ⟨distinct,?_⟩
  have residue := step_color _ _ distinct
  obtain ⟨lo,hi⟩ := step_bounds (shiftColor z a) (shiftColor (z+d) a)
  omega

lemma shiftRung_potential (z : ℤ) {r : Rung} (good : rungProper r) :
    potential (shiftRung z r) = potential r := by
  have lo := step_bounds r.1 r.2
  have hi := step_bounds (shiftColor z r.1) (shiftColor z r.2)
  have R := step_color _ _ good
  have S := step_color _ _ (shiftRung_proper z good)
  change step (shiftColor z r.1) (shiftColor z r.2) % 3 =
    (((shiftColor z r.2).val:ℤ) - (shiftColor z r.1).val) % 3 at S
  have A := shiftColor_val z r.1
  have B := shiftColor_val z r.2
  have same : step (shiftColor z r.1) (shiftColor z r.2) = step r.1 r.2 := by omega
  unfold potential shiftRung
  rw [same]

lemma translatedWalk (r : Rung) (good : rungProper r) (h : ℕ) (total : ℤ)
    (lower : -(h:ℤ) ≤ total) (upper : total ≤ (h:ℤ)) (parity : total % 2 = (h:ℤ) % 2) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = r ∧
      shaft h = shiftRung total r ∧ innerSum h shaft = total := by
  let rises : ℤ := ((h:ℤ) + total) / 2
  have risesBounds : 0 ≤ rises ∧ rises ≤ (h:ℤ) := by dsimp [rises]; omega
  have endOffset : 2 * rises - (h:ℤ) = total := by dsimp [rises]; omega
  let offset : ℕ → ℤ := fun j => if (j:ℤ) ≤ rises then (j:ℤ) else 2*rises - (j:ℤ)
  have start : offset 0 = 0 := by simp [offset,risesBounds.1]
  have last : offset h = total := by
    unfold offset
    split <;> omega
  have compare (j : ℕ) : offset (j+1) - offset j = 1 ∨ offset (j+1) - offset j = -1 := by
    dsimp [offset]
    split_ifs <;> omega
  let shaft := fun j => shiftRung (offset j) r
  have moves (j : ℕ) (v : Color) :
      shiftColor (offset j) v ≠ shiftColor (offset (j+1)) v ∧
        step (shiftColor (offset j) v) (shiftColor (offset (j+1)) v) = offset (j+1)-offset j := by
    have t := shift_step v (offset j) (offset (j+1)-offset j) (compare j)
    rwa [show offset j + (offset (j+1) - offset j) = offset (j+1) by omega] at t
  refine ⟨shaft, ⟨fun j _ => shiftRung_proper _ good, fun j _ => ⟨(moves j r.1).1,(moves j r.2).1⟩⟩,
    by simp [shaft,start,shiftRung_zero], by simp [shaft,last], ?_⟩
  unfold innerSum
  trans ∑ j ∈ range h, (offset (j+1) - offset j)
  · exact sum_congr rfl (fun j _ => (moves j r.2).2)
  · rw [telescope, last, start, sub_zero]


lemma sameColor_sameRung : ∀ r s : Rung, rungProper r → rungProper s →
    potential r = potential s → r.2 = s.2 → r = s := by
  unfold rungProper
  decide +kernel

lemma shiftRung_to {a b : Rung} {z : ℤ} (aGood : rungProper a) (bGood : rungProper b)
    (orient : potential a = potential b) (color : z % 3 = ((b.2.val:ℤ) - a.2.val) % 3) :
    shiftRung z a = b := by
  apply sameColor_sameRung _ _ (shiftRung_proper z aGood) bGood
    ((shiftRung_potential z aGood).trans orient)
  change shiftColor z a.2 = b.2
  apply Fin.ext
  have value := shiftColor_val z a.2
  have bound := b.2.isLt
  omega

lemma swapped_orientation : ∀ a b : Rung, rungProper a → potential a ≠ potential b →
    potential a.swap = potential b ∧ step a.2 a.1 = potential b - potential a := by
  unfold rungProper
  decide +kernel

lemma innerSum_cons (r : Rung) (shaft : ℕ → Rung) (h : ℕ) :
    innerSum (h+1) (fun j => match j with | 0 => r | k+1 => shaft k) =
      step r.2 (shaft 0).2 + innerSum h shaft := by
  unfold innerSum
  rw [sum_range_succ']
  exact add_comm _ _

lemma ladder_exists (a b : Rung) (aGood : rungProper a) (bGood : rungProper b)
    (h : ℕ) (positive : 0 < h) (score : ℤ)
    (parity : score % 2 = (h:ℤ) % 2)
    (color : score % 3 = ((b.2.val:ℤ) - a.2.val) % 3)
    (fits : let loss : ℤ := if potential a = potential b then 0 else 1
            let adjusted := score - (potential b - potential a)
            (-(h:ℤ) + loss ≤ adjusted ∧ adjusted ≤ (h:ℤ) - loss)) :
    ∃ shaft : ℕ → Rung, pathProper h shaft ∧ shaft 0 = a ∧
      shaft h = b ∧ innerSum h shaft = score := by
  by_cases same : potential a = potential b
  · have fits' : -(h:ℤ) ≤ score ∧ score ≤ (h:ℤ) := by simpa [same] using fits
    obtain ⟨shaft,proper,start,finish,value⟩ := translatedWalk a aGood h score fits'.1 fits'.2 parity
    exact ⟨shaft,proper,start,finish.trans (shiftRung_to aGood bGood same color),value⟩
  · have aSwapGood : rungProper a.swap := fun eq => aGood eq.symm
    have aSwapSteps : consecutive a a.swap := ⟨aGood,Ne.symm aGood⟩
    obtain ⟨newOrient,flipCost⟩ := swapped_orientation a b aGood same
    let d := h-1
    have len : d+1=h := by dsimp [d]; omega
    have lenInt : (d:ℤ)+1 = (h:ℤ) := by exact_mod_cast len
    let rest := score - step a.2 a.1
    have restFits : -(d:ℤ) ≤ rest ∧ rest ≤ (d:ℤ) := by
      have inequality : -(h:ℤ)+1 ≤ rest ∧ rest ≤ (h:ℤ)-1 := by
        simpa [same,rest,flipCost] using fits
      omega
    have restParity : rest % 2 = (d:ℤ) % 2 := by
      have e := step_parity a.2 a.1
      dsimp [rest]; omega
    have restColor : rest % 3 = ((b.2.val:ℤ) - a.swap.2.val) % 3 := by
      have e := step_color a.2 a.1 (Ne.symm aGood)
      change (score - step a.2 a.1) % 3 = ((b.2.val:ℤ) - a.1.val) % 3
      omega
    obtain ⟨tail,tailGood,tailStart,tailFinish,tailValue⟩ :=
      translatedWalk a.swap aSwapGood d rest restFits.1 restFits.2 restParity
    have last : tail d = b :=
      tailFinish.trans (shiftRung_to aSwapGood bGood newOrient restColor)
    let shaft : ℕ → Rung := fun j => match j with | 0 => a | k+1 => tail k
    have good : pathProper (d+1) shaft := by
      refine ⟨?_,?_⟩
      · intro j hj
        cases j with
        | zero => exact aGood
        | succ k => exact tailGood.1 k (by omega)
      · intro j hj
        cases j with
        | zero =>
          change consecutive a (tail 0)
          rw [tailStart]
          exact aSwapSteps
        | succ k => exact tailGood.2 k (by omega)
    refine ⟨shaft,len ▸ good,rfl,?_ ,?_⟩
    · rw [← len]
      exact last
    · rw [← len]
      change innerSum (d+1) (fun j => match j with | 0 => a | k+1 => tail k) = score
      rw [innerSum_cons,tailStart,tailValue]
      dsimp [rest]
      omega

def increment (move : Fin 3) : ℤ :=
  if move = 0 then 0 else if move = 1 then 1 else -1

def advance (r : Rung) (move : Fin 3) : Rung :=
  if move = 0 then r.swap else shiftRung (increment move) r

lemma advance_valid : ∀ (r : Rung) (m : Fin 3), rungProper r →
    rungProper (advance r m) ∧ consecutive r (advance r m) := by
  unfold rungProper consecutive
  decide +kernel

lemma advance_unique : ∀ r s : Rung, rungProper r → rungProper s → consecutive r s →
    ∃! m : Fin 3, advance r m = s := by
  unfold rungProper consecutive ExistsUnique
  decide +kernel

lemma advance_equations : ∀ (r : Rung) (m : Fin 3), rungProper r →
    step r.2 (advance r m).2 = increment m + (potential (advance r m) - potential r) ∧
    (potential (advance r m) - potential r) % 2 = (1 - increment m) % 2 := by
  unfold rungProper
  decide +kernel

def follow (moves : ℕ → Fin 3) (start : Rung) : ℕ → Rung
  | 0 => start
  | i+1 => advance (follow moves start i) (moves i)

lemma follow_rungs {moves : ℕ → Fin 3} {start : Rung} (good : rungProper start) (i : ℕ) :
    rungProper (follow moves start i) := by
  induction i with
  | zero => exact good
  | succ i ih => exact (advance_valid _ _ ih).1

lemma follow_proper (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    pathProper h (follow moves start) :=
  ⟨fun i _ => follow_rungs good i,
    fun i _ => (advance_valid _ _ (follow_rungs good i)).2⟩

def wordScore (moves : ℕ → Fin 3) (h : ℕ) : ℤ :=
  ∑ i ∈ range h, increment (moves i)

lemma follow_score (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    innerSum h (follow moves start) = wordScore moves h +
      (potential (follow moves start h) - potential start) := by
  induction h with
  | zero => simp [innerSum,wordScore,follow]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).1
    change step (follow moves start i).2 (follow moves start (i+1)).2 =
      increment (moves i) + (potential (follow moves start (i+1)) - potential (follow moves start i)) at once
    unfold innerSum wordScore at *
    rw [sum_range_succ,sum_range_succ,ih,once]
    abel

lemma follow_orientation (moves : ℕ → Fin 3) {start : Rung} (good : rungProper start) (h : ℕ) :
    (potential (follow moves start h) - potential start) % 2 = ((h:ℤ)-wordScore moves h) % 2 := by
  induction h with
  | zero => simp [follow,wordScore]
  | succ i ih =>
    have once := (advance_equations (follow moves start i) (moves i) (follow_rungs good i)).2
    change (potential (follow moves start (i+1)) - potential (follow moves start i)) % 2 =
      (1 - increment (moves i)) % 2 at once
    unfold wordScore at *
    rw [sum_range_succ]
    omega

def markedLow : Rung := (1,0)
def markedHigh : Rung := (0,1)

lemma markedLow_proper : rungProper markedLow := by unfold rungProper markedLow; decide
lemma markedHigh_proper : rungProper markedHigh := by unfold rungProper markedHigh; decide
lemma low_potential : potential markedLow = -1 := by decide
lemma high_potential : potential markedHigh = 0 := by decide

lemma over_three (n : ℕ) (moves : ℕ → Fin 3) :
    follow moves markedLow (3*n) = markedHigh ↔ wordScore moves (3*n) % 6 = (3*(n:ℤ)-3) % 6 := by
  have ori := follow_orientation moves markedLow_proper (3*n)
  have dis := follow_score moves markedLow_proper (3*n)
  have color := innerSum_color (follow_proper moves markedLow_proper (3*n)).2
  have good := follow_rungs (moves:=moves) markedLow_proper (3*n)
  have possible := potential_eq (follow moves markedLow (3*n))
  rw [low_potential] at ori dis
  change innerSum (3*n) (follow moves markedLow) % 3 =
    (((follow moves markedLow (3*n)).2.val:ℤ) - markedLow.2.val) % 3 at color
  rw [dis] at color
  have lowColor : markedLow.2.val = 0 := rfl
  have highColor : markedHigh.2.val = 1 := rfl
  rw [lowColor] at color
  constructor
  · intro same
    rw [same,high_potential] at ori color
    rw [highColor] at color
    omega
  · intro modSix
    have endPot : potential (follow moves markedLow (3*n)) = potential markedHigh := by
      rw [high_potential]
      omega
    have endColor : (follow moves markedLow (3*n)).2 = markedHigh.2 := by
      apply Fin.ext
      have small := (follow moves markedLow (3*n)).2.isLt
      rw [highColor]
      have endpoint := endPot.trans high_potential
      omega
    exact sameColor_sameRung _ _ good markedHigh_proper endPot endColor

def extendWord {h : ℕ} (moves : Fin h → Fin 3) (i : ℕ) : Fin 3 :=
  if hi : i<h then moves ⟨i,hi⟩ else 0

def readScore {h : ℕ} (moves : Fin h → Fin 3) : ℤ :=
  ∑ i : Fin h, increment (moves i)

lemma readScore_eq {h : ℕ} (moves : Fin h → Fin 3) :
    wordScore (extendWord moves) h = readScore moves := by
  unfold wordScore readScore
  rw [← Fin.sum_univ_eq_sum_range (fun j => increment (extendWord moves j))]
  apply sum_congr rfl
  intro i _
  simp [extendWord,i.isLt]

abbrev rungPath (h : ℕ) := Fin (h+1) → Rung

def track {h : ℕ} (moves : Fin h → Fin 3) : rungPath h :=
  fun j => follow (extendWord moves) markedLow j.val

structure fixedEnds (h : ℕ) (v : rungPath h) : Prop where
  good : ∀ i, rungProper (v i)
  steps : ∀ i : Fin h, consecutive (v i.castSucc) (v i.succ)
  beginAt : v 0 = markedLow
  endAt : v (Fin.last h) = markedHigh

def filteredWord (n : ℕ) (moves : Fin (3*n) → Fin 3) : Prop :=
  readScore moves % 6 = (3*(n:ℤ)-3) % 6

lemma track_good {n : ℕ} {moves : Fin (3*n) → Fin 3} (ok : filteredWord n moves) :
    fixedEnds (3*n) (track moves) := by
  constructor
  · intro i
    exact follow_rungs markedLow_proper i.val
  · intro i
    exact (advance_valid _ _ (follow_rungs markedLow_proper i.val)).2
  · rfl
  · apply (over_three n (extendWord moves)).mpr
    rw [readScore_eq]
    exact ok

lemma matching_move {h : ℕ} {v : rungPath h} (valid : fixedEnds h v) (i : Fin h) :
    ∃! m : Fin 3, advance (v i.castSucc) m = v i.succ :=
  advance_unique _ _ (valid.good _) (valid.good _) (valid.steps i)

noncomputable def decodeTrack {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) : Fin 3 :=
  Classical.choose (matching_move valid i)

lemma decodeTrack_step {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) (i : Fin h) :
    advance (v i.castSucc) (decodeTrack v valid i) = v i.succ :=
  (Classical.choose_spec (matching_move valid i)).1

lemma track_decode {h : ℕ} (v : rungPath h) (valid : fixedEnds h v) :
    track (decodeTrack v valid) = v := by
  have align (j : ℕ) (inside : j ≤ h) :
      follow (extendWord (decodeTrack v valid)) markedLow j = v ⟨j, by omega⟩ := by
    induction j with
    | zero => exact valid.beginAt.symm
    | succ j ih =>
      let i : Fin h := ⟨j,by omega⟩
      change advance (follow (extendWord (decodeTrack v valid)) markedLow j)
        (extendWord (decodeTrack v valid) j) = v i.succ
      rw [ih (by omega)]
      change advance (v i.castSucc) (extendWord (decodeTrack v valid) j) = v i.succ
      have moves : extendWord (decodeTrack v valid) j = decodeTrack v valid i := by
        have ji : j < h := i.isLt
        simp [extendWord,ji,i]
      rw [moves]
      exact decodeTrack_step v valid i
  funext j
  exact align j.val (by have := j.isLt; omega)

lemma decode_filtered {n : ℕ} (v : rungPath (3*n)) (valid : fixedEnds (3*n) v) :
    filteredWord n (decodeTrack v valid) := by
  have right := congrFun (track_decode v valid) (Fin.last (3*n))
  rw [valid.endAt] at right
  have shape := (over_three n (extendWord (decodeTrack v valid))).mp right
  rw [readScore_eq] at shape
  exact shape

noncomputable def ladderWordsEquiv (n : ℕ) :
    {moves : Fin (3*n) → Fin 3 // filteredWord n moves} ≃
    {path : rungPath (3*n) // fixedEnds (3*n) path} where
  toFun w := ⟨track w.val,track_good w.property⟩
  invFun v := ⟨decodeTrack v.val v.property,decode_filtered v.val v.property⟩
  left_inv := by
    intro w
    apply Subtype.ext
    funext i
    have identifies : advance (track w.val i.castSucc) (w.val i) = track w.val i.succ := by
      change advance (follow (extendWord w.val) markedLow i.val) (w.val i) =
        advance (follow (extendWord w.val) markedLow i.val) (extendWord w.val i.val)
      simp [extendWord,i.isLt]
    exact ((Classical.choose_spec (matching_move (track_good w.property) i)).2 _ identifies).symm
  right_inv := by
    intro p
    apply Subtype.ext
    exact track_decode p.val p.property

abbrev ColorGrid (h : ℕ) := Fin 5 → Fin (h+3) → Color

def gridAt {h : ℕ} (f : ColorGrid h) (x y : ℕ) : Color :=
  f (Fin.ofNat 5 x) (Fin.ofNat (h+3) y)

def gridLive (h x y : ℕ) : Prop := ¬ (x=2 ∧ 1<y ∧ y<1+h)

def gridRule {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, ∀ y≤h+2,
    (¬ gridLive h x y → gridAt f x y = 0) ∧
    (gridLive h x y →
      (x<4 → gridLive h (x+1) y → gridAt f x y ≠ gridAt f (x+1) y) ∧
      (y<h+2 → gridLive h x (y+1) → gridAt f x y ≠ gridAt f x (y+1)))

def bottomMark (x : ℕ) : Color := if x=0 ∨ x=4 then 1 else 0
def topMark (x : ℕ) : Color := if x=0 ∨ x=4 then 0 else 1

def gridMarks {h : ℕ} (f : ColorGrid h) : Prop :=
  ∀ x≤4, x≠2 →
    gridAt f x 0 = topMark x ∧ gridAt f x (h+2) = bottomMark x ∧
      gridAt f x 1 = bottomMark x ∧ gridAt f x (1+h) = topMark x

def gridRise {h : ℕ} (f : ColorGrid h) : ℤ :=
  (∑ x ∈ range 2, (step (gridAt f (1+x) 1) (gridAt f (2+x) 1) -
    step (gridAt f (1+x) (1+h)) (gridAt f (2+x) (1+h)))) +
  (∑ j ∈ range h, (step (gridAt f 3 (1+j)) (gridAt f 3 (1+j+1)) -
    step (gridAt f 1 (1+j)) (gridAt f 1 (1+j+1))))

def leftTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 0 (1+j.val), gridAt f 1 (1+j.val))

def rightTrack {h : ℕ} (f : ColorGrid h) : rungPath h :=
  fun j => (gridAt f 4 (1+j.val), gridAt f 3 (1+j.val))

lemma grid_live_side {h x y : ℕ} (hx : x ≠ 2) : gridLive h x y :=
  fun h => hx h.1

lemma grid_edge_horizontal {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x<4) (yh : y≤h+2) (alive : gridLive h x y)
    (next : gridLive h (x+1) y) : gridAt f x y ≠ gridAt f (x+1) y :=
  ((good x (by omega) y yh).2 alive).1 xh next

lemma grid_edge_vertical {h : ℕ} {f : ColorGrid h} (good : gridRule f)
    {x y : ℕ} (xh : x≤4) (yh : y<h+2) (alive : gridLive h x y)
    (next : gridLive h x (y+1)) : gridAt f x y ≠ gridAt f x (y+1) :=
  ((good x xh y (le_of_lt yh)).2 alive).2 yh next

lemma left_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (leftTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact grid_edge_horizontal legal (x:=0) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=0) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=1) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.1 (marks 1 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 0 (by decide) (by decide)).2.2.2 (marks 1 (by decide) (by decide)).2.2.2

lemma right_fixed {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    fixedEnds h (rightTrack f) := by
  constructor
  · intro j
    have inside := j.isLt
    exact (grid_edge_horizontal legal (x:=3) (y:=1+j.val)
      (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))).symm
  · intro j
    have inside := j.isLt
    refine ⟨?_,?_⟩
    · exact grid_edge_vertical legal (x:=4) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
    · exact grid_edge_vertical legal (x:=3) (y:=1+j.val)
        (by decide) (by omega) (grid_live_side (by decide)) (grid_live_side (by decide))
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.1 (marks 3 (by decide) (by decide)).2.2.1
  · exact Prod.ext (marks 4 (by decide) (by decide)).2.2.2 (marks 3 (by decide) (by decide)).2.2.2

def midGood (m : Color × Color) : Prop := m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2

instance (m : Color × Color) : Decidable (midGood m) :=
  inferInstanceAs (Decidable (m.1 ≠ 1 ∧ m.2 ≠ 0 ∧ m.1 ≠ m.2))

abbrev MidPair := {m : Color × Color // midGood m}

lemma midPair_card : Fintype.card MidPair = 3 := by decide +kernel

lemma mid_low {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 0,gridAt f 2 1) := by
  have low := (marks 1 (by decide) (by decide)).1
  have high := (marks 1 (by decide) (by decide)).2.2.1
  have live0 : gridLive h 2 0 := fun a => by omega
  have live1 : gridLive h 2 1 := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=0) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=1) (by decide) (by omega)
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  exact ⟨e0.symm,e1.symm,grid_edge_vertical legal (x:=2) (y:=0)
    (by decide) (by omega) live0 live1⟩

lemma mid_high {h : ℕ} {f : ColorGrid h} (legal : gridRule f) (marks : gridMarks f) :
    midGood (gridAt f 2 (1+h),gridAt f 2 (h+2)) := by
  have low := (marks 1 (by decide) (by decide)).2.2.2
  have high := (marks 1 (by decide) (by decide)).2.1
  have live0 : gridLive h 2 (1+h) := fun a => by omega
  have live1 : gridLive h 2 (h+2) := fun a => by omega
  have e0 := grid_edge_horizontal legal (x:=1) (y:=1+h) (by decide) (by omega)
    (grid_live_side (by decide)) live0
  have e1 := grid_edge_horizontal legal (x:=1) (y:=h+2) (by decide) le_rfl
    (grid_live_side (by decide)) live1
  rw [low] at e0
  rw [high] at e1
  have next : gridLive h 2 (1+h+1) := by
    rwa [show 1+h+1=h+2 by omega]
  have e2 := grid_edge_vertical legal (x:=2) (y:=1+h) (by decide) (by omega) live0 next
  rw [show 1+h+1=h+2 by omega] at e2
  exact ⟨e0.symm,e1.symm,e2⟩


namespace Grid
open Finset
abbrev Color := Fin 3
abbrev Rung := Color × Color

def rungProper (r : Rung) : Prop := r.1 ≠ r.2

def consecutive (r s : Rung) : Prop := r.1 ≠ s.1 ∧ r.2 ≠ s.2

def pathProper (h : ℕ) (shaft : ℕ → Rung) : Prop :=
  (∀ j ≤ h, rungProper (shaft j)) ∧ (∀ j < h, consecutive (shaft j) (shaft (j+1)))

structure Ends where
  leftBottom : Rung
  leftTop : Rung
  rightBottom : Rung
  rightTop : Rung

def bottom (H : ℕ → ℕ) (i : ℕ) : ℕ := 1 + ∑ j ∈ range i, (H j+1)
def top (H : ℕ → ℕ) (i : ℕ) : ℕ := bottom H i+H i

def X (i : Fin 4) : ℕ := if i.val < 2 then i.val else i.val+1

def Y (n : ℕ) (H : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 2*n+1 then bottom H n else
    bottom H ((j-1)/2) + (if j % 2 = 0 then H ((j-1)/2) else 0)

def live (n : ℕ) (H : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i < n, ¬ (x = 2 ∧ bottom H i < y ∧ y < top H i)

def band (H : ℕ → ℕ) (i y : ℕ) : Prop :=
  bottom H i ≤ y ∧ y ≤ top H i

lemma bottom_zero (H : ℕ → ℕ) : bottom H 0 = 1 := by simp [bottom]
lemma bottom_succ (H : ℕ → ℕ) (i : ℕ) : bottom H (i+1) = top H i+1 := by
  simp only [bottom,top,sum_range_succ]
  omega

lemma bottom_pos (H : ℕ → ℕ) (i : ℕ) : 0 < bottom H i := by unfold bottom; omega

lemma bottom_mono (H : ℕ → ℕ) : Monotone (bottom H) :=
  monotone_nat_of_le_succ (fun i => by rw [bottom_succ]; unfold top; omega)

lemma band_short {H : ℕ → ℕ} {n i y : ℕ} (hi : i < n) (inBand : band H i y) :
    0 < y ∧ y < bottom H n := by
  have ceil := bottom_mono H (show i+1 ≤ n by omega)
  rw [bottom_succ] at ceil
  have pos := bottom_pos H i
  exact ⟨by have := inBand.1; omega, by have := inBand.2; omega⟩

lemma band_unique_of_order {H : ℕ → ℕ} {i j y : ℕ} (lt : i < j)
    (a : band H i y) (b : band H j y) : False := by
  have m := bottom_mono H (show i+1 ≤ j by omega)
  rw [bottom_succ] at m
  obtain ⟨_,a⟩ := a
  obtain ⟨b,_⟩ := b
  omega

lemma band_unique {H : ℕ → ℕ} {i j y : ℕ} (a : band H i y) (b : band H j y) : i = j := by
  rcases lt_trichotomy i j with lt | same | gt
  · exact (band_unique_of_order lt a b).elim
  · exact same
  · exact (band_unique_of_order gt b a).elim

lemma band_exists (H : ℕ → ℕ) {n y : ℕ} (lo : 0 < y) (hi : y < bottom H n) :
    ∃ i < n, band H i y := by
  induction n with
  | zero => rw [bottom_zero] at hi; omega
  | succ n ih =>
    by_cases lower : y < bottom H n
    · obtain ⟨i,hi,band⟩ := ih lower
      exact ⟨i,by omega,band⟩
    · rw [bottom_succ] at hi
      exact ⟨n,by omega,by unfold band; omega⟩

lemma bottom_band (H : ℕ → ℕ) (i : ℕ) : band H i (bottom H i) := by
  unfold band top; omega

lemma top_band (H : ℕ → ℕ) (i : ℕ) : band H i (top H i) := by
  unfold band top; omega

lemma Y_odd (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i+1) = bottom H i := by
  unfold Y
  rw [if_neg (by omega)]
  split_ifs with last even
  · congr 1; omega
  · omega
  · rw [show (2*i+1-1)/2 = i by omega,Nat.add_zero]

lemma Y_even (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i+1 ≤ n) :
    Y n H (2*i+2) = top H i := by
  unfold Y top
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),show (2*i+2-1)/2 = i by omega]

lemma Y_zero (n : ℕ) (H : ℕ → ℕ) : Y n H 0 = 0 := by simp [Y]

lemma marked_in_grid (n : ℕ) (H : ℕ → ℕ) {j : ℕ} (hj : j ≤ 2*n+1) :
    Y n H j ≤ bottom H n ∧ ∀ x, live n H x (Y n H j) := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [Y_zero]; refine ⟨by omega,?_⟩
    intro x k hk bad
    have positive := bottom_pos H k
    have below := bad.2.1
    omega
  · rw [Y_odd n H hi]
    refine ⟨bottom_mono H hi,?_⟩
    intro x k hk bad
    have eq := band_unique (bottom_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.1
  · rw [Y_even n H (by omega)]
    have reach := band_short hi (top_band H i)
    refine ⟨by omega,?_⟩
    intro x k hk bad
    have eq := band_unique (top_band H i) ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    exact (lt_irrefl _) bad.2.2

lemma strip_adjacent (n : ℕ) (H : ℕ → ℕ) {i : ℕ} (hi : i ≤ n) :
    Y n H (2*i) + 1 = Y n H (2*i+1) := by
  rw [Y_odd n H hi]
  cases i with
  | zero => simp [Y_zero,bottom_zero]
  | succ k =>
    rw [show 2*(k+1) = 2*k+2 by omega,Y_even n H hi,bottom_succ]

lemma live_in_band_iff {n : ℕ} {H : ℕ → ℕ} {i x y : ℕ} (hi : i < n)
    (inBand : band H i y) :
    live n H x y ↔ x ≠ 2 ∨ y = bottom H i ∨ y = top H i := by
  constructor
  · intro alive
    have never := alive i hi
    obtain ⟨low,high⟩ := inBand
    by_cases notTwo : x ≠ 2
    · exact Or.inl notTwo
    · right
      push_neg at notTwo
      by_contra! neither
      exact never ⟨notTwo,by omega,by omega⟩
  · intro added k hk bad
    have eq := band_unique inBand ⟨le_of_lt bad.2.1,le_of_lt bad.2.2⟩
    subst k
    rcases added with notTwo | rfl | rfl
    · exact notTwo bad.1
    · exact (lt_irrefl _) bad.2.1
    · exact (lt_irrefl _) bad.2.2

abbrev Marked := Fin 4 → ℕ → Color
abbrev Coloring := ℕ → ℕ → Color

def leftMark (C : Marked) (j : ℕ) : Rung := (C 0 j,C 1 j)
def rightMark (C : Marked) (j : ℕ) : Rung := (C 3 j,C 2 j)

def holeEnds (C : Marked) (i : ℕ) : Ends :=
  ⟨leftMark C (2*i+1), leftMark C (2*i+2), rightMark C (2*i+1), rightMark C (2*i+2)⟩

def markRow (C : Marked) (mid : ℕ → Color) (x j : ℕ) : Color :=
  match x with
  | 0 => C 0 j
  | 1 => C 1 j
  | 2 => mid j
  | 3 => C 2 j
  | _ => C 3 j

structure RowsGood (n : ℕ) (C : Marked) (mid : ℕ → Color) : Prop where
  rows : ∀ j ≤ 2*n+1, ∀ x < 4, markRow C mid x j ≠ markRow C mid (x+1) j
  joins : ∀ i ≤ n, ∀ x ≤ 4, markRow C mid x (2*i) ≠ markRow C mid x (2*i+1)

def stackProper (n : ℕ) (H : ℕ → ℕ) (f : Coloring) : Prop :=
  ∀ x ≤ 4, ∀ y ≤ bottom H n, live n H x y →
    (x < 4 → live n H (x+1) y → f x y ≠ f (x+1) y) ∧
    (y < bottom H n → live n H x (y+1) → f x y ≠ f x (y+1))

structure Pieces (n : ℕ) (H : ℕ → ℕ) (C : Marked) where
  left : ℕ → ℕ → Rung
  right : ℕ → ℕ → Rung
  leftProper : ∀ i < n, pathProper (H i) (left i)
  rightProper : ∀ i < n, pathProper (H i) (right i)
  leftBottom : ∀ i < n, left i 0 = (holeEnds C i).leftBottom
  leftTop : ∀ i < n, left i (H i) = (holeEnds C i).leftTop
  rightBottom : ∀ i < n, right i 0 = (holeEnds C i).rightBottom
  rightTop : ∀ i < n, right i (H i) = (holeEnds C i).rightTop

noncomputable def holeAt (n : ℕ) (H : ℕ → ℕ) (y : ℕ) : ℕ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  if found : ∃ i < n, band H i y then Classical.choose found else 0

lemma holeAt_eq {n : ℕ} {H : ℕ → ℕ} {i y : ℕ} (hi : i < n) (hb : band H i y) :
    holeAt n H y = i := by
  classical
  have found : ∃ j < n, band H j y := ⟨i,hi,hb⟩
  unfold holeAt
  simp only [dif_pos found]
  exact band_unique (Classical.choose_spec found).2 hb

def paintRow (l r : Rung) (mid : Color) (x : ℕ) : Color :=
  match x with
  | 0 => l.1
  | 1 => l.2
  | 2 => mid
  | 3 => r.2
  | _ => r.1

def piecesMid (H : ℕ → ℕ) (mid : ℕ → Color) (i j : ℕ) : Color :=
  if j=0 then mid (2*i+1) else if j=H i then mid (2*i+2) else 0

noncomputable def filled {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) (x y : ℕ) : Color :=
  if y=0 then markRow C mid x 0
  else if y=bottom H n then markRow C mid x (2*n+1)
  else
    let i := holeAt n H y
    let j := y-bottom H i
    paintRow (P.left i j) (P.right i j) (piecesMid H mid i j) x

lemma filled_band {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i y : ℕ} (hi : i < n) (hb : band H i y) (x : ℕ) :
    filled P mid x y = paintRow (P.left i (y-bottom H i)) (P.right i (y-bottom H i))
      (piecesMid H mid i (y-bottom H i)) x := by
  have inside := band_short hi hb
  unfold filled
  rw [if_neg (by omega), if_neg (by omega), holeAt_eq hi hb]

lemma paint_marks (C : Marked) (mid : ℕ → Color) (j x : ℕ) :
    paintRow (leftMark C j) (rightMark C j) (mid j) x = markRow C mid x j := by
  rcases x with _ | _ | _ | _ | x <;> rfl

lemma filled_bottom {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (x : ℕ) :
    filled P mid x (bottom H i) = markRow C mid x (2*i+1) := by
  rw [filled_band P mid hi (bottom_band H i), Nat.sub_self, P.leftBottom i hi, P.rightBottom i hi]
  simp only [piecesMid,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_top {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) (height : 0 < H i) (x : ℕ) :
    filled P mid x (top H i) = markRow C mid x (2*i+2) := by
  rw [filled_band P mid hi (top_band H i),show top H i-bottom H i = H i by unfold top; omega,
    P.leftTop i hi,P.rightTop i hi]
  simp only [piecesMid,show H i ≠ 0 by omega,ite_false,ite_true,holeEnds]
  exact paint_marks C mid _ x

lemma filled_marks {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C) (mid : ℕ → Color)
    (height : ∀ i < n, 2 ≤ H i) {j : ℕ} (hj : j ≤ 2*n+1) (x : ℕ) :
    filled P mid x (Y n H j) = markRow C mid x j := by
  have options : j=0 ∨ (∃ i ≤ n, j=2*i+1) ∨ ∃ i < n, j=2*i+2 := by
    let i := (j-1)/2
    have residue := Nat.mod_lt (j-1) (show 0<2 by decide)
    by_cases z : j=0
    · exact Or.inl z
    · have cases : j=2*i+1 ∨ j=2*i+2 := by dsimp [i]; omega
      rcases cases with h | h
      · exact Or.inr (Or.inl ⟨i,by omega,h⟩)
      · exact Or.inr (Or.inr ⟨i,by omega,h⟩)
  rcases options with rfl | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp [Y_zero,filled]
  · rw [Y_odd n H hi]
    rcases lt_or_eq_of_le hi with lt | rfl
    · exact filled_bottom P mid lt x
    · simp [filled,(bottom_pos H i).ne']
  · rw [Y_even n H (by omega)]
    have wide := height i hi
    exact filled_top P mid hi (by omega) x

lemma local_marks_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {j x : ℕ} (hj : j ≤ 2*n+1) (hx : x < 4) :
    filled P mid x (Y n H j) ≠ filled P mid (x+1) (Y n H j) := by
  rw [filled_marks P mid size hj x, filled_marks P mid size hj (x+1)]
  exact rows.rows j hj x hx

lemma strip_proper_step {n : ℕ} {H : ℕ → ℕ} {C : Marked}
    {P : Pieces n H C} {mid : ℕ → Color} (rows : RowsGood n C mid)
    (size : ∀ i < n, 2 ≤ H i) {i x : ℕ} (hi : i ≤ n) (hx : x ≤ 4) :
    filled P mid x (Y n H (2*i)) ≠ filled P mid x (Y n H (2*i)+1) := by
  rw [strip_adjacent n H hi, filled_marks P mid size (by omega), filled_marks P mid size (by omega)]
  exact rows.joins i hi x hx

lemma filled_proper {n : ℕ} {H : ℕ → ℕ} {C : Marked} {P : Pieces n H C}
    {mid : ℕ → Color} (rows : RowsGood n C mid) (size : ∀ i < n, 2 ≤ H i) :
    stackProper n H (filled P mid) := by
  intro x hx y hy alive
  constructor
  · intro hx' neighbor
    by_cases y0 : y = 0
    · rw [y0,←Y_zero n H]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yc : y = bottom H n
    · rw [yc,←Y_odd n H (i:=n) le_rfl]
      exact local_marks_proper rows size (by omega) hx'
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) (show y < bottom H n by omega)
    by_cases yb : y = bottom H i
    · rw [yb,←Y_odd n H (show i ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    by_cases yt : y = top H i
    · rw [yt,←Y_even n H (show i+1 ≤ n by omega)]
      exact local_marks_proper rows size (by omega) hx'
    have noCenter : x ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp alive with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have nextNoCenter : x+1 ≠ 2 := by
      rcases (live_in_band_iff hi inBand).mp neighbor with yes | b | t
      · exact yes
      · exact (yb b).elim
      · exact (yt t).elim
    have depth : y-bottom H i ≤ H i := by have high := inBand.2; unfold top at high; omega
    rw [filled_band P mid hi inBand, filled_band P mid hi inBand]
    have sides : x=0 ∨ x=3 := by omega
    rcases sides with rfl | rfl
    · exact (P.leftProper i hi).1 _ depth
    · exact ((P.rightProper i hi).1 _ depth).symm
  · intro hy' neighbor
    by_cases y0 : y=0
    · rw [y0,←Y_zero n H]
      exact strip_proper_step rows size (i:=0) (by omega) hx
    obtain ⟨i,hi,inBand⟩ := band_exists H (by omega) hy'
    by_cases yt : y = top H i
    · have even := Y_even n H (show i+1 ≤ n by omega)
      have geom : y = Y n H (2*(i+1)) := by
        rw [show 2*(i+1)=2*i+2 by omega,even,yt]
      rw [geom]
      exact strip_proper_step rows size (i:=i+1) (by omega) hx
    have head := inBand.1
    have tail := inBand.2
    have nextInBand : band H i (y+1) := ⟨by omega,by omega⟩
    have depth : y-bottom H i < H i := by unfold top at tail yt; omega
    have noCenter : x ≠ 2 := by
      intro equal
      have cur : y=bottom H i ∨ y=top H i :=
        ((live_in_band_iff hi inBand).mp alive).resolve_left (fun nope => nope equal)
      have succ : y+1=bottom H i ∨ y+1=top H i :=
        ((live_in_band_iff hi nextInBand).mp neighbor).resolve_left (fun nope => nope equal)
      have width := size i hi
      unfold top at cur succ
      omega
    rw [filled_band P mid hi inBand, filled_band P mid hi nextInBand,
      show y+1-bottom H i = y-bottom H i+1 by omega]
    have L := (P.leftProper i hi).2 _ depth
    have R := (P.rightProper i hi).2 _ depth
    interval_cases x
    · exact L.1
    · exact L.2
    · exact (noCenter rfl).elim
    · exact R.2
    · exact R.1

lemma read_piece {n : ℕ} {H : ℕ → ℕ} {C : Marked} (P : Pieces n H C)
    (mid : ℕ → Color) {i : ℕ} (hi : i < n) {j : ℕ} (hj : j ≤ H i) :
    (filled P mid 0 (bottom H i+j), filled P mid 1 (bottom H i+j)) = P.left i j ∧
    (filled P mid 4 (bottom H i+j), filled P mid 3 (bottom H i+j)) = P.right i j := by
  have inside : band H i (bottom H i+j) := by unfold band top; omega
  simp [filled_band P mid hi inside,paintRow]


end Grid
def constantHeight (h : ℕ) : ℕ → ℕ := fun _ => h

def prescribed : Grid.Marked :=
  fun i j => if j%2=0 then topMark (Grid.X i) else bottomMark (Grid.X i)

def centers (before after : MidPair) : ℕ → Color
  | 0 => before.val.1
  | 1 => before.val.2
  | 2 => after.val.1
  | _ => after.val.2

lemma prescribed_rows_good (before after : MidPair) :
    Grid.RowsGood 1 prescribed (centers before after) := by
  obtain ⟨lowAway,firstAway,lowPair⟩ := before.property
  obtain ⟨highAway,lastAway,highPair⟩ := after.property
  constructor
  · intro j hj x hx
    interval_cases j <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowAway | exact lowAway.symm | exact firstAway | exact firstAway.symm |
        exact highAway | exact highAway.symm | exact lastAway | exact lastAway.symm
  · intro i hi x hx
    interval_cases i <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,Grid.X,topMark,bottomMark,centers] <;>
      first | exact lowPair | exact highPair

lemma ofNat_fin_val {n : ℕ} [NeZero n] (i : Fin n) : Fin.ofNat n i.val = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

lemma pathOfNat {h : ℕ} {l : rungPath h} (good : fixedEnds h l) :
    Grid.pathProper h (fun j => l (Fin.ofNat (h+1) j)) := by
  constructor
  · intro j hj
    exact good.good _
  · intro j hj
    let i : Fin h := ⟨j,hj⟩
    have a : Fin.ofNat (h+1) j = i.castSucc := ofNat_fin_val i.castSucc
    have b : Fin.ofNat (h+1) (j+1) = i.succ := ofNat_fin_val i.succ
    change Grid.consecutive (l (Fin.ofNat (h+1) j)) (l (Fin.ofNat (h+1) (j+1)))
    rw [a,b]
    exact good.steps i

def piecesOf {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r) :
    Grid.Pieces 1 (constantHeight h) prescribed where
  left := fun _ j => l (Fin.ofNat (h+1) j)
  right := fun _ j => r (Fin.ofNat (h+1) j)
  leftProper := fun _ _ => pathOfNat vL
  rightProper := fun _ _ => pathOfNat vR
  leftBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vL.beginAt
  leftTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change l (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vL.endAt
  rightBottom := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    exact vR.beginAt
  rightTop := by
    intro i hi
    have eq : i=0 := by omega
    subst i
    change r (Fin.ofNat (h+1) h) = _
    have lastEq : Fin.ofNat (h+1) h = Fin.last h := ofNat_fin_val (Fin.last h)
    rw [lastEq]
    exact vR.endAt

noncomputable def writeGrid {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) : ColorGrid h :=
  fun x y => Grid.filled (piecesOf l r vL vR) (centers before after) x.val y.val

lemma at_write {h : ℕ} {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r} {before after : MidPair}
    {x y : ℕ} (xh : x≤4) (yh : y≤h+2) :
    gridAt (writeGrid l r vL vR before after) x y =
      Grid.filled (piecesOf l r vL vR) (centers before after) x y := by
  unfold gridAt writeGrid
  have xl : x<5 := by omega
  have yl : y<h+3 := by omega
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl]

lemma one_bottom {h : ℕ} : Grid.bottom (constantHeight h) 0 = 1 := Grid.bottom_zero _
lemma one_top {h : ℕ} : Grid.top (constantHeight h) 0 = 1+h := by simp [Grid.top,one_bottom,constantHeight]
lemma one_ceiling {h : ℕ} : Grid.bottom (constantHeight h) 1 = h+2 := by
  rw [show (1:ℕ)=0+1 by decide,Grid.bottom_succ,one_top]
  omega

lemma one_live {h x y : ℕ} : Grid.live 1 (constantHeight h) x y ↔ gridLive h x y := by
  constructor
  · intro good
    simpa only [one_bottom,one_top,gridLive] using good 0 (by decide)
  · intro good i hi
    have eq : i=0 := by omega
    subst i
    simpa only [one_bottom,one_top,gridLive] using good

lemma write_rules {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridRule (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have proper : Grid.stackProper 1 (constantHeight h) (Grid.filled P mid) :=
    Grid.filled_proper (prescribed_rows_good before after) (fun _ _ => height)
  intro x hx y hy
  constructor
  · intro missing
    have excluded : x=2 ∧ 1<y ∧ y<1+h := by simpa only [gridLive,not_not] using missing
    obtain ⟨rfl,low,high⟩ := excluded
    have band : Grid.band (constantHeight h) 0 y := by
      unfold Grid.band
      rw [one_bottom,one_top]
      omega
    rw [at_write (by decide) hy,Grid.filled_band _ _ (i:=0) (by decide) band,one_bottom]
    have not0 : y-1≠0 := by omega
    have notH : y-1≠h := by omega
    simp [Grid.paintRow,Grid.piecesMid,not0,notH,constantHeight]
  · intro alive
    have point := proper x hx y (by rw [one_ceiling]; exact hy) (one_live.mpr alive)
    constructor
    · intro side next
      rw [at_write hx hy,at_write (by omega) hy]
      exact point.1 side (one_live.mpr next)
    · intro below next
      rw [at_write hx hy,at_write hx (by omega)]
      exact point.2 (by rw [one_ceiling]; exact below) (one_live.mpr next)

lemma write_marks {h : ℕ} (height : 2≤h) {l r : rungPath h} {vL : fixedEnds h l} {vR : fixedEnds h r}
    (before after : MidPair) : gridMarks (writeGrid l r vL vR before after) := by
  let P := piecesOf l r vL vR
  let mid := centers before after
  have rule (j x : ℕ) (hj : j≤3) (hx : x≤4) :
      gridAt (writeGrid l r vL vR before after) x (Grid.Y 1 (constantHeight h) j) =
        Grid.markRow prescribed mid x j := by
    have inside := (Grid.marked_in_grid 1 (constantHeight h) (j:=j) (by omega)).1
    rw [one_ceiling] at inside
    rw [at_write hx inside]
    exact Grid.filled_marks P mid (fun _ _ => height) (by omega) x
  have z0 := Grid.Y_zero 1 (constantHeight h)
  have z1 : Grid.Y 1 (constantHeight h) 1 = 1 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=0) (by decide),one_bottom]
  have z2 : Grid.Y 1 (constantHeight h) 2 = 1+h := by
    rw [Grid.Y_even 1 (constantHeight h) (i:=0) (by decide),one_top]
  have z3 : Grid.Y 1 (constantHeight h) 3 = h+2 := by
    rw [Grid.Y_odd 1 (constantHeight h) (i:=1) (by decide),one_ceiling]
  intro x hx different
  have r0 := rule 0 x (by decide) hx
  have r1 := rule 1 x (by decide) hx
  have r2 := rule 2 x (by decide) hx
  have r3 := rule 3 x (by decide) hx
  rw [z0] at r0
  rw [z1] at r1
  rw [z2] at r2
  rw [z3] at r3
  interval_cases x <;> first
    | exact ⟨r0,r3,r1,r2⟩
    | exact (different rfl).elim

abbrev GoodGrid (h : ℕ) := {f : ColorGrid h // gridRule f ∧ gridMarks f}
abbrev EndTrack (h : ℕ) := {l : rungPath h // fixedEnds h l}
abbrev GridPayload (h : ℕ) := (EndTrack h × EndTrack h) × (MidPair × MidPair)

def readGrid {h : ℕ} (f : GoodGrid h) : GridPayload h :=
  (⟨⟨leftTrack f.val,left_fixed f.property.1 f.property.2⟩,
    ⟨rightTrack f.val,right_fixed f.property.1 f.property.2⟩⟩,
    ⟨⟨(gridAt f.val 2 0,gridAt f.val 2 1),mid_low f.property.1 f.property.2⟩,
    ⟨(gridAt f.val 2 (1+h),gridAt f.val 2 (h+2)),mid_high f.property.1 f.property.2⟩⟩)

noncomputable def writePayload {h : ℕ} (height : 2≤h) (data : GridPayload h) : GoodGrid h :=
  ⟨writeGrid data.1.1.val data.1.2.val data.1.1.property data.1.2.property data.2.1 data.2.2,
    write_rules height _ _,write_marks height _ _⟩

lemma written_tracks {h : ℕ} (l r : rungPath h) (vL : fixedEnds h l) (vR : fixedEnds h r)
    (before after : MidPair) :
    leftTrack (writeGrid l r vL vR before after) = l ∧
    rightTrack (writeGrid l r vL vR before after) = r := by
  have cells (j : Fin (h+1)) :=
    Grid.read_piece (piecesOf l r vL vR) (centers before after) (i:=0) (by decide)
      (j:=j.val) (by have := j.isLt; change j.val ≤ h; omega)
  rw [one_bottom] at cells
  have went (j : Fin (h+1)) (x : ℕ) (hx : x≤4) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=x) (y:=1+j.val) hx (by have := j.isLt; omega)
  constructor
  · funext j
    unfold leftTrack
    rw [went j 0 (by decide),went j 1 (by decide)]
    exact (cells j).1.trans (by change l (Fin.ofNat (h+1) j.val) = l j; rw [ofNat_fin_val])
  · funext j
    unfold rightTrack
    rw [went j 4 (by decide),went j 3 (by decide)]
    exact (cells j).2.trans (by change r (Fin.ofNat (h+1) j.val) = r j; rw [ofNat_fin_val])

lemma written_mids {h : ℕ} (height : 2≤h) (l r : rungPath h) (vL : fixedEnds h l)
    (vR : fixedEnds h r) (before after : MidPair) :
    let f := writeGrid l r vL vR before after
    (gridAt f 2 0,gridAt f 2 1) = before.val ∧
      (gridAt f 2 (1+h),gridAt f 2 (h+2)) = after.val := by
  dsimp
  have written (y : ℕ) (bound : y≤h+2) := at_write
    (l:=l) (r:=r) (vL:=vL) (vR:=vR) (before:=before) (after:=after)
    (x:=2) (y:=y) (by decide) bound
  rw [written 0 (by omega),written 1 (by omega),written (1+h) (by omega),written (h+2) le_rfl]
  have lo := Grid.filled_bottom (piecesOf l r vL vR) (centers before after) (i:=0) (by decide) 2
  have hi := Grid.filled_top (piecesOf l r vL vR) (centers before after) (i:=0)
    (by decide) (by change 0<h; omega) 2
  rw [one_bottom] at lo
  rw [one_top] at hi
  rw [lo,hi]
  simp [Grid.filled,Grid.markRow,one_ceiling,centers]

lemma read_written {h : ℕ} (height : 2≤h) (data : GridPayload h) :
    readGrid (writePayload height data) = data := by
  obtain ⟨⟨l,r⟩,before,after⟩ := data
  have ladders := written_tracks l.val r.val l.property r.property before after
  have middle := written_mids height l.val r.val l.property r.property before after
  exact Prod.ext (Prod.ext (Subtype.ext ladders.1) (Subtype.ext ladders.2))
    (Prod.ext (Subtype.ext middle.1) (Subtype.ext middle.2))

lemma write_read {h : ℕ} (height : 2≤h) (g : GoodGrid h) :
    writePayload height (readGrid g) = g := by
  apply Subtype.ext
  funext col row
  let f := g.val
  let x := col.val
  let y := row.val
  have xh : x≤4 := by dsimp [x]; have := col.isLt; omega
  have yh : y≤h+2 := by dsimp [y]; have := row.isLt; omega
  have value : gridAt f x y = f col row := by
    unfold gridAt
    rw [ofNat_fin_val col, ofNat_fin_val row]
  let data := readGrid g
  let P := piecesOf data.1.1.val data.1.2.val data.1.1.property data.1.2.property
  let mid := centers data.2.1 data.2.2
  change Grid.filled P mid x y = f col row
  rw [←value]
  by_cases zero : y=0
  · rw [zero]
    simp only [Grid.filled,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).1.symm
    · exact (m 1 (by decide) (by decide)).1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).1.symm
    · exact (m 4 (by decide) (by decide)).1.symm
  by_cases last : y=h+2
  · rw [last]
    simp only [Grid.filled,one_ceiling,show h+2 ≠ 0 by omega,ite_false,ite_true]
    have m := g.property.2
    interval_cases x
    · exact (m 0 (by decide) (by decide)).2.1.symm
    · exact (m 1 (by decide) (by decide)).2.1.symm
    · rfl
    · exact (m 3 (by decide) (by decide)).2.1.symm
    · exact (m 4 (by decide) (by decide)).2.1.symm
  have band : Grid.band (constantHeight h) 0 y := by unfold Grid.band; rw [one_bottom,one_top]; omega
  rw [Grid.filled_band P mid (i:=0) (by decide) band x,one_bottom]
  have depth : y-1<h+1 := by omega
  have lifted : (Fin.ofNat (h+1) (y-1)).val = y-1 := Nat.mod_eq_of_lt depth
  have place : 1+(y-1)=y := by omega
  have L : P.left 0 (y-1) = (gridAt f 0 y,gridAt f 1 y) := by
    change leftTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [leftTrack,lifted,place]
  have R : P.right 0 (y-1) = (gridAt f 4 y,gridAt f 3 y) := by
    change rightTrack f (Fin.ofNat (h+1) (y-1)) = _
    rw [rightTrack,lifted,place]
  rw [L,R]
  interval_cases x
  · rfl
  · rfl
  · by_cases lower : y=1
    · rw [lower]
      rfl
    · by_cases upper : y=1+h
      · rw [upper]
        have offset : 1+h-1=h := by omega
        rcases h with _ | h
        · omega
        · simp [Grid.paintRow,Grid.piecesMid,constantHeight,offset]
          rfl
      · have absent : ¬gridLive h 2 y := by
          intro yes
          exact yes ⟨rfl,by omega,by omega⟩
        have no0 : y-1≠0 := by omega
        have noH : y-1≠h := by omega
        have noEnd : y - 1 ≠ constantHeight h 0 := noH
        simp only [Grid.paintRow,Grid.piecesMid,if_neg no0,if_neg noEnd]
        exact ((g.property.1 2 (by decide) y yh).1 absent).symm
  · rfl
  · rfl

noncomputable def gridPiecesEquiv (h : ℕ) (height : 2≤h) : GoodGrid h ≃ GridPayload h where
  toFun := readGrid
  invFun := writePayload height
  left_inv := write_read height
  right_inv := read_written height


lemma step_opposite (a b : Color) (different : a≠b) : step a b + step b a = 0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | decide

lemma winding_cross_zero {h : ℕ} (f : GoodGrid h) {y : ℕ} (bound : y≤h+2)
    (alive : gridLive h 2 y) (sides : gridAt f.val 3 y = gridAt f.val 1 y) :
    ∑ x ∈ range 2, step (gridAt f.val (1+x) y) (gridAt f.val (2+x) y) = 0 := by
  have edge := grid_edge_horizontal f.property.1 (x:=1) (y:=y)
    (by decide) bound (grid_live_side (by decide)) alive
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  change step (gridAt f.val 1 y) (gridAt f.val 2 y) +
    step (gridAt f.val 2 y) (gridAt f.val 3 y) = 0
  rw [sides]
  exact step_opposite _ _ edge

lemma track_inner_score {h : ℕ} (l : rungPath h) (valid : fixedEnds h l) :
    (∑ j : Fin h, step (l j.castSucc).2 (l j.succ).2) = readScore (decodeTrack l valid) + 1 := by
  have compare := follow_score (extendWord (decodeTrack l valid)) markedLow_proper h
  rw [readScore_eq,low_potential] at compare
  have lastRung : follow (extendWord (decodeTrack l valid)) markedLow h = markedHigh :=
    (congrFun (track_decode l valid) (Fin.last h)).trans valid.endAt
  rw [lastRung,high_potential,show (0:ℤ)-(-1)=1 by decide] at compare
  rw [←compare]
  unfold innerSum
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have fits := track_decode l valid
  rw [←congrFun fits j.castSucc,←congrFun fits j.succ]
  rfl

lemma winding_by_words {n : ℕ} (f : GoodGrid (3*n)) :
    gridRise f.val = score (3*n) (decodeTrack (readGrid f).1.2.val (readGrid f).1.2.property) -
      score (3*n) (decodeTrack (readGrid f).1.1.val (readGrid f).1.1.property) := by
  have marks (x : ℕ) (bound : x≤4) (side : x≠2) := f.property.2 x bound side
  have lower : gridAt f.val 3 1 = gridAt f.val 1 1 :=
    (marks 3 (by decide) (by decide)).2.2.1.trans (marks 1 (by decide) (by decide)).2.2.1.symm
  have upper : gridAt f.val 3 (1+3*n) = gridAt f.val 1 (1+3*n) :=
    (marks 3 (by decide) (by decide)).2.2.2.trans (marks 1 (by decide) (by decide)).2.2.2.symm
  have lo := winding_cross_zero f (y:=1) (by omega) (fun dead => (Nat.lt_irrefl 1) dead.2.1) lower
  have hi := winding_cross_zero f (y:=1+3*n) (by omega)
    (fun dead => (Nat.lt_irrefl (1+3*n)) dead.2.2) upper
  unfold gridRise
  rw [sum_sub_distrib,lo,hi,sub_self,zero_add,sum_sub_distrib]
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (3*n), step ((rightTrack f.val) j.castSucc).2 ((rightTrack f.val) j.succ).2) -
    (∑ j : Fin (3*n), step ((leftTrack f.val) j.castSucc).2 ((leftTrack f.val) j.succ).2) = _
  have R := track_inner_score (rightTrack f.val) (right_fixed f.property.1 f.property.2)
  have L := track_inner_score (leftTrack f.val) (left_fixed f.property.1 f.property.2)
  rw [R,L]
  change _ = readScore (decodeTrack (rightTrack f.val) _) - readScore (decodeTrack (leftTrack f.val) _)
  omega

abbrev SideWord (n : ℕ) := {w : Fin (3*n) → Fin 3 // acceptedWord n w}
abbrev TwoWords (n : ℕ) := SideWord n × SideWord n

noncomputable def gridWordEquiv (n : ℕ) (positive : 0<n) :
    GoodGrid (3*n) ≃ TwoWords n × (MidPair × MidPair) :=
  (gridPiecesEquiv (3*n) (by omega)).trans
    (Equiv.prodCongr (Equiv.prodCongr (ladderWordsEquiv n).symm (ladderWordsEquiv n).symm) (Equiv.refl _))

def wordCharge (n : ℕ) (w : SideWord n) : ZMod (2*n) := sideIndex n w.val

lemma grid_winding_mod (n : ℕ) (positive : 0<n) (f : GoodGrid (3*n)) (a : ℤ) :
    gridRise f.val % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ)) ↔
      let w := (gridWordEquiv n positive f).1
      wordCharge n w.2 - wordCharge n w.1 = (a:ZMod (2*n)) := by
  let left := (gridWordEquiv n positive f).1.1
  let right := (gridWordEquiv n positive f).1.2
  have gridFormula := winding_by_words f
  change gridRise f.val = score (3*n) right.val - score (3*n) left.val at gridFormula
  have exactScore (w : SideWord n) : 6 * sideIndex n w.val = score (3*n) w.val - boundaryResidue n := by
    have valid := w.property
    unfold sideIndex acceptedWord at *
    omega
  have rise : gridRise f.val = 6*(sideIndex n right.val - sideIndex n left.val) := by
    rw [gridFormula,mul_sub,exactScore,exactScore]
    omega
  change _ ↔ (sideIndex n right.val : ZMod (2*n))-(sideIndex n left.val : ZMod (2*n)) = (a:ZMod (2*n))
  rw [rise,←Int.cast_sub,ZMod.intCast_eq_intCast_iff]
  change 6 * _ ≡ 6 * a [ZMOD 6 * ((2*n:ℕ):ℤ)] ↔ _ ≡ a [ZMOD ((2*n:ℕ):ℤ)]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,←mul_sub,mul_dvd_mul_iff_left (by decide : (6:ℤ)≠0)]

abbrev ChargedWord (n : ℕ) (c : ZMod (2*n)) :=
  {w : SideWord n // wordCharge n w = c}

abbrev WordDifference (n : ℕ) (c : ZMod (2*n)) :=
  {w : TwoWords n // wordCharge n w.2 - wordCharge n w.1 = c}

def fiberEquiv (n : ℕ) (c : ZMod (2*n)) :
    WordDifference n c ≃ Σ l : ZMod (2*n), ChargedWord n l × ChargedWord n (c+l) where
  toFun w := ⟨wordCharge n w.val.1, ⟨⟨w.val.1,rfl⟩,⟨w.val.2,sub_eq_iff_eq_add.mp w.property⟩⟩⟩
  invFun d := ⟨(d.2.1.val,d.2.2.val), by
    change wordCharge n d.2.2.val - wordCharge n d.2.1.val = c
    rw [d.2.1.property,d.2.2.property,add_sub_cancel_right]⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i,l,r⟩
    obtain ⟨l,eq⟩ := l
    cases eq
    rfl

lemma charged_card (n : ℕ) (c : ZMod (2*n)) [Fintype (ChargedWord n c)] :
    (Fintype.card (ChargedWord n c):ℂ) = sideBank n c := by
  classical
  unfold sideBank
  let s := univ.filter (fun w : Fin (3*n) → Fin 3 =>
    acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = c)
  have members (w : Fin (3*n) → Fin 3) :
      w ∈ s ↔ acceptedWord n w ∧ (sideIndex n w : ZMod (2*n)) = c := by simp [s]
  let e : ChargedWord n c ≃ ↥s := {
    toFun w := ⟨w.val.val,(members _).2 ⟨w.val.property,w.property⟩⟩
    invFun w := ⟨⟨w.val,((members _).1 w.property).1⟩,((members _).1 w.property).2⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  change _ = (s.card:ℂ)
  exact congrArg (fun z : ℕ => (z:ℂ))
    ((Fintype.card_congr e).trans (Fintype.card_coe s))

lemma winding_card (n : ℕ) (positive : 0<n) [NeZero (2*n)] (a : ℤ)
    (s : Finset (ColorGrid (3*n)))
    (members : ∀ f, f∈s ↔ gridRule f ∧ gridMarks f ∧
      gridRise f % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))) :
      (s.card:ℂ) = 9 * correlation n (a:ZMod (2*n)) := by
  classical
  let Predicate := fun f : ColorGrid (3*n) =>
    gridRise f % (6*((2*n:ℕ):ℤ)) = (6*a) % (6*((2*n:ℕ):ℤ))
  let q := (a:ZMod (2*n))
  let initial : ↥s ≃ {f : GoodGrid (3*n) // Predicate f.val} := {
    toFun f := ⟨⟨f.val,((members _).1 f.property).1,((members _).1 f.property).2.1⟩,
      ((members _).1 f.property).2.2⟩
    invFun f := ⟨f.val.val,(members _).2 ⟨f.val.property.1,f.val.property.2,f.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let destination := WordDifference n q × (MidPair × MidPair)
  let regroup : {v : TwoWords n × (MidPair × MidPair) //
      wordCharge n v.1.2 - wordCharge n v.1.1 = q} ≃ destination := {
    toFun v := (⟨v.val.1,v.property⟩,v.val.2)
    invFun v := ⟨(v.1.val,v.2),v.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  have equiv := initial.trans (((gridWordEquiv n positive).subtypeEquiv
    (fun f => grid_winding_mod n positive f a)).trans regroup)
  have cards : s.card = Fintype.card (WordDifference n q × (MidPair × MidPair)) :=
    (Fintype.card_coe s).symm.trans (Fintype.card_congr equiv)
  rw [cards]
  rw [Fintype.card_prod,Fintype.card_prod,midPair_card,Fintype.card_congr (fiberEquiv n q),
    Fintype.card_sigma]
  push_cast
  norm_num
  simp only [Fintype.card_prod,Nat.cast_mul,charged_card]
  unfold correlation cyclicConv
  have reindex : (∑ l : ZMod (2*n), sideBank n l * sideBank n (q+l)) =
      ∑ l : ZMod (2*n), sideBank n (q-l) * sideBank n (-l) := by
    apply Fintype.sum_equiv (Equiv.neg _)
    intro l
    simp [sub_neg_eq_add,mul_comm]
  rw [reindex]
  ring

lemma residue_fin {p : ℕ} [NeZero p] (t : Fin p) :
    ZMod.finEquiv p t = (t.val:ZMod p) := by
  cases p with
  | zero => exact (Fin.elim0 t)
  | succ p =>
    change t = (t.val:ZMod (p+1))
    exact (ZMod.natCast_zmod_val (n:=p+1) t).symm

lemma half_character (n : ℕ) (positive : 0<n) [NeZero (2*n)] (j : ℕ) :
    ZMod.stdAddChar ((n:ZMod (2*n))*(j:ZMod (2*n))) = (-1:ℂ)^j := by
  have nc : (n:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt positive)
  rw [←Nat.cast_mul,←Int.cast_natCast,ZMod.stdAddChar_coe,←Complex.exp_pi_mul_I,←Complex.exp_nat_mul]
  push_cast
  congr 1
  field_simp
  <;> ring

noncomputable def rationalLift {p : ℕ} [NeZero p] (w : Fin p → ℚ) (j : ZMod p) : ℂ :=
  (w ((ZMod.finEquiv p).symm j):ℂ)

lemma rational_conv (n : ℕ) [NeZero (2*n)] (M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ)
    (coeff : ∀ j t, (M j t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))))
    (w : Fin (2*n) → ℚ) :
    (∀ j, (∑ t : Fin (2*n), M j t*w t)=0) ↔
      cyclicConv (windingKernel n) (rationalLift w)=0 := by
  let e := (ZMod.finEquiv (2*n)).toEquiv
  have ev (t : Fin (2*n)) : e t = (t.val:ZMod (2*n)) := residue_fin t
  have sum_eq (j : Fin (2*n)) :
      ((∑ t : Fin (2*n), M j t*w t : ℚ):ℂ) =
      cyclicConv (windingKernel n) (rationalLift w) (e j) := by
    push_cast
    unfold cyclicConv
    apply Fintype.sum_equiv e
    intro t
    rw [coeff,←ev j,←ev t]
    change _ = windingKernel n (e j-e t) * (w (e.symm (e t)):ℂ)
    rw [e.symm_apply_apply]
  constructor
  · intro annihilate
    funext j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [←sum_eq,annihilate]
    simp
  · intro vanish j
    have eq := sum_eq j
    rw [vanish,Pi.zero_apply] at eq
    exact_mod_cast eq

lemma rational_winding_kernel (n : ℕ) (positive : 0<n) [NeZero (2*n)]
    (M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ)
    (coeff : ∀ j t, (M j t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n)))) :
    M.rank = (if n % 2 = 0 then 2*n-1 else 2*n) ∧
    ∀ w : Fin (2*n) → ℚ, (∀ j, (∑ t : Fin (2*n), M j t*w t)=0) ↔
      (if n % 2=0 then ∃ a : ℚ, ∀ t, w t = a * (-1)^t.val else ∀ t, w t=0) := by
  let e := (ZMod.finEquiv (2*n)).toEquiv
  have cast_e (t : Fin (2*n)) : e t = (t.val:ZMod (2*n)) := residue_fin t
  have lift_e (w : Fin (2*n) → ℚ) (t : Fin (2*n)) :
      rationalLift w (e t) = (w t:ℂ) := by
    change (w (e.symm (e t)):ℂ) = _
    rw [e.symm_apply_apply]
  by_cases even : n%2=0
  · simp only [if_pos even]
    have relation (w : Fin (2*n) → ℚ) : (∀ j, (∑ t : Fin (2*n), M j t*w t)=0) ↔
        ∃ a : ℚ, ∀ t, w t = a * (-1)^t.val := by
      rw [rational_conv n M coeff w,kernel_character_modes _ _ (n:ZMod (2*n))
        (fun k => by simp [winding_kernel_spectrum n positive,even])]
      constructor
      · rintro ⟨a,formula⟩
        let origin : Fin (2*n) := ⟨0,by omega⟩
        have eq (t : Fin (2*n)) : (w t:ℂ)=a*(-1:ℂ)^t.val := by
          rw [←lift_e w t,formula,cast_e,half_character n positive]
        have rational : (w origin:ℂ)=a := by simpa [origin] using eq origin
        refine ⟨w origin,fun t => ?_⟩
        have exactEq := eq t
        rw [←rational] at exactEq
        exact_mod_cast exactEq
      · rintro ⟨a,formula⟩
        refine ⟨(a:ℂ),fun j => ?_⟩
        obtain ⟨t,rfl⟩ := e.surjective j
        rw [lift_e,cast_e,half_character n positive,formula]
        push_cast
        rfl
    exact ⟨rank_from_alternating (by omega) M relation,relation⟩
  · simp only [if_neg even]
    have relation (w : Fin (2*n) → ℚ) : (∀ j, (∑ t : Fin (2*n), M j t*w t)=0) ↔
        ∀ t, w t=0 := by
      rw [rational_conv n M coeff w,kernel_without_zero _ _
        (fun k => by simpa [winding_kernel_spectrum n positive,even])]
      constructor
      · intro vanish t
        have eq := (lift_e w t).symm.trans (congrFun vanish (e t))
        change (w t:ℂ)=0 at eq
        exact_mod_cast eq
      · intro vanish
        funext j
        obtain ⟨t,rfl⟩ := e.surjective j
        rw [lift_e,vanish]
        simp
    exact ⟨rank_from_zero M relation,relation⟩

end PEqualNP.Outside.L_lib_2507_aux.Base

namespace PEqualNP.Outside.L_lib_2507_aux.Base

lemma winding_only_zero (P : ℕ → Prop) : (∀ i < 1, P i) ↔ P 0 := by
  constructor
  · exact fun all => all 0 (by decide)
  · intro atZero i less
    have : i=0 := by omega
    subst i
    exact atZero

lemma winding_classical_ite {A : Type} (a b : ℕ) (x y : A) :
    @ite A (a=b) (Classical.propDecidable _) x y = (if a=b then x else y) :=
  congrArg (fun dec => @ite A (a=b) dec x y) (Subsingleton.elim _ _)

lemma winding_normalize_ite {A : Type} (q : Prop) (dec : Decidable q) (x y : A) :
    @ite A q dec x y = @ite A q (Classical.propDecidable q) x y :=
  congrArg (fun d => @ite A q d x y) (Subsingleton.elim _ _)

open Fin.NatCast in
lemma winding_column_one : ((1:ℕ):Fin 5) = (1:Fin 5) := by decide

noncomputable def windingPostedMass (h p Y : ℕ) (a : ℤ) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let live := fun (x y : Nat) => ∀ i < 1, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < 1, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < 1,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*(p : Int)) = (6*a) % (6*(p : Int))))).card


lemma windingPostedMass_correct (n : ℕ) (positive : 0<n) [NeZero (2*n)] (j t : Fin (2*n)) :
    (windingPostedMass (3*n) (2*n) (1+1*(3*n+1)) ((n:ℤ)-j.val+t.val):ℂ) =
      windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
  classical
  let a : ℤ := (n:ℤ)-j.val+t.val
  change (windingPostedMass _ _ _ a:ℂ) = _
  rw [show 1+1*(3*n+1) = 3*n+2 by omega]
  unfold windingPostedMass
  have target : (a:ZMod (2*n)) = (n:ZMod (2*n)) -
      ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
    dsimp [a]
    push_cast
    ring
  rw [windingKernel,←target]
  apply winding_card n positive a
  intro f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,winding_only_zero,Nat.zero_mul,Nat.add_zero,
    gridRule,gridMarks,gridLive,gridRise,topMark,bottomMark,step]
  simp (config := { singlePass := true }) only [winding_normalize_ite]
  rfl

end PEqualNP.Outside.L_lib_2507_aux.Base

open PEqualNP.Outside.L_lib_2507_aux.Base

namespace PEqualNP.Outside.L_lib_2507_aux.Phase

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem weighted_bound_set (s : Finset ι) (w : ι → ℝ) (z : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    ‖∑ i ∈ s, w i • z i‖ ≤ ∑ i ∈ s, w i := by
  calc
    _ ≤ ∑ i ∈ s, ‖w i • z i‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_of_nonneg (hw i hi), hz i hi, mul_one]

theorem cancel_smul {c : ℝ} (hc : c ≠ 0) {x y : E} (h : c • x = c • y) : x = y := by
  have hi := congrArg (fun v : E => c⁻¹ • v) h
  simpa [smul_smul, hc] using hi

theorem weighted_norm_eq_iff [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (z : ι → E) (hw : ∀ i, 0 ≤ w i) (hz : ∀ i, ‖z i‖ = 1)
    (hW : 0 < ∑ i, w i) :
    ‖∑ i, w i • z i‖ = ∑ i, w i ↔
      ∀ i j, 0 < w i → 0 < w j → z i = z j := by
  classical
  let W : ℝ := ∑ i, w i
  let S : E := ∑ i, w i • z i
  change 0 < W at hW
  constructor
  · intro hn
    change ‖S‖ = W at hn
    have one (i : ι) (hi : 0 < w i) : W • z i = S := by
      let R : E := ∑ j ∈ Finset.univ.erase i, w j • z j
      let r : ℝ := ∑ j ∈ Finset.univ.erase i, w j
      have hs : w i • z i + R = S := by
        simpa only [R,S] using
          Finset.add_sum_erase Finset.univ (fun j => w j • z j) (Finset.mem_univ i)
      have hws : w i + r = W := by
        simpa only [r,W] using
          Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
      have hxi : ‖w i • z i‖ = w i := by
        rw [norm_smul, Real.norm_of_nonneg (hw i), hz i, mul_one]
      have hRle : ‖R‖ ≤ r :=
        weighted_bound_set (Finset.univ.erase i) w z (fun j _ => hw j) (fun j _ => hz j)
      have hR : ‖R‖ = r := by
        have ht := norm_add_le (w i • z i) R
        rw [hs, hn, hxi] at ht
        linarith
      have ht : ‖w i • z i + R‖ = ‖w i • z i‖ + ‖R‖ := by
        rw [hs, hn, hxi, hR, hws]
      have hp := norm_add_eq_iff_real.mp ht
      have hc : w i • (r • z i) = w i • R := by
        calc
          _ = r • (w i • z i) := by rw [smul_smul, smul_smul, mul_comm]
          _ = _ := by simpa only [hR,hxi] using hp
      have hr : r • z i = R := cancel_smul (ne_of_gt hi) hc
      calc
        _ = (w i+r) • z i := by rw [hws]
        _ = w i • z i + r • z i := add_smul _ _ _
        _ = w i • z i + R := by rw [hr]
        _ = S := hs
    intro i j hi hj
    exact cancel_smul (ne_of_gt hW) ((one i hi).trans (one j hj).symm)
  · intro halign
    have hex : ∃ i, 0 < w i := by
      by_contra hn
      have hzero : ∀ i, w i = 0 := by
        intro i
        have hnot : ¬ 0 < w i := fun h => hn ⟨i,h⟩
        exact le_antisymm (le_of_not_gt hnot) (hw i)
      have he : W = 0 := by simp [W,hzero]
      exact (ne_of_gt hW) he
    obtain ⟨i,hi⟩ := hex
    have heach : ∀ j, w j • z j = w j • z i := by
      intro j
      rcases lt_or_eq_of_le (hw j) with hp | he
      · rw [halign j i hp hi]
      · rw [← he]
        simp
    change ‖S‖ = W
    calc
      _ = ‖∑ j, w j • z i‖ := by
        change ‖∑ j, w j • z j‖ = _
        congr 1
        exact Finset.sum_congr rfl (fun j _ => heach j)
      _ = ‖W • z i‖ := by
        change ‖∑ j, w j • z i‖ = ‖(∑ j, w j) • z i‖
        rw [Finset.sum_smul]
      _ = W := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt hW), hz i, mul_one]


end PEqualNP.Outside.L_lib_2507_aux.Phase

namespace PEqualNP.Outside.L_lib_2507_aux.Correlation

open PEqualNP.Outside.L_lib_2507_aux.Base

noncomputable def spectral (n : ℕ) [NeZero (2*n)] (r : ZMod (2*n)) : ℝ :=
  ‖ZMod.dft (sideBank n) r‖^2

theorem correlation_fourier (n : ℕ) [NeZero (2*n)] (r : ZMod (2*n)) :
    ZMod.dft (correlation n) r = (spectral n r : ℂ) := by
  unfold correlation
  rw [transform_conv,show ZMod.dft (fun j => sideBank n (-j)) r =
    ZMod.dft (sideBank n) (-r) by rw [ZMod.dft_comp_neg],side_reversal]
  simpa [spectral,Complex.ofReal_pow] using Complex.mul_conj' (ZMod.dft (sideBank n) r)

theorem spectral_nonneg (n : ℕ) [NeZero (2*n)] (r : ZMod (2*n)) :
    0 ≤ spectral n r := sq_nonneg _

theorem spectral_positive (n : ℕ) (hn : 0<n) [NeZero (2*n)] (r : ZMod (2*n)) :
    0 < spectral n r ↔ ¬(n%2=0 ∧ r=(n:ZMod (2*n))) := by
  constructor
  · intro hp he
    have hz := (side_full_spectrum n hn r).mpr he
    simp [spectral,hz] at hp
  · intro he
    apply pow_pos (norm_pos_iff.mpr ?_)
    intro hz
    exact he ((side_full_spectrum n hn r).mp hz)

noncomputable def profile (n : ℕ) (q : ZMod (2*n)) : ℕ := by
  classical
  exact Fintype.card (WordDifference n q)

theorem correlation_count (n : ℕ) [NeZero (2*n)] (q : ZMod (2*n)) :
    (profile n q : ℂ)=correlation n q := by
  classical
  unfold profile
  rw [Fintype.card_congr (fiberEquiv n q),Fintype.card_sigma]
  push_cast
  simp only [Fintype.card_prod,Nat.cast_mul,charged_card]
  unfold correlation cyclicConv
  apply Fintype.sum_equiv (Equiv.neg _)
  intro l
  simp [sub_neg_eq_add,mul_comm]


end PEqualNP.Outside.L_lib_2507_aux.Correlation

namespace PEqualNP.Outside.L_lib_2507_aux.Fourier

open Finset

theorem character_sum {p : ℕ} [NeZero p] {ι : Type*}
    (s : Finset ι) (a : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, a i)=∏ i ∈ s, ZMod.stdAddChar (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,AddChar.map_add_eq_mul,ih]

theorem character_orthogonal {p : ℕ} [NeZero p] (a : ZMod p) :
    (∑ t : ZMod p, ZMod.stdAddChar (a*t))=if a=0 then (p:ℂ) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha,ZMod.card]
  · rw [if_neg ha]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p ha)

theorem inverse_formula {p : ℕ} [NeZero p] (c : ZMod p → ℂ) (x : ZMod p) :
    c x=(p:ℂ)⁻¹*∑ r : ZMod p, ZMod.stdAddChar (r*x)*ZMod.dft c r := by
  have he := congrFun ((ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] (ZMod p → ℂ)).symm_apply_apply c) x
  simpa only [ZMod.invDFT_apply,smul_eq_mul] using he.symm

theorem product_expansion {p m : ℕ} [NeZero p]
    (c : ZMod p → ℂ) (word : Fin m → ZMod p) (t : ZMod p) :
    (∏ i : Fin m, c (t-word i)) = (p:ℂ)⁻¹^m *
      ∑ r : Fin m → ZMod p,
        ZMod.stdAddChar ((∑ i, r i)*t-∑ i, r i*word i) * ∏ i, ZMod.dft c (r i) := by
  classical
  calc
    _ = ∏ i : Fin m, ((p:ℂ)⁻¹*∑ q : ZMod p, ZMod.stdAddChar (q*(t-word i))*ZMod.dft c q) := by
      apply prod_congr rfl
      intro i _
      exact inverse_formula c (t-word i)
    _ = (p:ℂ)⁻¹^m * ∑ r : Fin m → ZMod p,
        ∏ i : Fin m, (ZMod.stdAddChar (r i*(t-word i))*ZMod.dft c (r i)) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,Fintype.prod_sum]
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro r _
      rw [prod_mul_distrib,← character_sum]
      congr 2
      simp only [mul_sub,sum_sub_distrib,←sum_mul]

theorem filtered_product {p m : ℕ} [NeZero p]
    (c : ZMod p → ℂ) (word : Fin m → ZMod p) (s : ZMod p) :
    (∑ t : ZMod p, ZMod.stdAddChar (-(s*t)) * ∏ i, c (t-word i)) =
      ((p:ℂ)*(p:ℂ)⁻¹^m) * ∑ r : Fin m → ZMod p,
        if (∑ i, r i)=s then
          ZMod.stdAddChar (-(∑ i, r i*word i))*∏ i, ZMod.dft c (r i) else 0 := by
  classical
  calc
    _ = (p:ℂ)⁻¹^m * ∑ r : Fin m → ZMod p,
        (∑ t : ZMod p, ZMod.stdAddChar (((∑ i, r i)-s)*t)) *
          (ZMod.stdAddChar (-(∑ i, r i*word i))*∏ i, ZMod.dft c (r i)) := by
      simp_rw [product_expansion,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro t _
      have hc : ZMod.stdAddChar (-(s*t))*
          ZMod.stdAddChar ((∑ i, r i)*t-∑ i, r i*word i) =
          ZMod.stdAddChar (((∑ i, r i)-s)*t)*
          ZMod.stdAddChar (-(∑ i, r i*word i)) := by
        rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
        congr 1
        ring
      calc
        _ = (p:ℂ)⁻¹^m *
          (ZMod.stdAddChar (-(s*t))*ZMod.stdAddChar ((∑ i, r i)*t-∑ i, r i*word i))*
            ∏ i, ZMod.dft c (r i) := by ring
        _ = _ := by rw [hc]; ring
    _ = _ := by
      simp_rw [character_orthogonal,sub_eq_zero]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro r _
      split_ifs <;> ring


end PEqualNP.Outside.L_lib_2507_aux.Fourier

namespace PEqualNP.Outside.L_lib_2507_aux.Weighted

open Finset

noncomputable def weight {p m : ℕ} [NeZero p] (a : ZMod p → ℝ)
    (s : ZMod p) (r : Fin m → ZMod p) : ℝ :=
  if (∑ i, r i)=s then ∏ i, a (r i) else 0

noncomputable def phase {p m : ℕ} [NeZero p]
    (word r : Fin m → ZMod p) : ℂ := ZMod.stdAddChar (-(∑ i, r i*word i))

noncomputable def factor (p m : ℕ) : ℝ := (p:ℝ)*(p:ℝ)⁻¹^m

theorem factor_pos (p m : ℕ) [NeZero p] : 0 < factor p m := by
  unfold factor
  have hp : (0:ℝ)<p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  positivity

theorem weight_nonneg {p m : ℕ} [NeZero p] (a : ZMod p → ℝ)
    (ha : ∀ r, 0 ≤ a r) (s : ZMod p) (r : Fin m → ZMod p) :
    0 ≤ weight a s r := by
  unfold weight
  split_ifs
  · exact prod_nonneg (fun i _ => ha (r i))
  · exact le_rfl

theorem phase_norm {p m : ℕ} [NeZero p] (word r : Fin m → ZMod p) :
    ‖phase word r‖=1 := by simp [phase,ZMod.stdAddChar_apply]

theorem test_expansion {p m : ℕ} [NeZero p] (c : ZMod p → ℂ)
    (a : ZMod p → ℝ) (hc : ∀ r, ZMod.dft c r=(a r:ℂ))
    (word : Fin m → ZMod p) (s : ZMod p) :
    (∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (t-word i)) =
      factor p m • ∑ r : Fin m → ZMod p, weight a s r • phase word r := by
  classical
  rw [PEqualNP.Outside.L_lib_2507_aux.Fourier.filtered_product]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_natCast,factor]
  congr 1
  apply sum_congr rfl
  intro r _
  simp_rw [hc]
  by_cases hs : (∑ i, r i)=s
  · simp [weight,hs,phase,Complex.ofReal_prod,mul_comm]
  · simp [weight,hs]

theorem test_bound {p m : ℕ} [NeZero p] (c : ZMod p → ℂ)
    (a : ZMod p → ℝ) (hc : ∀ r, ZMod.dft c r=(a r:ℂ))
    (ha : ∀ r, 0 ≤ a r) (word : Fin m → ZMod p) (s : ZMod p) :
    ‖∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (t-word i)‖ ≤
      factor p m * ∑ r : Fin m → ZMod p, weight a s r := by
  rw [test_expansion c a hc word s,norm_smul,Real.norm_of_nonneg (factor_pos p m).le]
  apply mul_le_mul_of_nonneg_left _ (factor_pos p m).le
  exact PEqualNP.Outside.L_lib_2507_aux.Phase.weighted_bound_set univ (weight a s) (phase word)
    (fun r _ => weight_nonneg a ha s r) (fun r _ => phase_norm word r)

theorem test_eq_iff {p m : ℕ} [NeZero p] (c : ZMod p → ℂ)
    (a : ZMod p → ℝ) (hc : ∀ r, ZMod.dft c r=(a r:ℂ))
    (ha : ∀ r, 0 ≤ a r) (word : Fin m → ZMod p) (s : ZMod p)
    (hW : 0 < ∑ r : Fin m → ZMod p, weight a s r) :
    ‖∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (t-word i)‖ =
      factor p m * (∑ r : Fin m → ZMod p, weight a s r) ↔
        ∀ r q : Fin m → ZMod p,
          0 < weight a s r → 0 < weight a s q → phase word r=phase word q := by
  rw [test_expansion c a hc word s,norm_smul,Real.norm_of_nonneg (factor_pos p m).le]
  have hcanc (x y : ℝ) : factor p m*x=factor p m*y ↔ x=y := by
    constructor
    · intro he
      nlinarith [factor_pos p m]
    · exact congrArg (fun z : ℝ => factor p m*z)
  rw [hcanc]
  exact PEqualNP.Outside.L_lib_2507_aux.Phase.weighted_norm_eq_iff (weight a s) (phase word)
    (weight_nonneg a ha s) (phase_norm word) hW


end PEqualNP.Outside.L_lib_2507_aux.Weighted

namespace PEqualNP.Outside.L_lib_2507_aux.Names

open Finset PEqualNP.Outside.L_lib_2507_aux.Weighted PEqualNP.Outside.L_lib_2507_aux.Correlation

noncomputable def two {p m : ℕ} [NeZero p] (i j : Fin m) (a b : ZMod p) : Fin m → ZMod p :=
  Pi.single i a+Pi.single j b

theorem sum_two {p m : ℕ} [NeZero p] (i j : Fin m) (a b : ZMod p) :
    (∑ k, two i j a b k)=a+b := by
  classical
  simp [two,sum_add_distrib]

theorem dot_two {p m : ℕ} [NeZero p] (word : Fin m → ZMod p)
    (i j : Fin m) (a b : ZMod p) :
    (∑ k, two i j a b k*word k)=a*word i+b*word j := by
  classical
  simp [two,Pi.single_apply,add_mul,ite_mul,sum_add_distrib]

theorem small_spectral_positive (n a : ℕ) (hn : 0<n) (ha : a<n) [NeZero (2*n)] :
    0 < spectral n (a:ZMod (2*n)) := by
  apply (spectral_positive n hn _).mpr
  rintro ⟨_,he⟩
  have hv := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt (by omega : a<2*n),
    ZMod.val_natCast_of_lt (by omega : n<2*n)] at hv
  omega

theorem two_weight_positive {n m : ℕ} (hn : 0<n) [NeZero (2*n)]
    (i j : Fin m) (hij : i≠j) (a b : ℕ) (ha : a<n) (hb : b<n) (hab : a+b=n) :
    0 < weight (spectral n) (n:ZMod (2*n)) (two i j (a:ZMod (2*n)) (b:ZMod (2*n))) := by
  classical
  unfold weight
  rw [sum_two,← Nat.cast_add,hab,if_pos rfl]
  apply prod_pos
  intro k _
  by_cases hki : k=i
  · subst k
    simpa [two,hij,Ne.symm hij] using small_spectral_positive n a hn ha
  · by_cases hkj : k=j
    · subst k
      simpa [two,hij,Ne.symm hij] using small_spectral_positive n b hn hb
    · simpa [two,Pi.single_apply,hki,hkj,Ne.symm hki,Ne.symm hkj] using
        small_spectral_positive n 0 hn hn

theorem phase_eq_dot {p m : ℕ} [NeZero p] (word r q : Fin m → ZMod p)
    (he : phase word r=phase word q) :
    (∑ i, r i*word i)=(∑ i, q i*word i) := by
  exact neg_injective (ZMod.injective_stdAddChar he)

theorem names_forced {n m : ℕ} (hn : 3≤n) [NeZero (2*n)]
    (word : Fin m → ZMod (2*n))
    (halign : ∀ r q : Fin m → ZMod (2*n),
      0 < weight (spectral n) (n:ZMod (2*n)) r →
      0 < weight (spectral n) (n:ZMod (2*n)) q → phase word r=phase word q) :
    ∀ i j, word i=word j := by
  intro i j
  by_cases hij : i=j
  · exact congrArg word hij
  · have hpos : 0<n := by omega
    have hp := two_weight_positive hpos i j hij 1 (n-1) (by omega) (by omega) (by omega)
    have hq := two_weight_positive hpos i j hij 2 (n-2) (by omega) (by omega) (by omega)
    have hd := phase_eq_dot word _ _ (halign _ _ hp hq)
    rw [dot_two,dot_two,Nat.cast_sub (by omega : 1≤n),Nat.cast_sub (by omega : 2≤n)] at hd
    norm_num only [Nat.cast_one,Nat.cast_ofNat] at hd
    linear_combination -hd

theorem uniform_phase {p m : ℕ} [NeZero p] (a : ZMod p → ℝ)
    (word : Fin m → ZMod p) (v s : ZMod p) (hw : ∀ i, word i=v)
    (r : Fin m → ZMod p) (hr : 0 < weight a s r) :
    phase word r=ZMod.stdAddChar (-(s*v)) := by
  have hs : (∑ i, r i)=s := by
    by_contra he
    simp [weight,he] at hr
  unfold PEqualNP.Outside.L_lib_2507_aux.Weighted.phase
  simp_rw [hw]
  rw [← sum_mul,hs]

theorem alignment_iff_names {n m : ℕ} (hn : 3≤n) (hm : 0<m) [NeZero (2*n)]
    (word : Fin m → ZMod (2*n)) :
    (∀ r q : Fin m → ZMod (2*n),
      0 < weight (spectral n) (n:ZMod (2*n)) r →
      0 < weight (spectral n) (n:ZMod (2*n)) q → phase word r=phase word q) ↔
      ∀ i j, word i=word j := by
  constructor
  · exact names_forced hn word
  · intro hw r q hr hq
    let i0 : Fin m := ⟨0,hm⟩
    rw [uniform_phase (spectral n) word (word i0) n (fun i => hw i i0) r hr,
      uniform_phase (spectral n) word (word i0) n (fun i => hw i i0) q hq]


end PEqualNP.Outside.L_lib_2507_aux.Names

namespace PEqualNP.Outside.L_lib_2507_aux.Names

open Finset PEqualNP.Outside.L_lib_2507_aux.Weighted PEqualNP.Outside.L_lib_2507_aux.Correlation

theorem third_index {m : ℕ} (hm : 3≤m) (i j : Fin m) :
    ∃ k : Fin m, k≠i ∧ k≠j := by
  by_contra! hall
  have cover (k : Fin m) : k=i ∨ k=j := by
    by_cases hk : k=i
    · exact Or.inl hk
    · exact Or.inr (hall k hk)
  have h0 := cover ⟨0,by omega⟩
  have h1 := cover ⟨1,by omega⟩
  have h2 := cover ⟨2,by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  change (0=i.val ∨ 0=j.val) at h0
  change (1=i.val ∨ 1=j.val) at h1
  change (2=i.val ∨ 2=j.val) at h2
  omega

theorem names_forced_two {m : ℕ} (hm : 3≤m)
    (word : Fin m → ZMod 4)
    (halign : ∀ r q : Fin m → ZMod 4,
      0 < weight (spectral 2) (2:ZMod 4) r →
      0 < weight (spectral 2) (2:ZMod 4) q → phase word r=phase word q) :
    ∀ i j, word i=word j := by
  intro i j
  by_cases hij : i=j
  · exact congrArg word hij
  · obtain ⟨k,hki,hkj⟩ := third_index hm i j
    have hp := two_weight_positive (by decide : 0<2) i k (Ne.symm hki)
      1 1 (by decide) (by decide) (by decide)
    have hq := two_weight_positive (by decide : 0<2) j k (Ne.symm hkj)
      1 1 (by decide) (by decide) (by decide)
    have hd := phase_eq_dot word _ _ (halign _ _ hp hq)
    rw [dot_two,dot_two] at hd
    norm_num at hd
    exact hd

theorem one_weight_positive {m : ℕ} (i : Fin m) :
    0 < weight (spectral 1) (1:ZMod 2) (Pi.single i (1:ZMod 2)) := by
  classical
  unfold weight
  have hs : (∑ k : Fin m, Pi.single i (1:ZMod 2) k)=1 := by simp
  rw [hs,if_pos rfl]
  apply prod_pos
  intro k _
  exact (spectral_positive 1 (by decide) _).mpr (by norm_num)

theorem names_forced_one {m : ℕ} (word : Fin m → ZMod 2)
    (halign : ∀ r q : Fin m → ZMod 2,
      0 < weight (spectral 1) (1:ZMod 2) r →
      0 < weight (spectral 1) (1:ZMod 2) q → phase word r=phase word q) :
    ∀ i j, word i=word j := by
  intro i j
  have hd := phase_eq_dot word _ _
    (halign _ _ (one_weight_positive i) (one_weight_positive j))
  simpa [Pi.single_apply,ite_mul] using hd


end PEqualNP.Outside.L_lib_2507_aux.Names

namespace PEqualNP.Outside.L_lib_2507_aux.Names

open Finset PEqualNP.Outside.L_lib_2507_aux.Weighted PEqualNP.Outside.L_lib_2507_aux.Correlation

theorem weight_positive_iff {p m : ℕ} [NeZero p] (a : ZMod p → ℝ)
    (ha : ∀ r, 0 ≤ a r) (s : ZMod p) (r : Fin m → ZMod p) :
    0 < weight a s r ↔ (∑ i, r i)=s ∧ ∀ i, 0<a (r i) := by
  classical
  by_cases hs : (∑ i, r i)=s
  · simp only [weight,hs,ite_true,true_and]
    constructor
    · intro hp i
      by_contra he
      have hz : a (r i)=0 := le_antisymm (le_of_not_gt he) (ha _)
      have hprod : (∏ j, a (r j))=0 := prod_eq_zero (mem_univ i) hz
      linarith
    · intro hp
      exact prod_pos (fun i _ => hp i)
  · simp [weight,hs]

theorem support_four (a b : ZMod 4) :
    (a+b=2 ∧ a≠2 ∧ b≠2) ↔ (a=1 ∧ b=1) ∨ (a=3 ∧ b=3) := by
  have hinj (x y : ZMod 4) : x.val=y.val ↔ x=y := (ZMod.val_injective 4).eq_iff
  simp_rw [ne_eq,← hinj]
  rw [ZMod.val_add]
  norm_num only [ZMod.val_ofNat,ZMod.val_one_eq_one_mod,Nat.reduceMod]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  omega

theorem weight_two_support (r : Fin 2 → ZMod 4) :
    0 < weight (spectral 2) (2:ZMod 4) r ↔
      (r 0=1 ∧ r 1=1) ∨ (r 0=3 ∧ r 1=3) := by
  rw [weight_positive_iff (spectral 2) (spectral_nonneg 2)]
  simp_rw [spectral_positive 2 (by decide)]
  simp only [Fin.sum_univ_two]
  simp [Fin.forall_fin_succ]
  exact support_four (r 0) (r 1)

theorem exceptional_alignment (word : Fin 2 → ZMod 4) :
    (∀ r q : Fin 2 → ZMod 4,
      0 < weight (spectral 2) (2:ZMod 4) r →
      0 < weight (spectral 2) (2:ZMod 4) q → phase word r=phase word q) ↔
      2*(word 0+word 1)=0 := by
  constructor
  · intro ha
    have hp : 0 < weight (spectral 2) (2:ZMod 4) (fun _ : Fin 2 => 1) :=
      (weight_two_support _).mpr (Or.inl ⟨rfl,rfl⟩)
    have hq : 0 < weight (spectral 2) (2:ZMod 4) (fun _ : Fin 2 => 3) :=
      (weight_two_support _).mpr (Or.inr ⟨rfl,rfl⟩)
    have hd := phase_eq_dot word _ _ (ha _ _ hp hq)
    simp only [Fin.sum_univ_two] at hd
    linear_combination -hd
  · intro hw r q hr hq
    rcases (weight_two_support r).mp hr with ⟨hr0,hr1⟩ | ⟨hr0,hr1⟩ <;>
      rcases (weight_two_support q).mp hq with ⟨hq0,hq1⟩ | ⟨hq0,hq1⟩
    all_goals unfold PEqualNP.Outside.L_lib_2507_aux.Weighted.phase
    all_goals simp only [Fin.sum_univ_two,hr0,hr1,hq0,hq1]
    all_goals congr 1
    all_goals solve | ring | linear_combination hw | linear_combination -hw

theorem parity_four (a b : ZMod 4) :
    2*(a+b)=0 ↔ a.val % 2=b.val % 2 := by
  fin_cases a <;> fin_cases b <;> decide

theorem exceptional_alignment_parity (word : Fin 2 → ZMod 4) :
    (∀ r q : Fin 2 → ZMod 4,
      0 < weight (spectral 2) (2:ZMod 4) r →
      0 < weight (spectral 2) (2:ZMod 4) q → phase word r=phase word q) ↔
      ∀ i j, (word i).val % 2=(word j).val % 2 := by
  rw [exceptional_alignment,parity_four]
  constructor
  · intro he i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact he | exact he.symm
  · intro he
    exact he 0 1


end PEqualNP.Outside.L_lib_2507_aux.Names

namespace PEqualNP.Outside.L_lib_2507_aux.Extrema

open Finset PEqualNP.Outside.L_lib_2507_aux.Weighted PEqualNP.Outside.L_lib_2507_aux.Correlation PEqualNP.Outside.L_lib_2507_aux.Names
open PEqualNP.Outside.L_lib_2507_aux.Base

def Aligned {n m : ℕ} [NeZero (2*n)] (word : Fin m → ZMod (2*n)) : Prop :=
  ∀ r q : Fin m → ZMod (2*n),
    0 < weight (spectral n) (n:ZMod (2*n)) r →
    0 < weight (spectral n) (n:ZMod (2*n)) q → phase word r=phase word q

theorem uniform_aligned {n m : ℕ} [NeZero (2*n)] (hm : 0<m)
    (word : Fin m → ZMod (2*n)) (hw : ∀ i j, word i=word j) : Aligned word := by
  intro r q hr hq
  let i0 : Fin m := ⟨0,hm⟩
  rw [uniform_phase (spectral n) word (word i0) n (fun i => hw i i0) r hr,
    uniform_phase (spectral n) word (word i0) n (fun i => hw i i0) q hq]

theorem alignment_classification {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 2≤m)
    (word : Fin m → ZMod (2*n)) :
    Aligned word ↔ (if n=2 ∧ m=2 then ∀ i j, (word i).val % 2=(word j).val % 2
      else ∀ i j, word i=word j) := by
  classical
  by_cases he : n=2 ∧ m=2
  · rcases he with ⟨rfl,rfl⟩
    simpa [Aligned] using exceptional_alignment_parity word
  · rw [if_neg he]
    constructor
    · intro ha
      by_cases hn1 : n=1
      · subst n
        exact names_forced_one word ha
      · by_cases hn2 : n=2
        · subst n
          exact names_forced_two (by omega) word ha
        · exact names_forced (by omega) word ha
    · exact uniform_aligned (by omega) word

theorem zero_weight_sum_pos {n m : ℕ} [NeZero (2*n)] (hn : 0<n) :
    0 < ∑ r : Fin m → ZMod (2*n), weight (spectral n) 0 r := by
  classical
  let r : Fin m → ZMod (2*n) := fun _ => 0
  have hr : 0 < weight (spectral n) 0 r := by
    simpa [r,weight] using pow_pos (small_spectral_positive n 0 hn hn) m
  exact hr.trans_le (single_le_sum (fun q _ => weight_nonneg _ (spectral_nonneg n) 0 q) (mem_univ r))

theorem half_weight_sum_pos {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 2≤m) :
    0 < ∑ r : Fin m → ZMod (2*n), weight (spectral n) n r := by
  classical
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have hij : i≠j := by intro he; have ht := congrArg Fin.val he; norm_num [i,j] at ht
  have exists_pos : ∃ r : Fin m → ZMod (2*n), 0<weight (spectral n) n r := by
    by_cases hn1 : n=1
    · subst n
      exact ⟨Pi.single i (1:ZMod 2),one_weight_positive i⟩
    · have hp := two_weight_positive (n:=n) (m:=m) hn i j hij
        1 (n-1) (by omega) (by omega) (by omega)
      exact ⟨_,hp⟩
  obtain ⟨r,hr⟩ := exists_pos
  exact hr.trans_le (single_le_sum (fun q _ => weight_nonneg _ (spectral_nonneg n) n q) (mem_univ r))

noncomputable def test {n m : ℕ} [NeZero (2*n)] (s : ZMod (2*n))
    (word : Fin m → ZMod (2*n)) : ℂ :=
  ∑ t : ZMod (2*n), ZMod.stdAddChar (-(s*t))*∏ i, correlation n (t-word i)

theorem zero_test_norm {n m : ℕ} [NeZero (2*n)] (s : ZMod (2*n))
    (hW : 0<∑ r : Fin m → ZMod (2*n), weight (spectral n) s r) :
    ‖test s (fun _ : Fin m => 0)‖ = factor (2*n) m * ∑ r : Fin m → ZMod (2*n), weight (spectral n) s r := by
  apply (test_eq_iff (correlation n) (spectral n) (correlation_fourier n)
    (spectral_nonneg n) (fun _ => 0) s hW).mpr
  intro r q _ _
  simp [PEqualNP.Outside.L_lib_2507_aux.Weighted.phase]

theorem test_norm_bound {n m : ℕ} [NeZero (2*n)] (s : ZMod (2*n))
    (hW : 0<∑ r : Fin m → ZMod (2*n), weight (spectral n) s r)
    (word : Fin m → ZMod (2*n)) :
    ‖test s word‖ ≤ ‖test s (fun _ : Fin m => 0)‖ := by
  rw [zero_test_norm s hW]
  exact test_bound (correlation n) (spectral n) (correlation_fourier n)
    (spectral_nonneg n) word s

theorem profile_extremum {n m : ℕ} [NeZero (2*n)] (hn : 0<n) (hm : 2≤m) :
    0<‖test (n:ZMod (2*n)) (fun _ : Fin m => 0)‖ ∧
      ∀ word : Fin m → ZMod (2*n),
        ‖test (n:=n) (m:=m) 0 word‖ ≤ ‖test (n:=n) (m:=m) 0 (fun _ : Fin m => 0)‖ ∧
        ‖test (n:ZMod (2*n)) word‖ ≤ ‖test (n:ZMod (2*n)) (fun _ : Fin m => 0)‖ ∧
        (‖test (n:ZMod (2*n)) word‖ = ‖test (n:ZMod (2*n)) (fun _ : Fin m => 0)‖ ↔
          if n=2 ∧ m=2 then ∀ i j, (word i).val % 2=(word j).val % 2
          else ∀ i j, word i=word j) := by
  have hW := half_weight_sum_pos hn hm
  constructor
  · rw [zero_test_norm n hW]
    exact mul_pos (factor_pos (2*n) m) hW
  · intro word
    refine ⟨test_norm_bound (n:=n) (m:=m) 0 (zero_weight_sum_pos hn) word,test_norm_bound n hW word,?_⟩
    rw [zero_test_norm n hW]
    exact (test_eq_iff (correlation n) (spectral n) (correlation_fourier n)
      (spectral_nonneg n) word n hW).trans (alignment_classification hn hm word)


end PEqualNP.Outside.L_lib_2507_aux.Extrema

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open Finset PEqualNP.Outside.L_lib_2507_aux.Base

def ceiling (m h : ℕ) := 1+m*(h+1)
abbrev Painting (m h : ℕ) := Fin 5 → Fin (ceiling m h+1) → Color

def atColor {m h : ℕ} (f : Painting m h) (x y : ℕ) : Color :=
  f (Fin.ofNat 5 x) (Fin.ofNat (ceiling m h+1) y)

def rules {m h : ℕ} (f : Painting m h) : Prop :=
  ∀ x≤4, ∀ y≤ceiling m h,
    (¬ Grid.live m (constantHeight h) x y → atColor f x y=0) ∧
    (Grid.live m (constantHeight h) x y →
      (x<4 → Grid.live m (constantHeight h) (x+1) y → atColor f x y≠atColor f (x+1) y) ∧
      (y<ceiling m h → Grid.live m (constantHeight h) x (y+1) → atColor f x y≠atColor f x (y+1)))

def marks {m h : ℕ} (f : Painting m h) : Prop :=
  ∀ j≤2*m+1, ∀ k : Fin 4,
    atColor f (Grid.X k) (Grid.Y m (constantHeight h) j)=prescribed k j

abbrev Good (m h : ℕ) := {f : Painting m h // rules f ∧ marks f}
abbrev Payload (m h : ℕ) := (Fin m → EndTrack h × EndTrack h) × (Fin (m+1) → MidPair)

theorem bottom_constant (h i : ℕ) : Grid.bottom (constantHeight h) i=1+i*(h+1) := by
  simp [Grid.bottom,constantHeight]

def mid {m : ℕ} (g : Fin (m+1) → MidPair) (j : ℕ) : Color :=
  if j%2=0 then (g (Fin.ofNat (m+1) (j/2))).val.1 else (g (Fin.ofNat (m+1) (j/2))).val.2

theorem rows_good {m : ℕ} (g : Fin (m+1) → MidPair) :
    Grid.RowsGood m prescribed (mid g) := by
  constructor
  · intro j hj x hx
    have hg := (g (Fin.ofNat (m+1) (j/2))).property
    have hjc : j%2=0 ∨ j%2=1 := by omega
    rcases hg with ⟨ha,hb,hc⟩
    rcases hjc with he | he <;> interval_cases x <;>
      simp [Grid.markRow,prescribed,mid,he,Grid.X,topMark,bottomMark] <;>
      first | exact ha | exact ha.symm | exact hb | exact hb.symm
  · intro i hi x hx
    have he : (2*i)/2=i := by omega
    have ho : (2*i+1)/2=i := by omega
    have hg := (g (Fin.ofNat (m+1) i)).property.2.2
    interval_cases x <;>
      simp [Grid.markRow,prescribed,mid,Grid.X,topMark,bottomMark,he,ho,
        Nat.add_mod,Nat.mul_mod] <;> exact hg

def pieces {m h : ℕ} [NeZero m] (a : Fin m → EndTrack h × EndTrack h) :
    Grid.Pieces m (constantHeight h) prescribed where
  left := fun i j => (a (Fin.ofNat m i)).1.val (Fin.ofNat (h+1) j)
  right := fun i j => (a (Fin.ofNat m i)).2.val (Fin.ofNat (h+1) j)
  leftProper := fun i _ => pathOfNat (a (Fin.ofNat m i)).1.property
  rightProper := fun i _ => pathOfNat (a (Fin.ofNat m i)).2.property
  leftBottom := by
    intro i hi
    simpa [Grid.holeEnds,Grid.leftMark,prescribed,Grid.X,topMark,bottomMark,
      markedLow,Nat.add_mod,Nat.mul_mod] using (a (Fin.ofNat m i)).1.property.beginAt
  rightBottom := by
    intro i hi
    simpa [Grid.holeEnds,Grid.rightMark,prescribed,Grid.X,topMark,bottomMark,
      markedLow,Nat.add_mod,Nat.mul_mod] using (a (Fin.ofNat m i)).2.property.beginAt
  leftTop := by
    intro i hi
    have ht : Fin.ofNat (h+1) h=Fin.last h := ofNat_fin_val (Fin.last h)
    simpa [constantHeight,ht,Grid.holeEnds,Grid.leftMark,prescribed,Grid.X,topMark,bottomMark,
      markedHigh,Nat.add_mod,Nat.mul_mod] using (a (Fin.ofNat m i)).1.property.endAt
  rightTop := by
    intro i hi
    have ht : Fin.ofNat (h+1) h=Fin.last h := ofNat_fin_val (Fin.last h)
    simpa [constantHeight,ht,Grid.holeEnds,Grid.rightMark,prescribed,Grid.X,topMark,bottomMark,
      markedHigh,Nat.add_mod,Nat.mul_mod] using (a (Fin.ofNat m i)).2.property.endAt

noncomputable def put {m h : ℕ} [NeZero m] (d : Payload m h) : Painting m h :=
  fun x y => Grid.filled (pieces d.1) (mid d.2) x.val y.val

theorem at_put {m h : ℕ} [NeZero m] (d : Payload m h)
    {x y : ℕ} (hx : x≤4) (hy : y≤ceiling m h) :
    atColor (put d) x y=Grid.filled (pieces d.1) (mid d.2) x y := by
  unfold atColor put
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : x<5),
    Nat.mod_eq_of_lt (by omega : y<ceiling m h+1)]

theorem put_rules {m h : ℕ} [NeZero m] (hh : 2≤h) (d : Payload m h) : rules (put d) := by
  have proper := Grid.filled_proper (P:=pieces d.1) (rows_good d.2) (fun _ _ => hh)
  intro x hx y hy
  constructor
  · intro missing
    unfold Grid.live at missing
    push_neg at missing
    obtain ⟨i,hi,rfl,hb,ht⟩ := missing
    have hband : Grid.band (constantHeight h) i y := ⟨hb.le,ht.le⟩
    rw [at_put d (by decide) hy,Grid.filled_band _ _ hi hband]
    have h0 : y-Grid.bottom (constantHeight h) i≠0 := by omega
    have ht' : Grid.top (constantHeight h) i=Grid.bottom (constantHeight h) i+h := rfl
    have hH : y-Grid.bottom (constantHeight h) i≠h := by omega
    simp [Grid.paintRow,Grid.piecesMid,h0,hH,constantHeight]
  · intro alive
    have hp := proper x hx y (by simpa [bottom_constant,ceiling] using hy) alive
    constructor
    · intro edge next
      rw [at_put d hx hy,at_put d (by omega) hy]
      exact hp.1 edge next
    · intro below next
      rw [at_put d hx hy,at_put d hx (by omega)]
      exact hp.2 (by simpa [bottom_constant,ceiling] using below) next

theorem put_marks {m h : ℕ} [NeZero m] (hh : 2≤h) (d : Payload m h) : marks (put d) := by
  intro j hj k
  have hy := (Grid.marked_in_grid m (constantHeight h) hj).1
  have hx : Grid.X k≤4 := by fin_cases k <;> decide
  rw [at_put d hx (by simpa [bottom_constant,ceiling] using hy),
    Grid.filled_marks (pieces d.1) (mid d.2) (fun _ _ => hh) hj]
  fin_cases k <;> rfl

noncomputable def putGood {m h : ℕ} [NeZero m] (hh : 2≤h) (d : Payload m h) : Good m h :=
  ⟨put d,put_rules hh d,put_marks hh d⟩


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open PEqualNP.Outside.L_lib_2507_aux.Base

theorem side_live (m h x y : ℕ) (hx : x≠2) : Grid.live m (constantHeight h) x y :=
  fun _ _ bad => hx bad.1

theorem track_y_bound {m h : ℕ} (i : Fin m) {j : ℕ} (hj : j≤h) :
    Grid.bottom (constantHeight h) i.val+j < ceiling m h := by
  have hb : Grid.band (constantHeight h) i.val (Grid.bottom (constantHeight h) i.val+j) := by
    unfold Grid.band Grid.top constantHeight
    omega
  have ht := (Grid.band_short i.isLt hb).2
  simpa [bottom_constant,ceiling] using ht

theorem bottom_mark {m h : ℕ} (f : Good m h) (i : Fin m) (x : Fin 4) :
    atColor f.val (Grid.X x) (Grid.bottom (constantHeight h) i.val)=bottomMark (Grid.X x) := by
  have hm := f.property.2 (2*i.val+1) (by omega) x
  rw [Grid.Y_odd m (constantHeight h) (Nat.le_of_lt i.isLt)] at hm
  simpa [prescribed,Nat.add_mod,Nat.mul_mod] using hm

theorem top_mark {m h : ℕ} (f : Good m h) (i : Fin m) (x : Fin 4) :
    atColor f.val (Grid.X x) (Grid.top (constantHeight h) i.val)=topMark (Grid.X x) := by
  have hm := f.property.2 (2*i.val+2) (by omega) x
  rw [Grid.Y_even m (constantHeight h) (show i.val+1≤m by omega)] at hm
  simpa [prescribed,Nat.add_mod,Nat.mul_mod] using hm

def readLeft {m h : ℕ} (f : Painting m h) (i : Fin m) : rungPath h := fun j =>
  (atColor f 0 (Grid.bottom (constantHeight h) i.val+j.val),
   atColor f 1 (Grid.bottom (constantHeight h) i.val+j.val))

def readRight {m h : ℕ} (f : Painting m h) (i : Fin m) : rungPath h := fun j =>
  (atColor f 4 (Grid.bottom (constantHeight h) i.val+j.val),
   atColor f 3 (Grid.bottom (constantHeight h) i.val+j.val))

theorem read_left_fixed {m h : ℕ} (f : Good m h) (i : Fin m) :
    fixedEnds h (readLeft f.val i) := by
  constructor
  · intro j
    exact ((f.property.1 0 (by decide) _
      (track_y_bound i (by omega : j.val≤h)).le).2 (side_live _ _ _ _ (by decide))).1
      (by decide) (side_live _ _ _ _ (by decide))
  · intro j
    have hy := track_y_bound i (by omega : j.val≤h)
    refine ⟨?_,?_⟩
    · exact ((f.property.1 0 (by decide) _ hy.le).2
        (side_live _ _ _ _ (by decide))).2 hy (side_live _ _ _ _ (by decide))
    · exact ((f.property.1 1 (by decide) _ hy.le).2
        (side_live _ _ _ _ (by decide))).2 hy (side_live _ _ _ _ (by decide))
  · apply Prod.ext
    · simpa [readLeft,Grid.X,bottomMark,markedLow] using bottom_mark f i 0
    · simpa [readLeft,Grid.X,bottomMark,markedLow] using bottom_mark f i 1
  · apply Prod.ext
    · simpa [readLeft,Grid.X,Grid.top,constantHeight,topMark,markedHigh] using top_mark f i 0
    · simpa [readLeft,Grid.X,Grid.top,constantHeight,topMark,markedHigh] using top_mark f i 1

theorem read_right_fixed {m h : ℕ} (f : Good m h) (i : Fin m) :
    fixedEnds h (readRight f.val i) := by
  constructor
  · intro j
    exact (((f.property.1 3 (by decide) _
      (track_y_bound i (by omega : j.val≤h)).le).2 (side_live _ _ _ _ (by decide))).1
      (by decide) (side_live _ _ _ _ (by decide))).symm
  · intro j
    have hy := track_y_bound i (by omega : j.val≤h)
    refine ⟨?_,?_⟩
    · exact ((f.property.1 4 (by decide) _ hy.le).2
        (side_live _ _ _ _ (by decide))).2 hy (side_live _ _ _ _ (by decide))
    · exact ((f.property.1 3 (by decide) _ hy.le).2
        (side_live _ _ _ _ (by decide))).2 hy (side_live _ _ _ _ (by decide))
  · apply Prod.ext
    · simpa [readRight,Grid.X,bottomMark,markedLow] using bottom_mark f i 3
    · simpa [readRight,Grid.X,bottomMark,markedLow] using bottom_mark f i 2
  · apply Prod.ext
    · simpa [readRight,Grid.X,Grid.top,constantHeight,topMark,markedHigh] using top_mark f i 3
    · simpa [readRight,Grid.X,Grid.top,constantHeight,topMark,markedHigh] using top_mark f i 2

def readTracks {m h : ℕ} (f : Good m h) : Fin m → EndTrack h × EndTrack h := fun i =>
  (⟨readLeft f.val i,read_left_fixed f i⟩,⟨readRight f.val i,read_right_fixed f i⟩)


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open PEqualNP.Outside.L_lib_2507_aux.Base

theorem gap_good {m h : ℕ} (f : Good m h) (i : Fin (m+1)) :
    midGood (atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val)),
      atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val+1))) := by
  have hi : i.val≤m := by omega
  have h0 := Grid.marked_in_grid m (constantHeight h) (show 2*i.val≤2*m+1 by omega)
  have h1 := Grid.marked_in_grid m (constantHeight h) (show 2*i.val+1≤2*m+1 by omega)
  have hstrip := Grid.strip_adjacent m (constantHeight h) hi
  have ma := f.property.2 (2*i.val) (by omega) (1:Fin 4)
  have mb := f.property.2 (2*i.val+1) (by omega) (1:Fin 4)
  have markA : atColor f.val 1 (Grid.Y m (constantHeight h) (2*i.val))=1 := by
    simpa [Grid.X,prescribed,topMark,bottomMark,Nat.mul_mod] using ma
  have markB : atColor f.val 1 (Grid.Y m (constantHeight h) (2*i.val+1))=0 := by
    simpa [Grid.X,prescribed,topMark,bottomMark,Nat.add_mod,Nat.mul_mod] using mb
  have ba : Grid.Y m (constantHeight h) (2*i.val)≤ceiling m h := by
    simpa [bottom_constant,ceiling] using h0.1
  have bb : Grid.Y m (constantHeight h) (2*i.val+1)≤ceiling m h := by
    simpa [bottom_constant,ceiling] using h1.1
  have ea := ((f.property.1 1 (by decide) _ ba).2 (side_live _ _ _ _ (by decide))).1
    (by decide) (h0.2 2)
  have eb := ((f.property.1 1 (by decide) _ bb).2 (side_live _ _ _ _ (by decide))).1
    (by decide) (h1.2 2)
  rw [markA] at ea
  rw [markB] at eb
  refine ⟨ea.symm,eb.symm,?_⟩
  rw [← hstrip]
  exact ((f.property.1 2 (by decide) _ ba).2 (h0.2 2)).2 (by omega)
    (by rw [hstrip]; exact h1.2 2)

def readGaps {m h : ℕ} (f : Good m h) : Fin (m+1) → MidPair := fun i =>
  ⟨(atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val)),
    atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val+1))),gap_good f i⟩

def read {m h : ℕ} (f : Good m h) : Payload m h := (readTracks f,readGaps f)

theorem written_left {m h : ℕ} [NeZero m] (d : Payload m h) (i : Fin m) :
    readLeft (put d) i=(d.1 i).1.val := by
  funext j
  have hy := (track_y_bound i (by omega : j.val≤h)).le
  change (atColor (put d) 0 _,atColor (put d) 1 _) = _
  rw [at_put d (by decide) hy,at_put d (by decide) hy]
  have hp := (Grid.read_piece (pieces d.1) (mid d.2) i.isLt (j:=j.val) (by omega : j.val≤h)).1
  simpa [pieces,ofNat_fin_val] using hp

theorem written_right {m h : ℕ} [NeZero m] (d : Payload m h) (i : Fin m) :
    readRight (put d) i=(d.1 i).2.val := by
  funext j
  have hy := (track_y_bound i (by omega : j.val≤h)).le
  change (atColor (put d) 4 _,atColor (put d) 3 _) = _
  rw [at_put d (by decide) hy,at_put d (by decide) hy]
  have hp := (Grid.read_piece (pieces d.1) (mid d.2) i.isLt (j:=j.val) (by omega : j.val≤h)).2
  simpa [pieces,ofNat_fin_val] using hp

theorem written_gaps {m h : ℕ} [NeZero m] (hh : 2≤h) (d : Payload m h) :
    readGaps (putGood hh d)=d.2 := by
  funext i
  apply Subtype.ext
  have b0 := (Grid.marked_in_grid m (constantHeight h) (show 2*i.val≤2*m+1 by omega)).1
  have b1 := (Grid.marked_in_grid m (constantHeight h) (show 2*i.val+1≤2*m+1 by omega)).1
  change (atColor (put d) 2 _,atColor (put d) 2 _)=(d.2 i).val
  rw [at_put d (by decide) (by simpa [bottom_constant,ceiling] using b0),
    at_put d (by decide) (by simpa [bottom_constant,ceiling] using b1),
    Grid.filled_marks (pieces d.1) (mid d.2) (fun _ _ => hh) (show 2*i.val≤2*m+1 by omega),
    Grid.filled_marks (pieces d.1) (mid d.2) (fun _ _ => hh) (show 2*i.val+1≤2*m+1 by omega)]
  have he : (2*i.val)/2=i.val := by omega
  have ho : (2*i.val+1)/2=i.val := by omega
  simp [Grid.markRow,mid,he,ho,Nat.mul_mod,Nat.add_mod,ofNat_fin_val]

theorem read_put {m h : ℕ} [NeZero m] (hh : 2≤h) (d : Payload m h) :
    read (putGood hh d)=d := by
  apply Prod.ext
  · funext i
    apply Prod.ext
    · apply Subtype.ext
      exact written_left d i
    · apply Subtype.ext
      exact written_right d i
  · exact written_gaps hh d


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open PEqualNP.Outside.L_lib_2507_aux.Base

theorem mid_read_even {m h : ℕ} (f : Good m h) (i : Fin (m+1)) :
    mid (readGaps f) (2*i.val)=atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val)) := by
  have hd : (2*i.val)/2=i.val := by omega
  simp [mid,readGaps,hd,Nat.mul_mod,ofNat_fin_val]

theorem mid_read_odd {m h : ℕ} (f : Good m h) (i : Fin (m+1)) :
    mid (readGaps f) (2*i.val+1)=atColor f.val 2 (Grid.Y m (constantHeight h) (2*i.val+1)) := by
  have hd : (2*i.val+1)/2=i.val := by omega
  simp [mid,readGaps,hd,Nat.mul_mod,Nat.add_mod,ofNat_fin_val]

theorem mid_read {m h : ℕ} (f : Good m h) (j : ℕ) (hj : j≤2*m+1) :
    mid (readGaps f) j=atColor f.val 2 (Grid.Y m (constantHeight h) j) := by
  let i : Fin (m+1) := ⟨j/2,by omega⟩
  have he : j=2*i.val ∨ j=2*i.val+1 := by dsimp [i]; omega
  rcases he with he | he
  · rw [he]
    exact mid_read_even f i
  · rw [he]
    exact mid_read_odd f i

theorem mark_read {m h : ℕ} (f : Good m h) (j : ℕ) (hj : j≤2*m+1)
    (x : ℕ) (hx : x≤4) :
    Grid.markRow prescribed (mid (readGaps f)) x j=atColor f.val x (Grid.Y m (constantHeight h) j) := by
  interval_cases x
  · simpa [Grid.markRow,Grid.X] using (f.property.2 j hj (0:Fin 4)).symm
  · simpa [Grid.markRow,Grid.X] using (f.property.2 j hj (1:Fin 4)).symm
  · exact mid_read f j hj
  · simpa [Grid.markRow,Grid.X] using (f.property.2 j hj (2:Fin 4)).symm
  · simpa [Grid.markRow,Grid.X] using (f.property.2 j hj (3:Fin 4)).symm

theorem at_fin {m h : ℕ} (f : Painting m h) (x : Fin 5) (y : Fin (ceiling m h+1)) :
    atColor f x.val y.val=f x y := by simp [atColor,ofNat_fin_val]

theorem put_read {m h : ℕ} [NeZero m] (hh : 2≤h) (f : Good m h) :
    putGood hh (read f)=f := by
  apply Subtype.ext
  funext x y
  change put (read f) x y=f.val x y
  rw [← at_fin f.val x y]
  change Grid.filled (pieces (read f).1) (mid (read f).2) x.val y.val=atColor f.val x.val y.val
  have hx : x.val≤4 := by omega
  have hyB : y.val≤Grid.bottom (constantHeight h) m := by
    simpa [bottom_constant,ceiling] using (show y.val≤ceiling m h by omega)
  by_cases hy0 : y.val=0
  · rw [hy0]
    simp only [Grid.filled,ite_true]
    simpa only [Grid.Y_zero,read] using mark_read f 0 (by omega) x.val hx
  · by_cases hyD : y.val=Grid.bottom (constantHeight h) m
    · rw [Grid.filled,if_neg hy0,if_pos hyD]
      have hm := mark_read f (2*m+1) le_rfl x.val hx
      rw [Grid.Y_odd m (constantHeight h) (i:=m) le_rfl] at hm
      simpa only [hyD,read] using hm
    · obtain ⟨i,hi,hband⟩ := Grid.band_exists (constantHeight h)
        (show 0<y.val by omega) (show y.val<Grid.bottom (constantHeight h) m by omega)
      rw [Grid.filled_band (pieces (read f).1) (mid (read f).2) hi hband]
      let b := Grid.bottom (constantHeight h) i
      let depth := y.val-b
      change b≤y.val ∧ y.val≤b+h at hband
      have hd : depth≤h := by dsimp [depth]; omega
      have add_depth : b+depth=y.val := by dsimp [depth]; omega
      have hL : (pieces (read f).1).left i depth=(atColor f.val 0 y.val,atColor f.val 1 y.val) := by
        simp [pieces,read,readTracks,readLeft,Fin.val_ofNat,Nat.mod_eq_of_lt hi,
          Nat.mod_eq_of_lt (show depth<h+1 by omega),add_depth,b]
      have hR : (pieces (read f).1).right i depth=(atColor f.val 4 y.val,atColor f.val 3 y.val) := by
        simp [pieces,read,readTracks,readRight,Fin.val_ofNat,Nat.mod_eq_of_lt hi,
          Nat.mod_eq_of_lt (show depth<h+1 by omega),add_depth,b]
      have hC : Grid.piecesMid (constantHeight h) (mid (read f).2) i depth=atColor f.val 2 y.val := by
        unfold Grid.piecesMid
        by_cases hd0 : depth=0
        · rw [if_pos hd0]
          have hm := mid_read f (2*i+1) (by omega)
          rw [Grid.Y_odd m (constantHeight h) (show i≤m by omega)] at hm
          have hy : y.val=Grid.bottom (constantHeight h) i := by
            change y.val=b
            dsimp [depth] at hd0
            omega
          simpa only [read,hy] using hm
        · by_cases hdh : depth=constantHeight h i
          · rw [if_neg hd0,if_pos hdh]
            have hm := mid_read f (2*i+2) (by omega)
            rw [Grid.Y_even m (constantHeight h) (show i+1≤m by omega)] at hm
            change depth=h at hdh
            have hy : y.val=Grid.top (constantHeight h) i := by
              change y.val=b+h
              dsimp [depth] at hdh
              omega
            simpa only [read,hy] using hm
          · rw [if_neg hd0,if_neg hdh]
            change depth≠h at hdh
            symm
            apply (f.property.1 2 (by decide) y.val (by omega)).1
            intro alive
            apply alive i hi
            refine ⟨rfl,?_,?_⟩
            · change b<y.val
              dsimp [depth] at hd0
              omega
            · change y.val<b+h
              dsimp [depth] at hdh
              omega
      rw [hL,hR,hC]
      fin_cases x <;> rfl

noncomputable def piecesEquiv (m h : ℕ) [NeZero m] (hh : 2≤h) : Good m h ≃ Payload m h where
  toFun := read
  invFun := putGood hh
  left_inv := put_read hh
  right_inv := read_put hh


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open Finset PEqualNP.Outside.L_lib_2507_aux.Base

def rise {m h : ℕ} (f : Painting m h) (i : Fin m) : ℤ :=
  (∑ x ∈ range 2, (step (atColor f (1+x) (Grid.bottom (constantHeight h) i.val))
      (atColor f (2+x) (Grid.bottom (constantHeight h) i.val)) -
    step (atColor f (1+x) (Grid.top (constantHeight h) i.val))
      (atColor f (2+x) (Grid.top (constantHeight h) i.val)))) +
  ∑ j ∈ range h, (step (atColor f 3 (Grid.bottom (constantHeight h) i.val+j))
      (atColor f 3 (Grid.bottom (constantHeight h) i.val+j+1)) -
    step (atColor f 1 (Grid.bottom (constantHeight h) i.val+j))
      (atColor f 1 (Grid.bottom (constantHeight h) i.val+j+1)))

theorem cross_zero {m h : ℕ} (f : Good m h) (y : ℕ) (hy : y≤ceiling m h)
    (alive : Grid.live m (constantHeight h) 2 y) (same : atColor f.val 3 y=atColor f.val 1 y) :
    (∑ x ∈ range 2, step (atColor f.val (1+x) y) (atColor f.val (2+x) y))=0 := by
  have edge := ((f.property.1 1 (by decide) y hy).2 (side_live _ _ _ _ (by decide))).1
    (by decide) alive
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add]
  change step (atColor f.val 1 y) (atColor f.val 2 y)+step (atColor f.val 2 y) (atColor f.val 3 y)=0
  rw [same]
  exact step_opposite _ _ edge

noncomputable def holeWords {m n : ℕ} (f : Good m (3*n)) (i : Fin m) : TwoWords n :=
  ((ladderWordsEquiv n).symm (readTracks f i).1,(ladderWordsEquiv n).symm (readTracks f i).2)

theorem winding_by_words {m n : ℕ} (f : Good m (3*n)) (i : Fin m) :
    rise f.val i=score (3*n) (holeWords f i).2.val-score (3*n) (holeWords f i).1.val := by
  have b1 := bottom_mark f i (1:Fin 4)
  have b3 := bottom_mark f i (2:Fin 4)
  have t1 := top_mark f i (1:Fin 4)
  have t3 := top_mark f i (2:Fin 4)
  norm_num [Grid.X,bottomMark,topMark] at b1 b3 t1 t3
  have hb : Grid.live m (constantHeight (3*n)) 2 (Grid.bottom (constantHeight (3*n)) i.val) :=
    (Grid.live_in_band_iff i.isLt (Grid.bottom_band _ i.val)).mpr (Or.inr (Or.inl rfl))
  have ht : Grid.live m (constantHeight (3*n)) 2 (Grid.top (constantHeight (3*n)) i.val) :=
    (Grid.live_in_band_iff i.isLt (Grid.top_band _ i.val)).mpr (Or.inr (Or.inr rfl))
  have lo := cross_zero f (Grid.bottom (constantHeight (3*n)) i.val)
    (by simpa only [Nat.add_zero] using (track_y_bound i (by omega : 0≤3*n)).le) hb (b3.trans b1.symm)
  have hi := cross_zero f (Grid.top (constantHeight (3*n)) i.val)
    (by simpa only [Grid.top,constantHeight] using (track_y_bound i (le_refl (3*n))).le) ht (t3.trans t1.symm)
  have R := track_inner_score (readRight f.val i) (read_right_fixed f i)
  have L := track_inner_score (readLeft f.val i) (read_left_fixed f i)
  unfold rise
  rw [sum_sub_distrib,lo,hi,sub_self,zero_add,sum_sub_distrib]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  change (∑ j : Fin (3*n), step ((readRight f.val i) j.castSucc).2 ((readRight f.val i) j.succ).2) -
    (∑ j : Fin (3*n), step ((readLeft f.val i) j.castSucc).2 ((readLeft f.val i) j.succ).2)=_
  rw [R,L]
  change (readScore (decodeTrack (readRight f.val i) (read_right_fixed f i))+1)-
    (readScore (decodeTrack (readLeft f.val i) (read_left_fixed f i))+1)=
    readScore (decodeTrack (readRight f.val i) (read_right_fixed f i))-
      readScore (decodeTrack (readLeft f.val i) (read_left_fixed f i))
  ring

theorem winding_mod {m n : ℕ} (f : Good m (3*n)) (i : Fin m)
    [NeZero (2*n)] (a : ℤ) :
    rise f.val i % (6*((2*n:ℕ):ℤ))=(6*a) % (6*((2*n:ℕ):ℤ)) ↔
      wordCharge n (holeWords f i).2-wordCharge n (holeWords f i).1=(a:ZMod (2*n)) := by
  let left := (holeWords f i).1
  let right := (holeWords f i).2
  have formula := winding_by_words f i
  change rise f.val i=score (3*n) right.val-score (3*n) left.val at formula
  have exactScore (w : SideWord n) : 6*sideIndex n w.val=score (3*n) w.val-boundaryResidue n := by
    have valid := w.property
    unfold sideIndex acceptedWord at *
    omega
  have hrise : rise f.val i=6*(sideIndex n right.val-sideIndex n left.val) := by
    rw [formula,mul_sub,exactScore,exactScore]
    omega
  change _ ↔ (sideIndex n right.val:ZMod (2*n))-(sideIndex n left.val:ZMod (2*n))=(a:ZMod (2*n))
  rw [hrise,← Int.cast_sub,ZMod.intCast_eq_intCast_iff]
  change 6*_ ≡ 6*a [ZMOD 6*((2*n:ℕ):ℤ)] ↔ _ ≡ a [ZMOD ((2*n:ℕ):ℤ)]
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,← mul_sub,mul_dvd_mul_iff_left (by decide : (6:ℤ)≠0)]


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open PEqualNP.Outside.L_lib_2507_aux.Base PEqualNP.Outside.L_lib_2507_aux.Correlation

abbrev WordPayload (m n : ℕ) := (Fin m → TwoWords n) × (Fin (m+1) → MidPair)

noncomputable def wordsEquiv (m n : ℕ) [NeZero m] (hn : 0<n) :
    Good m (3*n) ≃ WordPayload m n :=
  (piecesEquiv m (3*n) (by omega)).trans
    (Equiv.prodCongr
      (Equiv.piCongrRight (fun _ : Fin m =>
        Equiv.prodCongr (ladderWordsEquiv n).symm (ladderWordsEquiv n).symm)) (Equiv.refl _))

abbrev RestrictedWords (m n : ℕ) (q : Fin m → ZMod (2*n)) :=
  {d : WordPayload m n // ∀ i, wordCharge n (d.1 i).2-wordCharge n (d.1 i).1=q i}

def regroup (m n : ℕ) (q : Fin m → ZMod (2*n)) :
    RestrictedWords m n q ≃ (∀ i : Fin m, WordDifference n (q i)) × (Fin (m+1) → MidPair) where
  toFun d := ((fun i => ⟨d.val.1 i,d.property i⟩),d.val.2)
  invFun d := ⟨((fun i => (d.1 i).val),d.2),fun i => (d.1 i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Winding {m n : ℕ} (a : Fin m → ℤ) (f : Good m (3*n)) : Prop :=
  ∀ i, rise f.val i % (6*((2*n:ℕ):ℤ))=(6*a i) % (6*((2*n:ℕ):ℤ))

noncomputable def windingEquiv (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (a : Fin m → ℤ) :
    {f : Good m (3*n) // Winding a f} ≃
      (∀ i : Fin m, WordDifference n (a i:ZMod (2*n))) × (Fin (m+1) → MidPair) := by
  let e := wordsEquiv m n hn
  have relates (f : Good m (3*n)) : Winding a f ↔
      ∀ i, wordCharge n ((e f).1 i).2-wordCharge n ((e f).1 i).1=(a i:ZMod (2*n)) := by
    change (∀ i, rise f.val i % (6*((2*n:ℕ):ℤ))=(6*a i) % (6*((2*n:ℕ):ℤ))) ↔
      ∀ i, wordCharge n (holeWords f i).2-wordCharge n (holeWords f i).1=(a i:ZMod (2*n))
    exact forall_congr' (fun i => winding_mod f i (a i))
  exact (e.subtypeEquiv relates).trans (regroup m n (fun i => (a i:ZMod (2*n))))

theorem winding_count (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (a : Fin m → ℤ) :
    Nat.card {f : Good m (3*n) // Winding a f} =
      3^(m+1)*∏ i : Fin m, profile n (a i:ZMod (2*n)) := by
  classical
  rw [Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (windingEquiv m n hn a),Fintype.card_prod]
  simp [Fintype.card_pi,profile,midPair_card,mul_comm]


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.MultiGrid

open PEqualNP.Outside.L_lib_2507_aux.Base

def Boundary {m h : ℕ} (f : Painting m h) : Prop :=
  ∀ x≤4, x≠2 → atColor f x 0=topMark x ∧
    atColor f x (ceiling m h)=bottomMark x ∧ ∀ i<m,
      atColor f x (Grid.bottom (constantHeight h) i)=bottomMark x ∧
      atColor f x (Grid.top (constantHeight h) i)=topMark x

theorem side_column (x : ℕ) (hx : x≤4) (hne : x≠2) : ∃ k : Fin 4, Grid.X k=x := by
  interval_cases x
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact (hne rfl).elim
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem good_boundary {m h : ℕ} (f : Good m h) : Boundary f.val := by
  intro x hx hne
  obtain ⟨k,rfl⟩ := side_column x hx hne
  refine ⟨?_,?_,?_⟩
  · simpa [Grid.Y_zero,prescribed] using f.property.2 0 (by omega) k
  · have hm := f.property.2 (2*m+1) le_rfl k
    rw [Grid.Y_odd m (constantHeight h) (i:=m) le_rfl] at hm
    simpa [bottom_constant,ceiling,prescribed,Nat.add_mod,Nat.mul_mod] using hm
  · intro i hi
    exact ⟨bottom_mark f ⟨i,hi⟩ k,top_mark f ⟨i,hi⟩ k⟩

theorem mark_index_cases (m j : ℕ) (hj : j≤2*m+1) :
    j=0 ∨ (∃ i≤m, j=2*i+1) ∨ ∃ i<m, j=2*i+2 := by
  by_cases hz : j=0
  · exact Or.inl hz
  · have hr := Nat.mod_lt (j-1) (by decide : 0<2)
    have hs : (j-1)%2=0 ∨ (j-1)%2=1 := by omega
    rcases hs with he | he
    · exact Or.inr (Or.inl ⟨(j-1)/2,by omega,by omega⟩)
    · exact Or.inr (Or.inr ⟨(j-1)/2,by omega,by omega⟩)

theorem boundary_marks {m h : ℕ} (f : Painting m h) (hb : Boundary f) : marks f := by
  intro j hj k
  have hx : Grid.X k≤4 := by fin_cases k <;> decide
  have hne : Grid.X k≠2 := by fin_cases k <;> decide
  have b := hb (Grid.X k) hx hne
  rcases mark_index_cases m j hj with he | ⟨i,hi,he⟩ | ⟨i,hi,he⟩
  · rw [he,Grid.Y_zero]
    simpa [prescribed] using b.1
  · rw [he,Grid.Y_odd m (constantHeight h) hi]
    by_cases him : i=m
    · subst i
      simpa [bottom_constant,ceiling,prescribed,Nat.add_mod,Nat.mul_mod] using b.2.1
    · simpa [prescribed,Nat.add_mod,Nat.mul_mod] using (b.2.2 i (by omega)).1
  · rw [he,Grid.Y_even m (constantHeight h) (show i+1≤m by omega)]
    simpa [prescribed,Nat.add_mod,Nat.mul_mod] using (b.2.2 i hi).2


end PEqualNP.Outside.L_lib_2507_aux.MultiGrid

namespace PEqualNP.Outside.L_lib_2507_aux.Posted

open Finset PEqualNP.Outside.L_lib_2507_aux.Base PEqualNP.Outside.L_lib_2507_aux.MultiGrid PEqualNP.Outside.L_lib_2507_aux.Correlation

noncomputable def postedSet (m n : ℕ) [NeZero m]
    (word : Fin m → Fin (2*n)) (t : Fin (2*n)) : Finset (Painting m (3*n)) :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (m)
  let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < m,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val))

noncomputable def postedMass (m n : ℕ) [NeZero m]
    (word : Fin m → Fin (2*n)) (t : Fin (2*n)) : ℕ :=
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let Y := bottom (m)
  let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
  let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
  let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
    let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
    (∀ x ≤ 4, ∀ y ≤ Y,
      (¬ live x y → c x y = 0) ∧
      (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
        (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
    (∀ x ≤ 4, x ≠ 2 →
      let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
      let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
      c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
    (∀ i < m,
      let y := bottom i
      let rise :=
        (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
          step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
        (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
          step (c 1 (y+j)) (c 1 (y+j+1))))
      rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
  (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card

theorem postedMass_set (m n : ℕ) [NeZero m]
    (word : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    postedMass m n word t=(postedSet m n word t).card := rfl

def RawWinding {m n : ℕ} (a : Fin m → ℤ) (f : Painting m (3*n)) : Prop :=
  ∀ i, rise f i % (6*((2*n:ℕ):ℤ))=(6*a i) % (6*((2*n:ℕ):ℤ))

theorem filter_count (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (a : Fin m → ℤ) (s : Finset (Painting m (3*n)))
    (members : ∀ f, f∈s ↔ rules f ∧ Boundary f ∧ RawWinding a f) :
    s.card=3^(m+1)*∏ i : Fin m, profile n (a i:ZMod (2*n)) := by
  classical
  let e : ↥s ≃ {f : Good m (3*n) // Winding a f} := {
    toFun f := ⟨⟨f.val,((members _).mp f.property).1,
      boundary_marks f.val ((members _).mp f.property).2.1⟩,((members _).mp f.property).2.2⟩
    invFun f := ⟨f.val.val,(members _).mpr ⟨f.val.property.1,good_boundary f.val,f.property⟩⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  calc
    s.card=Nat.card {f : Good m (3*n) // Winding a f} := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_coe s).symm.trans (Fintype.card_congr e)
    _ = _ := winding_count m n hn a

theorem postedMass_count (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (word : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    postedMass m n word t=3^(m+1)*∏ i : Fin m,
      profile n (((n:ℤ)-(word i).val+t.val):ZMod (2*n)) := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  rw [postedMass_set]
  refine (filter_count m n hn (fun i => (n:ℤ)-(word i).val+t.val) (postedSet m n word t) ?_).trans ?_
  · intro f
    dsimp only [Painting,ceiling,Color] at f ⊢
    change (f ∈ Finset.univ.filter _) ↔ _
    rw [Finset.mem_filter]
    refine Iff.trans (and_iff_right (Finset.mem_univ f)) ?_
    simp only [rules,Boundary,RawWinding,
      rise,Grid.live,Grid.top,bottom_constant,constantHeight,ceiling,topMark,bottomMark,step,atColor]
    simp (config := {singlePass := true}) only [winding_normalize_ite]
    constructor
    · rintro ⟨hr,hb,hw⟩
      refine ⟨hr,hb,?_⟩
      intro i
      simpa only [ofNat_fin_val] using hw i.val i.isLt
    · rintro ⟨hr,hb,hw⟩
      refine ⟨hr,hb,?_⟩
      intro i hi
      simpa only [ofNat_fin_val (⟨i,hi⟩:Fin m)] using hw ⟨i,hi⟩
  · push_cast <;> rfl


end PEqualNP.Outside.L_lib_2507_aux.Posted

namespace PEqualNP.Outside.L_lib_2507_aux.Translation

open Finset PEqualNP.Outside.L_lib_2507_aux.Base

theorem shifted_test {p m : ℕ} [NeZero p] (c : ZMod p → ℂ)
    (word : Fin m → ZMod p) (s a : ZMod p) :
    (∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (a-word i+t)) =
      ZMod.stdAddChar (s*a) * ∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (t-word i) := by
  classical
  calc
    _ = ∑ z : ZMod p, ZMod.stdAddChar (-(s*(z-a)))*∏ i, c (a-word i+(z-a)) := by
      symm
      apply Fintype.sum_equiv (Equiv.addRight (-a))
      intro z
      simp only [sub_eq_add_neg] <;> rfl
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      have arg (i : Fin m) : a-word i+(z-a)=z-word i := by ring
      simp_rw [arg]
      rw [show -(s*(z-a))=s*a+(-(s*z)) by ring,AddChar.map_add_eq_mul]
      ring

theorem shifted_norm {p m : ℕ} [NeZero p] (c : ZMod p → ℂ)
    (word : Fin m → ZMod p) (s a : ZMod p) :
    ‖∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (a-word i+t)‖ =
      ‖∑ t : ZMod p, ZMod.stdAddChar (-(s*t))*∏ i, c (t-word i)‖ := by
  rw [shifted_test,norm_mul]
  simp [ZMod.stdAddChar_apply]

theorem sum_fin_zmod {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    (∑ t : Fin p, f (ZMod.finEquiv p t))=∑ t : ZMod p, f t := by
  apply Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
  intro t
  rfl

theorem alternating_half (n : ℕ) [NeZero (2*n)] (hn : 0<n) (t : Fin (2*n)) :
    ZMod.stdAddChar (-((n:ZMod (2*n))*ZMod.finEquiv (2*n) t))=(-1:ℂ)^t.val := by
  rw [← neg_mul,half_turn n,residue_fin t,half_character n hn]

theorem nat_norm (a : ℕ) : ‖(a:ℂ)‖=(a:ℝ) := by simp

theorem int_norm (a : ℤ) : ‖(a:ℂ)‖=(a.natAbs:ℝ) := by
  simp only [Complex.norm_intCast,Nat.cast_natAbs,Int.cast_abs]


end PEqualNP.Outside.L_lib_2507_aux.Translation

namespace PEqualNP.Outside.L_lib_2507_aux.MassNorm

open Finset PEqualNP.Outside.L_lib_2507_aux.Base PEqualNP.Outside.L_lib_2507_aux.Correlation PEqualNP.Outside.L_lib_2507_aux.Posted
open PEqualNP.Outside.L_lib_2507_aux.Translation PEqualNP.Outside.L_lib_2507_aux.Extrema

def liftWord {m n : ℕ} [NeZero (2*n)] (word : Fin m → Fin (2*n)) : Fin m → ZMod (2*n) :=
  fun i => ZMod.finEquiv (2*n) (word i)

theorem lift_val {m n : ℕ} [NeZero (2*n)] (word : Fin m → Fin (2*n)) (i : Fin m) :
    (liftWord word i).val=(word i).val := by
  change (ZMod.finEquiv (2*n) (word i)).val=(word i).val
  rw [residue_fin]
  exact ZMod.val_natCast_of_lt (word i).isLt

theorem lift_names {m n : ℕ} [NeZero (2*n)] (word : Fin m → Fin (2*n)) :
    (∀ i j, liftWord word i=liftWord word j) ↔ ∀ i j, word i=word j := by
  constructor
  · intro hw i j
    exact (ZMod.finEquiv (2*n)).injective (hw i j)
  · intro hw i j
    exact congrArg (ZMod.finEquiv (2*n)) (hw i j)

theorem lift_zero {m n : ℕ} [NeZero (2*n)] :
    liftWord (fun _ : Fin m => Fin.ofNat (2*n) 0)=(fun _ => 0) := by
  funext i
  change ZMod.finEquiv (2*n) (Fin.ofNat (2*n) 0)=0
  rw [residue_fin]
  simp

theorem mass_complex (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (word : Fin m → Fin (2*n)) (t : Fin (2*n)) :
    (postedMass m n word t:ℂ)=((3^(m+1):ℕ):ℂ)*
      ∏ i : Fin m, correlation n ((n:ZMod (2*n))-liftWord word i+ZMod.finEquiv (2*n) t) := by
  rw [postedMass_count m n hn]
  push_cast
  congr 1
  apply prod_congr rfl
  intro i _
  rw [correlation_count]
  congr 1
  simp [liftWord,residue_fin]

theorem mass_test_norm (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (word : Fin m → Fin (2*n)) (s : ZMod (2*n)) :
    ‖∑ t : Fin (2*n), ZMod.stdAddChar (-(s*ZMod.finEquiv (2*n) t))*(postedMass m n word t:ℂ)‖ =
      ((3^(m+1):ℕ):ℝ)*‖PEqualNP.Outside.L_lib_2507_aux.Extrema.test (n:=n) (m:=m) s (liftWord word)‖ := by
  have he : (∑ t : Fin (2*n), ZMod.stdAddChar (-(s*ZMod.finEquiv (2*n) t))*(postedMass m n word t:ℂ)) =
      ((3^(m+1):ℕ):ℂ)*∑ t : ZMod (2*n), ZMod.stdAddChar (-(s*t))*
        ∏ i : Fin m, correlation n ((n:ZMod (2*n))-liftWord word i+t) := by
    calc
      _ = ((3^(m+1):ℕ):ℂ)*∑ t : Fin (2*n), ZMod.stdAddChar (-(s*ZMod.finEquiv (2*n) t))*
          ∏ i : Fin m, correlation n ((n:ZMod (2*n))-liftWord word i+ZMod.finEquiv (2*n) t) := by
        simp_rw [mass_complex m n hn]
        rw [mul_sum]
        apply sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [sum_fin_zmod (fun t : ZMod (2*n) => ZMod.stdAddChar (-(s*t))*
          ∏ i : Fin m, correlation n ((n:ZMod (2*n))-liftWord word i+t))]
  rw [he,norm_mul,nat_norm]
  exact congrArg (fun z : ℝ => ((3^(m+1):ℕ):ℝ)*z)
    (shifted_norm (p:=2*n) (m:=m) (correlation n) (liftWord word) s (n:ZMod (2*n)))

noncomputable def totalPosted (m n : ℕ) [NeZero m] (word : Fin m → Fin (2*n)) : ℕ :=
  ∑ t : Fin (2*n), postedMass m n word t

noncomputable def deltaPosted (m n : ℕ) [NeZero m] (word : Fin m → Fin (2*n)) : ℕ :=
  (∑ t : Fin (2*n), (-1:ℤ)^t.val*(postedMass m n word t:ℤ)).natAbs

theorem total_formula (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (word : Fin m → Fin (2*n)) :
    (totalPosted m n word:ℝ)=((3^(m+1):ℕ):ℝ)*
      ‖PEqualNP.Outside.L_lib_2507_aux.Extrema.test (n:=n) (m:=m) 0 (liftWord word)‖ := by
  have he := mass_test_norm m n hn word 0
  simp only [zero_mul,neg_zero,AddChar.map_zero_eq_one,one_mul] at he
  have ht := nat_norm (∑ t : Fin (2*n), postedMass m n word t)
  simp only [Nat.cast_sum] at ht
  simpa only [totalPosted,Nat.cast_sum] using ht.symm.trans he

theorem delta_formula (m n : ℕ) [NeZero m] [NeZero (2*n)] (hn : 0<n)
    (word : Fin m → Fin (2*n)) :
    (deltaPosted m n word:ℝ)=((3^(m+1):ℕ):ℝ)*
      ‖PEqualNP.Outside.L_lib_2507_aux.Extrema.test (n:=n) (m:=m) (n:ZMod (2*n)) (liftWord word)‖ := by
  have he := mass_test_norm m n hn word (n:ZMod (2*n))
  simp_rw [alternating_half n hn] at he
  have ht := int_norm (∑ t : Fin (2*n), (-1:ℤ)^t.val*(postedMass m n word t:ℤ))
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at ht
  simpa only [deltaPosted] using ht.symm.trans he


end PEqualNP.Outside.L_lib_2507_aux.MassNorm

namespace PEqualNP.Outside.L_lib_2507_aux.Complete

open PEqualNP.Outside.L_lib_2507_aux.MassNorm PEqualNP.Outside.L_lib_2507_aux.Extrema PEqualNP.Outside.L_lib_2507_aux.Posted

theorem posted_extremum (m n : ℕ) [NeZero m] [NeZero (2*n)] (hm : 2≤m) (hn : 0<n) :
    let zero : Fin m → Fin (2*n) := fun _ => Fin.ofNat (2*n) 0
    0<deltaPosted m n zero ∧ ∀ word : Fin m → Fin (2*n),
      totalPosted m n word≤totalPosted m n zero ∧ deltaPosted m n word≤deltaPosted m n zero ∧
      (deltaPosted m n word=deltaPosted m n zero ↔
        if n=2 ∧ m=2 then ∀ i j, (word i).val % 2=(word j).val % 2 else ∀ i j, word i=word j) := by
  let zero : Fin m → Fin (2*n) := fun _ => Fin.ofNat (2*n) 0
  have hz : liftWord zero=(fun _ => 0) := lift_zero
  have hk : (0:ℝ)<((3^(m+1):ℕ):ℝ) := by positivity
  have model := profile_extremum (n:=n) (m:=m) hn hm
  constructor
  · have hp : (0:ℝ)<(deltaPosted m n zero:ℝ) := by
      rw [delta_formula m n hn zero,hz]
      exact mul_pos hk model.1
    exact_mod_cast hp
  · intro word
    have hw := model.2 (liftWord word)
    refine ⟨?_,?_,?_⟩
    · have he : (totalPosted m n word:ℝ)≤(totalPosted m n zero:ℝ) := by
        rw [total_formula m n hn word,total_formula m n hn zero,hz]
        exact mul_le_mul_of_nonneg_left hw.1 hk.le
      exact_mod_cast he
    · have he : (deltaPosted m n word:ℝ)≤(deltaPosted m n zero:ℝ) := by
        rw [delta_formula m n hn word,delta_formula m n hn zero,hz]
        exact mul_le_mul_of_nonneg_left hw.2.1 hk.le
      exact_mod_cast he
    · have he : deltaPosted m n word=deltaPosted m n zero ↔
          ‖PEqualNP.Outside.L_lib_2507_aux.Extrema.test (n:=n) (m:=m) n (liftWord word)‖=
            ‖PEqualNP.Outside.L_lib_2507_aux.Extrema.test (n:=n) (m:=m) n (fun _ => 0)‖ := by
        constructor
        · intro h
          have hr := congrArg (fun a : ℕ => (a:ℝ)) h
          rw [delta_formula m n hn word,delta_formula m n hn zero,hz] at hr
          exact (mul_left_cancel₀ hk.ne') hr
        · intro h
          have hr : (deltaPosted m n word:ℝ)=(deltaPosted m n zero:ℝ) := by
            rw [delta_formula m n hn word,delta_formula m n hn zero,hz,h]
          exact_mod_cast hr
      refine he.trans (hw.2.2.trans ?_)
      by_cases hs : n=2 ∧ m=2
      · simp only [if_pos hs,lift_val]
      · simp only [if_neg hs]
        exact lift_names word

end PEqualNP.Outside.L_lib_2507_aux.Complete

open PEqualNP.Outside.L_lib_2507_aux.Complete PEqualNP.Outside.L_lib_2507_aux.MassNorm PEqualNP.Outside.L_lib_2507_aux.Posted PEqualNP.Outside.L_lib_2507_aux.Base

set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_2507 : (
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k l : Nat,
  let m := l+2
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let mass := fun (word : Fin m → Fin p) (t : Fin p) =>
    let Y := bottom (m)
    let live := fun (x y : Nat) => ∀ i < m, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
    let step := fun (a b : Fin 3) => if (a.val+1) % 3 = b.val then (1 : Int) else -1
    let ok := fun (f : Fin 5 → Fin (Y+1) → Fin 3) (name : Nat → Nat) (t : Nat) =>
      let c := fun (x y : Nat) => f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
      (∀ x ≤ 4, ∀ y ≤ Y,
        (¬ live x y → c x y = 0) ∧
        (live x y → (x < 4 → live (x+1) y → c x y ≠ c (x+1) y) ∧
          (y < Y → live x (y+1) → c x y ≠ c x (y+1)))) ∧
      (∀ x ≤ 4, x ≠ 2 →
        let b : Fin 3 := if x=0 ∨ x=4 then 1 else 0
        let u : Fin 3 := if x=0 ∨ x=4 then 0 else 1
        c x 0 = u ∧ c x Y = b ∧ ∀ i < m, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < m,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => (word (Fin.ofNat m i)).val) t.val)).card
  let delta := fun (word : Fin m → Fin p) =>
    (∑ t : Fin p, ((-1 : Int)^t.val) * (mass word t : Int)).natAbs
  let total := fun (word : Fin m → Fin p) => ∑ t : Fin p, mass word t
  let zero : Fin m → Fin p := fun _ => Fin.ofNat p 0
  0 < delta zero ∧ ∀ word, total word ≤ total zero ∧ delta word ≤ delta zero ∧
    (delta word = delta zero ↔
      (if n = 2 ∧ m = 2 then ∀ i j, (word i).val % 2 = (word j).val % 2
       else ∀ i j, word i = word j))
) := by
  intro k l
  let m := l+2
  let n := k+1
  letI : NeZero m := ⟨by dsimp [m]; omega⟩
  letI : NeZero (2*n) := ⟨by dsimp [n]; omega⟩
  have hp := posted_extremum m n (by dsimp [m]; omega) (by dsimp [n]; omega)
  simpa (config := {singlePass := true}) only [m,n,deltaPosted,totalPosted,postedMass,winding_normalize_ite] using hp
