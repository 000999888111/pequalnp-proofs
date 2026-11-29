import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2492

section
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
end

section
noncomputable def menuMass (n : Nat) [NeZero (2*n)] (word : List (Fin (2*n))) (t : Fin (2*n)) : Nat := by
  letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  exact
    let Y := bottom (word.length)
    let live := fun (x y : Nat) => ∀ i < word.length, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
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
        c x 0 = u ∧ c x Y = b ∧ ∀ i < word.length, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < word.length,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*((2*n : Nat) : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*((2*n : Nat) : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => ((word[i]?).getD (Fin.ofNat (2*n) 0)).val) t.val)).card
end

section
namespace Menu
open Finset

def recovers {p : Nat} (mass : List (Fin p) → Fin p → Nat) (menu : Finset (List (Fin p))) : Prop :=
  ∀ u v : Fin p → Nat, (∀ word ∈ menu, (∑ t, mass word t*u t) = ∑ t, mass word t*v t) → u=v

def cost {p : Nat} (menu : Finset (List (Fin p))) := ∑ word ∈ menu, word.length

theorem intKernel {p : Nat} {mass : List (Fin p) → Fin p → Nat} {menu : Finset (List (Fin p))}
    (rec : recovers mass menu) (w : Fin p → ℤ)
    (kill : ∀ j ∈ menu, (∑ t, (mass j t:ℤ)*w t)=0) : w=0 := by
  let u (t : Fin p) := (w t).toNat
  let v (t : Fin p) := (-(w t)).toNat
  have diff (t : Fin p) : w t = (u t:ℤ)-(v t:ℤ) := by dsimp [u,v]; omega
  have e := rec u v (by
    intro j hj
    have z := kill j hj
    simp_rw [diff, mul_sub,Finset.sum_sub_distrib] at z
    have e := sub_eq_zero.mp z
    exact_mod_cast e)
  funext t
  have h := congrFun e t
  simpa [h] using diff t

theorem countRows {p : Nat} {mass : List (Fin p) → Fin p → Nat} {menu : Finset (List (Fin p))}
    (rec : recovers mass menu) : p ≤ menu.card := by
  classical
  let f : (Fin p → ℤ) →ₗ[ℤ] (menu → ℤ) :=
    { toFun := fun w j => ∑ t, (mass j.val t:ℤ)*w t
      map_add' := by intro u v; ext j; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro a v; ext j; simp [Finset.mul_sum,mul_left_comm] }
  have inj : Function.Injective f := by
    intro v w eq
    apply sub_eq_zero.mp
    apply intKernel rec (v-w)
    intro j hj
    have e := congrFun eq (⟨j,hj⟩ : menu)
    change (∑ t, (mass j t:ℤ)*v t) = ∑ t, (mass j t:ℤ)*w t at e
    simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,e]
  simpa using LinearMap.finrank_le_finrank_of_injective inj

end Menu
end

section
namespace Menu
open Finset

def singles (p m : Nat) : Finset (List (Fin p)) :=
  (Finset.univ.filter (fun j : Fin p => j.val < m)).image (fun j => [j])

def choice (p : Nat) [NeZero p] (ev : Prop) [Decidable ev] : Finset (List (Fin p)) :=
  insert [] (if ev then insert [Fin.ofNat p 0,Fin.ofNat p 0] (singles p (if ev then p-2 else p-1))
    else singles p (if ev then p-2 else p-1))

end Menu
end

section
namespace Menu
open Finset

theorem nonemptyPrice {p : Nat} (s : Finset (List (Fin p))) (h : [] ∉ s) :
    s.card ≤ cost s := by
  calc
    s.card = ∑ w ∈ s, (1:Nat) := by simp
    _ ≤ cost s := Finset.sum_le_sum fun w m => by
      have ne : w ≠ [] := fun e => h (e ▸ m)
      cases w <;> simp_all

theorem anyPrice {p : Nat} (s : Finset (List (Fin p))) : s.card ≤ cost s+1 := by
  classical
  by_cases nil : [] ∈ s
  · have k := nonemptyPrice (s.erase []) (Finset.notMem_erase _ _)
    have z := Finset.sum_erase_add s List.length nil
    change _ ≤ ∑ w ∈ s, w.length+1
    simp only [List.length_nil,Nat.add_zero] at z
    unfold cost at k
    have c := Finset.card_erase_add_one nil
    omega
  · exact (nonemptyPrice s nil).trans (by omega)

theorem longPrice {p : Nat} (s : Finset (List (Fin p))) (w : List (Fin p)) (mem : w∈s) (long : 2 ≤ w.length) :
    s.card ≤ cost s := by
  classical
  have k := anyPrice (s.erase w)
  have c := Finset.card_erase_add_one mem
  have z := Finset.sum_erase_add s List.length mem
  unfold cost at k ⊢
  omega

theorem altZero (n : Nat) : ∑ t : Fin (2*n), (-1:ℤ)^t.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1:ℤ)^i)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,pow_succ]
    ring

theorem priceLower {n : Nat} (hn : 0<n) [NeZero (2*n)] (mass : List (Fin (2*n)) → Fin (2*n) → Nat)
    (empty : ∀t, mass [] t=3)
    (sing : n%2=0 → ∀j : Fin (2*n), (∑ t : Fin (2*n), (mass [j] t:ℤ)*(-1)^t.val)=0)
    (s : Finset (List (Fin (2*n)))) (rec : recovers mass s) :
    (if n%2=0 then 2*n else 2*n-1) ≤ cost s := by
  classical
  have count := countRows rec
  split
  next ev =>
    by_cases existsLong : ∃ w ∈ s, 2 ≤ w.length
    · obtain ⟨w,m,l⟩ := existsLong
      exact count.trans (longPrice s w m l)
    · have bad := intKernel rec (fun t => (-1:ℤ)^t.val) (by
        intro w hw
        cases w with
        | nil => simp only [empty]; rw [← Finset.mul_sum,altZero]; simp
        | cons j l =>
          cases l with
          | nil => exact sing ev j
          | cons b tl => exact (existsLong ⟨_,hw,by simp⟩).elim)
      have z := congrFun bad (⟨0,by omega⟩ : Fin (2*n))
      simp at z
  next =>
    have k := anyPrice s
    omega

end Menu
end

section
theorem menuSingle {n : ℕ} (hn : 0<n) [NeZero (2*n)] (j t : Fin (2*n)) :
    (menuMass n [j] t:ℂ) = windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
  apply Eq.trans _ (windingPostedMass_correct n hn j t)
  apply congrArg (fun k : Nat => (k:ℂ))
  unfold menuMass windingPostedMass
  apply congrArg Finset.card
  ext f
  simp only [List.length_cons,List.length_nil,zero_add,Finset.mem_filter,Finset.mem_univ,true_and,
    winding_only_zero,List.getElem?_cons_zero,Option.getD_some]
end

section
namespace Stack

abbrev Plane := Nat → Nat → Fin 3
abbrev Board (Y : Nat) := Fin 5 → Fin (Y+1) → Fin 3
def get {Y : Nat} (f : Board Y) (x y : Nat) := f (Fin.ofNat 5 x) (Fin.ofNat (Y+1) y)
def base (h i : Nat) := 1+i*(h+1)
def live (h m x y : Nat) := ∀ i < m, ¬ (x=2 ∧ base h i<y ∧ y<base h i+h)
def rule (h m : Nat) (c : Plane) := ∀ x≤4, ∀ y≤base h m,
  (¬live h m x y → c x y=0) ∧ (live h m x y →
    (x<4 → live h m (x+1) y → c x y ≠ c (x+1) y) ∧
    (y<base h m → live h m x (y+1) → c x y ≠ c x (y+1)))
def marks (h m : Nat) (c : Plane) := ∀ x≤4, x≠2 →
  c x 0=topMark x ∧ c x (base h m)=bottomMark x ∧
  ∀ i < m, c x (base h i)=bottomMark x ∧ c x (base h i+h)=topMark x
def rise (h y : Nat) (c : Plane) :=
  (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
    step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
  (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
    step (c 1 (y+j)) (c 1 (y+j+1))))
def wind (h p m : Nat) (a : Nat → Int) (c : Plane) := ∀ i < m,
  rise h (base h i) c % (6*(p:Int)) = (6*a i) % (6*(p:Int))
def ok (h p m : Nat) (a : Nat → Int) (c : Plane) := rule h m c ∧ marks h m c ∧ wind h p m a c
abbrev Valid (h p m : Nat) (a : Nat → Int) := {f : Board (base h m) // ok h p m a (get f)}
def offset (h : Nat) (c : Plane) : Plane := fun x y => c x ((h+1)+y)

theorem menuMass_card (n : Nat) [NeZero (2*n)] (w : List (Fin (2*n))) (t : Fin (2*n)) :
    menuMass n w t = Nat.card (Valid (3*n) (2*n) w.length
      (fun i => (n:Int)-((w[i]?).getD (Fin.ofNat (2*n) 0)).val+t.val)) := by
  classical
  unfold menuMass
  dsimp only
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  unfold ok rule marks wind live base get rise topMark bottomMark step
  simp (config := { singlePass := true }) only [winding_normalize_ite]
private def emptyPaint (h : Nat) (m : MidPair) : Board (base h 0) := fun x y =>
  if x.val=2 then if y.val=0 then m.val.1 else m.val.2
  else if y.val=0 then topMark x.val else bottomMark x.val

private theorem emptyPaintGood (h p : Nat) (a : Nat → Int) (m : MidPair) :
    ok h p 0 a (get (Y := base h 0) (emptyPaint h m)) := by
  have ha := m.property.1
  have hb := m.property.2.1
  have hd := m.property.2.2
  unfold ok rule marks wind
  simp only [live,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,and_true,
    base,Nat.zero_mul,Nat.add_zero,not_true_eq_false,true_and,true_implies]
  constructor
  · intro x hx y hy
    interval_cases x <;> interval_cases y <;>
      simp [get,emptyPaint,topMark,bottomMark,Fin.ofNat,base,ha.symm,hb.symm,ha,hb,hd]
  · intro x hx nx
    interval_cases x <;> simp_all [get,emptyPaint,Fin.ofNat,base]

private theorem empty_equiv (h p : Nat) (a : Nat → Int) :
    Nonempty (Valid h p 0 a ≃ MidPair) := by
  let ev (f : Valid h p 0 a) : MidPair :=
    ⟨(get f.val 2 0,get f.val 2 1),by
      have r := f.property.1
      have m := f.property.2.1 1 (by decide) (by decide)
      have all (x y : Nat) : live h 0 x y := fun i hi => (Nat.not_lt_zero _ hi).elim
      have x : get f.val 1 0 = 1 := m.1
      have y : get f.val 1 1 = 0  := by simpa [base,bottomMark] using m.2.1
      have g := ((r 1 (by decide) 0 (by simp [base])).2 (all _ _)).1 (by decide) (all _ _)
      have j := ((r 1 (by decide) 1 (by simp [base])).2 (all _ _)).1 (by decide) (all _ _)
      have k := ((r 2 (by decide) 0 (by simp [base])).2 (all _ _)).2 (by simp [base]) (all _ _)
      exact ⟨x ▸ g.symm,y ▸ j.symm,k⟩⟩
  refine ⟨⟨ev,fun m => ⟨emptyPaint h m,emptyPaintGood h p a m⟩,?_,?_⟩⟩
  · intro f
    apply Subtype.ext
    funext x y
    have bound := x.isLt
    have by' : y.val ≤ 1 := by have := y.isLt; simpa [base] using Nat.le_of_lt_succ this
    have eq (z : Fin 5) (v : Fin (base h 0+1)) : get f.val z.val v.val = f.val z v := by
      unfold get
      simp [Fin.ofNat, Nat.mod_eq_of_lt z.isLt,Nat.mod_eq_of_lt v.isLt]
    rw [← eq x y]
    by_cases middle : x.val=2
    · by_cases z : y.val=0
      · simp [ev,emptyPaint,middle,z]
      · have o : y.val=1 := by omega
        simp [ev,emptyPaint,middle,o]
    · obtain ⟨u,b,_⟩ := f.property.2.1 x.val (by omega) middle
      by_cases z : y.val=0
      · simpa [emptyPaint,middle,z] using u.symm
      · have o : y.val=1 := by omega
        simpa [emptyPaint,middle,o,base] using b.symm
  · intro m
    apply Subtype.ext
    simp [ev,get,emptyPaint,Fin.ofNat,base]

theorem empty_card (h p : Nat) (a : Nat → Int) : Nat.card (Valid h p 0 a)=3 := by
  rw [Nat.card_congr (empty_equiv h p a).some,Nat.card_eq_fintype_card,midPair_card]
private theorem two {P : Nat → Prop} : (∀ i < 2, P i) ↔ P 0 ∧ P 1 := by
  constructor
  · exact fun g => ⟨g 0 (by decide),g 1 (by decide)⟩
  · rintro ⟨a,b⟩ i hi
    interval_cases i <;> assumption

@[simp] theorem base_zero (h : Nat) : base h 0 = 1 := by simp [base]
@[simp] theorem base_one (h : Nat) : base h 1 = h+2 := by simp [base]; omega
@[simp] theorem base_two (h : Nat) : base h 2 = h+h+3 := by unfold base; omega

private theorem live_left (h x y : Nat) (hh : y ≤ h+2) : live h 2 x y ↔ live h 1 x y := by
  simp only [live,two,winding_only_zero,base_zero,base_one]
  omega
private theorem live_right (h x y : Nat) : live h 2 x ((h+1)+y) ↔ live h 1 x y := by
  simp only [live,two,winding_only_zero,base_zero,base_one]
  omega

theorem rule_split (h : Nat) (c : Plane) : rule h 2 c ↔ rule h 1 c ∧ rule h 1 (offset h c) := by
  simp only [rule,base_two,base_one,offset]
  constructor
  · intro g
    constructor
    · intro x hx y hy
      have a := g x hx y (by omega)
      rw [live_left h x y hy,live_left h (x+1) y hy] at a
      refine ⟨a.1,fun v => ⟨(a.2 v).1,?_⟩⟩
      intro z l
      exact (a.2 v).2 (by omega) ((live_left h x (y+1) (by omega)).2 l)
    · intro x hx y hy
      have a := g x hx ((h+1)+y) (by omega)
      simpa only [show (h+1)+y+1 = (h+1)+(y+1) by omega,live_right,show ((h+1)+y < h+h+3) ↔ y<h+2 by omega] using a
  · rintro ⟨l,r⟩ x hx y hy
    by_cases hy' : y<h+2
    · have a := l x hx y (by omega)
      rw [live_left h x y (by omega),live_left h (x+1) y (by omega),
        live_left h x (y+1) (by omega)]
      exact ⟨a.1,fun v => ⟨(a.2 v).1,fun _ => (a.2 v).2 hy'⟩⟩
    · obtain ⟨z,rfl⟩ : ∃ z, y=(h+1)+z := ⟨y-(h+1),by omega⟩
      have a := r x hx z (by omega)
      simpa only [show (h+1)+z+1 = (h+1)+(z+1) by omega,live_right,show ((h+1)+z < h+h+3) ↔ z<h+2 by omega] using a

theorem marks_split (h : Nat) (c : Plane) : marks h 2 c ↔ marks h 1 c ∧ marks h 1 (offset h c) := by
  simp only [marks,offset,two,winding_only_zero,base_zero,base_one,base_two,Nat.add_zero]
  have a : 1+h=h+1 := by omega
  have b : h+1+1=h+2 := by omega
  have d : h+1+(h+2)=h+h+3 := by omega
  have e : h+1+(1+h)=h+2+h := by omega
  rw [b,d,e,a]
  constructor
  · intro g
    exact ⟨fun x hx nx => ⟨(g x hx nx).1,(g x hx nx).2.2.2.1,(g x hx nx).2.2.1⟩,
      fun x hx nx => ⟨(g x hx nx).2.2.1.2,(g x hx nx).2.1,(g x hx nx).2.2.2⟩⟩
  · rintro ⟨l,r⟩ x hx nx
    exact ⟨(l x hx nx).1,(r x hx nx).2.1,(l x hx nx).2.2,(r x hx nx).2.2⟩

theorem rise_offset (h : Nat) (c : Plane) : rise h 1 (offset h c) = rise h (h+2) c := by
  simp only [rise,offset,←Nat.add_assoc]

theorem ok_split (h p : Nat) (a : Int) (c : Plane) :
    ok h p 2 (fun _ => a) c ↔ ok h p 1 (fun _ => a) c ∧ ok h p 1 (fun _ => a) (offset h c) := by
  simp only [ok,rule_split,marks_split,wind,two,winding_only_zero,base_zero,base_one,rise_offset]
  tauto
def slice (h s : Nat) (f : Board (base h 2)) : Board (base h 1) := fun x y =>
  f x (Fin.ofNat _ (s+y.val))

theorem slice_at (h s : Nat) (f : Board (base h 2)) (x y : Nat) (hy : y≤h+2) :
    get (slice h s f) x y = get f x (s+y) := by
  simp [get,slice,Fin.ofNat,Nat.mod_eq_of_lt (show y < h+2+1 by omega)]

def glue (h : Nat) (l r : Board (base h 1)) : Board (base h 2) := fun x y =>
  if y.val≤h+2 then l x (Fin.ofNat _ y.val) else r x (Fin.ofNat _ (y.val-(h+1)))

def seam (h : Nat) (l r : Board (base h 1)) := ∀ x≤4,
    get l x (h+1)=get r x 0 ∧ get l x (h+2)=get r x 1

theorem at_glue (h : Nat) (l r : Board (base h 1)) (x y : Nat) (b : y≤h+h+3) :
    get (glue h l r) x y = if y≤h+2 then get l x y else get r x (y-(h+1)) := by
  simp [get,glue,Fin.ofNat,Nat.mod_eq_of_lt (show y < h+h+3+1 by omega)]

private theorem at_val {Y : Nat} (f : Board Y) (x : Fin 5) (y : Fin (Y+1)) :
    get f x.val y.val=f x y := by
  simp [get,Fin.ofNat,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt]

private theorem ext_board {Y : Nat} {l r : Board Y} (e : ∀ x≤4, ∀ y≤Y, get l x y = get r x y) : l=r := by
  funext x y
  simpa only [at_val] using e x.val (by have := x.isLt; omega) y.val (by have := y.isLt; omega)

theorem slice_glue_left (h : Nat) (l r : Board (base h 1)) : slice h 0 (glue h l r)=l := by
  apply ext_board
  intro x hx y hy
  simp only [base_one] at hy
  rw [slice_at h 0 _ _ _ hy,zero_add,at_glue _ _ _ _ _ (by omega),ite_eq_left hy]

theorem slice_glue_right (h : Nat) (l r : Board (base h 1)) (same : seam h l r) :
    slice h (h+1) (glue h l r)=r := by
  apply ext_board
  intro x hx y hy
  simp only [base_one] at hy
  rw [slice_at _ _ _ _ _ hy,at_glue _ _ _ _ _ (by omega)]
  split
  · next le =>
      rcases (show y=0 ∨ y=1 by omega) with rfl|rfl
      · simpa using (same x hx).1
      · exact (same x hx).2
  · simp

theorem glue_slice (h : Nat) (f : Board (base h 2)) :
    glue h (slice h 0 f) (slice h (h+1) f)=f := by
  apply ext_board
  intro x hx y hy
  simp only [base_two] at hy
  rw [at_glue _ _ _ _ _ hy]
  split
  · next le => rw [slice_at _ _ _ _ _ le,zero_add]
  · next le => rw [slice_at _ _ _ _ _ (by omega),show h+1+(y-(h+1))=y by omega]

private theorem rise_congr (h : Nat) {c d : Plane} (e : ∀ x≤4, ∀ y≤h+2,c x y=d x y) :
    rise h 1 c=rise h 1 d := by
  unfold rise
  congr 1 <;> apply Finset.sum_congr rfl
  · intro x hx
    have v := Finset.mem_range.mp hx
    simp only [e _ (by omega : 1+x≤4) _ (by omega : 1≤h+2),
      e _ (by omega : 2+x≤4) _ (by omega : 1≤h+2),
      e _ (by omega : 1+x≤4) _ (by omega : 1+h≤h+2),
      e _ (by omega : 2+x≤4) _ (by omega : 1+h≤h+2)]
  · intro j hj
    have v := Finset.mem_range.mp hj
    simp only [e 3 (by decide) _ (by omega : 1+j≤h+2),e 1 (by decide) _ (by omega : 1+j≤h+2),
      e 3 (by decide) _ (by omega : 1+j+1≤h+2),e 1 (by decide) _ (by omega : 1+j+1≤h+2)]

private theorem one_transfer (h p : Nat) (a : Int) {c d : Plane}
    (e : ∀ x≤4, ∀ y≤h+2,c x y=d x y) (good : ok h p 1 (fun _ => a) c) :
    ok h p 1 (fun _ => a) d := by
  obtain ⟨r,m,w⟩ := good
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy
    have vb : y≤h+2 := by simpa using hy
    obtain ⟨away,on⟩ := r x hx y hy
    rw [← e x hx y vb]
    refine ⟨away,fun alive => ⟨?_,?_⟩⟩
    · intro small
      rw [←e (x+1) (by omega) y vb]
      exact (on alive).1 small
    · intro small
      rw [←e x hx (y+1) (by simp only [base_one] at small; omega)]
      exact (on alive).2 small
  · intro x hx xx
    have src := m x hx xx
    simp only [winding_only_zero,base_zero,base_one] at src ⊢
    simpa only [← e x hx 0 (by omega),← e x hx 1 (by omega),
      ← e x hx (h+2) (by omega),← e x hx (1+h) (by omega)] using src
  · simp only [wind,winding_only_zero,base_zero] at w ⊢
    simpa only [←rise_congr h e] using w

theorem one_congr (h p : Nat) (a : Int) {c d : Plane} (e : ∀ x≤4, ∀ y≤h+2,c x y=d x y) :
    ok h p 1 (fun _ => a) c ↔ ok h p 1 (fun _ => a) d :=
  ⟨one_transfer h p a e,one_transfer h p a (fun x hx y hy => (e x hx y hy).symm)⟩

theorem sliced_ok (h p : Nat) (a : Int) (f : Board (base h 2)) :
    ok h p 2 (fun _ => a) (get f) ↔
    ok h p 1 (fun _ => a) (get (slice h 0 f)) ∧
    ok h p 1 (fun _ => a) (get (slice h (h+1) f)) := by
  rw [ok_split]
  apply and_congr
  · apply one_congr
    intro x _ y hy
    simp [slice_at _ _ _ _ _ hy]
  · apply one_congr
    intro x _ y hy
    rw [slice_at _ _ _ _ _ hy]
    rfl

abbrev Matched (h p : Nat) (a : Int) :=
  { v : Valid h p 1 (fun _ => a) × Valid h p 1 (fun _ => a) // seam h v.1.val v.2.val }

def spliceEquiv (h p : Nat) (a : Int) : Valid h p 2 (fun _ => a) ≃ Matched h p a where
  toFun f :=
    let g := (sliced_ok h p a f.val).mp f.property
    ⟨(⟨_,g.1⟩,⟨_,g.2⟩),by
      intro x _
      simp only [slice_at _ _ _ _ _ (by omega : h+1≤h+2),slice_at _ _ _ _ _ (by omega : h+2≤h+2),
        slice_at _ _ _ _ _ (by omega : 0≤h+2),slice_at _ _ _ _ _ (by omega : 1≤h+2),zero_add,
        Nat.add_zero,and_self]⟩
  invFun v := ⟨glue h v.val.1.val v.val.2.val,by
    apply (sliced_ok ..).mpr
    rw [slice_glue_left,slice_glue_right _ _ _ v.property]
    exact ⟨v.val.1.property,v.val.2.property⟩⟩
  left_inv f := Subtype.ext (glue_slice h f.val)
  right_inv v := Subtype.ext (Prod.ext (Subtype.ext (slice_glue_left ..))
    (Subtype.ext (slice_glue_right _ _ _ v.property)))
def boardEquiv (h : Nat) : Board (base h 1) ≃ ColorGrid h where
  toFun f x y := f x (Fin.cast (by simp) y)
  invFun f x y := f x (Fin.cast (by simp) y)
  left_inv _ := rfl
  right_inv _ := rfl

theorem at_boardEquiv (h : Nat) (f : Board (base h 1)) (x y : Nat) :
    gridAt (boardEquiv h f) x y = get f x y := by
  unfold gridAt get
  apply congrArg (f _)
  apply Fin.ext
  simp [Fin.ofNat]

theorem arch_iff (h p : Nat) (a : Int) (f : Board (base h 1)) :
    ok h p 1 (fun _ => a) (get f) ↔
    gridRule (boardEquiv h f) ∧ gridMarks (boardEquiv h f) ∧
      gridRise (boardEquiv h f) % (6*(p:Int)) = (6*a) % (6*(p:Int)) := by
  simp only [ok,rule,marks,wind,gridRule,gridMarks,gridRise,gridLive,live,
    winding_only_zero,base_zero,base_one,rise,at_boardEquiv]

abbrev WindBoard (n : Nat) (a : Int) := {f : GoodGrid (3*n) //
  gridRise f.val % (6*((2*n:Nat):Int)) = (6*a) % (6*((2*n:Nat):Int))}

noncomputable def archEquiv (n : Nat) (a : Int) :
    Valid (3*n) (2*n) 1 (fun _ => a) ≃ WindBoard n a where
  toFun f :=
    let w := (arch_iff (3*n) (2*n) a f.val).mp f.property
    ⟨⟨boardEquiv _ f.val,w.1,w.2.1⟩,w.2.2⟩
  invFun g := ⟨(boardEquiv _).symm g.val.val,by
    apply (arch_iff ..).mpr
    rw [Equiv.apply_symm_apply]
    exact ⟨g.val.property.1,g.val.property.2,g.property⟩⟩
  left_inv f := Subtype.ext ((boardEquiv _).symm_apply_apply f.val)
  right_inv g := Subtype.ext (Subtype.ext ((boardEquiv _).apply_symm_apply g.val.val))

abbrev WindPayload (n : Nat) (a : Int) := WordDifference n (a : ZMod (2*n)) × (MidPair × MidPair)

def regroup (n : Nat) (a : Int) :
    {v : TwoWords n × (MidPair × MidPair) // wordCharge n v.1.2 - wordCharge n v.1.1 = (a:ZMod (2*n))} ≃
      WindPayload n a where
  toFun v := (⟨v.val.1,v.property⟩,v.val.2)
  invFun v := ⟨(v.1.val,v.2),v.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def toPayload (n : Nat) (hn : 0<n) (a : Int) :
    Valid (3*n) (2*n) 1 (fun _ => a) ≃ WindPayload n a :=
  (archEquiv n a).trans (((gridWordEquiv n hn).subtypeEquiv
    (fun f => grid_winding_mod n hn f a)).trans (regroup n a))

private theorem payloadLow (n : Nat) (hn : 0<n) (a : Int) (f : Valid (3*n) (2*n) 1 (fun _ => a)) :
    ((toPayload n hn a f).2.1).val = (get f.val 2 0,get f.val 2 1) := by
  change (gridAt (boardEquiv _ f.val) 2 0,gridAt (boardEquiv _ f.val) 2 1) = _
  simp only [at_boardEquiv]

private theorem payloadHigh (n : Nat) (hn : 0<n) (a : Int) (f : Valid (3*n) (2*n) 1 (fun _ => a)) :
    ((toPayload n hn a f).2.2).val = (get f.val 2 (3*n+1),get f.val 2 (3*n+2)) := by
  change (gridAt (boardEquiv _ f.val) 2 (1+3*n),gridAt (boardEquiv _ f.val) 2 (3*n+2)) = _
  simp only [at_boardEquiv,show 1+3*n=3*n+1 by omega]

theorem seam_payload (n : Nat) (hn : 0<n) (a : Int)
    (f g : Valid (3*n) (2*n) 1 (fun _ => a)) :
    seam (3*n) f.val g.val ↔ (toPayload n hn a f).2.2 = (toPayload n hn a g).2.1 := by
  rw [Subtype.ext_iff,payloadHigh,payloadLow,Prod.mk.injEq]
  constructor
  · exact fun h => h 2 (by decide)
  · intro h x hx
    by_cases e : x=2
    · exact e ▸ h
    have fm := f.property.2.1 x hx e
    have gm := g.property.2.1 x hx e
    have f₂ := fm.2.1
    have f₄ := (fm.2.2 0 (by decide)).2
    have g₁ := gm.1
    have g₃ := (gm.2.2 0 (by decide)).1
    simp only [base_one,base_zero,show 1+3*n=3*n+1 by omega] at f₂ f₄ g₃
    exact ⟨f₄.trans g₁.symm,f₂.trans g₃.symm⟩

def freeSeam (W M : Type) :
    ({v : (W × (M × M)) × (W × (M × M)) // v.1.2.2 = v.2.2.1} × M) ≃
      (W × (M × M)) × (W × (M × M)) where
  toFun t := (t.1.val.1,t.1.val.2.1,t.2,t.1.val.2.2.2)
  invFun v := (⟨(v.1,v.2.1,v.1.2.2,v.2.2.2),rfl⟩,v.2.2.1)
  left_inv t := by
    rcases t with ⟨⟨⟨⟨w,l,c⟩,⟨z,d,r⟩⟩,e⟩,u⟩
    change c=d at e
    subst d
    rfl
  right_inv _ := rfl

theorem double_card (n : Nat) (hn : 0<n) (a : Int) :
    3*Nat.card (Valid (3*n) (2*n) 2 (fun _ => a)) =
      (Nat.card (Valid (3*n) (2*n) 1 (fun _ => a)))^2 := by
  let P := toPayload n hn a
  let twice := Equiv.prodCongr P P
  let matchEquiv := twice.subtypeEquiv (p := fun v => seam (3*n) v.1.val v.2.val)
    (q := fun v => v.1.2.2=v.2.2.1) (fun v => seam_payload n hn a v.1 v.2)
  have E := (Equiv.prodCongr ((spliceEquiv (3*n) (2*n) a).trans matchEquiv) (Equiv.refl MidPair)).trans
    ((freeSeam (WordDifference n (a : ZMod (2*n))) MidPair).trans twice.symm)
  have ar := Nat.card_congr E
  rw [Nat.card_prod,Nat.card_prod,Nat.card_eq_fintype_card (α:=MidPair),midPair_card] at ar
  simpa [mul_comm,pow_two] using ar

end Stack

theorem menuMass_empty (n : Nat) [NeZero (2*n)] (t : Fin (2*n)) :
    menuMass n [] t = 3 := by
  rw [Stack.menuMass_card]
  apply Stack.empty_card

theorem menuMass_double (n : Nat) (hn : 0<n) [NeZero (2*n)] (t : Fin (2*n)) :
    3 * menuMass n [Fin.ofNat (2*n) 0, Fin.ofNat (2*n) 0] t =
      (menuMass n [Fin.ofNat (2*n) 0] t)^2 := by
  have one (i : Nat) :
      (([Fin.ofNat (2*n) 0] : List (Fin (2*n)))[i]?).getD (Fin.ofNat (2*n) 0)
        = Fin.ofNat (2*n) 0 := by
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  have two (i : Nat) :
      (([Fin.ofNat (2*n) 0,Fin.ofNat (2*n) 0] : List (Fin (2*n)))[i]?).getD (Fin.ofNat (2*n) 0)
        = Fin.ofNat (2*n) 0 := by
    cases i with
    | zero => rfl
    | succ i => cases i with
      | zero => rfl
      | succ i => cases i <;> rfl
  rw [Stack.menuMass_card,Stack.menuMass_card]
  simp only [one,two,List.length_cons,List.length_nil]
  exact Stack.double_card _ hn _
end

section
open Finset

lemma dft_square_conv {p : ℕ} [NeZero p] (f : ZMod p → ℂ) :
    cyclicConv (ZMod.dft f) (ZMod.dft f) = fun k => (p:ℂ)*ZMod.dft (fun j => f j^2) k := by
  apply (ZMod.dft : (ZMod p → ℂ) ≃ₗ[ℂ] _).injective
  funext k
  rw [transform_conv,ZMod.dft_const_mul,ZMod.dft_dft,ZMod.dft_dft]
  simp only [smul_eq_mul]
  ring

lemma correlation_square_mode (n : ℕ) (hn : 0<n) (even : n%2=0) [NeZero (2*n)] :
    0 < (ZMod.dft (fun t => correlation n t ^ 2) (n:ZMod (2*n))).re := by
  classical
  let H := (n:ZMod (2*n))
  let a := fun k : ZMod (2*n) => Complex.normSq (ZMod.dft (sideBank n) k)
  have mode (k : ZMod (2*n)) : ZMod.dft (correlation n) k = (a k:ℂ) := by
    unfold correlation
    simp only [transform_conv,ZMod.dft_comp_neg,side_reversal,Complex.mul_conj,a]
  have nn : 1<n := by omega
  let _ : Fact (1 < 2*n) := ⟨by omega⟩
  have h1 : (1:ZMod (2*n)) ≠ H := by
    intro eq
    have e := congrArg ZMod.val eq
    change ZMod.val 1 = ZMod.val (n:ZMod (2*n)) at e
    rw [ZMod.val_one,ZMod.val_natCast_of_lt (by omega)] at e
    omega
  have h2 : H-1 ≠ H := by simp
  have pos (k : ZMod (2*n)) (nk : k ≠ H) : 0 < a k := by
    apply Complex.normSq_pos.mpr
    exact fun z => nk ((side_full_spectrum n hn k).mp z).2
  have total : 0 < ∑ k : ZMod (2*n), a (H-k)*a k :=
    Finset.sum_pos' (fun i _ => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      ⟨1,mem_univ _,mul_pos (pos _ h2) (pos _ h1)⟩
  have eq := congrFun (dft_square_conv (correlation n)) H
  change (∑ k : ZMod (2*n), ZMod.dft (correlation n) (H-k) * ZMod.dft (correlation n) k) =
    ((2*n:ℕ):ℂ)*ZMod.dft (fun t => correlation n t^2) H at eq
  simp only [mode,←Complex.ofReal_mul,←Complex.ofReal_sum] at eq
  have realEq := congrArg Complex.re eq
  simp [Complex.mul_re] at realEq
  change 0 < (ZMod.dft (fun t => correlation n t^2) H).re
  by_contra! bad
  have : 2*(n:ℝ)*(ZMod.dft (fun t => correlation n t^2) H).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) bad
  linarith

lemma squareAlternating {n : ℕ} (hn : 0<n) (even : n%2=0) [NeZero (2*n)]
    (M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ)
    (coeff : ∀ j t, (M j t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n)))) :
    0 < ∑ t : Fin (2*n), M ⟨0,by omega⟩ t ^ 2 * (-1:ℚ)^t.val := by
  classical
  let H := (n:ZMod (2*n))
  let sq := fun t : ZMod (2*n) => correlation n t^2
  let f := fun t : ZMod (2*n) => sq (t+H)
  let e := (ZMod.finEquiv (2*n)).toEquiv
  have sign (t : Fin (2*n)) : ZMod.stdAddChar (-(e t*H)) = (-1:ℂ)^t.val := by
    have et : e t = (t.val:ZMod (2*n)) := residue_fin _
    rw [←mul_neg,show -H=H from half_turn n,et,mul_comm (t.val:ZMod (2*n)) H]
    exact half_character n hn _
  have transform : ZMod.dft f H = ZMod.dft sq H := by
    have shift := transform_translate sq (-H) H
    have phase : ZMod.stdAddChar (-(-H*H)) = 1 := by
      rw [neg_mul,neg_neg]
      exact (half_character n hn n).trans ((Nat.even_iff.mpr even).neg_one_pow)
    simpa only [sub_neg_eq_add,phase,one_mul] using shift
  let W := ∑ t : Fin (2*n), M ⟨0,by omega⟩ t ^ 2 * (-1:ℚ)^t.val
  have complexEq : (W:ℂ) = 81 * ZMod.dft f H := by
    unfold W
    push_cast
    rw [ZMod.dft_apply,Finset.mul_sum]
    apply Fintype.sum_equiv e
    intro t
    rw [coeff,sign]
    have et : e t = (t.val:ZMod (2*n)) := residue_fin _
    change (9*correlation n (H-((0:ℕ)-(t.val:ZMod (2*n)))))^2 * (-1:ℂ)^t.val =
      81 * ((-1:ℂ)^t.val * correlation n (e t+H)^2)
    rw [et]
    simp only [Nat.cast_zero,zero_sub,sub_neg_eq_add]
    rw [add_comm H]
    ring
  rw [transform] at complexEq
  have re := congrArg Complex.re complexEq
  simp [Complex.mul_re] at re
  have pos := correlation_square_mode n hn even
  change 0 < W
  have : 0 < (W:ℝ) := by
    change 0 < (ZMod.dft sq H).re at pos
    linarith
  exact_mod_cast this
end

section
open Finset

lemma windingTotals {n : ℕ} [NeZero (2*n)] (M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ)
    (coeff : ∀ j t, (M j t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n)))) :
    (∀ j k, ∑ t, M j t = ∑ t, M k t) ∧ (∀ s t, ∑ j, M j s = ∑ j, M j t) := by
  let e := (ZMod.finEquiv (2*n)).toEquiv
  let total := ∑ k : ZMod (2*n), windingKernel n k
  have rows (j : Fin (2*n)) : ((∑ t, M j t : ℚ):ℂ) = total := by
    push_cast
    apply Fintype.sum_equiv (e.trans (Equiv.subLeft (j.val:ZMod (2*n))))
    intro t
    change (M j t:ℂ) = windingKernel n ((j.val:ZMod (2*n))-e t)
    rw [coeff,show e t = (t.val:ZMod (2*n)) from residue_fin t]
  have cols (t : Fin (2*n)) : ((∑ j, M j t : ℚ):ℂ) = total := by
    push_cast
    apply Fintype.sum_equiv (e.trans (Equiv.subRight (t.val:ZMod (2*n))))
    intro j
    change (M j t:ℂ) = windingKernel n (e j-(t.val:ZMod (2*n)))
    rw [coeff,show e j = (j.val:ZMod (2*n)) from residue_fin j]
  exact ⟨fun j k => by exact_mod_cast (rows j).trans (rows k).symm,
    fun s t => by exact_mod_cast (cols s).trans (cols t).symm⟩

lemma alternatingColumn {n : ℕ} (hn : 0<n) (even : n%2=0) [NeZero (2*n)]
    (M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ)
    (coeff : ∀ j t, (M j t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))))
    (t : Fin (2*n)) : (∑ j : Fin (2*n), (-1:ℚ)^j.val * M j t) = 0 := by
  let H := (n:ZMod (2*n))
  let e := (ZMod.finEquiv (2*n)).toEquiv
  have values : ((∑ j : Fin (2*n), (-1:ℚ)^j.val*M j t : ℚ):ℂ) =
      ZMod.dft (fun j => windingKernel n (j-(t.val:ZMod (2*n)))) H := by
    push_cast
    rw [ZMod.dft_apply]
    apply Fintype.sum_equiv e
    intro j
    have ej : e j = (j.val:ZMod (2*n)) := residue_fin _
    have sg : ZMod.stdAddChar (-(e j*H)) = (-1:ℂ)^j.val := by
      rw [←mul_neg,show -H=H from half_turn n,ej,mul_comm (j.val:ZMod (2*n)) H]
      exact half_character n hn _
    rw [ej] at sg
    simp only [smul_eq_mul,coeff,ej,sg]
  rw [transform_translate, (winding_kernel_spectrum n hn H).mpr ⟨even,rfl⟩,mul_zero] at values
  exact_mod_cast values
end

section
namespace Menu
open Finset

theorem restoreKnown {n : Nat} (hn : 0<n) (g : Fin (2*n) → ℚ)
    (small : ∀ j, j.val < (if n%2=0 then 2*n-2 else 2*n-1) → g j=0)
    (total : ∑ j,g j=0)
    (altern : n%2=0 → ∑ j,(-1:ℚ)^j.val*g j=0) : ∀ j, g j=0 := by
  classical
  let c : Fin (2*n) := ⟨2*n-1,by omega⟩
  by_cases even : n%2=0
  · have many : 2 ≤ n := by omega
    let b : Fin (2*n) := ⟨2*n-2,by omega⟩
    have bc : b≠c := fun h => by have z := congrArg Fin.val h; dsimp [b,c] at z; omega
    have few (j : Fin (2*n)) (jb : j≠b) (jc : j≠c) : g j=0 := by
      apply small j
      simp only [even,↓reduceIte]
      have jn := j.isLt
      have nb : j.val≠2*n-2 := fun h => jb (Fin.ext h)
      have nc : j.val≠2*n-1 := fun h => jc (Fin.ext h)
      omega
    have two (f : Fin (2*n) → ℚ) (vanish : ∀ j, j≠b → j≠c → f j=0) :
        ∑ j,f j = f b+f c := by
      rw [← Finset.sum_subset (s₁:=({b,c}:Finset _)) (s₂:=univ) (subset_univ _) (f:=f)
        (fun j _ out => vanish j (fun eq => out (eq ▸ by simp)) (fun eq => out (eq ▸ by simp)))]
      simp [bc]
    rw [two g few] at total
    have alt := altern even
    rw [two _ (fun j jb jc => by rw [few j jb jc,mul_zero])] at alt
    have eb : b.val=2*(n-1) := by dsimp [b]; omega
    have ec : c.val=2*(n-1)+1 := by dsimp [c]; omega
    simp [eb,ec,pow_add,pow_mul] at alt
    intro j
    by_cases jb : j=b
    · rw [jb]; linarith
    by_cases jc : j=c
    · rw [jc]; linarith
    exact few j jb jc
  · have few (j : Fin (2*n)) (jc : j≠c) : g j=0 := by
      apply small j
      simp only [even,↓reduceIte]
      have jn := j.isLt
      have nc : j.val≠2*n-1 := fun h => jc (Fin.ext h)
      omega
    rw [Finset.sum_eq_single c (fun j _ jc => few j jc) (fun h => (h (mem_univ _)).elim)] at total
    intro j
    by_cases jc : j=c
    · simpa [jc] using total
    exact few j jc

end Menu
end

section
namespace Menu
open Finset

theorem chosenRecovers {n : ℕ} (hn : 0<n) [NeZero (2*n)]
    (mass : List (Fin (2*n)) → Fin (2*n) → ℕ)
    (empty : ∀ t, mass [] t=3)
    (double : ∀ t, 3*mass [Fin.ofNat (2*n) 0,Fin.ofNat (2*n) 0] t = (mass [Fin.ofNat (2*n) 0] t)^2)
    (coeff : ∀ j t, (mass [j] t:ℂ)=windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n)))) :
    recovers mass (choice (2*n) (n%2=0)) := by
  classical
  intro u v obs
  let w := fun t => (u t:ℚ)-(v t:ℚ)
  let M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ := fun j t => (mass [j] t : ℚ)
  have mc (j t) : (M j t:ℂ) = windingKernel n ((j.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
    simpa only [M,Rat.cast_natCast] using coeff j t
  let Z := Fin.ofNat (2*n) 0
  have kill (L : List (Fin (2*n))) (hL : L∈choice (2*n) (n%2=0)) :
      ∑ t,(mass L t:ℚ)*w t = 0 := by
    simp only [w,mul_sub,Finset.sum_sub_distrib,sub_eq_zero]
    exact_mod_cast obs L hL
  have totalW : ∑ t,w t = 0 := by
    have h := kill [] (by simp [choice])
    simp_rw [empty,Nat.cast_ofNat,←Finset.mul_sum] at h
    linarith
  let g (j : Fin (2*n)) := ∑ t,M j t*w t
  have small (j : Fin (2*n)) (h : j.val < (if n%2=0 then 2*n-2 else 2*n-1)) : g j = 0 := by
    apply kill [j]
    have mem : [j]∈singles (2*n) (if n%2=0 then 2*n-2 else 2*n-1) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold choice
    split <;> simp_all
  have gtotal : ∑ j,g j=0 := by
    unfold g
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    calc ∑ t, (∑ j,M j t)*w t = (∑ j,M j Z)*(∑ t,w t) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            rw [(windingTotals M mc).2 t Z]
      _ = 0 := by rw [totalW,mul_zero]
  have galt (ev : n%2=0) : ∑ j,(-1:ℚ)^j.val*g j=0 := by
    unfold g
    simp_rw [Finset.mul_sum,←mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul,alternatingColumn hn ev M mc,zero_mul]
    simp
  have k := ((rational_winding_kernel n hn M mc).2 w).mp (restoreKnown hn g small gtotal galt)
  have vanish : ∀ t, w t=0 := by
    by_cases ev : n%2=0
    · simp only [ev,ite_true] at k
      obtain ⟨a,form⟩ := k
      have probe := kill [Z,Z] (by simp [Z,choice,ev])
      have sq (t) : (3:ℚ)*(mass [Z,Z] t:ℚ) = M Z t^2 := by
        dsimp [M,Z]
        exact_mod_cast double t
      have eq : a * (∑ t, M Z t^2 * (-1:ℚ)^t.val) = 0 := by
        calc a * (∑ t, M Z t^2 * (-1:ℚ)^t.val) = 3 * (∑ t,(mass [Z,Z] t:ℚ)*w t) := by
               simp only [Finset.mul_sum]
               apply Finset.sum_congr rfl
               intro t _
               rw [form,←sq]
               ring
          _ = 0 := by rw [probe,mul_zero]
      have eZ : Z = ⟨0,by omega⟩ := by apply Fin.ext; simp [Z]
      have nz := squareAlternating hn ev M mc
      rw [eZ] at eq
      have az := (mul_eq_zero.mp eq).resolve_right (ne_of_gt nz)
      simpa [az] using form
    · simpa [ev] using k
  funext t
  exact_mod_cast (sub_eq_zero.mp (vanish t))

end Menu
end

section
namespace Menu
open Finset

theorem costSingles {p m : Nat} (hm : m<p) : cost (singles p m) = m := by
  classical
  let bound : Fin p := ⟨m,hm⟩
  have eq : Finset.univ.filter (fun j : Fin p => j.val < m) = Finset.Iio bound := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    rfl
  unfold cost singles
  rw [eq,Finset.sum_image]
  · simp [Fin.card_Iio,bound]
  · intro i _ j _ e
    simpa using e

theorem costChoice {n : Nat} (hn : 0<n) [NeZero (2*n)] :
    cost (choice (2*n) (n%2=0)) = if n%2=0 then 2*n else 2*n-1 := by
  classical
  have empty (m : Nat) : ([] : List (Fin (2*n))) ∉ singles (2*n) m := by simp [singles]
  have pair (m : Nat) : [Fin.ofNat (2*n) 0,Fin.ofNat (2*n) 0] ∉ singles (2*n) m := by simp [singles]
  by_cases ev : n%2=0
  · simp only [choice,ev,↓reduceIte,cost]
    rw [Finset.sum_insert (by simp [empty]),Finset.sum_insert (pair _)]
    change 0+(2+cost (singles (2*n) (2*n-2))) = 2*n
    rw [costSingles (by omega)]
    omega
  · simp only [choice,ev,↓reduceIte,cost]
    rw [Finset.sum_insert (empty _)]
    exact (Nat.zero_add _).trans (costSingles (by omega))

end Menu
end

section
theorem menuAlternates {n : Nat} (hn : 0<n) [NeZero (2*n)] (ev : n%2=0) (j : Fin (2*n)) :
    (∑ t : Fin (2*n), (menuMass n [j] t:ℤ)*(-1)^t.val)=0 := by
  let M : Matrix (Fin (2*n)) (Fin (2*n)) ℚ := fun i t => (menuMass n [i] t:ℚ)
  have coeff (i t) : (M i t:ℂ)=windingKernel n ((i.val:ZMod (2*n))-(t.val:ZMod (2*n))) := by
    simpa only [M,Rat.cast_natCast] using menuSingle hn i t
  have kernel := (rational_winding_kernel n hn M coeff).2 (fun t => (-1:ℚ)^t.val)
  simp only [ev,ite_true] at kernel
  have eq := kernel.mpr ⟨1,fun t => (one_mul _).symm⟩ j
  dsimp only [M] at eq
  exact_mod_cast eq
end

end PEqualNP.Outside.L_lib_2492

open PEqualNP.Outside.L_lib_2492

theorem PEqualNP.Outside.L_lib_2492 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ k : Nat,
  let n := k+1
  let p := 2*n
  let h := 3*n
  let bottom := fun (i : Nat) => 1+i*(h+1)
  let mass := fun (word : List (Fin p)) (t : Fin p) =>
    let Y := bottom (word.length)
    let live := fun (x y : Nat) => ∀ i < word.length, ¬ (x=2 ∧ bottom i < y ∧ y < bottom i+h)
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
        c x 0 = u ∧ c x Y = b ∧ ∀ i < word.length, c x (bottom i) = b ∧ c x (bottom i+h) = u) ∧
      (∀ i < word.length,
        let y := bottom i
        let rise :=
          (∑ x ∈ Finset.range 2, (step (c (1+x) y) (c (2+x) y) -
            step (c (1+x) (y+h)) (c (2+x) (y+h)))) +
          (∑ j ∈ Finset.range h, (step (c 3 (y+j)) (c 3 (y+j+1)) -
            step (c 1 (y+j)) (c 1 (y+j+1))))
        rise % (6*(p : Int)) = (6*((n : Int) - (name i : Int) + (t : Int))) % (6*(p : Int)))
    (Finset.univ.filter (fun f : Fin 5 → Fin (Y+1) → Fin 3 => ok f (fun i => ((word[i]?).getD (Fin.ofNat p 0)).val) t.val)).card
  let recovers := fun (menu : Finset (List (Fin p))) =>
    ∀ u v : Fin p → Nat,
      (∀ word ∈ menu, (∑ t : Fin p, mass word t * u t) = ∑ t : Fin p, mass word t * v t) → u = v
  let cost := fun (menu : Finset (List (Fin p))) => ∑ word ∈ menu, word.length
  let evenN := n % 2 = 0
  let budget := if evenN then p else p-1
  let singles := (Finset.univ.filter (fun j : Fin p => j.val < (if evenN then p-2 else p-1))).image
    (fun j => [j])
  let zero := Fin.ofNat p 0
  let chosen := insert [] (if evenN then insert [zero,zero] singles else singles)
  recovers chosen ∧ cost chosen = budget ∧ ∀ menu, recovers menu → budget ≤ cost menu) := by
  classical
  intro k
  let n := k+1
  have hn : 0<n := by omega
  let : NeZero (2*n) := ⟨by omega⟩
  let listed : Finset (List (Fin (2*n))) := by
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let evenN := n%2=0
    let singles := (Finset.univ.filter (fun j : Fin (2*n) => j.val < (if evenN then 2*n-2 else 2*n-1))).image
      (fun j => [j])
    let z := Fin.ofNat (2*n) 0
    exact insert [] (if evenN then insert [z,z] singles else singles)
  change Menu.recovers (menuMass n) listed ∧ Menu.cost listed = _ ∧
    ∀ s, Menu.recovers (menuMass n) s → _ ≤ Menu.cost s
  have same : listed = Menu.choice (2*n) (n%2=0) := by
    ext w
    by_cases e : n%2=0 <;> simp [listed,Menu.choice,Menu.singles,e]
  rw [same]
  have chosen := Menu.chosenRecovers hn (menuMass n) (menuMass_empty n) (menuMass_double n hn) (menuSingle hn)
  have cost := Menu.costChoice hn
  have low := Menu.priceLower hn (menuMass n) (menuMass_empty n) (menuAlternates hn)
  refine ⟨chosen,?_,?_⟩
  · convert cost using 1
    exact winding_classical_ite _ _ _ _
  · intro s rec
    convert low s rec using 1
    exact winding_classical_ite _ _ _ _
