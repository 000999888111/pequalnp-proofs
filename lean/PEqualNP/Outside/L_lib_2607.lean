import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2607

theorem rb : (72.17:ℝ) < Real.sqrt 5209 ∧ Real.sqrt 5209 < 72.18 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem cost_le (r : ℝ) (hr : 0 < r) (b0 d0 b d : ℝ)
    (h : 0 ≤ 3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2)) :
    b0^2/(1024*r)+((75-r)/4-1/4)*d0^2/48 ≤ b^2/(1024*r)+((75-r)/4-1/4)*d^2/48 := by
  have e : b^2/(1024*r)+((75-r)/4-1/4)*d^2/48 - (b0^2/(1024*r)+((75-r)/4-1/4)*d0^2/48)
      = (3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2))/(3072*r) := by
    field_simp
    ring
  have : 0 ≤ (3*(b^2-b0^2)+16*(74*r-r^2)*(d^2-d0^2))/(3072*r) := div_nonneg h (by positivity)
  linarith

theorem int0 (δ m P : ℤ) (h3 : (40*δ+64*m)^2-(2*δ)^2 = 3*P)
    (hA : (2*δ)^2 ≤ 4 → 3*((40*δ+64*m)^2-1600)+2128*((2*δ)^2-4) < 0)
    (hB : 4 ≤ (2*δ)^2 → 3*((40*δ+64*m)^2-1600)+2096*((2*δ)^2-4) < 0) :
    δ = 0 ∧ m = 0 := by
  have hbd : -1 ≤ δ ∧ δ ≤ 1 ∧ -116 ≤ 40*δ+64*m ∧ 40*δ+64*m ≤ 116 := by
    rcases le_total ((2*δ)^2) 4 with h | h
    · have h' := hA h
      refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
    · have h' := hB h
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
  obtain ⟨h1, h2, h4, h5⟩ := hbd
  have hm1 : m ≤ 3 := by omega
  have hm2 : -3 ≤ m := by omega
  interval_cases δ <;> interval_cases m <;> norm_num at hA <;> norm_num at hB <;>
    norm_num at h3 <;> omega

theorem int1 (δ m P : ℤ) (h3 : (40*δ+64*m)^2-(2*δ)^2+64 = 3*P)
    (hA : (2*δ)^2 ≤ 16 → 3*((40*δ+64*m)^2-2304)+2128*((2*δ)^2-16) < 0)
    (hB : 16 ≤ (2*δ)^2 → 3*((40*δ+64*m)^2-2304)+2096*((2*δ)^2-16) < 0) :
    (δ = 1 ∧ m = -1) ∨ (δ = -1 ∧ m = 1) := by
  have hbd : -2 ≤ δ ∧ δ ≤ 2 ∧ -116 ≤ 40*δ+64*m ∧ 40*δ+64*m ≤ 116 := by
    rcases le_total ((2*δ)^2) 16 with h | h
    · have h' := hA h
      refine ⟨by nlinarith, by nlinarith, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
    · have h' := hB h
      refine ⟨?_, ?_, ?_, ?_⟩
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
      · nlinarith [sq_nonneg δ, sq_nonneg (40*δ+64*m)]
  obtain ⟨h1, h2, h4, h5⟩ := hbd
  have hm1 : m ≤ 3 := by omega
  have hm2 : -3 ≤ m := by omega
  interval_cases δ <;> interval_cases m <;> norm_num at hA <;> norm_num at hB <;>
    norm_num at h3 <;> omega

theorem irr (k S : ℤ) (hS : 0 < S) (hk : 0 < k) (h : k^2 = 5209*S^2) : False := by
  have hirr : Irrational (Real.sqrt 5209) := by
    have := Nat.Prime.irrational_sqrt (p := 5209) (by norm_num)
    simpa using this
  apply hirr.ne_rational k S
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have h' : ((k:ℝ)/S)^2 = 5209 := by
    rw [div_pow, div_eq_iff (by positivity)]
    exact_mod_cast h
  rw [← h', Real.sqrt_sq (by positivity)]

theorem m11 (Z k : ℤ) (h : Z^2 - 5209*k^2 = 5001216) : False := by
  have key : ∀ u v : ZMod 11, u^2 - 6*v^2 = 0 → u = 0 ∧ v = 0 := by decide
  have hc : ((Z:ZMod 11))^2 - 6*((k:ZMod 11))^2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod 11) h
    push_cast at this
    have e1 : (5209 : ZMod 11) = 6 := by decide
    have e2 : (5001216 : ZMod 11) = 0 := by decide
    rw [e1, e2] at this
    exact this
  obtain ⟨hu, hv⟩ := key _ _ hc
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hu hv
  obtain ⟨z, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := hv
  have : 121*(z^2 - 5209*w^2) = 5001216 := by linear_combination h
  omega

theorem norm_id (S X Y b d : ℤ) (hb : b = 384*X+148*Y-304*S) :
    (5209*S+b)^2 - 5209*(75*S-4*Y)^2 = b^2 + 83344*(48*S*X-64*S^2+56*S*Y-Y^2+d^2 - d^2) := by
  subst hb
  ring

theorem part0 (S A X Y b d : ℤ) (h1 : 0 < A) (h2 : A < S) (_h3 : 0 < X) (_h4 : X < S)
    (_h5 : 0 < Y) (h6 : Y < S) (e1 : Even S) (e2 : Even A) (e3 : Even X) (e4 : Even Y)
    (hb : b = 384*X+148*Y-304*S) (hd : d = 8*A-4*S+Y)
    (him : 48*S*X-64*S^2+56*S*Y-Y^2+d^2 = 0) :
    ((40:ℤ):ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*((2:ℤ):ℝ)^2/48 ≤
    (b:ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*(d:ℝ)^2/48 := by
  obtain ⟨hr1, hr2⟩ := rb
  have hrr : Real.sqrt 5209 ^ 2 = 5209 := Real.sq_sqrt (by norm_num)
  apply cost_le _ (by linarith)
  by_contra hQ
  have hQ' := not_le.mp hQ
  push_cast at hQ'
  obtain ⟨s, hs⟩ := e1
  obtain ⟨a, ha⟩ := e2
  obtain ⟨x, hx⟩ := e3
  obtain ⟨y, hy⟩ := e4
  have hd2 : d = 2*(8*a-4*s+y) := by rw [hd, hs, ha, hy]; ring
  have hb2 : b = 40*(8*a-4*s+y)+64*(12*x+4*y-7*s-5*a) := by rw [hb, hs, hx, hy]; ring
  have hP : b^2 - d^2 = 3*(16*S*X-21*S^2+18*S*Y+2*(Y-S)*(128*X+49*Y-101*S)
      +3*(128*X+49*Y-101*S)^2) := by
    rw [hb]; linear_combination (-1:ℤ)*him
  have hA : d^2 ≤ 4 → 3*(b^2-1600)+2128*(d^2-4) < 0 := by
    intro hle
    have hle' : ((d:ℝ))^2 ≤ 4 := by exact_mod_cast hle
    have hc : (133 - (74*Real.sqrt 5209 - Real.sqrt 5209^2))*((d:ℝ)^2-4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-1600)+2128*((d:ℝ)^2-4) < 0 := by linarith
    exact_mod_cast this
  have hB : 4 ≤ d^2 → 3*(b^2-1600)+2096*(d^2-4) < 0 := by
    intro hle
    have hle' : (4:ℝ) ≤ ((d:ℝ))^2 := by exact_mod_cast hle
    have hc : 0 ≤ ((74*Real.sqrt 5209 - Real.sqrt 5209^2) - 131)*((d:ℝ)^2-4) :=
      mul_nonneg (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-1600)+2096*((d:ℝ)^2-4) < 0 := by linarith
    exact_mod_cast this
  rw [hb2, hd2] at hA hB hP
  obtain ⟨hδ, hm⟩ := int0 _ _ _ hP hA hB
  have hb0 : b = 0 := by rw [hb2, hδ, hm]; ring
  have hd0 : d = 0 := by rw [hd2, hδ]; ring
  have hn := norm_id S X Y b d hb
  rw [him, hb0, hd0] at hn
  have hk : (75*S-4*Y)^2 = 5209*S^2 := by linarith
  exact irr (75*S-4*Y) S (by linarith) (by linarith) hk

theorem part1 (S A X Y b d : ℤ) (_h1 : 0 < A) (_h2 : A < S) (_h3 : 0 < X) (_h4 : X < S)
    (_h5 : 0 < Y) (_h6 : Y < S) (e1 : Even S) (e2 : Even A) (e3 : Even X) (e4 : Even Y)
    (hb : b = 384*X+148*Y-304*S) (hd : d = 8*A-4*S+Y)
    (him : 48*S*X-64*S^2+56*S*Y-Y^2+d^2 = 64) :
    ((48:ℤ):ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*((4:ℤ):ℝ)^2/48 ≤
    (b:ℝ)^2/(1024*Real.sqrt 5209)+((75-Real.sqrt 5209)/4-1/4)*(d:ℝ)^2/48 := by
  obtain ⟨hr1, hr2⟩ := rb
  have hrr : Real.sqrt 5209 ^ 2 = 5209 := Real.sq_sqrt (by norm_num)
  apply cost_le _ (by linarith)
  by_contra hQ
  have hQ' := not_le.mp hQ
  push_cast at hQ'
  obtain ⟨s, hs⟩ := e1
  obtain ⟨a, ha⟩ := e2
  obtain ⟨x, hx⟩ := e3
  obtain ⟨y, hy⟩ := e4
  have hd2 : d = 2*(8*a-4*s+y) := by rw [hd, hs, ha, hy]; ring
  have hb2 : b = 40*(8*a-4*s+y)+64*(12*x+4*y-7*s-5*a) := by rw [hb, hs, hx, hy]; ring
  have hP : b^2 - d^2 + 64 = 3*(16*S*X-21*S^2+18*S*Y+2*(Y-S)*(128*X+49*Y-101*S)
      +3*(128*X+49*Y-101*S)^2) := by
    rw [hb]; linear_combination (-1:ℤ)*him
  have hA : d^2 ≤ 16 → 3*(b^2-2304)+2128*(d^2-16) < 0 := by
    intro hle
    have hle' : ((d:ℝ))^2 ≤ 16 := by exact_mod_cast hle
    have hc : (133 - (74*Real.sqrt 5209 - Real.sqrt 5209^2))*((d:ℝ)^2-16) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-2304)+2128*((d:ℝ)^2-16) < 0 := by linarith
    exact_mod_cast this
  have hB : 16 ≤ d^2 → 3*(b^2-2304)+2096*(d^2-16) < 0 := by
    intro hle
    have hle' : (16:ℝ) ≤ ((d:ℝ))^2 := by exact_mod_cast hle
    have hc : 0 ≤ ((74*Real.sqrt 5209 - Real.sqrt 5209^2) - 131)*((d:ℝ)^2-16) :=
      mul_nonneg (by linarith) (by linarith)
    have : 3*((b:ℝ)^2-2304)+2096*((d:ℝ)^2-16) < 0 := by linarith
    exact_mod_cast this
  rw [hb2, hd2] at hA hB hP
  have hn := norm_id S X Y b d hb
  rw [him] at hn
  rcases int1 _ _ _ hP hA hB with ⟨hδ, hm⟩ | ⟨hδ, hm⟩
  · have hb0 : b = -24 := by rw [hb2, hδ, hm]; ring
    have hd0 : d = 2 := by rw [hd2, hδ]; ring
    rw [hb0, hd0] at hn
    exact m11 _ _ (by rw [hn]; norm_num)
  · have hb0 : b = 24 := by rw [hb2, hδ, hm]; ring
    have hd0 : d = -2 := by rw [hd2, hδ]; ring
    rw [hb0, hd0] at hn
    exact m11 _ _ (by rw [hn]; norm_num)

end PEqualNP.Outside.L_lib_2607

theorem PEqualNP.Outside.L_lib_2607 : ∀ S A X Y : ℤ, 0 < A → A < S → 0 < X → X < S → 0 < Y → Y < S →
  Even S → Even A → Even X → Even Y →
  let b := 384*X+148*Y-304*S
  let d := 8*A-4*S+Y
  let imbalance := 48*S*X-64*S^2+56*S*Y-Y^2+d^2
  let root := Real.sqrt 5209
  let h := (75-root)/4
  let cost := fun (v w : ℤ) => (v : ℝ)^2/(1024*root)+(h-1/4)*(w : ℝ)^2/48
  (imbalance = 0 → cost 40 2 ≤ cost b d) ∧
  (imbalance = 64 → cost 48 4 ≤ cost b d) := by
  intro S A X Y h1 h2 h3 h4 h5 h6 e1 e2 e3 e4 b d imbalance root h cost
  exact ⟨fun hi => PEqualNP.Outside.L_lib_2607.part0 S A X Y b d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4
      rfl rfl hi,
    fun hi => PEqualNP.Outside.L_lib_2607.part1 S A X Y b d h1 h2 h3 h4 h5 h6 e1 e2 e3 e4
      rfl rfl hi⟩
