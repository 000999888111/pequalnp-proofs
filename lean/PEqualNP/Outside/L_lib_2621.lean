import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2621

def errorBound (B Q : ℝ) := Q*(Q+2*B)*(Q+Q+4*B^2)+2*B*Q^2

theorem abs_div_large (v d : ℝ) (hd : 1 ≤ d) : |v/d| ≤ |v| := by
  rw [abs_div,abs_of_nonneg (by linarith : 0 ≤ d)]
  apply (div_le_iff₀ (by linarith : 0<d)).mpr
  nlinarith [mul_nonneg (abs_nonneg v) (sub_nonneg.mpr hd)]

theorem scaled_error {B Q s b M T : ℝ} (hB : 0 ≤ B) (hQ : 0 ≤ Q) (hs : 1 ≤ s)
    (hb : |b| ≤ B) (hm : |M| ≤ Q) (hl : |s*T| ≤ Q)
    (eqn : 2*5209*s*T=M-2*b*T+T^2) :
    |s^3*T*(T-4*b)+s^2*(2*b*M/5209)-s*(M*(M+8*b^2)/(4*5209^2))| ≤ errorBound B Q := by
  let L:=s*T
  let a:=M/(2*5209)
  have hL : |L| ≤ Q := hl
  have ha : |a| ≤ Q := (abs_div_large M _ (by norm_num : (1:ℝ)≤2*5209)).trans hm
  have ht : |T| ≤ Q := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ s)] at hl
    nlinarith [mul_nonneg (abs_nonneg T) (sub_nonneg.mpr hs)]
  have b2 : |2*b| ≤ 2*B := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  have diff : s*(L-a)=L*(T-2*b)/(2*5209) := by
    dsimp only [L,a]
    linear_combination (s/(2*5209))*eqn
  have hd : |s*(L-a)| ≤ Q*(Q+2*B) := by
    rw [diff]
    apply (abs_div_large _ _ (by norm_num)).trans
    rw [abs_mul]
    exact mul_le_mul hL ((abs_sub _ _).trans (add_le_add ht b2)) (abs_nonneg _) hQ
  have hbSq : |b|^2 ≤ B^2 := by gcongr
  have hlSq : |L|^2 ≤ Q^2 := by gcongr
  have hd2 : |4*b^2/5209| ≤ 4*B^2 := by
    apply (abs_div_large _ _ (by norm_num)).trans
    rw [abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith
  have hh : |L+a+4*b^2/5209| ≤ Q+Q+4*B^2 :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hL ha)) hd2)
  have last : |2*b/5209*L^2| ≤ 2*B*Q^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul ((abs_div_large _ _ (by norm_num)).trans b2) hlSq (by positivity) (by positivity)
  have id : s^3*T*(T-4*b)+s^2*(2*b*M/5209)-s*(M*(M+8*b^2)/(4*5209^2)) =
      (s*(L-a))*(L+a+4*b^2/5209)-(2*b/5209)*L^2 := by
    dsimp only [L,a]
    linear_combination (-2*b*s^2/5209)*eqn
  rw [id]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul hd hh (abs_nonneg _) (by positivity)) last

end PEqualNP.Outside.L_lib_2621

namespace PEqualNP.Outside.L_lib_2621

theorem corner_identities (r s a x y : ℝ) (rr : r^2=5209) (pos : 0<r) :
    let p := x*y+(s-x)*s/4
    let m := a*(s-a)+(s-x)*(s-y)+(s-a)*y/4
    let j := p-m
    let b := 384*x+148*y-304*s
    let d := 8*a-4*s+y
    let M := b^2+16*5209*(64*j-d^2)
    let Z := 5209*s+b
    let t := Z-r*(75*s-4*y)
    let h := (75-r)/4
    let density := (5209*r-375203)/1536
    let base := b^2/(1024*r)+(h-1/4)*d^2/48-((4*h-1)/3)*j
    t*(Z+r*(75*s-4*y))=M ∧
    3072*r*(density*s^2-p-base)=t*(t-4*b) := by
  dsimp only
  constructor
  · ring_nf
    rw [rr]
    ring
  · field_simp [ne_of_gt pos]
    ring_nf
    simp only [rr]
    ring

end PEqualNP.Outside.L_lib_2621

open PEqualNP.Outside.L_lib_2621 in
theorem PEqualNP.Outside.L_lib_2621 : (let root := Real.sqrt 5209
let h := (75-root)/4
let density := (5209*root-375203)/1536
∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 ≤ C ∧ ∃ N : Nat, 1 ≤ N ∧
 ∀ S A X Y : Nat, N ≤ S → A < S → X < S → Y < S →
   let s : ℝ := S
   let a : ℝ := A
   let x : ℝ := X
   let y : ℝ := Y
   let p := x*y+(s-x)*s/4
   let m := a*(s-a)+(s-x)*(s-y)+(s-a)*y/4
   let j := p-m
   let b := 384*x+148*y-304*s
   let d := 8*a-4*s+y
   let norm := b^2+16*5209*(64*j-d^2)
   let base := b^2/(1024*root)+(h-1/4)*d^2/48-((4*h-1)/3)*j
   let k := -b*norm/(1536*5209*root)
   let e := norm*(norm+8*b^2)/(12288*(5209 : ℝ)^2*root)
   |b| ≤ B → |d| ≤ B → |j| ≤ B →
     |density*s^2-p-base-k/s-e/s^2| ≤ C/s^3) := by
  intro root h density B hB
  let Q : ℝ := B^2+16*5209*(64*B+B^2)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have rp : 0<root := Real.sqrt_pos.mpr (by norm_num)
  have rr : root^2=5209 := Real.sq_sqrt (by norm_num)
  have den : 0<3072*root := by positivity
  have hK : 0 ≤ errorBound B Q := by unfold errorBound; positivity
  refine ⟨errorBound B Q/(3072*root),by positivity,1,by decide,?_⟩
  intro S A X Y hS hA hX hY s a x y p m j b d M base k e hb hd hj
  have hs : 1 ≤ s := by dsimp only [s]; exact_mod_cast hS
  have hsp : 0<s := by linarith
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have ys : y<s := by dsimp only [y,s]; exact_mod_cast hY
  let Z:=5209*s+b
  let W:=75*s-4*y
  let T:=Z-root*W
  let D:=Z+root*W
  have zp : s ≤ Z := by dsimp only [Z,b]; linarith
  have wp : 0 ≤ W := by dsimp only [W]; linarith
  have dp : s ≤ D := by dsimp only [D]; linarith [mul_nonneg rp.le wp]
  have facts:=corner_identities root s a x y rr rp
  change T*D=M ∧ 3072*root*(density*s^2-p-base)=T*(T-4*b) at facts
  have normBound : |M| ≤ Q := by
    have db : |d|^2 ≤ B^2 := by gcongr
    have bb : |b|^2 ≤ B^2 := by gcongr
    have j64 : |64*j| ≤ 64*B := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
      linarith
    have bound : |64*j-d^2| ≤ 64*B+B^2 := (abs_sub _ _).trans (add_le_add j64 (by rwa [abs_pow]))
    dsimp only [M,Q]
    apply (abs_add_le _ _).trans
    rw [abs_pow,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<16*5209)]
    exact add_le_add bb (mul_le_mul_of_nonneg_left bound (by norm_num))
  have lbound : |s*T| ≤ Q := by
    rw [abs_mul,abs_of_pos hsp]
    calc
      _ ≤ D*|T| := mul_le_mul_of_nonneg_right dp (abs_nonneg _)
      _ = |M| := by rw [←facts.1,abs_mul,abs_of_nonneg (hsp.le.trans dp),mul_comm]
      _ ≤ Q := normBound
  have relation : 2*5209*s*T=M-2*b*T+T^2 := by
    rw [←facts.1]
    dsimp only [T,D,Z]
    ring
  have err:=scaled_error hB hQ hs hb normBound lbound relation
  have kEq : (3072*root)*k= -2*b*M/5209 := by
    dsimp only [k]; field_simp [ne_of_gt rp]; ring
  have eEq : (3072*root)*e=M*(M+8*b^2)/(4*5209^2) := by
    dsimp only [e]; field_simp [ne_of_gt rp]; ring
  have exactScale : (3072*root)*s^3*(density*s^2-p-base-k/s-e/s^2)=
      s^3*T*(T-4*b)+s^2*(2*b*M/5209)-s*(M*(M+8*b^2)/(4*5209^2)) := by
    calc
      _ = s^3*((3072*root)*(density*s^2-p-base))-s^2*((3072*root)*k)-s*((3072*root)*e) := by
        field_simp [ne_of_gt hsp]
      _ = _ := by rw [facts.2,kEq,eEq]; ring
  rw [←exactScale,abs_mul,abs_of_pos (mul_pos den (pow_pos hsp 3))] at err
  apply (le_div_iff₀ (pow_pos hsp 3)).mpr
  apply (le_div_iff₀ den).mpr
  linarith only [err]
