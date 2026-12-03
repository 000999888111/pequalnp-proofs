import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.GroupTheory.Nilpotent
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ReduceModChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Extension
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.QuadraticAlgebra.AlgHom
namespace PEqualNP.Outside.L_gct_232_aux
namespace U77
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [Pow R ℕ] [OfNat R 2]
def blockValue (d i j l x w v y u z : R) : R :=
  -(d*(x*y*z+x*u^2+y*v^2+z*w^2+2*w*v*u)+
    (y*z+u^2)*i^2+(x*z+v^2)*j^2+(x*y+w^2)*l^2+
    2*((w*z+v*u)*i*j+(v*y+w*u)*i*l+(u*x+w*v)*j*l))
def form (a b c x y z u v w : R) :=
  blockValue (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u)
    (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w)
    (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w)
    (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w)
def cube (a b c x y z u v w : R) :=
  x*y*z-a*b*c+(a-u)*(b-v)*(c-w)+x*(a+u)^2+y*(b+v)^2+z*(c+w)^2+
    (x+y+z)*(a*u+b*v+c*w)
end U77
namespace U143
variable {k : Type*} [CommRing k]
abbrev Tail (k : Type*) := Fin 6 → k
def block (n : k) (b : Fin 3 → k) (T : Tail k) : Matrix (Fin 4) (Fin 4) k :=
  !![n,b 0,b 1,b 2; b 0,T 0,T 3,T 4; b 1,T 3,T 1,T 5; b 2,T 4,T 5,T 2]
def permTail (T : Tail k) : k :=
  T 0*T 1*T 2 + T 0*(T 5)^2 + T 1*(T 4)^2 + T 2*(T 3)^2 + 2*T 3*T 4*T 5
def cofForm (T : Tail k) (b : Fin 3 → k) : k :=
  (T 1*T 2+(T 5)^2)*(b 0)^2 + (T 0*T 2+(T 4)^2)*(b 1)^2 +
  (T 0*T 1+(T 3)^2)*(b 2)^2 + 2*(T 3*T 2+T 4*T 5)*b 0*b 1 +
  2*(T 4*T 1+T 3*T 5)*b 0*b 2 + 2*(T 5*T 0+T 3*T 4)*b 1*b 2
def derivative (T V : Tail k) : k :=
  (T 1*T 2+(T 5)^2)*V 0 + (T 0*T 2+(T 4)^2)*V 1 + (T 0*T 1+(T 3)^2)*V 2 +
  2*(T 3*T 2+T 4*T 5)*V 3 + 2*(T 4*T 1+T 3*T 5)*V 4 + 2*(T 5*T 0+T 3*T 4)*V 5
private def columns : List (Fin 4 → Fin 4) := [
    ![0,1,2,3],
    ![0,1,3,2],
    ![0,2,1,3],
    ![0,2,3,1],
    ![0,3,1,2],
    ![0,3,2,1],
    ![1,0,2,3],
    ![1,0,3,2],
    ![1,2,0,3],
    ![1,2,3,0],
    ![1,3,0,2],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,0,3,1],
    ![2,1,0,3],
    ![2,1,3,0],
    ![2,3,0,1],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,0,2,1],
    ![3,1,0,2],
    ![3,1,2,0],
    ![3,2,0,1],
    ![3,2,1,0]]
private theorem permutations_table :
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).image (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4)) =
    columns.toFinset := by decide
private theorem columns_nodup : columns.Nodup := by decide
theorem permanent_block (n : k) (b : Fin 3 → k) (T : Tail k) :
    (block n b T).permanent = n * permTail T + cofForm T b := by
  classical
  let term (p : Fin 4 → Fin 4) := ∏ i, block n b T (p i) i
  change (∑ σ : Equiv.Perm (Fin 4), term σ) = _
  have inj : Set.InjOn (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4))
      (Finset.univ : Finset (Equiv.Perm (Fin 4))) :=
    fun _ _ _ _ h => Equiv.ext (congrFun h)
  calc
    _ = ∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))).image
        (fun σ : Equiv.Perm (Fin 4) => (σ : Fin 4 → Fin 4)), term p :=
      (Finset.sum_image inj).symm
    _ = (columns.map term).sum := by
      rw [permutations_table]
      exact List.sum_toFinset _ columns_nodup
    _ = _ := by
      simp [columns, term, block, permTail, cofForm, Fin.prod_univ_four]
      ring
private theorem permTail_add (T V : Tail k) (t : k) :
    permTail (fun i => T i+t*V i) =
      permTail T+t*derivative T V+t^2*derivative V T+t^3*permTail V := by
  unfold permTail derivative
  ring
private theorem cofForm_add (T V : Tail k) (b : Fin 3 → k) (t : k) :
    cofForm (fun i => T i+t*V i) (fun i => t*b i) =
      t^2*(cofForm T b+t*(cofForm (fun i => T i+V i) b-cofForm T b-cofForm V b)+
      t^2*cofForm V b) := by
  unfold cofForm
  ring
section
variable {K : Type*} [Field K] [CharZero K]
private theorem first_coeffs (p l s m u v w d n h : K)
    (law : ∀ t : K, (d+t*n)*(p+t*l+t^2*s+t^3*m)+t^2*(u+t*v+t^2*w)=h) :
    d*p=h ∧ n*p+d*l=0 ∧ n*l+d*s+u=0 := by
  refine ⟨by simpa using law 0, ?_, ?_⟩
  · have hz : (12 : K)*(n*p+d*l)=0 := by
      linear_combination 8 * (law 1 - law (-1)) - (law 2 - law (-2))
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
  · have hz : (24 : K)*(n*l+d*s+u)=0 := by
      linear_combination 16*(law 1+law (-1)-2*law 0)-(law 2+law (-2)-2*law 0)
    exact (mul_eq_zero.mp hz).resolve_left (by norm_num)
theorem divided_cofactors (T V : Tail K) (b : Fin 3 → K) (r δ n : K)
    (hr : r ≠ 0) (hδ : δ ≠ 0)
    (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0)
    (law : ∀ t : K,
      (block (δ*r+t*n) (fun i => t*b i) (fun i => T i+t*V i)).permanent = 24*r^4) :
    (1+4*δ)*derivative T V=(δ^2+16*δ+72)*r^2*n ∧
    (1+4*δ)*(δ*r*derivative V T+cofForm T b)=-(δ^2+16*δ+72)*r^2*n^2 := by
  simp_rw [permanent_block, permTail_add, cofForm_add] at law
  obtain ⟨h₀,h₁,h₂⟩ := first_coeffs _ _ _ _ _ _ _ _ _ _ law
  have aux : r^2*(δ^2*derivative T V + 24*r^2*n)=0 := by
    linear_combination δ*r*h₁ - n*h₀
  have h := (mul_eq_zero.mp aux).resolve_left (pow_ne_zero 2 hr)
  have z : δ^2*((1+4*δ)*derivative T V-(δ^2+16*δ+72)*r^2*n)=0 := by
    linear_combination (1+4*δ)*h-r^2*n*tag
  have e := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 hδ))
  refine ⟨e, ?_⟩
  linear_combination (1+4*δ)*h₂ - n*e
end
end U143
namespace U75
open Matrix U143
variable {O : Type*} [CommRing O]
def total (T : Tail O) := T 0+T 1+T 2+2*(T 3+T 4+T 5)
def sumK (T : Tail O) := derivative T (fun _ => 1)
def lin (v : Fin 3 → O) := v 0+v 1+v 2
def dot (T : Tail O) (v : Fin 3 → O) :=
  v 0*(T 0+T 3+T 4)+v 1*(T 1+T 3+T 5)+v 2*(T 2+T 4+T 5)
def K (T : Tail O) : Tail O :=
  ![T 1*T 2+T 5^2,T 0*T 2+T 4^2,T 0*T 1+T 3^2,
    T 3*T 2+T 4*T 5,T 4*T 1+T 3*T 5,T 5*T 0+T 3*T 4]
def quad (T : Tail O) (v : Fin 3 → O) :=
  T 0*v 0^2+T 1*v 1^2+T 2*v 2^2+2*(T 3*v 0*v 1+T 4*v 0*v 2+T 5*v 1*v 2)
def L (a : O) (v : Fin 3 → O) (T : Tail O) := a+2*lin v+total T
def Q (a : O) (v : Fin 3 → O) (T : Tail O) :=
  a*total T+sumK T+lin v^2+2*total T*lin v-2*dot T v
def C (a : O) (v : Fin 3 → O) (T : Tail O) :=
  permTail T+a*sumK T+quad T v-2*lin v*dot T v+total T*lin v^2+2*dot (K T) v
def F (a : O) (v : Fin 3 → O) (T : Tail O) := a*permTail T+cofForm T v
set_option maxHeartbeats 1800000 in
theorem expand (a : O) (v : Fin 3 → O) (T : Tail O) (t : O) :
    (block (a+t) (fun i => v i+t) (fun i => T i+t)).permanent=
      24*t^4+6*L a v T*t^3+2*Q a v T*t^2+C a v T*t+F a v T := by
  rw [permanent_block]
  simp [L,Q,C,F,lin,sumK,derivative,total,quad,dot,K,cofForm,permTail]
  ring
variable [IsDomain O] [CharZero O]
private theorem coeff (l q c f s : O)
    (h : ∀ t,24*t^4+6*l*t^3+2*q*t^2+c*t+f=24*(t-s)^4) :
    l= -16*s ∧ q=72*s^2 ∧ c= -96*s^3 ∧ f=24*s^4 := by
  have e : l= -16*s := by
    apply mul_left_cancel₀ (show (36:O)≠0 by norm_num)
    linear_combination h 2-3*h 1-h (-1)+3*h 0
  refine ⟨e,?_,?_,by linear_combination h 0⟩
  · apply mul_left_cancel₀ (show (4:O)≠0 by norm_num)
    linear_combination h 1+h (-1)-2*h 0
  · apply mul_left_cancel₀ (show (2:O)≠0 by norm_num)
    linear_combination h 1-h (-1)-12*e
theorem equations (a : O) (v : Fin 3 → O) (T : Tail O) (s : O)
    (h : ∀ t,(Matrix.of fun i j => t+block a v T i j).permanent=24*(t-s)^4) :
    L a v T= -16*s ∧ Q a v T=72*s^2 ∧ C a v T= -96*s^3 ∧ F a v T=24*s^4 := by
  apply coeff
  intro t
  rw [← expand]
  have e : block (a+t) (fun i => v i+t) (fun i => T i+t)=Matrix.of fun i j => t+block a v T i j := by
    ext i j
    fin_cases i <;> fin_cases j <;> exact add_comm _ _
  rw [e,h]
end U75
section
namespace U68
def HasThreeSpace : Prop :=
  ∃ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ), Module.finrank ℂ L = 3 ∧
    (∀ t ∈ L, ∀ i j : Fin 4, t (i,j) = t (j,i)) ∧
    ∀ t ∈ L, Matrix.permanent (Matrix.of fun (i j : Fin 4) => (1 : ℂ) + t (i,j)) = 24
namespace IntegralReduction
abbrev FourMatrix (R : Type*) := Matrix (Fin 4) (Fin 4) R
def translated {R : Type*} [CommRing R] (M : FourMatrix R) (t : R) : R :=
  Matrix.permanent (Matrix.of fun i j => 1 + t * M i j)
def combine {R : Type*} [CommRing R] (A : Fin 3 → FourMatrix R) (c : Fin 3 → R) : FourMatrix R :=
  Matrix.of fun i j => ∑ t, c t * A t i j
def mapped {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (A : Fin 3 → FourMatrix R) :
    Fin 3 → FourMatrix S := fun t => (A t).map φ
end IntegralReduction
namespace ValuationChart
open scoped Matrix
def selected {n ι K : Type*} (A : Matrix n ι K) (p : n → ι) : Matrix n n K := A.submatrix id p
theorem normalize {n ι K Γ : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : Matrix n ι K) (full : ∃ b, (selected A b).det ≠ 0) :
    ∃ (p : n → ι), (selected A p).det ≠ 0 ∧
      ∃ C : Matrix n ι v.valuationSubring,
        (∀ i t, (C i t : K) = ((selected A p)⁻¹ * A) i t) ∧ selected C p = 1 := by
  classical
  obtain ⟨b, hb⟩ := full
  obtain ⟨p, _, largest⟩ := Finset.exists_max_image (Finset.univ : Finset (n → ι))
    (fun k => v (selected A k).det) ⟨b, Finset.mem_univ _⟩
  let M := selected A p
  have positive : 0 < v M.det := lt_of_lt_of_le (v.pos_iff.mpr hb) (largest b (Finset.mem_univ _))
  have nonzero : M.det ≠ 0 := v.pos_iff.mp positive
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr nonzero
  let D := M⁻¹ * A
  have ratio (i : n) (t : ι) :
      D i t = (selected A (Function.update p i t)).det / M.det := by
    apply (eq_div_iff nonzero).mpr
    have h := congrFun (M.det_smul_inv_mulVec_eq_cramer (fun j => A j t) unit) i
    change M.det * (M⁻¹ *ᵥ (fun j => A j t)) i = M.cramer (fun j => A j t) i at h
    have changed : M.updateCol i (fun j => A j t) = selected A (Function.update p i t) := by
      ext j k
      by_cases eq : k = i
      · subst k
        simp [selected, Matrix.updateCol]
      · simp [M, selected, Matrix.updateCol, Function.update, eq, Ne.symm eq]
    rw [Matrix.cramer_apply, changed] at h
    calc
      D i t * M.det = M.det * (M⁻¹ *ᵥ (fun j => A j t)) i := by rw [mul_comm]; rfl
      _ = _ := h
  have bounded (i : n) (t : ι) : D i t ∈ v.valuationSubring := by
    apply (v.mem_valuationSubring_iff _).mpr
    rw [ratio, v.map_div, div_le_one₀ positive]
    exact largest _ (Finset.mem_univ _)
  let C : Matrix n ι v.valuationSubring := Matrix.of fun i t => ⟨D i t, bounded i t⟩
  refine ⟨p, nonzero, C, fun _ _ => rfl, ?_⟩
  ext i j
  have eq := congrFun (congrFun (M.nonsing_inv_mul unit) i) j
  change D i (p j) = ((1 : Matrix n n v.valuationSubring) i j : K)
  have same : D i (p j) = (M⁻¹ * M) i j := rfl
  rw [same, eq, Matrix.one_apply, Matrix.one_apply]
  split <;> rfl
end ValuationChart
namespace DirectModel
open IntegralReduction
def flat {F : Type*} (A : Fin 3 → FourMatrix F) : Matrix (Fin 3) (Fin 4 × Fin 4) F :=
  Matrix.of fun t s => A t s.1 s.2
noncomputable def inclusion {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) :
    v.valuationSubring →+* K := v.valuationSubring.toSubring.subtype
def unflat {R : Type*} (C : Matrix (Fin 3) (Fin 4 × Fin 4) R) : Fin 3 → FourMatrix R :=
  fun t => Matrix.of fun i j => C t (i,j)
end DirectModel
end U68
namespace U71
abbrev Mat (k : Type*) := Matrix (Fin 4) (Fin 4) k
def combine {k : Type*} [CommRing k] (A : Fin 3 → Mat k) (z : Fin 3 → k) : Mat k :=
  Matrix.of fun i j => ∑ r, z r * A r i j
def shift {k : Type*} [CommRing k] (M : Mat k) (t s : k) : Mat k :=
  Matrix.of fun i j => t + s*M i j
end U71
namespace U70
open U71
def spokeMap {k : Type*} [Field k] (A : Fin 3 → Mat k) (i : Fin 4) :
    (Fin 3 → k) →ₗ[k] (Fin 3 → k) where
  toFun z j := combine A z i ((Equiv.swap 0 i) j.succ)
  map_add' x y := by ext j; simp [combine,add_mul,Finset.sum_add_distrib]
  map_smul' t x := by ext j; simp [combine,Finset.mul_sum,mul_assoc]
end U70
namespace U22
open U71
open U70 (spokeMap)
variable {k : Type*} [Field k]
private theorem fourth_diff {k : Type*} [CommRing k] (M : Mat k) :
    (shift M 1 2).permanent - 4*(shift M 1 1).permanent + 6*(shift M 1 0).permanent -
    4*(shift M 1 (-1)).permanent + (shift M 1 (-2)).permanent = 24*M.permanent := by
  classical
  simp only [Matrix.permanent, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Fin.prod_univ_four,shift]
  ring
private theorem homogeneous_level {k : Type*} [Field k] [CharZero k] (A : Fin 3 → Mat k)
    (level : ∀ z, (shift (combine A z) 1 1).permanent=24) (z : Fin 3 → k) (t : k) :
    (shift (combine A z) t 1).permanent = 24*t^4 := by
  have line (s : k) : (shift (combine A z) 1 s).permanent = 24 := by
    convert level (fun r => s*z r) using 2
    ext i j
    simp [shift,combine,Finset.mul_sum,mul_assoc]
  by_cases ht : t=0
  · subst t
    have h := fourth_diff (combine A z)
    rw [line,line,line,line,line] at h
    have nz : (24 : k) ≠ 0 := by norm_num
    have hzero : (combine A z).permanent=0 := by
      apply (mul_eq_zero.mp _).resolve_left nz
      linear_combination -h
    have eq : shift (combine A z) 0 1 = combine A z := by ext i j; simp [shift]
    rw [eq,hzero]
    norm_num
  · have eq : shift (combine A z) t 1=t • shift (combine A z) 1 t⁻¹ := by
      ext i j
      simp [shift,mul_add,ht]
    rw [eq]
    calc
      _ = t^4*(shift (combine A z) 1 t⁻¹).permanent := by
        simp [Matrix.permanent,Finset.prod_mul_distrib,Finset.mul_sum]
      _ = _ := by rw [line]; ring
open U143 U75

private theorem eliminate {k : Type*} [Field k] [CharZero k] (m s : k) (D : Tail k)
    (h : ∀ t,(Matrix.of fun i j => t+block (m-s) 0 D i j).permanent=24*(t-s)^4) :
    m^4+12*s*m^3+30*s^2*m^2-4*s^3*m-15*s^4=0 := by
  obtain ⟨a,b,c,d⟩:=equations _ _ _ _ h
  simp [L,Q,C,F,lin,dot,quad,cofForm] at a b c d
  linear_combination (m-s)^3*a-(m-s)^2*b+(m-s)*c-d

theorem first_row_law {k : Type*} [Field k] [CharZero k] (M : Mat k) (s : k)
    (symmetric : ∀ i j,M i j=M j i)
    (h1 : M 0 1=s) (h2 : M 0 2=s) (h3 : M 0 3=s)
    (level : ∀ t,(shift M t 1).permanent=24*t^4) :
    (M 0 0)^4+12*s*(M 0 0)^3+30*s^2*(M 0 0)^2-4*s^3*M 0 0-15*s^4=0 := by
  apply eliminate _ _ ![M 1 1-s,M 2 2-s,M 3 3-s,M 1 2-s,M 1 3-s,M 2 3-s]
  intro t
  refine Eq.trans (congrArg Matrix.permanent ?_) (level (t-s))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shift,block,h1,h2,h3,symmetric 1 0,symmetric 2 0,symmetric 3 0,
      symmetric 2 1,symmetric 3 1,symmetric 3 2] <;> ring
theorem physical_row_law {k : Type*} [Field k] [CharZero k] (A : Fin 3 → Mat k)
    (sym : ∀ t i j, A t i j = A t j i)
    (level : ∀ z, (shift (combine A z) 1 1).permanent = 24)
    (i : Fin 4) (z : Fin 3 → k) (s : k) (equal : spokeMap A i z = fun _ => s) :
    (combine A z i i)^4 + 12*s*(combine A z i i)^3 + 30*s^2*(combine A z i i)^2 - 4*s^3*combine A z i i - 15*s^4 = 0 := by
  let σ := Equiv.swap 0 i
  let M := combine A z
  have hi : σ 0 = i := Equiv.swap_apply_left 0 i
  have symmetric : ∀ j l, M j l = M l j := by
    intro j l
    change (∑ t, z t * A t j l) = ∑ t, z t * A t l j
    simp only [fun t => sym t j l]
  have spokes (j : Fin 3) : M (σ 0) (σ j.succ) = s := by
    rw [hi]
    exact congrFun equal j
  have perm (t : k) : (shift (M.submatrix σ σ) t 1).permanent = 24 * t^4 := by
    change (((shift M t 1).submatrix σ id).submatrix id σ).permanent = _
    rw [Matrix.permanent_permute_rows, Matrix.permanent_permute_cols]
    exact homogeneous_level A level z t
  have h := first_row_law (M.submatrix σ σ) s (fun j l => symmetric (σ j) (σ l))
    (spokes 0) (spokes 1) (spokes 2) perm
  simpa only [Matrix.submatrix_apply, hi] using h
end U22
namespace U115
open Matrix
def flag {R : Type*} [CommRing R] (d : R) : Matrix (Fin 3) (Fin 4) R :=
  !![0,1,-1,0; 0,1,0,-1; 1,-d,0,0]
def Matches {R : Type*} [CommRing R] (d : R) (x : Fin 4 → R) : Prop :=
  x 1 = x 2 ∧ x 1 = x 3 ∧ x 0 = d*x 1
private theorem equations {R : Type*} [CommRing R] (d : R) (x : Fin 4 → R) :
    (flag d) *ᵥ x = 0 ↔ Matches d x := by
  constructor
  · intro h
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 2
    simp [flag, mulVec,dotProduct,Fin.sum_univ_four] at a b c
    exact ⟨by linear_combination a,by linear_combination b,by linear_combination c⟩
  · rintro ⟨a,b,c⟩
    ext i
    fin_cases i <;> simp [flag,mulVec,dotProduct,Fin.sum_univ_four,a,b,c] <;> grind
theorem det_test {k : Type*} [Field k] (B : Matrix (Fin 4) (Fin 3) k) (d : k) :
    (∃ x ≠ 0, Matches d (B *ᵥ x)) ↔ (flag d * B).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  simp only [← equations, mulVec_mulVec]
end U115
namespace U112
open Matrix U115
open U68
open IntegralReduction ValuationChart DirectModel
def rowBlock {R : Type*} (A : Fin 3 → FourMatrix R) (i : Fin 4) :
    Matrix (Fin 4) (Fin 3) R := fun j t => A t i (Equiv.swap 0 i j)
def ProjectiveMark {K : Type*} [Field K] (A : Fin 3 → FourMatrix K) (i : Fin 4) (d : K) :=
  ∃ x ≠ 0, Matches d (rowBlock A i *ᵥ x)
private theorem basis_for_values {O K : Type*} [CommRing O] [Field K] (j : O →+* K)
    (A : Fin 3 → FourMatrix K) (C : Matrix (Fin 3) (Fin 4 × Fin 4) O)
    (M : Matrix (Fin 3) (Fin 3) K)
    (entries : ∀ r t, j (C r t) = (M*flat A) r t) (z : Fin 3 → K) :
    combine (mapped j (unflat C)) z = combine A (fun t => ∑ r, z r*M r t) := by
  ext i l
  change (∑ t, z t*j (C t (i,l)))=∑ h, (∑ t, z t*M t h)*A h i l
  simp only [entries,Matrix.mul_apply,flat,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm
theorem integral_marked {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) (A : Fin 3 → FourMatrix K) (sym : ∀ t i j, A t i j=A t j i)
    (law : ∀ z, translated (combine A z) 1=24) (full : ∃ b, (selected (flat A) b).det≠0) :
    ∃ B : Fin 3 → FourMatrix v.valuationSubring, (∀ t i j, B t i j=B t j i) ∧
      (∀ z, translated (combine (mapped (inclusion v) B) z) 1=24) ∧
      (∃ b : Fin 3 → Fin 4 × Fin 4, ∀ i j, B i (b j).1 (b j).2=if i=j then 1 else 0) ∧
      ∀ i d, ProjectiveMark A i d → ProjectiveMark (mapped (inclusion v) B) i d := by
  classical
  obtain ⟨b, _, C, eq, pivot⟩ := normalize v (flat A) full
  let M := (selected (flat A) b)⁻¹
  have entries (i t) : inclusion v (C i t) = (M*flat A) i t := eq i t
  refine ⟨unflat C,?_,?_,⟨b,?_⟩,?_⟩
  · intro t i j
    apply Subtype.val_injective
    change inclusion v (C t (i,j))=inclusion v (C t (j,i))
    rw [entries,entries]
    simp only [Matrix.mul_apply,flat,Matrix.of_apply,Finset.mul_sum,mul_assoc]
    exact Finset.sum_congr rfl fun r _ => congrArg (fun x => M t r*x) (sym r i j)
  · intro z
    rw [basis_for_values _ A C M entries z]
    exact law _
  · intro i j
    exact (congrFun (congrFun pivot i) j).trans Matrix.one_apply
  · intro i d marked
    have transform : rowBlock (mapped (inclusion v) (unflat C)) i = rowBlock A i * M.transpose := by
      ext l t
      change inclusion v (C t (i,Equiv.swap 0 i l)) = _
      rw [entries]
      simp [Matrix.mul_apply,flat,rowBlock,mul_comm]
    apply (det_test _ _).mpr
    rw [transform, ←Matrix.mul_assoc, Matrix.det_mul, (det_test _ _).mp marked, zero_mul]
end U112
namespace U114
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev K := ZMod 7
noncomputable def tagPoly (R : Type*) [CommRing R] : R[X] :=
  X^4 + 12*X^3 + 30*X^2 - 4*X - 15
private theorem monic_tag (R : Type*) [CommRing R] [Nontrivial R] : (tagPoly R).Monic := by
  unfold tagPoly
  monicity!
private theorem irreducible_seven : Irreducible (tagPoly (ZMod 7)) := by
  have deg : (tagPoly K).natDegree = 4 := by unfold tagPoly; compute_degree!
  have ne : tagPoly K ≠ 1 := by intro h; simp [h] at deg
  apply ((monic_tag K).irreducible_iff_lt_natDegree_lt ne).2
  intro q mq dq dvd
  rw [deg, Finset.mem_Ioc] at dq
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with d₁ | d₂
  · rw [mq.eq_X_add_C d₁] at dvd
    obtain ⟨v,hv⟩ := dvd
    let u := -q.coeff 0
    have root := congrArg (eval u) hv
    have impossible : ∀ y : ZMod 7, y^4 + 12*y^3 + 30*y^2 - 4*y - 15 ≠ 0 := by decide
    exact impossible u (by simpa [tagPoly,u] using root)
  · let b := q.coeff 1
    let c := q.coeff 0
    have form : q = X^2 + C b*X + C c := by
      have h := q.as_sum_range_C_mul_X_pow
      have top : q.coeff 2=1 := d₂ ▸ mq.coeff_natDegree
      rw [d₂] at h
      simp [Finset.sum_range_succ,top,b,c] at h ⊢
      linear_combination h
    let r := -b^3 + 2*b*c + 12*(b^2-c) - 30*b - 4
    let t := -b^2*c + c^2 + 12*b*c - 30*c - 15
    let v : K[X] := X^2+(12-C b)*X+(30+(C b)^2-12*C b-C c)
    have rem_eq : C r * X + C t = tagPoly K - q*v := by
      rw [form]
      simp [tagPoly,r,t,v,map_ofNat] <;> ring
    have dr : q ∣ C r*X+C t := rem_eq ▸ dvd_sub dvd (dvd_mul_right _ _)
    have zero : C r*X+C t = 0 := by
      by_contra hn
      have low := natDegree_le_of_dvd dr hn
      have high : (C r*X+C t).natDegree ≤ 1 := natDegree_linear_le
      omega
    have coefficients (u w : K) (h : C u*X+C w=0) : u=0 ∧ w=0 := by
      constructor
      · simpa using congrArg (fun p : K[X] => p.coeff 1) h
      · simpa using congrArg (fun p : K[X] => p.coeff 0) h
    have impossible : ∀ b c : ZMod 7,
      ¬ (-b^3+2*b*c+12*(b^2-c)-30*b-4=0 ∧ -b^2*c+c^2+12*b*c-30*c-15=0) := by decide
    exact impossible b c (coefficients r t zero)
theorem tag_irreducible : Irreducible (tagPoly ℤ) := by
  apply (monic_tag ℤ).irreducible_of_irreducible_map (Int.castRingHom (ZMod 7))
  simpa [tagPoly] using irreducible_seven
theorem tag_minpoly {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
    (d : O) (root : d^4+12*d^3+30*d^2-4*d-15=0) :
    minpoly ℤ d = tagPoly ℤ := by
  have van : (tagPoly ℤ).aeval d = 0 := by simpa [tagPoly, map_ofNat] using root
  have hi : IsIntegral ℤ d := ⟨_,monic_tag ℤ,van⟩
  obtain ⟨v,h⟩ := minpoly.isIntegrallyClosed_dvd hi van
  have unit := (tag_irreducible.isUnit_or_isUnit h).resolve_left (minpoly.not_isUnit ℤ d)
  apply eq_of_monic_of_associated (minpoly.monic hi) (monic_tag ℤ)
  rw [h]
  simpa only [mul_one] using
    (Associated.refl (minpoly ℤ d)).mul_mul (associated_one_iff_isUnit.mpr unit).symm
end U114
namespace U116
open Algebra Polynomial AdjoinRoot U114
theorem exists_valuation_at_root {F k : Type*} [Field F] [CharZero F] [Field k]
    (d : F) (hd : IsIntegral ℤ d) (y : k)
    (hy : (minpoly ℤ d).eval₂ (Int.castRingHom k) y = 0) (p : ℕ) [CharP k p] :
    ∃ V : ValuationSubring F, V.valuation (p : F) < 1 ∧ d ∈ V ∧
      (y = 0 → V.valuation d < 1) := by
  classical
  let A := Algebra.adjoin ℤ ({d} : Set F)
  let e := minpoly.equivAdjoin hd
  let δ : A := ⟨d, Algebra.subset_adjoin (Set.mem_singleton d)⟩
  have gen : e (AdjoinRoot.root (minpoly ℤ d)) = δ := by
    change Minpoly.toAdjoin ℤ d (AdjoinRoot.root _) = _
    simp [Minpoly.toAdjoin,δ]
  let f : A →+* k := (AdjoinRoot.lift (Int.castRingHom k) y hy).comp e.symm.toRingHom
  have image : f δ = y := by rw [←gen]; simp [f]
  let I : Ideal A.toSubring := RingHom.ker f
  have prime : I.IsPrime := RingHom.ker_isPrime f
  obtain ⟨V,inc,small⟩ := I.image_subset_nonunits_valuationSubring prime.ne_top
  have below (a : A) (ha : f a = 0) : V.valuation (a : F) < 1 :=
    V.mem_nonunits_iff.mp (small ⟨a,ha,rfl⟩)
  have hp : V.valuation ((p : A) : F) < 1 :=
    below p ((map_natCast f p).trans (CharP.cast_eq_zero k p))
  exact ⟨V,by simpa using hp,inc δ.property,fun h => below δ (image.trans h)⟩
theorem uniform_three {F : Type*} [Field F] [CharZero F] (d : F)
    (root : d^4+12*d^3+30*d^2-4*d-15=0) :
    ∃ V : ValuationSubring F, CharP (IsLocalRing.ResidueField V) 3 ∧
      ∃ a : V, (a : F)=d ∧ IsLocalRing.residue V a=0 := by
  let f := tagPoly ℤ
  have integral : IsIntegral ℤ d := by
    refine ⟨f,?_,?_⟩
    · dsimp [f,tagPoly]; monicity!
    · simpa [f,tagPoly,map_ofNat] using root
  have vanish : (minpoly ℤ d).eval₂ (Int.castRingHom (ZMod 3)) 0=0 := by
    rw [tag_minpoly d root]
    simp [tagPoly,map_ofNat]
    decide
  obtain ⟨V,hp,mem,zero⟩ := exists_valuation_at_root d integral 0 vanish 3
  have small (a : V) (lt : V.valuation (a:F)<1) : IsLocalRing.residue V a=0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr (V.coe_mem_nonunits_iff.mp (V.mem_nonunits_iff.mpr lt))
  have three : IsLocalRing.residue V (3:V)=0 := small 3 hp
  have cp := (CharP.charP_iff_prime_eq_zero (R:=IsLocalRing.ResidueField V) (by decide : Nat.Prime 3)).mpr
    (show (3:IsLocalRing.ResidueField V)=0 by simpa only [map_ofNat,Nat.cast_ofNat] using three)
  exact ⟨V,cp,⟨d,mem⟩,rfl,small _ (zero rfl)⟩
end U116
namespace U72
open Matrix Polynomial U114
open U112 U115
open U68 IntegralReduction
open U70 (spokeMap)
abbrev Tag {F:Type*} [CommRing F] (d:F) := d^4+12*d^3+30*d^2-4*d-15=0
private theorem row_values {F:Type*} [Field F] (A:Fin 3 → FourMatrix F) (i:Fin 4) (z:Fin 3 → F) :
    rowBlock A i *ᵥ z=Fin.cons (combine A z i i) (spokeMap A i z) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · simp [rowBlock,mulVec,dotProduct,combine,Fin.cons_zero,mul_comm]
  · simp [rowBlock,mulVec,dotProduct,combine,spokeMap,U71.combine,
      Fin.cons_succ,mul_comm]
theorem four_tags {F:Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (A:Fin 3 → FourMatrix F) (sym:∀ t i j,A t i j=A t j i)
    (law:∀ z,translated (combine A z) 1=24) :
    ∃ d:Fin 4 → F, (∀ i,Tag (d i)) ∧ ∀ i,ProjectiveMark A i (d i) := by
  classical
  have anyRoot : ∃ x:F, Tag x := by
    have deg : (tagPoly F).degree=4 := by unfold tagPoly; compute_degree!
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (tagPoly F) (by rw [deg]; decide)
    exact ⟨x,by simpa [Tag,IsRoot,tagPoly,map_ofNat] using hx⟩
  obtain ⟨defaultTag,defaultRoot⟩ := anyRoot
  have each (i:Fin 4) : ∃ d:F,Tag d ∧ ProjectiveMark A i d := by
    have rowlaw := U22.physical_row_law A sym law i
    by_cases good : Function.Injective (spokeMap A i)
    · obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f:=spokeMap A i) rfl).mp good (fun _ => (1:F))
      let d := combine A x i i
      have rt : Tag d := by
        simpa [Tag,d,combine,U71.combine] using rowlaw x 1 hx
      have nz : x≠0 := by
        intro z
        rw [z,map_zero] at hx
        exact zero_ne_one (congrFun hx 0)
      refine ⟨d,rt,x,nz,?_⟩
      rw [row_values,hx]
      exact ⟨rfl,rfl,(mul_one _).symm⟩
    · have nk : (spokeMap A i).ker≠⊥ := fun h => good (LinearMap.ker_eq_bot.mp h)
      obtain ⟨x,hx,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nk
      have zero : spokeMap A i x=0 := hx
      have diag : combine A x i i=0 := by
        simpa [combine,U71.combine] using rowlaw x 0 zero
      refine ⟨defaultTag,defaultRoot,x,nz,?_⟩
      rw [row_values,diag,zero]
      exact ⟨rfl,rfl,(mul_zero _).symm⟩
  choose d root mark using each
  exact ⟨d,root,mark⟩
end U72
namespace U194
variable {R : Type*} [CommRing R] [IsLocalRing R]
variable [CharP (IsLocalRing.ResidueField R) 3]
def tagPolynomial (x : R) : R := x^4 + 12*x^3 + 30*x^2 - 4*x - 15
theorem unique_tag {x y : R} (hx : IsLocalRing.residue R x = 0)
    (hy : IsLocalRing.residue R y = 0)
    (fx : tagPolynomial x = 0) (fy : tagPolynomial y = 0) : x = y := by
  let b := x^3 + x^2*y + x*y^2 + y^3 + 12*(x^2+x*y+y^2) + 30*(x+y) - 4
  have factor : (x-y)*b = 0 := by
    dsimp [b]
    unfold tagPolynomial at fx fy
    linear_combination fx - fy
  have value : IsLocalRing.residue R b = -(4 : IsLocalRing.ResidueField R) := by
    dsimp [b]
    rw [map_sub]
    simp only [map_add, map_mul, map_pow, map_ofNat, hx, hy]
    ring
  have unit : IsUnit b := by
    by_contra hn
    have zero : IsLocalRing.residue R b = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hn
    rw [value] at zero
    have three : (3 : IsLocalRing.ResidueField R) = 0 := CharP.cast_eq_zero _ 3
    exact one_ne_zero (α := IsLocalRing.ResidueField R) (by linear_combination -zero - three)
  exact sub_eq_zero.mp ((unit.mul_left_inj).mp (show (x-y)*b = 0*b by simpa using factor))
end U194
namespace U24
open Polynomial U114
private theorem separable_quartic (F : Type*) [Field F] [CharZero F] : (tagPoly F).Separable := by
  have deriv : derivative (tagPoly F) = 4*X^3+36*X^2+60*X-4 := by
    simp [tagPoly,derivative_pow,map_ofNat] <;> ring
  let k : F[X] := C ((576 : F)⁻¹)
  have inv : k*576 = 1 := by
    change C ((576 : F)⁻¹) * 576 = 1
    have h : ((576:F)⁻¹)*576=1 := by norm_num
    simpa only [map_mul,map_ofNat,map_one] using congrArg (C : F →+* F[X]) h
  rw [separable_def',deriv]
  refine ⟨k*(-4*X^2-32*X-36),k*(X^3+11*X^2+21*X-9),?_⟩
  unfold tagPoly
  linear_combination inv
theorem choose_root {F : Type*} [Field F] [CharZero F] [IsAlgClosed F] (d : Fin 4 → F)
    (ht : ∀ i, (tagPoly F).IsRoot (d i)) :
    ∃ r : F, (tagPoly F).IsRoot r ∧ ∀ i j, d i=r → d j=r → i=j := by
  classical
  let f := tagPoly F
  let rs := f.roots.toFinset
  have degree : f.natDegree=4 := by dsimp [f,tagPoly]; compute_degree!
  have nonzero : f≠0 := fun h => by simp [h] at degree
  have mem (r : F) : r∈rs ↔ f.IsRoot r := by
    simp [rs,mem_roots nonzero]
  have card : rs.card=4 := by
    rw [show rs=f.roots.toFinset from rfl,Multiset.toFinset_card_of_nodup
      (nodup_roots (separable_quartic F)),←(IsAlgClosed.splits f).natDegree_eq_card_roots,degree]
  by_cases missing : ∃ r∈rs, ∀ i, d i≠r
  · obtain ⟨r,hr,hm⟩ := missing
    exact ⟨r,(mem r).mp hr, fun i _ hi _ => (hm i hi).elim⟩
  push Not at missing
  have eq : Finset.univ.image d=rs := by
    ext r
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => hi ▸ (mem _).mpr (ht i), missing r⟩
  have sameCard : (Finset.univ.image d).card=(Finset.univ : Finset (Fin 4)).card := by
    rw [eq,card]; decide
  have inj := Finset.card_image_iff.mp sameCard
  exact ⟨d 0,ht 0, fun i j hi hj => inj (Finset.mem_univ i) (Finset.mem_univ j) (hi.trans hj.symm)⟩
end U24
namespace U23
open Matrix Polynomial U68 IntegralReduction ValuationChart DirectModel
open U114 U112
open U72 U116
private theorem residue_type {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    (ρ : O →+* k) (x : O) (h : Tag x) : ρ x=0 ∨ ρ x=1 := by
  have red : (ρ x)^4+12*(ρ x)^3+30*(ρ x)^2-4*ρ x-15=0 := by
    simpa [Tag,map_ofNat] using congrArg ρ h
  have fac : ρ x*(ρ x-1)^3=0 := by
    linear_combination red - (5*(ρ x)^3+9*(ρ x)^2-ρ x-5)*CharP.cast_eq_zero k 3
  rcases mul_eq_zero.mp fac with z|z
  · exact Or.inl z
  · right
    apply sub_eq_zero.mp
    by_contra hn
    exact pow_ne_zero 3 hn z
theorem chosen_model {F : Type*} [Field F] [CharZero F] [IsAlgClosed F]
    (A : Fin 3 → FourMatrix F) (sym : ∀ r i j, A r i j=A r j i)
    (law : ∀ z, translated (combine A z) 1=24) (full : ∃ b, (selected (flat A) b).det≠0) :
    ∃ V : ValuationSubring F, let O := V.valuation.valuationSubring
      CharP (IsLocalRing.ResidueField O) 3 ∧
      ∃ (u : Fin 4 → O) (B : Fin 3 → FourMatrix O),
        (∀ r i j,B r i j=B r j i) ∧
        (∀ z,translated (combine (mapped (inclusion V.valuation) B) z) 1=24) ∧
        (∃ b : Fin 3 → Fin 4 × Fin 4,∀ i j,B i (b j).1 (b j).2=if i=j then 1 else 0) ∧
        (∀ i, Tag (u i) ∧ ProjectiveMark (mapped (inclusion V.valuation) B) i (u i : F)) ∧
        (∀ i, IsLocalRing.residue O (u i)=0 ∨ IsLocalRing.residue O (u i)=1) ∧
        (∀ i j, IsLocalRing.residue O (u i)=0 → IsLocalRing.residue O (u j)=0 → i=j) := by
  obtain ⟨d,hd,marks⟩ := four_tags A sym law
  have hh (j) : (tagPoly F).IsRoot (d j) := by simpa [IsRoot,tagPoly,Tag,map_ofNat] using hd j
  obtain ⟨r,hr,unique⟩ := U24.choose_root d hh
  have rt : Tag r := by simpa [IsRoot,tagPoly,Tag,map_ofNat] using hr
  obtain ⟨V,cp,y,yr,y0⟩ := uniform_three r rt
  let O := V.valuation.valuationSubring
  let selectedAt (S : ValuationSubring F) : Prop :=
    CharP (IsLocalRing.ResidueField S) 3 ∧ ∃ z:S, (z:F)=r ∧ IsLocalRing.residue S z=0
  have atO : selectedAt O := (congrArg selectedAt V.valuationSubring_valuation).mpr ⟨cp,y,yr,y0⟩
  obtain ⟨cp',z,hz,z0⟩ := atO
  letI : CharP (IsLocalRing.ResidueField O) 3 := cp'
  have liftRoot (x:F) (hx:Tag x) : ∃ a:O,(a:F)=x := by
    have h : IsIntegral ℤ x := by
      refine ⟨tagPoly ℤ,?_,?_⟩
      · unfold tagPoly; monicity!
      · simpa [tagPoly,map_ofNat,Tag] using hx
    exact IsIntegrallyClosedIn.algebraMap_eq_of_integral (h.tower_top (A:=O))
  choose u hu using fun i => liftRoot (d i) (hd i)
  have tag (a:O) {x:F} (e:(a:F)=x) (h:Tag x) : Tag a := by
    apply Subtype.val_injective
    change Tag (a:F)
    rw [e]; exact h
  obtain ⟨B,sy,lv,pivot,keep⟩ := integral_marked V.valuation A sym law full
  refine ⟨V,cp',u,B,sy,lv,pivot,?_,fun i => residue_type _ _ (tag _ (hu i) (hd i)),?_⟩
  · intro i
    refine ⟨tag _ (hu i) (hd i),?_⟩
    rw [hu]; exact keep i _ (marks i)
  · have same (i) (hi : IsLocalRing.residue O (u i)=0) : d i=r := by
      have h := U194.unique_tag hi z0 (tag _ (hu i) (hd i)) (tag _ hz rt)
      exact (hu i).symm.trans ((congrArg (fun a:O => (a:F)) h).trans hz)
    exact fun i j hi hj => unique i j (same i hi) (same j hj)
end U23
namespace U27
open Matrix U68 IntegralReduction ValuationChart DirectModel
open U112 U72
private theorem independent_minor {ι F : Type*} [Fintype ι] [Field F]
    (M : Matrix (Fin 3) ι F) (indep : LinearIndependent F M.row) :
    ∃ p : Fin 3 → ι, (selected M p).det ≠ 0 := by
  classical
  have full : Submodule.span F (Set.range M.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← M.rank_eq_finrank_span_cols, indep.rank_matrix]
    simp
  obtain ⟨κ,g,ginj,sp,lin⟩ := exists_linearIndependent' F M.col
  let : Fintype κ := Fintype.ofInjective g ginj
  let b : Module.Basis κ F (Fin 3 → F) := Module.Basis.mk lin (by rw [sp,full])
  have card : Fintype.card κ=3 := by simpa using (Module.finrank_eq_card_basis b).symm
  let e := (Fintype.equivFinOfCardEq card).symm
  refine ⟨g ∘ e,?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  exact lin.comp e e.injective
def LocalModel : Prop :=
  ∃ V : ValuationSubring ℂ, let O := V.valuation.valuationSubring
    CharP (IsLocalRing.ResidueField O) 3 ∧
    ∃ (u : Fin 4 → O) (B : Fin 3 → FourMatrix O),
      (∀ r i j,B r i j=B r j i) ∧
      (∀ z,translated (combine (mapped (inclusion V.valuation) B) z) 1=24) ∧
      (∃ b : Fin 3 → Fin 4 × Fin 4, ∀ i j,B i (b j).1 (b j).2=if i=j then 1 else 0) ∧
      (∀ i, Tag (u i) ∧ ProjectiveMark (mapped (inclusion V.valuation) B) i (u i : ℂ)) ∧
      (∀ i, IsLocalRing.residue O (u i)=0 ∨ IsLocalRing.residue O (u i)=1) ∧
      (∀ i j, IsLocalRing.residue O (u i)=0 → IsLocalRing.residue O (u j)=0 → i=j)
theorem of_complex (space : HasThreeSpace) : LocalModel := by
  classical
  obtain ⟨L,dim,sym,lev⟩ := space
  let b := Module.finBasisOfFinrankEq ℂ L dim
  let A : Fin 3 → FourMatrix ℂ := fun j s t => (b j : Fin 4 × Fin 4 → ℂ) (s,t)
  have indep : LinearIndependent ℂ (flat A).row :=
    b.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have full := independent_minor (flat A) indep
  apply U23.chosen_model A
    (fun j s t => sym _ (b j).property s t) _ full
  intro z
  let v : L := ∑ t, z t • b t
  have eval (s t) : (v : Fin 4 × Fin 4 → ℂ) (s,t)=combine A z s t := by
    simp [v,combine,A,Finset.sum_apply,Pi.smul_apply]
  have h := lev _ v.property
  simpa only [translated,Matrix.of_apply,one_mul,eval] using h
end U27
end
namespace U143
open U68.IntegralReduction
variable {K : Type*} [Field K] [CharZero K]
def tailOf (M : FourMatrix K) : Tail K :=
  ![M 1 1, M 2 2, M 3 3, M 1 2, M 1 3, M 2 3]
def spokesOf (M : FourMatrix K) : Fin 3 → K := ![M 0 1, M 0 2, M 0 3]
end U143
namespace U141
open Matrix U68.IntegralReduction
open U143
private theorem trace_from_line {F : Type*} [Field F] [CharZero F]
    (d : F) (b : Fin 3 → F) (T : Tail F) (law : ∀ t : F,
      (block (1+t*d) (fun j => 1+t*b j) (fun j => 1+t*T j)).permanent=24) :
    d+2*(b 0+b 1+b 2)+T 0+T 1+T 2+2*(T 3+T 4+T 5)=0 := by
  have one := law 1
  have neg := law (-1)
  have two := law 2
  have negtwo := law (-2)
  simp only [permanent_block,permTail,cofForm] at one neg two negtwo
  have eq : (72:F)*(d+2*(b 0+b 1+b 2)+T 0+T 1+T 2+2*(T 3+T 4+T 5))=0 := by
    linear_combination 8*(one-neg)-(two-negtwo)
  exact (mul_eq_zero.mp eq).resolve_left (by norm_num)
theorem integral_trace {O F : Type*} [CommRing O] [Field F] [CharZero F]
    (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z, translated (combine (mapped f A) z) 1=24)
    (z : Fin 3 → O) :
    let M := combine A z
    M 0 0+2*(M 0 1+M 0 2+M 0 3)+M 1 1+M 2 2+M 3 3+2*(M 1 2+M 1 3+M 2 3)=0 := by
  let M := combine A z
  have sym (i j : Fin 4) : M i j=M j i := by simp [M,combine,fun q => sy q i j]
  let N := M.map f
  have syN (i j : Fin 4) : N i j=N j i := congrArg f (sym i j)
  have law (t : F) : (block (1+t*N 0 0) (fun j => 1+t*spokesOf N j)
      (fun j => 1+t*tailOf N j)).permanent=24 := by
    have scale (i j : Fin 4) : combine (mapped f A) (fun k => t*f (z k)) i j=t*N i j := by
      simp [N,M,mapped,combine,Finset.mul_sum,mul_assoc]
    have eq : block (1+t*N 0 0) (fun j => 1+t*spokesOf N j) (fun j => 1+t*tailOf N j)=
        Matrix.of (fun i j => 1+1*combine (mapped f A) (fun k => t*f (z k)) i j) := by
      ext i j
      simp only [Matrix.of_apply,scale,one_mul]
      fin_cases i <;> fin_cases j <;> simp [block,spokesOf,tailOf,syN 1 0,syN 2 0,syN 3 0,
        syN 2 1,syN 3 1,syN 3 2]
    rw [eq]
    exact lv _
  have sum := trace_from_line _ _ _ law
  have h : M 0 0+2*(M 0 1+M 0 2+M 0 3)+M 1 1+M 2 2+M 3 3+2*(M 1 2+M 1 3+M 2 3)=0 := by
    apply inj
    simpa [N,spokesOf,tailOf,map_ofNat] using sum
  exact h
theorem residue_trace {O F k : Type*} [CommRing O] [Field F] [CharZero F] [Field k]
    (f : O →+* F) (inj : Function.Injective f) (g : O →+* k) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z, translated (combine (mapped f A) z) 1=24)
    (z : Fin 3 → O) (d : k) (b : Fin 3 → k) (T : Tail k)
    (red : (combine A z).map g=block d b T) :
    d+2*(b 0+b 1+b 2)+T 0+T 1+T 2+2*(T 3+T 4+T 5)=0 := by
  let M := combine A z
  have h := integral_trace f inj A sy lv z
  have mapped_sum := congrArg g h
  have e (i j : Fin 4) : g (combine A z i j)=block d b T i j := congrFun (congrFun red i) j
  simpa [e,map_ofNat,block] using mapped_sum
end U141
namespace U146
open Matrix IsLocalRing U68.IntegralReduction
private theorem map_per {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K) (M : FourMatrix R) :
    φ M.permanent=(M.map φ).permanent := by simp [Matrix.permanent]
theorem reduced_level {O F : Type*} [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) 3] [Field F] [CharZero F]
    (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (law : ∀ z,translated (combine (mapped f A) z) 1=24)
    (s : ResidueField O) (z : Fin 3 → ResidueField O) :
    (Matrix.of fun i j => s+combine (mapped (residue O) A) z i j).permanent=0 := by
  classical
  let g := residue O
  obtain ⟨t,ht⟩ := IsLocalRing.residue_surjective s
  obtain ⟨n,hn,ng⟩ : ∃ n : O,f n≠0 ∧ g n=s := by
    by_cases zero : t=0
    · refine ⟨3,by rw [map_ofNat]; norm_num,?_⟩
      rw [map_ofNat,show (3 : ResidueField O)=0 by reduce_mod_char!]
      simpa [zero] using ht
    · exact ⟨t,fun h => zero (inj (h.trans (map_zero f).symm)),ht⟩
  choose v hv using (fun i => IsLocalRing.residue_surjective (z i))
  let X : FourMatrix O := Matrix.of fun i j => n+combine A v i j
  let Y : FourMatrix F := Matrix.of fun i j => 1+1*combine (mapped f A) (fun q => f (v q)/f n) i j
  have frame : X.map f=f n • Y := by
    ext i j
    simp [X,Y,combine,mapped,Fin.sum_univ_three]
    field_simp
    <;> ring
  have h : X.permanent=24*n^4 := by
    apply inj
    rw [map_mul,map_pow,map_ofNat,map_per f X,frame]
    have level : Y.permanent=24 := law _
    calc
      _ = (f n)^4 * Y.permanent := by simp [Matrix.permanent,Finset.prod_mul_distrib,Finset.mul_sum]
      _ = _ := by rw [level,mul_comm]
  have red : X.map g=Matrix.of fun i j => s+combine (mapped g A) z i j := by
    ext i j
    simp [X,combine,mapped,ng,show ∀ i,g (v i)=z i from hv]
  rw [← red,← map_per g X,h,map_mul,map_ofNat]
  have vanish : (24:ResidueField O)=0 := by reduce_mod_char!
  rw [vanish,zero_mul]
end U146
section
open Matrix
namespace U111
open U68.IntegralReduction
open U115 U112
variable {O F : Type*} [CommRing O] [Field F]
def spokes (A : Fin 3 → FourMatrix O) (i : Fin 4) : Matrix (Fin 3) (Fin 3) O :=
  fun j l => rowBlock A i j.succ l
end U111
end
namespace U144
open Matrix U112
open U68.IntegralReduction
def rows {R : Type*} (A : Fin 3 → FourMatrix R) (e : Equiv.Perm (Fin 4)) := fun q => (A q).submatrix e e
theorem combine_rows {R : Type*} [CommRing R] (A : Fin 3 → FourMatrix R)
    (e : Equiv.Perm (Fin 4)) (z : Fin 3 → R) :
    combine (rows A e) z=(combine A z).submatrix e e := rfl
theorem rows_level {O F : Type*} [CommRing O] [CommRing F] (f : O →+* F)
    (A : Fin 3 → FourMatrix O) (law : ∀ z,translated (combine (mapped f A) z) 1=24)
    (e : Equiv.Perm (Fin 4)) (z : Fin 3 → F) :
    translated (combine (mapped f (rows A e)) z) 1=24 := by
  let X := Matrix.of fun i j => 1+1*combine (mapped f A) z i j
  change ((X.submatrix e id).submatrix id e).permanent=24
  rw [Matrix.permanent_permute_rows,Matrix.permanent_permute_cols]
  exact law z
theorem rows_mark_at {F : Type*} [Field F] (A : Fin 3 → FourMatrix F)
    (e : Equiv.Perm (Fin 4)) (i : Fin 4) (η : F) (mark : ProjectiveMark A (e i) η) :
    ProjectiveMark (rows A e) i η := by
  obtain ⟨x,hx,h12,h13,diag⟩ := mark
  let Q := rowBlock A (e i) *ᵥ x
  have equal (i : Fin 4) (ne : i≠0) : Q i=Q 1 := by
    fin_cases i
    · exact (ne rfl).elim
    · rfl
    · exact h12.symm
    · exact h13.symm
  let σ := Equiv.swap 0 (e i)
  let τ := Equiv.swap 0 i
  have ev (j : Fin 4) : (rowBlock (rows A e) i *ᵥ x) j=Q (σ (e (τ j))) := by
    simp [rowBlock,rows,Q,σ,τ,mulVec,dotProduct]
  have e0 : σ (e (τ 0))=0 := by simp [σ,τ]
  have ev' (j : Fin 4) (ne : j≠0) : (rowBlock (rows A e) i *ᵥ x) j=Q 1 := by
    rw [ev]
    exact equal _ (fun h => ne (τ.injective (e.injective (σ.injective (h.trans e0.symm)))))
  refine ⟨x,hx,(ev' 1 (by decide)).trans (ev' 2 (by decide)).symm,
    (ev' 1 (by decide)).trans (ev' 3 (by decide)).symm,?_⟩
  rw [ev 0,e0,ev' 1 (by decide)]
  exact diag
theorem rows_mark {F : Type*} [Field F] (A : Fin 3 → FourMatrix F)
    (e : Equiv.Perm (Fin 4)) (η : F) (mark : ProjectiveMark A (e 0) η) :
    ProjectiveMark (rows A e) 0 η := rows_mark_at A e 0 η mark
end U144
namespace U190
open Matrix IsLocalRing U68.IntegralReduction
open U143 U144
open U111 U112
private theorem diagonal {k : Type*} [Field k] [CharP k 3] (d : k) (T : Tail k)
    (tr : d+T 0+T 1+T 2+2*(T 3+T 4+T 5)=0)
    (law : ∀ s : k,(block (s+d) (fun _ => s) (fun j => T j+s)).permanent=0) : d=0 := by
  let A := permTail T
  let B := derivative T (fun _ => 1)
  let C := 2*(T 0+T 1+T 2+2*(T 3+T 4+T 5))
  have eq (s : k) : d*A+(A+d*B)*s+(2*B+d*C)*s^2=0 := by
    have val := law s
    simp only [permanent_block,permTail,cofForm] at val
    dsimp [A,B,C,permTail,derivative]
    linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring) val
  by_contra nz
  have e := eq 0
  simp at e
  have a : A=0 := e.resolve_left nz
  have p := eq 1
  have n := eq (-1)
  have b : d*B=0 := by
    rw [a] at p n
    linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring) n-p
  have bz := (mul_eq_zero.mp b).resolve_left nz
  have cc : d*C=0 := by rw [a,bz] at p; simpa using p
  have cz := (mul_eq_zero.mp cc).resolve_left nz
  dsimp [C] at cz
  apply nz
  linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring) tr+cz
theorem zero_witness {O F : Type*} [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) 3] [Field F] [CharZero F]
    (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (law : ∀ z,translated (combine (mapped f A) z) 1=24)
    (e : Equiv.Perm (Fin 4)) (sing : (spokes (mapped (residue O) (rows A e)) 0).det=0) :
    ∃ v : Fin 3 → ResidueField O,v≠0 ∧ ∀ j,combine (mapped (residue O) A) v (e 0) j=0 := by
  let g := residue O
  let B := rows A e
  obtain ⟨v,nz,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr sing
  let M := combine (mapped g B) v
  have off (j : Fin 3) : M 0 j.succ=0 := by
    have eq := congrFun ker j
    simpa [M,B,g,spokes,rowBlock,combine,mulVec,dotProduct,mul_comm] using eq
  have sym (i j : Fin 4) : M i j=M j i := by
    simp [M,B,rows,mapped,combine,fun q => sy q (e i) (e j)]
  let d := M 0 0
  let T := tailOf M
  have pack : M=block d (fun _ => 0) T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d,T,tailOf,block,show M 0 1=0 from off 0,show M 0 2=0 from off 1,
       show M 0 3=0 from off 2,sym 1 0,sym 2 0,sym 3 0,sym 2 1,sym 3 1,sym 3 2]
  choose z lift using (fun j => IsLocalRing.residue_surjective (v j))
  have liftM : (combine B z).map g=M := by
    ext i j
    simp [M,g,combine,mapped,lift]
  have tr := U141.residue_trace f inj g B (fun q i j => sy q _ _)
      (rows_level f A law e) z d (fun _ => 0) T (liftM.trans pack)
  have van : d=0 := by
    apply diagonal d T (by simpa using tr)
    intro s
    have lv := U146.reduced_level f inj B (rows_level f A law e) s v
    have eq : (Matrix.of fun i j => s+M i j)=block (s+d) (fun _ => s) (fun j => T j+s) := by
      ext i j
      rw [pack]
      fin_cases i <;> fin_cases j <;> simp [block,add_comm]
    rwa [←eq]
  refine ⟨v,nz,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  change M 0 i=0
  refine Fin.cases van (fun j => off j) i
end U190
namespace U110
open Matrix U68.IntegralReduction
open U112 U115
open U111 U143
open U72 (Tag)
variable {O F k : Type*} [CommRing O] [Field F] [CharZero F] [Field k] [CharP k 3]
def zeroMark (A : Fin 3 → FourMatrix O) (i : Fin 4) : O := (flag (0 : O) * rowBlock A i).det
private theorem det_mark (A : Fin 3 → FourMatrix O) (i : Fin 4) (d : O) :
    (flag d * rowBlock A i).det=zeroMark A i - d*(spokes A i).det := by
  simp [zeroMark,flag,det_fin_three,vecMul,dotProduct,Fin.sum_univ_four,spokes]
  ring
theorem marked_det (f : O →+* F) (inj : Function.Injective f)
    (A : Fin 3 → FourMatrix O) (i : Fin 4) (η : O)
    (mark : ProjectiveMark (mapped f A) i (f η)) : zeroMark A i=η*(spokes A i).det := by
  apply sub_eq_zero.mp
  rw [← det_mark]
  apply inj
  rw [map_zero, RingHom.map_det]
  have eq : (flag η * rowBlock A i).map f = flag (f η) * rowBlock (mapped f A) i := by
    ext l j
    fin_cases l <;> simp [vecMul,dotProduct,Fin.sum_univ_four,flag,mapped,rowBlock]
  change ((flag η * rowBlock A i).map f).det=0
  rw [eq]
  exact (det_test _ _).mp mark
end U110
namespace U192
open Matrix IsLocalRing U68.IntegralReduction
open U112 U111
open U110 U144
open U72 (Tag)
variable {O F : Type*} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
def zeroDirection (A : Fin 3 → FourMatrix O) (i : Fin 4) : Prop :=
  ∃ v : Fin 3 → ResidueField O,v≠0 ∧ ∀ j,combine (mapped (residue O) A) v i j=0
private theorem at_row (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (i : Fin 4) (sing : residue O (spokes A i).det=0) : zeroDirection A i := by
  let e := Equiv.swap 0 i
  let g := residue O
  have same : spokes (mapped g (rows A e)) 0=(spokes A i).map g := by
    ext j l
    simp [spokes,rowBlock,rows,mapped,e]
  have det : (spokes (mapped g (rows A e)) 0).det=0 := by
    rw [same]
    exact (RingHom.map_det g (spokes A i)).symm.trans sing
  simpa only [e,Equiv.swap_apply_left,zeroDirection] using
    U190.zero_witness f inj A sy lv e det
theorem from_marks (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (η : Fin 4 → O) (mark : ∀ i,ProjectiveMark (mapped f A) i (f (η i)))
    (kind : ∀ i,residue O (η i)=0 ∨ residue O (η i)=1)
    (uniq : ∀ i j,residue O (η i)=0 → residue O (η j)=0 → i=j)
    (no_full : ∀ i,residue O (η i)=1 → residue O (spokes A i).det=0) :
    (∀ i,residue O (zeroMark A i)=0) ∧ ∃ j : Fin 4,∀ i≠j,zeroDirection A i := by
  constructor
  · intro i
    rw [marked_det f inj A i _ (mark i),map_mul]
    rcases kind i with h|h
    · rw [h,zero_mul]
    · rw [no_full i h,mul_zero]
  · by_cases some : ∃ j,residue O (η j)=0
    · obtain ⟨j,hj⟩ := some
      refine ⟨j,fun i ne => at_row f inj A sy lv i (no_full i ?_)⟩
      exact (kind i).resolve_left (fun h => ne (uniq i j h hj))
    · refine ⟨0,fun i _ => at_row f inj A sy lv i (no_full i ?_)⟩
      exact (kind i).resolve_left (fun h => some ⟨i,h⟩)
end U192
namespace U65
open IsLocalRing U143
variable {R : Type*} [CommRing R]
def cofs (T : Tail R) : Tail R :=
  ![T 1*T 2+(T 5)^2, T 0*T 2+(T 4)^2, T 0*T 1+(T 3)^2,
    T 3*T 2+T 4*T 5, T 4*T 1+T 3*T 5, T 5*T 0+T 3*T 4]
def quadratic (H : Tail R) (z : Fin 3 → R) : R :=
  H 0*(z 0)^2+H 1*(z 1)^2+H 2*(z 2)^2+
    2*H 3*z 0*z 1+2*H 4*z 0*z 2+2*H 5*z 1*z 2
def contraction (H V : Tail R) : R :=
  H 0*V 0+H 1*V 1+H 2*V 2+2*H 3*V 3+2*H 4*V 4+2*H 5*V 5
theorem reconstruct [IsDomain R] (T : Tail R) (δ : R) (nz : δ≠0)
    (two : IsUnit (2:R)) (q : (Fin 3 → R) → R) (split : ∀ z,cofForm T z=δ*q z) :
    ∃ H : Tail R, (∀ j,cofs T j=δ*H j) ∧ ∀ z,quadratic H z=q z := by
  obtain ⟨e,he⟩ := two
  let half : R := ↑(e⁻¹)
  have hh : (2:R)*half=1 := by rw [← he]; simp [half]
  let H : Tail R := ![q ![1,0,0],
    q ![0,1,0],
    q ![0,0,1],
    half*(q ![1,1,0] - q ![1,0,0] - q ![0,1,0]),
    half*(q ![1,0,1] - q ![1,0,0] - q ![0,0,1]),
    half*(q ![0,1,1] - q ![0,1,0] - q ![0,0,1])]
  have r0 := split ![1,0,0]
  have r1 := split ![0,1,0]
  have r2 := split ![0,0,1]
  have r3 := split ![1,1,0]
  have r4 := split ![1,0,1]
  have r5 := split ![0,1,1]
  simp [cofForm] at r0 r1 r2 r3 r4 r5
  have eq (j : Fin 6) : cofs T j=δ*H j := by
    fin_cases j
    · exact r0
    · exact r1
    · exact r2
    · change T 3*T 2+T 4*T 5 = δ*(half*(q ![1,1,0] - q ![1,0,0] - q ![0,1,0]))
      linear_combination half*(r3-r0-r1) - (T 3*T 2+T 4*T 5)*hh
    · change T 4*T 1+T 3*T 5 = δ*(half*(q ![1,0,1] - q ![1,0,0] - q ![0,0,1]))
      linear_combination half*(r4-r0-r2) - (T 4*T 1+T 3*T 5)*hh
    · change T 5*T 0+T 3*T 4 = δ*(half*(q ![0,1,1] - q ![0,1,0] - q ![0,0,1]))
      linear_combination half*(r5-r1-r2) - (T 5*T 0+T 3*T 4)*hh
  refine ⟨H,eq,fun z => ?_⟩
  apply mul_left_cancel₀ nz
  rw [← split]
  change δ*quadratic H z=quadratic (cofs T) z
  simp only [quadratic,eq]
  ring
theorem divided_contraction [IsDomain R] (T V H : Tail R) (δ κ n : R)
    (nz : δ≠0) (eq : ∀ j, cofs T j=δ*H j) (first : derivative T V= -δ*κ*n) :
    contraction H V = -κ*n := by
  change contraction (cofs T) V = _ at first
  simp only [contraction,eq] at first
  apply mul_left_cancel₀ nz
  unfold contraction
  linear_combination first
end U65
namespace U143
variable {K : Type*} [Field K] [CharZero K]
def fullKappa (δ : K) : K := -(δ+16)/(1+4*δ+3*δ^2)
theorem full_mark_scalar (δ : K) (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0)
    (unit : 1+4*δ+3*δ^2 ≠ 0) : δ^3*fullKappa δ = 24 := by
  unfold fullKappa
  rw [← mul_div_assoc]
  apply (div_eq_iff unit).mpr
  linear_combination -tag
theorem full_row_division (T V : Tail K) (b : Fin 3 → K) (n δ : K)
    (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0) (unit : 1+4*δ+3*δ^2 ≠ 0)
    (law : ∀ t : K, (block (δ+t*n) (fun j => t*b j)
      (fun j => T j+t*V j)).permanent = 24) :
    derivative T V = -δ*fullKappa δ*n ∧
    cofForm T b = δ*(fullKappa δ*n^2 - derivative V T) := by
  have kappa := full_mark_scalar δ tag unit
  have nz : δ ≠ 0 := by intro e; rw [e] at tag; norm_num at tag
  have h := divided_cofactors T V b 1 δ n one_ne_zero nz tag (by simpa using law)
  have hz : 1+4*δ ≠ 0 := by
    intro z
    have d : δ=-(1/4:K) := by linear_combination z/4
    rw [d] at tag
    norm_num at tag
  have d : δ^2*(δ^2+16*δ+72+(1+4*δ)*δ*fullKappa δ)=0 := by
    linear_combination tag+(1+4*δ)*kappa
  have a := (mul_eq_zero.mp d).resolve_left (pow_ne_zero 2 nz)
  constructor
  · apply eq_of_sub_eq_zero
    apply (mul_eq_zero.mp _).resolve_left hz
    linear_combination h.1+n*a
  · apply eq_of_sub_eq_zero
    apply (mul_eq_zero.mp _).resolve_left hz
    linear_combination h.2-n^2*a
end U143
namespace U109
open IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [CharP (ResidueField O) 3]
theorem integral_constants (δ : O) (small : residue O δ=0)
    (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0) :
    ∃ κ b : O, κ*(1+4*δ+3*δ^2)=-(δ+16) ∧ δ^3*κ=24 ∧ 8*b=1 ∧
      residue O κ=residue O (8:O) := by
  let den := 1+4*δ+3*δ^2
  have du : IsUnit den := (residue_ne_zero_iff_isUnit _).mp (by simp [den,small,map_ofNat])
  have six : (6 : ResidueField O)=0 := by linear_combination 2*CharP.cast_eq_zero (ResidueField O) 3
  have r8 : (8 : ResidueField O) ≠ 0 := by
    intro h
    have bad : (1 : ResidueField O)=0 := by
      linear_combination 3*CharP.cast_eq_zero (ResidueField O) 3-h
    exact one_ne_zero bad
  have eu : IsUnit (8:O) := (residue_ne_zero_iff_isUnit _).mp (by simpa [map_ofNat] using r8)
  obtain ⟨d,hd⟩ := du
  obtain ⟨e,he⟩ := eu
  let κ : O := -(δ+16)*(↑(d⁻¹) : O)
  have rel : κ*den=-(δ+16) := by rw [← hd]; simp [κ,mul_assoc]
  have law : δ^3*κ=24 := by
    apply mul_right_cancel₀ (show den ≠ 0 from hd ▸ d.ne_zero)
    dsimp [den] at rel ⊢
    linear_combination δ^3*rel-tag
  have hκ : residue O κ=-(16:ResidueField O) := by
    simpa [den,small,map_ofNat] using congrArg (residue O) rel
  refine ⟨κ,↑(e⁻¹),rel,law,by rw [← he]; simp,?_⟩
  rw [hκ,map_ofNat]
  linear_combination -4*six
theorem scaled_three {δ κ b h d : O} (root : δ^3*κ=24) (eight : 8*b=1)
    (normal : residue O κ=residue O (8:O)) (scale : δ=h*d) :
    ∃ z : O, (3:O)=h^3*z ∧ residue O z = (residue O d)^3 := by
  refine ⟨κ*d^3*b,?_,?_⟩
  · rw [scale] at root
    linear_combination -b*root-3*eight
  · have h8 : residue O (8:O)*residue O b=1 := by
      simpa only [map_mul,map_one] using congrArg (residue O) eight
    simp only [map_mul,map_pow,normal]
    linear_combination (residue O d)^3*h8
end U109
namespace U147
open Polynomial
theorem residue_closed {F : Type*} [Field F] [IsAlgClosed F] (V : ValuationSubring F) :
    IsAlgClosed (IsLocalRing.ResidueField V) := by
  apply IsAlgClosed.of_exists_root
  intro p monic irr
  let ρ := IsLocalRing.residue V
  have lifts : p ∈ Polynomial.lifts ρ :=
    (Polynomial.lifts_iff_coeff_lifts p).mpr (fun j => IsLocalRing.residue_surjective (p.coeff j))
  obtain ⟨q,hq,deg,mq⟩ := Polynomial.lifts_and_degree_eq_and_monic lifts monic
  let inc := algebraMap V F
  have nd : (q.map inc).degree ≠ 0 := by
    rw [mq.degree_map,deg]
    exact (Polynomial.degree_pos_of_irreducible irr).ne'
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map inc) nd
  have integral : IsIntegral V x := ⟨q,mq,by simpa only [IsRoot,eval_map,aeval_def] using hx⟩
  obtain ⟨y,rfl⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  have root : q.eval y=0 := by
    apply (FaithfulSMul.algebraMap_injective V F)
    simpa only [inc,IsRoot,eval_map,eval₂_hom,map_zero] using hx
  refine ⟨ρ y,?_⟩
  rw [←hq,eval_map,eval₂_hom,root,map_zero]
end U147
theorem everyNine (P : Fin 9 → Prop) :
    (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧ P 8 := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3,h 4,h 5,h 6,h 7,h 8⟩
  · rintro ⟨a,b,c,d,e,f,g,h,k⟩ i; fin_cases i <;> assumption
theorem everyFour (P : Fin 4 → Prop) :
    (∀ i,P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨a,b,c,d⟩ i; fin_cases i
    exact a
    exact b
    exact c
    exact d
namespace U67
open U77 (form blockValue)
variable {R : Type*} [CommRing R]
def h1 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : R :=
  6*m00+12*m01+12*m02+12*m03+6*m11+12*m12+12*m13+6*m22+12*m23+6*m33
def h2 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : R :=
  2*m00*m11+4*m00*m12+4*m00*m13+2*m00*m22+4*m00*m23+2*m00*m33+2*m01^2+4*m01*m02+4*m01*m03+4*m01*m12+4*m01*m13+4*m01*m22+8*m01*m23+4*m01*m33+2*m02^2+4*m02*m03+4*m02*m11+4*m02*m12+8*m02*m13+4*m02*m23+4*m02*m33+2*m03^2+4*m03*m11+8*m03*m12+4*m03*m13+4*m03*m22+4*m03*m23+2*m11*m22+4*m11*m23+2*m11*m33+2*m12^2+4*m12*m13+4*m12*m23+4*m12*m33+2*m13^2+4*m13*m22+4*m13*m23+2*m22*m33+2*m23^2
def h3 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : R :=
  m00*m11*m22+2*m00*m11*m23+m00*m11*m33+m00*m12^2+2*m00*m12*m13+2*m00*m12*m23+2*m00*m12*m33+m00*m13^2+2*m00*m13*m22+2*m00*m13*m23+m00*m22*m33+m00*m23^2+m01^2*m22+2*m01^2*m23+m01^2*m33+2*m01*m02*m12+2*m01*m02*m13+2*m01*m02*m23+2*m01*m02*m33+2*m01*m03*m12+2*m01*m03*m13+2*m01*m03*m22+2*m01*m03*m23+2*m01*m12*m23+2*m01*m12*m33+2*m01*m13*m22+2*m01*m13*m23+2*m01*m22*m33+2*m01*m23^2+m02^2*m11+2*m02^2*m13+m02^2*m33+2*m02*m03*m11+2*m02*m03*m12+2*m02*m03*m13+2*m02*m03*m23+2*m02*m11*m23+2*m02*m11*m33+2*m02*m12*m13+2*m02*m12*m33+2*m02*m13^2+2*m02*m13*m23+m03^2*m11+2*m03^2*m12+m03^2*m22+2*m03*m11*m22+2*m03*m11*m23+2*m03*m12^2+2*m03*m12*m13+2*m03*m12*m23+2*m03*m13*m22+m11*m22*m33+m11*m23^2+m12^2*m33+2*m12*m13*m23+m13^2*m22
def h4 (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : R :=
  m00*m11*m22*m33+m00*m11*m23^2+m00*m12^2*m33+2*m00*m12*m13*m23+m00*m13^2*m22+m01^2*m22*m33+m01^2*m23^2+2*m01*m02*m12*m33+2*m01*m02*m13*m23+2*m01*m03*m12*m23+2*m01*m03*m13*m22+m02^2*m11*m33+m02^2*m13^2+2*m02*m03*m11*m23+2*m02*m03*m12*m13+m03^2*m11*m22+m03^2*m12^2
def symmetric (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![m00,m01,m02,m03; m01,m11,m12,m13; m02,m12,m22,m23; m03,m13,m23,m33]
def shift (M : Matrix (Fin 4) (Fin 4) R) (t:R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j => 1+t*M i j
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem expanded (m00 m01 m02 m03 m11 m12 m13 m22 m23 m33 t : R) :
    (shift (symmetric m00 m01 m02 m03 m11 m12 m13 m22 m23 m33) t).permanent =
    24+t^1*(h1 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33)+t^2*(h2 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33)+t^3*(h3 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33)+t^4*(h4 m00 m01 m02 m03 m11 m12 m13 m22 m23 m33) := by
  have e : shift (symmetric m00 m01 m02 m03 m11 m12 m13 m22 m23 m33) t=
      U143.block (1+t*m00) ![1+t*m01,1+t*m02,1+t*m03]
        ![1+t*m11,1+t*m22,1+t*m33,1+t*m12,1+t*m13,1+t*m23] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e,U143.permanent_block]
  simp [U143.permTail,U143.cofForm,h1,h2,h3,h4]
  grind only
def jet2 (a b c x y z u v w : R) : R :=
  -6*a^2-6*b^2-6*c^2+x^2+y^2+z^2+2*u^2+2*v^2+2*w^2
def jet3 (a b c x y z u v w : R) : R :=
  a^2*x+6*a*b*c+2*a*b*w+2*a*c*v-2*a*y*u-2*a*z*u-2*a*v*w+b^2*y+2*b*c*u-2*b*x*v-2*b*z*v-2*b*u*w+c^2*z-2*c*x*w-2*c*y*w-2*c*u*v+x*y*z+x*u^2+y*v^2+z*w^2+2*u*v*w
def jet4 (a b c x y z u v w : R) : R := form a b c x y z u v w
def hadamard : Matrix (Fin 4) (Fin 4) R :=
  !![1,1,1,1;1,1,-1,-1;1,-1,1,-1;1,-1,-1,1]
def block (a b c x y z u v w : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0,a,b,c;a,x,w,v;b,w,y,u;c,v,u,z]
def physical (a b c x y z u v w : R) : Matrix (Fin 4) (Fin 4) R :=
  hadamard * (block a b c x y z u v w) * hadamard.transpose
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem entries_eq (a b c x y z u v w : R) :
    physical a b c x y z u v w = symmetric (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u) (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w) (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w) (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w) := by
  refine Matrix.ext ?_
  simp [everyFour,physical,block,hadamard,symmetric,Matrix.mul_apply,Fin.sum_univ_four]
  and_intros <;> ring
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem primitive1 (a b c x y z u v w : R) :
    h1 (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u) (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w) (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w) (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w) = 0 := by
  unfold h1
  ring
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem primitive2 (a b c x y z u v w : R) :
    h2 (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u) (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w) (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w) (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w) = 16*(jet2 a b c x y z u v w) := by
  unfold h2 jet2
  ring
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem primitive3 (a b c x y z u v w : R) :
    h3 (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u) (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w) (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w) (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w) = 64*(jet3 a b c x y z u v w) := by
  unfold h3 jet3
  ring
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem primitive4 [CharP R 3] (a b c x y z u v w : R) :
    h4 (2*a+2*b+2*c+x+y+z+2*u+2*v+2*w) (2*a+x-y-z-2*u) (2*b-x+y-z-2*v) (2*c-x-y+z-2*w) (2*a-2*b-2*c+x+y+z+2*u-2*v-2*w) (-2*c-x-y+z+2*w) (-2*b-x+y-z+2*v) (-2*a+2*b-2*c+x+y+z-2*u+2*v-2*w) (-2*a+x-y-z+2*u) (-2*a-2*b+2*c+x+y+z-2*u-2*v+2*w) = 8*(jet4 a b c x y z u v w) := by
  have v (d i j l x w v y u z : R) :
      h4 d i j l x w v y u z= -blockValue d i j l x w v y u z := by
    unfold blockValue h4
    grind only
  have e : (8:R)= -1 := by linear_combination 3 * CharP.cast_eq_zero R 3
  rw [jet4,form,v,e,neg_one_mul]
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 12000 in
theorem permanent_expansion [CharP R 3] (a b c x y z u v w t : R) :
    (shift (physical a b c x y z u v w) t).permanent =
    24+16*t^2*(jet2 a b c x y z u v w)+64*t^3*(jet3 a b c x y z u v w)+8*t^4*(jet4 a b c x y z u v w) := by
  rw [entries_eq,expanded,primitive1,primitive2,primitive3,primitive4]
  ring
end U67
namespace U182
open Matrix IsLocalRing U143 U65
open U68.IntegralReduction
open U72 (Tag)
open U109
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F]
def conditions (δ : O) (T : Tail O) (n : (Fin 3 → O) → O) (V : (Fin 3 → O) → Tail O) : Prop :=
  ∃ (κ : O) (H : Tail O),δ≠0 ∧ residue O κ= -1 ∧ permTail T=δ^2*κ ∧
    (∀ j,cofs T j=δ*H j) ∧ ∀ z,quadratic H z=κ*(n z)^2-derivative (V z) T ∧ contraction H (V z)= -κ*(n z)
theorem from_law (f : O →+* F) (inj : Function.Injective f)
    (δ : O) (T : Tail O) (n : (Fin 3 → O) → O) (V : (Fin 3 → O) → Tail O)
    (small : residue O δ=0) (poly : δ^4+16*δ^3+72*δ^2+96*δ+24=0)
    (law : ∀ (z : Fin 3 → O) (t : F), (block (f δ+t*f (n z)) (fun j => t*f (z j))
      (fun j => f (T j)+t*f (V z j))).permanent=24) : conditions δ T n V := by
  obtain ⟨κ,b,ratio,root,eight,resκ⟩ := integral_constants δ small poly
  have red8 : (8 : ResidueField O)= -1 := by linear_combination 3*CharP.cast_eq_zero (ResidueField O) 3
  have weight : residue O κ = -1 := by simpa [map_ofNat,red8] using resκ
  have den : 1+4*f δ+3*(f δ)^2 ≠ 0 := by
    have unit : IsUnit (1+4*δ+3*δ^2) :=
      (residue_ne_zero_iff_isUnit _).mp (by simp [small,map_ofNat])
    simpa [map_ofNat] using (unit.map f).ne_zero
  have tag : (f δ)^4+16*(f δ)^3+72*(f δ)^2+96*f δ+24=0 := by
    simpa [map_ofNat] using congrArg f poly
  have nz : δ≠0 := by
    intro zero
    rw [zero,map_zero] at tag
    norm_num at tag
  have kmap : fullKappa (f δ)=f κ := by
    unfold fullKappa
    apply (div_eq_iff den).mpr
    simpa [map_ofNat] using (congrArg f ratio).symm
  let q := fun z => κ*(n z)^2-derivative (V z) T
  have raw (z) : derivative T (V z)= -δ*κ*(n z) ∧ cofForm T z=δ*q z := by
    have h := full_row_division (fun j => f (T j)) (fun j => f (V z j)) (fun j => f (z j))
      (f (n z)) (f δ) tag den (law z)
    rw [kmap] at h
    constructor <;> apply inj
    · simpa [derivative,map_ofNat] using h.1
    · simpa [q,cofForm,derivative,map_ofNat] using h.2
  have initial : δ*permTail T=24 := by
    apply inj
    simpa [permanent_block,cofForm,permTail,map_ofNat] using law (fun _ => 0) 0
  have per : permTail T=δ^2*κ := by
    apply mul_left_cancel₀ nz
    linear_combination initial-root
  have two : IsUnit (2:O) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_ofNat]
    intro hz
    have bad : (1:ResidueField O)=0 := by linear_combination CharP.cast_eq_zero (ResidueField O) 3-hz
    exact one_ne_zero bad
  obtain ⟨H,cof,quad⟩ := reconstruct T δ nz two q (fun z => (raw z).2)
  exact ⟨κ,H,nz,weight,per,cof,fun z => ⟨quad z,divided_contraction _ _ _ _ _ _ nz cof (raw z).1⟩⟩
theorem from_frame (f : O →+* F) (inj : Function.Injective f)
    (A : Fin 3 → FourMatrix O) (sym : ∀ q i j,A q i j=A q j i)
    (law : ∀ z,translated (combine (mapped f A) z) 1=24)
    (standard : ∀ (z : Fin 3 → O) (j : Fin 3),combine A z 0 j.succ=z j)
    (tag : Tag (combine A (fun _ => 1) 0 0)) (small : residue O (combine A (fun _ => 1) 0 0)=1) :
    let R := combine A (fun _ => 1)
    conditions (R 0 0-1) (fun j => tailOf R j-1) (fun z => combine A z 0 0) (fun z => tailOf (combine A z)) := by
  let R := combine A (fun _ => 1)
  let δ := R 0 0-1
  let T := fun j => tailOf R j-1
  have poly : δ^4+16*δ^3+72*δ^2+96*δ+24=0 := by
    dsimp [δ,R]
    unfold Tag at tag
    linear_combination tag
  apply from_law f inj δ T (fun z => combine A z 0 0) (fun z => tailOf (combine A z))
    (by simp [δ,R,small]) poly
  intro z t
  let N := combine A z
  let w := fun q => -(1:F)-t*f (z q)
  let X : FourMatrix F := Matrix.of fun i j => 1+1*combine (mapped f A) w i j
  have level : X.permanent=24 := law w
  have eval (i j : Fin 4) : -X i j=f (R i j)-1+t*f (N i j) := by
    simp [X,R,N,w,combine,mapped,Fin.sum_univ_three]
    ring
  have sy (u : Fin 3 → O) (i j : Fin 4) : combine A u i j=combine A u j i := by
    simp only [combine,Matrix.of_apply,fun q => sym q i j]
  have rz (i j : Fin 4) : R i j=R j i := sy (fun _ => 1) i j
  have sz (i j : Fin 4) : N i j=N j i := sy z i j
  have re (j : Fin 3) : R 0 j.succ=1 := standard (fun _ => 1) j
  have ze (j : Fin 3) : N 0 j.succ=z j := standard z j
  have mat : block (f δ+t*f (N 0 0)) (fun j => t*f (z j)) (fun j => f (T j)+t*f (tailOf N j)) =
      (-1:F) • X := by
    ext i j
    change _=(-1:F)*X i j
    rw [neg_one_mul,eval]
    fin_cases i <;> fin_cases j <;>
      simp [T,δ,tailOf,block,show R 0 1=1 from re 0,show R 0 2=1 from re 1,
        show R 0 3=1 from re 2,show N 0 1=z 0 from ze 0,show N 0 2=z 1 from ze 1,
        show N 0 3=z 2 from ze 2,rz 1 0,rz 2 0,rz 3 0,rz 2 1,rz 3 1,rz 3 2,
        sz 1 0,sz 2 0,sz 3 0,sz 2 1,sz 3 1,sz 3 2] <;> ring
  rw [show combine A z=N from rfl,mat]
  calc
    _ = (-1:F)^4 * X.permanent := by
      rw [show (-1:F)^4=1 by norm_num,one_mul]
      simp [Matrix.permanent,Fin.prod_univ_four]
    _ = _ := by rw [level]; norm_num
end U182
namespace U25
open Matrix U68.IntegralReduction
open U143
variable {R k : Type*} [CommRing R] [Field k]
def rotate : Equiv.Perm (Fin 4) :=
  (Equiv.swap 2 3).trans ((Equiv.swap 1 2).trans (Equiv.swap 0 1))
def pack (M : FourMatrix R) : Fin 9 → R :=
  ![M 0 1,M 0 2,M 0 3,M 1 2,M 1 3,M 2 3,M 0 0,M 1 1,M 2 2]
def n0 : Fin 3 → Fin 9 → R :=
  ![![1,0,0,2,0,0,2,0,1],![0,1,0,-1,0,0,-1,1,0],![0,0,1,0,1,1,0,0,0]]
def cross (i : R) : Fin 3 → Fin 9 → R :=
  ![![1,0,0,0,0,0,2+2*i,2+i,0],![0,1,0,1,0,0,2+i,2+2*i,1],![0,0,1,0,1,1,0,0,0]]
end U25
namespace U145
variable {O α : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Fintype α] [Nonempty α]
theorem choose_scale (f : α → O) : ∃ j : α,∃ z : α → O,z j=1 ∧ ∀ i,f i=f j*z i := by
  classical
  have best (S : Finset α) (ne : S.Nonempty) : ∃ j∈S,∀ i∈S,f j∣f i := by
    induction S using Finset.induction_on with
    | empty => simpa using ne
    | @insert a s fresh ih =>
      by_cases has : s.Nonempty
      · obtain ⟨j,hj,dvd⟩ := ih has
        obtain ⟨v,eq|eq⟩ := ValuationRing.cond (f a) (f j)
        · refine ⟨a,Finset.mem_insert_self _ _,fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl|mem
          · exact dvd_refl _
          · exact dvd_trans ⟨v,eq.symm⟩ (dvd i mem)
        · refine ⟨j,Finset.mem_insert_of_mem hj,fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl|mem
          · exact ⟨v,eq.symm⟩
          · exact dvd i mem
      · have hs := Finset.not_nonempty_iff_eq_empty.mp has
        subst s
        exact ⟨a,by simp,by simp⟩
  obtain ⟨j,_,all⟩ := best Finset.univ Finset.univ_nonempty
  choose w hw using fun i => all i (Finset.mem_univ i)
  refine ⟨j,fun i => if i=j then 1 else w i,by simp,fun i => ?_⟩
  by_cases eq : i=j
  · simp [eq]
  · simpa [eq] using hw i
end U145
namespace U181
open IsLocalRing
variable {O α : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3] [Fintype α]
theorem chart_scale (X L : α → O) (δ κ inv8 u c : O) (hn : (3:O)≠0)
    (center : ∀ j,residue O (X j)=0) (small : residue O δ=0)
    (root : δ^3*κ=24) (eight : 8*inv8=1) (unit : residue O u≠0)
    (normal : residue O κ=residue O (8:O))
    (linear : u*δ=3*c+∑ j,X j*L j) :
    ∃ (h d b : O) (w : α → O),h≠0 ∧ residue O h=0 ∧ δ=h*d ∧
      (3:O)=h^3*b ∧ residue O b=(residue O d)^3 ∧ (∀ j,X j=h*w j) ∧ ∃ j,residue O (w j)≠0 := by
  classical
  let get : Option α → O := fun j => j.elim δ X
  obtain ⟨p,z,one,parts⟩ := U145.choose_scale get
  let h := get p
  let d := z none
  let w := fun j => z (some j)
  have hd : δ=h*d := parts none
  have hw (j) : X j=h*w j := parts (some j)
  have sh : residue O h=0 := by cases p with | none => exact small | some j => exact center j
  obtain ⟨b,hb,rb⟩ := U109.scaled_three root eight normal hd
  have nz : h≠0 := by rintro hz; exact hn (by simpa [hz] using hb)
  refine ⟨h,d,b,w,nz,sh,hd,hb,rb,hw,?_⟩
  by_contra! dead
  have eq : u*d=h^2*b*c+∑ j,w j*L j := by
    apply mul_left_cancel₀ nz
    calc h*(u*d)=u*δ := by rw [hd]; ring
         _=3*c+∑ j,X j*L j := linear
         _=h*(h^2*b*c+∑ j,w j*L j) := by
           simp only [hb,hw,mul_add,Finset.mul_sum,mul_assoc]
           ring
  have rd : residue O d=0 := (mul_eq_zero.mp (by
    simpa [sh,dead] using congrArg (residue O) eq : residue O u*residue O d=0)).resolve_left unit
  cases p with
  | none =>
    have od : d=1 := one
    exact one_ne_zero (by simpa [od] using rd : (1:ResidueField O)=0)
  | some j =>
    have ow : w j=1 := one
    exact one_ne_zero (by simpa [ow] using dead j : (1:ResidueField O)=0)
end U181
namespace U16
open Matrix IsLocalRing U68.IntegralReduction
open U25 U109
open U72 (Tag)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F]
theorem tag_of_pivot (f : O →+* F) (inj : Function.Injective f) (N : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,N q i j=N q j i) (lv : ∀ z,translated (combine (mapped f N) z) 1=24)
    (pivot : ∀ i j : Fin 3,N i 0 j.succ=if i=j then 1 else 0) : Tag (∑ i,N i 0 0) := by
  let A := mapped f N
  have same : U70.spokeMap A 0 (fun _ => 1)=(fun _ => 1) := by
    funext j
    change (∑ i,(1:F)*f (N i 0 (Equiv.swap 0 (0:Fin 4) j.succ)))=1
    simp [pivot]
  have r := U22.physical_row_law A (fun q i j => congrArg f (sy q i j))
    lv 0 (fun _ => 1) 1 same
  unfold Tag
  apply inj
  simpa [A,mapped,U71.combine,map_ofNat] using r
def free (j : Fin 6) : Fin 9 := ![3,4,5,6,7,8] j
theorem from_level (f : O →+* F) (inj : Function.Injective f) (N : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,N q i j=N q j i) (lv : ∀ z,translated (combine (mapped f N) z) 1=24)
    (pivot : ∀ i j : Fin 3,N i 0 j.succ=if i=j then 1 else 0)
    (W : Fin 3 → Fin 9 → O) (c : O) (origin : (∑ i,W i 6)-1=3*c)
    (near : ∀ i j,residue O (pack (N i) j)=residue O (W i j)) :
    let δ := (∑ i,N i 0 0)-1
    ∃ (h d b : O) (w : Fin 3 × Fin 6 → O),h≠0 ∧ residue O h=0 ∧ δ=h*d ∧
      (3:O)=h^3*b ∧ residue O b=(residue O d)^3 ∧
      (∀ j,pack (N j.1) (free j.2)-W j.1 (free j.2)=h*w j) ∧ ∃ j,residue O (w j)≠0 := by
  let δ := (∑ i,N i 0 0)-1
  let X := fun j : Fin 3 × Fin 6 => pack (N j.1) (free j.2)-W j.1 (free j.2)
  let L := fun j : Fin 3 × Fin 6 => if j.2=3 then (1:O) else 0
  have smallX (j) : residue O (X j)=0 := by simp [X,near]
  have lower : δ=3*c+∑ j,X j*L j := by
    rw [←origin]
    simp [δ,X,L,Fintype.sum_prod_type,free,pack,Fin.sum_univ_three]
  have small : residue O δ=0 := by
    rw [lower]
    simp only [map_add,map_mul,map_sum,map_ofNat,smallX,show (3:ResidueField O)=0 from CharP.cast_eq_zero _ 3,
      zero_mul,zero_add,Finset.sum_const_zero]
  have tag := tag_of_pivot f inj N sy lv pivot
  have poly : δ^4+16*δ^3+72*δ^2+96*δ+24=0 := by
    dsimp [δ]; unfold Tag at tag; linear_combination tag
  obtain ⟨κ,v,_,root,eight,norm⟩ := integral_constants δ small poly
  have hn : (3:O)≠0 := fun z => (by norm_num : (3:F)≠0) (by simpa [map_ofNat] using congrArg f z)
  exact U181.chart_scale X L δ κ v 1 c hn smallX small root eight
    (by simp) norm (by simpa using lower)
end U16
namespace U108
variable {O : Type*} [CommRing O]
theorem kappa (I : Ideal O) (h b δ κ : O)
    (nil : h^4∈I) (three : (3:O)=h^3*b) (near : h∣δ)
    (unit : IsUnit (1+4*δ+3*δ^2))
    (law : κ*(1+4*δ+3*δ^2)= -(δ+16)) :
    Ideal.Quotient.mk I κ= -16 := by
  let g := Ideal.Quotient.mk I
  have z : g (h^4)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr nil
  obtain ⟨q,hq⟩ := near
  have eq : (κ+16)*(1+4*δ+3*δ^2)=3*δ*(21+16*δ) := by linear_combination law
  have rhs : (3:O)*δ=h^4*(b*q) := by rw [three,hq]; ring
  have left : g (κ+16)*g (1+4*δ+3*δ^2)=0 := by rw [←map_mul,eq,rhs,map_mul,map_mul,z,zero_mul,zero_mul]
  have cancel := (unit.map g).mul_right_cancel (left.trans (zero_mul _).symm)
  change g κ= -16
  rw [map_add,map_ofNat] at cancel
  linear_combination cancel
theorem half (I : Ideal O) (h b : O) (nil : h^4∈I) (three : (3:O)=h^3*b) :
    (2 : O ⧸ I)*5=1 := by
  let g := Ideal.Quotient.mk I
  have z : g (h^4)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr nil
  have eq : (2:O)*5-1=h^4*(h^2*b^2) := by
    calc (2:O)*5-1=(3:O)^2 := by norm_num
         _=_ := by rw [three]; ring
  have out := congrArg g eq
  simp only [map_sub,map_one,map_mul,map_ofNat,z,zero_mul] at out
  exact sub_eq_zero.mp out
end U108
namespace U26
open IsLocalRing U109
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
theorem divides (h δ κ r : O) (unit : IsUnit κ) (nz : δ≠0) (root : δ^3*κ=h^3*r) : h∣δ := by
  obtain ⟨v,e|e⟩ := ValuationRing.cond h δ
  · exact ⟨v,e.symm⟩
  · have eq : κ=v^3*r := by
      apply mul_left_cancel₀ (pow_ne_zero 3 nz)
      rw [root,←e]; ring
    obtain ⟨u,hu⟩ := unit
    have inv : κ*(↑(u⁻¹):O)=1 := by rw [←hu]; simp
    refine ⟨v^2*r*(↑(u⁻¹):O),?_⟩
    rw [eq] at inv
    rw [←e]
    linear_combination -δ*inv
theorem common_constant (I : Ideal O) (h b δ κ : O) (nil : h^4∈I)
    (three : (3:O)=h^3*b) (small : residue O δ=0) (nz : δ≠0)
    (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0) (physical : δ^3*κ=24) :
    h∣δ ∧ Ideal.Quotient.mk I κ= -16 := by
  obtain ⟨v,e,den,root,_,weight⟩ := integral_constants δ small tag
  have eq : κ=v := mul_left_cancel₀ (pow_ne_zero 3 nz) (physical.trans root.symm)
  subst v
  have unit : IsUnit κ := (residue_ne_zero_iff_isUnit _).mp (by
    rw [weight,map_ofNat]
    intro zero
    have bad : (1:ResidueField O)=0 := by linear_combination 3*CharP.cast_eq_zero (ResidueField O) 3-zero
    exact one_ne_zero bad)
  have hd := divides h δ κ (8*b) unit nz (by
    rw [physical]; linear_combination 8*three)
  exact ⟨hd,U108.kappa I h b δ κ nil three hd
    ((residue_ne_zero_iff_isUnit _).mp (by simp [small,map_ofNat])) den⟩
end U26
namespace U113
open Matrix IsLocalRing U68.IntegralReduction
open U143 U65
open U72 (Tag)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F]
private theorem product_at_mark (M : FourMatrix O) (sym : ∀ i j,M i j=M j i)
    (sp : ∀ j : Fin 3,M 0 j.succ=1) (level : (Matrix.of fun i j => 1-M i j).permanent=24) :
    (M 0 0-1)*permTail (fun j => tailOf M j-1)=24 := by
  have mat : (Matrix.of fun i j => 1-M i j)=block (1-M 0 0) (fun _ => 0) (fun j => 1-tailOf M j) := by
    refine Matrix.ext ?_; simp [everyFour,block,tailOf,sym 1 0,sym 2 0,sym 3 0,sym 2 1,sym 3 1,sym 3 2,
        show M 0 1=1 from sp 0,show M 0 2=1 from sp 1,show M 0 3=1 from sp 2]
  have neg : permTail (fun j => 1-tailOf M j)= -permTail (fun j => tailOf M j-1) := by unfold permTail; ring
  rw [mat,permanent_block,neg] at level
  simp [cofForm] at level
  linear_combination level
theorem from_pivot (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (piv : ∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0) (I : Ideal O) (h b : O)
    (nil : h^4∈I) (three : (3:O)=h^3*b) (small : residue O (∑ i,A i 0 0)=1) :
    let M := combine A (fun _ => 1)
    let δ := M 0 0-1
    let T := fun j => tailOf M j-1
    ∃ H : Tail O, (∀ j,cofs T j=δ*H j) ∧ ∃ κ : O, Ideal.Quotient.mk I κ= -16 ∧
      ∀ z,quadratic H z=κ*(combine A z 0 0)^2-derivative (tailOf (combine A z)) T ∧
        contraction H (tailOf (combine A z))= -κ*(combine A z 0 0) := by
  let M := combine A (fun _ => 1)
  let T := fun j => tailOf M j-1
  let δ := M 0 0-1
  have std (z : Fin 3 → O) (j : Fin 3) : combine A z 0 j.succ=z j := by simp [combine,piv]
  have top : M 0 0=∑ i,A i 0 0 := by simp [M,combine]
  have tag : Tag (M 0 0) := top ▸ U16.tag_of_pivot f inj A sy lv piv
  have at_zero : residue O (M 0 0)=1 := top ▸ small
  have eq : (Matrix.of fun i j => 1-M i j).permanent=24 := by
    apply inj
    rw [show f (Matrix.of fun i j => 1-M i j).permanent=((Matrix.of fun i j => 1-M i j).map f).permanent by simp [Matrix.permanent],map_ofNat]
    have mat : (Matrix.of fun i j => 1-M i j).map f=Matrix.of (fun i j => 1+1*combine (mapped f A) (fun _ => -1) i j) := by
      ext i j; simp [M,combine,mapped,sub_eq_add_neg]
    rw [mat]; exact lv _
  have initial := product_at_mark M (fun i j => by simp only [M,combine,Matrix.of_apply,fun q => sy q i j])
    (std (fun _ => 1)) eq
  obtain ⟨κ,H,nz,_,per,cofs,laws⟩ := U182.from_frame f inj A sy lv std tag at_zero
  have prod : δ^3*κ=24 := by change δ*permTail T=24 at initial; change permTail T=δ^2*κ at per; rw [per] at initial; linear_combination initial
  have poly : δ^4+16*δ^3+72*δ^2+96*δ+24=0 := by dsimp [δ]; unfold Tag at tag; linear_combination tag
  have hk := U26.common_constant I h b δ κ nil three (by simp [δ,at_zero]) nz poly prod
  exact ⟨H,cofs,κ,hk.2,laws⟩
end U113
namespace U12
open U143 U65
variable {R : Type*} [CommRing R]
def basis (i : Fin 3) : Fin 3 → R := fun j => if i=j then 1 else 0
def reconstructH (q : (Fin 3 → R) → R) : Tail R :=
  let e := basis (R:=R)
  let mixed := fun i j => 5*(q (e i+e j)-q (e i)-q (e j))
  ![q (e 0),q (e 1),q (e 2),mixed 0 1,mixed 0 2,mixed 1 2]
def qval (T : Tail R) (n : (Fin 3 → R) → R) (V : (Fin 3 → R) → Tail R)
    (z : Fin 3 → R) := (-16:R)*(n z)^2-derivative (V z) T
theorem recover (H : Tail R) (q : (Fin 3 → R) → R) (half : (2:R)*5=1)
    (law : ∀ z,quadratic H z=q z) : reconstructH q=H := by
  have readq : q=quadratic H := funext (fun z => (law z).symm)
  rw [readq]
  funext j
  fin_cases j <;> simp [reconstructH,basis,quadratic] <;>
    first | linear_combination (H 3)*half | linear_combination (H 4)*half | linear_combination (H 5)*half
theorem probes (δ : R) (T H : Tail R) (n : (Fin 3 → R) → R) (V : (Fin 3 → R) → Tail R)
    (half : (2:R)*5=1) (cof : ∀ j,cofs T j=δ*H j)
    (laws : ∀ z,quadratic H z=qval T n V z ∧ contraction H (V z)=16*n z) :
    let S := reconstructH (qval T n V)
    cofs T 0-δ*S 0=0 ∧ ∀ j : Fin 3,contraction S (V (basis j))-16*n (basis j)=0 := by
  dsimp only
  rw [recover H _ half (fun z => (laws z).1),cof]
  exact ⟨sub_self _,fun j => sub_eq_zero.mpr (laws _).2⟩
end U12
namespace U142
open Matrix IsLocalRing U68.IntegralReduction
open U143 U65 U12
variable {O F R : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F] [CommRing R]
def residual (A : Fin 3 → FourMatrix R) : Fin 4 → R :=
  let M := combine A (fun _ => 1)
  let δ := M 0 0-1
  let T := fun j => tailOf M j-1
  let n := fun z => combine A z 0 0
  let V := fun z => tailOf (combine A z)
  let S := reconstructH (qval T n V)
  Fin.cases (cofs T 0-δ*S 0) (fun j => contraction S (V (basis j))-16*n (basis j))
private theorem coordinates (g : O →+* R) (A : Fin 3 → FourMatrix O) (z : Fin 3 → O) (i j : Fin 4) :
    combine (mapped g A) (g ∘ z) i j=g (combine A z i j) := by simp [combine,mapped,Function.comp_def]
private theorem tail_map (g : O →+* R) (A : Fin 3 → FourMatrix O) (z : Fin 3 → O) (j : Fin 6) :
    tailOf (combine (mapped g A) (g ∘ z)) j=g (tailOf (combine A z) j) := by
  fin_cases j <;> simp [tailOf,coordinates]
theorem from_frame (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (piv : ∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0) (I : Ideal O) (h b : O)
    (nil : h^4∈I) (three : (3:O)=h^3*b) (small : residue O (∑ i,A i 0 0)=1) :
    ∀ j,residual (mapped (Ideal.Quotient.mk I) A) j=0 := by
  let g := Ideal.Quotient.mk I
  let B := mapped g A
  let M := combine A (fun _ => 1)
  let U := combine B (fun _ => 1)
  let T := fun j => tailOf M j-1
  let V := fun j => tailOf U j-1
  have one : g ∘ (fun _ : Fin 3 => (1:O))=fun _ => 1 := by funext; simp [Function.comp_def]
  have diag : U 0 0=g (M 0 0) := by simpa only [one] using coordinates g A (fun _ => 1) 0 0
  have tv (j) : V j=g (T j) := by
    simp only [V,T,map_sub,map_one]
    rw [show tailOf U j=g (tailOf M j) by simpa only [one] using tail_map g A (fun _ => 1) j]
  obtain ⟨H,cof,κ,hκ,laws⟩ := U113.from_pivot f inj A sy lv piv I h b nil three small
  have c (j) : cofs V j=(U 0 0-1)*(g ∘ H) j := by
    have src := congrArg g (cof j)
    change g (cofs T j)=g ((M 0 0-1)*H j) at src
    fin_cases j <;> simpa [cofs,tv,diag,Function.comp_def] using src
  have eq (z : Fin 3 → O ⧸ I) :
      quadratic (g ∘ H) z=qval V (fun y => combine B y 0 0) (fun y => tailOf (combine B y)) z ∧
      contraction (g ∘ H) (tailOf (combine B z))=16*combine B z 0 0 := by
    choose y hy using fun j => Ideal.Quotient.mk_surjective (z j)
    have spell : g ∘ y=z := funext hy
    rw [←spell]
    obtain ⟨a,b'⟩ := laws y
    change quadratic H y=κ*(combine A y 0 0)^2-derivative (tailOf (combine A y)) T at a
    have hk : g κ= -16 := hκ
    constructor
    · simpa [qval,quadratic,derivative,Function.comp_apply,B,tv,coordinates,tail_map,map_ofNat,hk]
        using congrArg g a
    · simpa [contraction,Function.comp_apply,B,coordinates,tail_map,map_ofNat,hk] using congrArg g b'
  obtain ⟨r,s⟩ := probes (U 0 0-1) V (g ∘ H) (fun z => combine B z 0 0) (fun z => tailOf (combine B z))
    (U108.half I h b nil three) c eq
  exact Fin.cases r s
end U142
namespace U11
open Matrix IsLocalRing U68.IntegralReduction
open U143 U25
open U65
variable {R F : Type*} [CommRing R] [Field F] [CharZero F]
def physical (z : Fin 9 → R) : FourMatrix R :=
  let last := -(z 6+z 7+z 8+2*(z 0+z 1+z 2+z 3+z 4+z 5))
  block (z 6) ![z 0,z 1,z 2] ![z 7,z 8,last,z 3,z 4,z 5]
def value (s : R) (z : Fin 9 → R) : R :=
  let M := physical z
  let T := fun j => s+tailOf M j
  (s+M 0 0)*permTail T+cofForm T (fun i => s+M 0 i.succ)-24*s^4
theorem is_permanent (s : R) (z : Fin 9 → R) :
    value s z=(Matrix.of fun i j => s+physical z i j).permanent-24*s^4 := by
  have block_eq : Matrix.of (fun i j => s+physical z i j)=
      block (s+physical z 0 0) (fun i => s+physical z 0 i.succ) (fun j => s+tailOf (physical z) j) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [block_eq,permanent_block]; rfl
theorem from_level (f : R →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix R)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (b : Fin 3 → R) (s : R) (shift : s=0 ∨ s=1) : value s (pack (combine A b))=0 := by
  let M := combine A b
  have sym (i j : Fin 4) : M i j=M j i := by simp only [M,combine,Matrix.of_apply,fun q => sy q i j]
  have tr := U141.integral_trace f inj A sy lv b
  have mat : physical (pack M)=M := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact sym _ _ | skip
    change -(M 0 0+M 1 1+M 2 2+2*(M 0 1+M 0 2+M 0 3+M 1 2+M 1 3+M 2 3))=M 3 3
    dsimp only [M]; linear_combination -tr
  have line (t : F) : (Matrix.of fun i j => 1+t*f (M i j)).permanent=24 := by
    have same : (Matrix.of fun i j => 1+t*f (M i j))=Matrix.of (fun i j => 1+1*combine (mapped f A) (fun q => t*f (b q)) i j) := by
      ext i j; simp [M,combine,mapped,Finset.mul_sum,mul_assoc]
    rw [same]; exact lv _
  rw [is_permanent,show physical (pack (combine A b))=M from mat]
  apply inj
  simp only [map_sub,map_mul,map_ofNat,map_pow,map_zero]
  have mp (B : FourMatrix R) : f B.permanent=(B.map f).permanent := by simp [Matrix.permanent]
  rw [mp]
  rcases shift with rfl|rfl
  · let diff (N : FourMatrix F) (v : F) := (Matrix.of fun i j => 1+v*N i j).permanent
    have eq : diff (M.map f) 2 -4*diff (M.map f) 1+6*diff (M.map f) 0-4*diff (M.map f) (-1)+diff (M.map f) (-2)=24*(M.map f).permanent := by
      simp only [diff,Matrix.permanent,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      simp [Fin.prod_univ_four]; ring
    have vl (t : F) : diff (M.map f) t=24 := line t
    rw [vl,vl,vl,vl,vl] at eq
    have zero : (M.map f).permanent=0 := by linear_combination -(1/24:F)*eq
    have eqM : Matrix.of (fun i j => (0:R)+M i j)=M := by ext i j; simp
    rw [eqM,zero,map_zero]; simp
  · have eq : ((Matrix.of fun i j => (1:R)+M i j).map f)=Matrix.of (fun i j => 1+(1:F)*f (M i j)) := by ext i j; simp
    rw [eq,line]; simp
end U11
namespace U180
open Matrix IsLocalRing U68.IntegralReduction
open U25 U11 U142
open U143 U12
variable {O F R : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F] [CommRing R]
def direct (s : R) (v : Fin 3 → R) (W : Fin 3 → Fin 9 → R) :=
  value s (fun l => ∑ q,v q*W q l)
def marked (j : Fin 4) (W : Fin 3 → Fin 9 → R) :=
  residual (fun q => physical (W q)) j
private theorem recover (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24) (q : Fin 3) :
    physical (pack (A q))=A q := by
  have basis_eq : combine A (basis q)=A q := by ext i j; simp [combine,basis,ite_mul]
  have tr := U141.integral_trace f inj A sy lv (basis q)
  dsimp only at tr
  rw [basis_eq] at tr
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact sy _ _ _ | skip
  change -((A q 0 0)+(A q 1 1)+(A q 2 2)+2*(A q 0 1+A q 0 2+A q 0 3+A q 1 2+A q 1 3+A q 2 3))=A q 3 3
  linear_combination -tr
theorem from_level (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (piv : ∀ q j : Fin 3,A q 0 j.succ=if q=j then 1 else 0) (I : Ideal O) (h b : O)
    (nil : h^4∈I) (three : (3:O)=h^3*b) (small : residue O (∑ i,A i 0 0)=1) :
    (∀ s v,s=0 ∨ s=1 → direct s v (fun q => pack (A q))=0) ∧
    (∀ j,marked j (fun q l => Ideal.Quotient.mk I (pack (A q) l))=0) := by
  constructor
  · intro s v hs
    have coordinates : (fun l => ∑ q,v q*pack (A q) l)=pack (combine A v) := by
      funext l; fin_cases l <;> rfl
    rw [direct,coordinates]; exact U11.from_level f inj A sy lv v s hs
  · let g := Ideal.Quotient.mk I
    have eq : (fun q => physical (fun l => g (pack (A q) l)))=mapped g A := by
      funext q
      have m : physical (fun l => g (pack (A q) l))=(physical (pack (A q))).map g := by
        refine Matrix.ext ?_; simp [everyFour,physical,block,map_ofNat]
      rw [m,recover f inj A sy lv]; rfl
    intro j
    change residual (fun q => physical (fun l => g (pack (A q) l))) j=0
    rw [eq]; exact U142.from_frame f inj A sy lv piv I h b nil three small j
end U180
namespace U7
open Polynomial
structure Jet (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  deriving DecidableEq
namespace Jet
variable {R : Type*} [CommRing R]
def pure (a : R) : Jet R := ⟨a,0,0,0⟩
instance : Zero (Jet R) := ⟨pure 0⟩
instance : One (Jet R) := ⟨pure 1⟩
instance : Add (Jet R) := ⟨fun a b => ⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩⟩
instance : Neg (Jet R) := ⟨fun a => ⟨-a.c0,-a.c1,-a.c2,-a.c3⟩⟩
instance : Mul (Jet R) := ⟨fun a b => ⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,
  a.c0*b.c2+a.c1*b.c1+a.c2*b.c0,a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0⟩⟩
private theorem ext (a b : Jet R) (h0 : a.c0=b.c0) (h1 : a.c1=b.c1)
    (h2 : a.c2=b.c2) (h3 : a.c3=b.c3) : a=b := by cases a; cases b; congr
private theorem add_mk (a b : Jet R) : a+b=⟨a.c0+b.c0,a.c1+b.c1,a.c2+b.c2,a.c3+b.c3⟩ := rfl
private theorem neg_mk (a : Jet R) : -a=⟨-a.c0,-a.c1,-a.c2,-a.c3⟩ := rfl
private theorem mul_mk (a b : Jet R) : a*b=⟨a.c0*b.c0,a.c0*b.c1+a.c1*b.c0,
  a.c0*b.c2+a.c1*b.c1+a.c2*b.c0,a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0⟩ := rfl
private theorem zero_mk : (0 : Jet R)=pure 0 := rfl
private theorem one_mk : (1 : Jet R)=pure 1 := rfl
instance : CommRing (Jet R) := CommRing.ofMinimalAxioms
  (by intros; apply ext <;> simp only [add_mk] <;> ring)
  (by intros; apply ext <;> simp only [add_mk,zero_mk,pure] <;> ring)
  (by intros; apply ext <;> simp only [add_mk,neg_mk,zero_mk,pure] <;> ring)
  (by intros; apply ext <;> simp only [mul_mk] <;> ring)
  (by intros; apply ext <;> simp only [mul_mk] <;> ring)
  (by intros; apply ext <;> simp only [mul_mk,one_mk,pure] <;> ring)
  (by intros; apply ext <;> simp only [mul_mk,add_mk] <;> ring)
def const : R →+* Jet R where
  toFun := pure
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := by apply ext <;> simp [add_mk,pure]
  map_mul' a b := by apply ext <;> simp [mul_mk,pure]
def param : Jet R := ⟨0,1,0,0⟩
noncomputable def cut : R[X] →+* Jet R where
  toFun p := ⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3⟩
  map_zero' := by apply ext <;> simp [zero_mk,pure]
  map_one' := by apply ext <;> simp [one_mk,pure,Polynomial.coeff_one]
  map_add' p q := by apply ext <;> simp [add_mk,coeff_add]
  map_mul' p q := by
    apply ext
    · have eq : Finset.HasAntidiagonal.antidiagonal (0:ℕ)={(0,0)} := by decide
      simp [mul_mk,coeff_mul,eq] <;> ring
    · have eq : Finset.HasAntidiagonal.antidiagonal (1:ℕ)={(0,1),(1,0)} := by decide
      simp [mul_mk,coeff_mul,eq] <;> ring
    · have eq : Finset.HasAntidiagonal.antidiagonal (2:ℕ)={(0,2),(1,1),(2,0)} := by decide
      simp [mul_mk,coeff_mul,eq] <;> ring
    · have eq : Finset.HasAntidiagonal.antidiagonal (3:ℕ)={(0,3),(1,2),(2,1),(3,0)} := by decide
      simp [mul_mk,coeff_mul,eq] <;> ring
theorem coefficients (p : R[X]) : cut p=⟨p.coeff 0,p.coeff 1,p.coeff 2,p.coeff 3⟩ := rfl
theorem cut_C (a : R) : cut (C a)=pure a := by rw [coefficients]; simp [pure,coeff_C]
theorem cut_X : cut (X : R[X])=param := by rw [coefficients]; simp [param,coeff_X]
end Jet
end U7
namespace U4
open MvPolynomial U7
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
def atom (a : R) : Jet R := ⟨0,a,0,0⟩
noncomputable def ray (g : R →+* S) (x : Fin n → S) : MvPolynomial (Fin n) R →+* Jet S :=
  eval₂Hom (Jet.const.comp g) (fun i => atom (x i))
def linear (g : R →+* S) (a : Fin n → R) (x : Fin n → S) := ∑ i,g (a i)*x i
def bilinear (g : R →+* S) (b : Fin n → Fin n → R) (x y : Fin n → S) := ∑ i,∑ j,g (b i j)*x i*y j
def represents (g : R →+* S) (p : MvPolynomial (Fin n) R) (c : R) (l : Fin n → R) (b : Fin n → Fin n → R) :=
  ∀ x,(ray g x p).c0=g c ∧ (ray g x p).c1=linear g l x ∧ (ray g x p).c2=bilinear g b x x
private theorem constant (g : R →+* S) (a : R) : represents (n:=n) g (C a) a 0 0 := by
  intro x
  simp [ray,Jet.const,Jet.pure,linear,bilinear]
private theorem plus (g : R →+* S) {p q : MvPolynomial (Fin n) R} {c d l m b e}
    (hp : represents g p c l b) (hq : represents g q d m e) : represents g (p+q) (c+d) (l+m) (b+e) := by
  intro x
  obtain ⟨p0,p1,p2⟩ := hp x
  obtain ⟨q0,q1,q2⟩ := hq x
  rw [map_add]
  change _+_=g (c+d) ∧ _+_=linear g (l+m) x ∧ _+_=bilinear g (b+e) x x
  simp only [p0,q0,p1,q1,p2,q2,linear,bilinear,Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib,and_self]
private theorem timesVar (g : R →+* S) {p : MvPolynomial (Fin n) R} {c l b} (hp : represents g p c l b)
    (i : Fin n) : represents g (p*X i) 0 (fun j => if j=i then c else 0)
      (fun j k => if k=i then l j else 0) := by
  intro x
  obtain ⟨e0,e1,_⟩ := hp x
  rw [map_mul,show ray g x (X i)=atom (x i) by simp [ray]]
  change _*0=g 0 ∧ _*x i+_*0=_ ∧ _*0+_*x i+_*0=_
  simp only [mul_zero,zero_add,add_zero,e0,e1,linear,bilinear,Finset.sum_mul,apply_ite,map_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,and_self]
theorem simultaneous (g : R →+* S) (p : MvPolynomial (Fin n) R) : ∃ c l b,
    represents (RingHom.id R) p c l b ∧ represents g p c l b := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_,_,_,constant _ a,constant _ a⟩
  | add p q hp hq =>
    obtain ⟨c,l,b,hr,hs⟩ := hp
    obtain ⟨d,m,e,kr,ks⟩ := hq
    exact ⟨_,_,_,plus _ hr kr,plus _ hs ks⟩
  | mul_X p i hp =>
    obtain ⟨c,l,b,hr,hs⟩ := hp
    exact ⟨_,_,_,timesVar _ hr i,timesVar _ hs i⟩
end U4
namespace U8
open Matrix BigOperators U7 U4
open U11 U143
variable {R S : Type*} [CommRing R] [CommRing S]
theorem value_map (g : R →+* S) (s : R) (z : Fin 9 → R) :
    g (value s z)=value (g s) (g ∘ z) := by
  rw [is_permanent,is_permanent,map_sub,map_mul,map_ofNat,map_pow]
  congr 1
  let A := Matrix.of (fun i j => s+physical z i j)
  have mapA : A.map g=Matrix.of (fun i j => g s+physical (g ∘ z) i j) := by
    refine Matrix.ext ?_; simp [everyFour,A,physical,block,map_ofNat]
  exact (show g A.permanent=(A.map g).permanent by simp [Matrix.permanent]).trans (congrArg Matrix.permanent mapA)
theorem add2 (u v : Jet R) : (u+v).c2=u.c2+v.c2 := rfl
theorem neg2 (u : Jet R) : (-u).c2= -u.c2 := rfl
theorem sub2 (u v : Jet R) : (u-v).c2=u.c2-v.c2 := by rw [sub_eq_add_neg,add2,neg2,sub_eq_add_neg]
theorem sum2 {ι : Type*} (a : Finset ι) (t : ι → Jet R) : (∑ j∈a,t j).c2=∑ j∈a,(t j).c2 := by
  classical
  induction a using Finset.induction_on with
  | empty => simp; rfl
  | insert j s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,add2,ih]
theorem pure_mul2 (c : R) (u : Jet R) : (Jet.pure c*u).c2=c*u.c2 := by
  change c*u.c2+0*u.c1+0*u.c0=_
  ring
theorem atom_sq2 (x : R) : (atom x^2).c2=x^2 := by
  rw [pow_two]; change 0*0+x*x+0*0=x^2; ring
theorem combined {ι : Type*} (s : Finset ι) (c x : ι → R) :
    (∑ j∈s,Jet.pure (c j)*atom (x j))=atom (∑ j∈s,c j*x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert j s n ih =>
    rw [Finset.sum_insert n,Finset.sum_insert n,ih]
    change (⟨c j*0,c j*x j+0*0,c j*0+0*x j+0*0,c j*0+0*0+0*x j+0*0⟩:Jet R)+atom _=_
    simp only [mul_zero,zero_mul,add_zero,zero_add]
    change (⟨0+0,c j*x j+_,0+0,0+0⟩:Jet R)=_
    simp [atom]
theorem pure_add_atom (c x : R) : Jet.pure c+atom x=⟨c,x,0,0⟩ := by
  change (⟨c+0,0+x,0+0,0+0⟩:Jet R)=_; simp
end U8
namespace U1
open Matrix IsLocalRing U68.IntegralReduction
open U180 U142
open U11 U12
open U143 U65
variable {R S : Type*} [CommRing R] [CommRing S]
theorem direct_map (g : R →+* S) (s : R) (v : Fin 3 → R) (W : Fin 3 → Fin 9 → R) :
    g (direct s v W)=direct (g s) (g ∘ v) (fun q l => g (W q l)) := by
  unfold direct
  rw [U8.value_map]
  congr 1
  funext l
  simp
private theorem map_combine (g : R →+* S) (A : Fin 3 → FourMatrix R) (z : Fin 3 → R) (i j : Fin 4) :
    combine (mapped g A) (g ∘ z) i j=g (combine A z i j) := by simp [combine,mapped]
private theorem map_tail (g : R →+* S) (A : Fin 3 → FourMatrix R) (z : Fin 3 → R) (j : Fin 6) :
    tailOf (combine (mapped g A) (g ∘ z)) j=g (tailOf (combine A z) j) := by
  fin_cases j <;> simp [tailOf,map_combine]
theorem residual_map (g : R →+* S) (A : Fin 3 → FourMatrix R) (j : Fin 4) :
    g (residual A j)=residual (mapped g A) j := by
  let B := mapped g A
  let T := fun k => tailOf (combine A (fun _ => 1)) k-1
  let U := fun k => tailOf (combine B (fun _ => 1)) k-1
  let source := fun z => qval T (fun y => combine A y 0 0) (fun y => tailOf (combine A y)) z
  let target := fun z => qval U (fun y => combine B y 0 0) (fun y => tailOf (combine B y)) z
  have one : g ∘ (fun _ : Fin 3 => (1:R))=fun _ => 1 := by funext; simp
  have top : combine B (fun _ => 1) 0 0=g (combine A (fun _ => 1) 0 0) := by simpa only [one] using map_combine g A (fun _ => 1) 0 0
  have hU (k) : U k=g (T k) := by
    simp only [U,T,map_sub,map_one]
    rw [show tailOf (combine B (fun _ => 1)) k=g (tailOf (combine A (fun _ => 1)) k) by simpa only [one] using map_tail g A (fun _ => 1) k]
  have qa (x) : target (g ∘ x)=g (source x) := by
    simp [target,source,qval,derivative,B,map_combine,map_tail,hU,map_ofNat]
  have bx (i : Fin 3) : g ∘ (basis i : Fin 3 → R)=basis i := by
    funext k
    by_cases e : i=k <;> simp [basis,e]
  have bsum (i k : Fin 3) : g ∘ (basis i+basis k : Fin 3 → R)=basis i+basis k := by
    funext l
    change g (basis i l+basis k l)=_
    rw [map_add,show g (basis i l)=basis i l from congrFun (bx i) l,show g (basis k l)=basis k l from congrFun (bx k) l]
    rfl
  have simple (i : Fin 3) : target (basis i)=g (source (basis i)) := (bx i) ▸ qa (basis i)
  have pair (i k : Fin 3) : target (basis i+basis k)=g (source (basis i+basis k)) := (bsum i k) ▸ qa (basis i+basis k)
  have H (k) : reconstructH target k=g (reconstructH source k) := by
    fin_cases k <;> simp [reconstructH,simple,pair,map_ofNat]
  refine Fin.cases ?_ (fun i => ?_) j
  · change g (cofs T 0-(combine A (fun _ => 1) 0 0-1)*reconstructH source 0)=
        cofs U 0-(combine B (fun _ => 1) 0 0-1)*reconstructH target 0
    simp [cofs,H,hU,top]
  · change g (contraction (reconstructH source) (tailOf (combine A (basis i)))-16*combine A (basis i) 0 0)=
        contraction (reconstructH target) (tailOf (combine B (basis i)))-16*combine B (basis i) 0 0
    have D (k) : tailOf (combine B (basis i)) k=g (tailOf (combine A (basis i)) k) := by simpa only [bx] using map_tail g A (basis i) k
    have a : combine B (basis i) 0 0=g (combine A (basis i) 0 0) := by simpa only [bx] using map_combine g A (basis i) 0 0
    simp [contraction,H,D,a,map_ofNat]
theorem marked_map (g : R →+* S) (j : Fin 4) (W : Fin 3 → Fin 9 → R) :
    g (marked j W)=marked j (fun q l => g (W q l)) := by
  rw [marked,residual_map,marked]
  congr 1
  funext q
  refine Matrix.ext ?_; simp [everyFour,mapped,physical,block,map_ofNat]
end U1
namespace U14
open MvPolynomial U4
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
def axis (j : Fin n) : Fin n → R := fun i => if i=j then 1 else 0
private theorem bilinear_axis (g : R →+* S) (b : Fin n → Fin n → R) (i j : Fin n) :
    bilinear g b (axis i) (axis j)=g (b i j) := by simp [bilinear,axis,mul_ite]
private theorem left_sum (g : R →+* S) (b : Fin n → Fin n → R) (x y z : Fin n → S) :
    bilinear g b (x+y) z=bilinear g b x z+bilinear g b y z := by
  simp [bilinear,mul_add,add_mul,Finset.sum_add_distrib]
private theorem right_sum (g : R →+* S) (b : Fin n → Fin n → R) (x y z : Fin n → S) :
    bilinear g b x (y+z)=bilinear g b x y+bilinear g b x z := by
  simp [bilinear,mul_add,Finset.sum_add_distrib]
theorem second (g : R →+* S) (two : IsUnit (2:S)) (p : MvPolynomial (Fin n) R)
    (axis0 : ∀ i,(ray (RingHom.id R) (axis i) p).c2=0)
    (pair0 : ∀ i j,i≠j → (ray (RingHom.id R) (axis i+axis j) p).c2=0)
    (x : Fin n → S) : (ray g x p).c2=0 := by
  obtain ⟨_,_,b,hr,hs⟩ := simultaneous g p
  have diag (i) : b i i=0 := by
    simpa [bilinear_axis] using ((hr (axis i)).2.2.symm.trans (axis0 i))
  have flip (i j) : b i j+b j i=0 := by
    by_cases eq : i=j
    · subst j; simp [diag]
    · have h := ((hr (axis i+axis j)).2.2.symm.trans (pair0 i j eq))
      simpa [left_sum,right_sum,bilinear_axis,diag,add_comm] using h
  have swapped : (∑ i,∑ j,g (b j i)*x i*x j)=bilinear g b x x := by
    rw [Finset.sum_comm]
    unfold bilinear
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    ring
  have z : (∑ i,∑ j,(g (b i j)+g (b j i))*x i*x j)=0 := by simp [←map_add,flip]
  simp only [add_mul,Finset.sum_add_distrib] at z
  rw [swapped] at z
  change bilinear g b x x+bilinear g b x x=0 at z
  rw [(hs x).2.2]
  apply two.mul_left_cancel
  linear_combination z
end U14
namespace U179
open MvPolynomial U7 U8
open U4 U14
open U180 U1
variable {R S : Type*} [CommRing R] [CommRing S]
inductive Probe where
  | raw (s x y z : ℤ)
  | divided (i : Fin 4)
  deriving DecidableEq
def run (a : Probe) (W : Fin 3 → Fin 9 → R) : R :=
  match a with
  | .raw s x y z => direct s ![(x:R),y,z] W
  | .divided i => marked i W
theorem run_map (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) :
    g (run a W)=run a (fun q l => g (W q l)) := by
  cases a with
  | raw s x y z =>
    rw [run,direct_map,run,map_intCast]
    congr 1
    funext j; fin_cases j <;> simp
  | divided i => exact marked_map g i W
def fill (x : Fin 18 → R) (q : Fin 3) (l : Fin 9) : R :=
  if h : l.val<3 then 0 else x ⟨6*q.val+(l.val-3),by omega⟩
noncomputable def polynomial (a : Probe) (W : Fin 3 → Fin 9 → R) : MvPolynomial (Fin 18) R :=
  run a (fun q l => C (W q l)+fill X q l)
def sample (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) : Jet R :=
  run a (fun q l => ⟨W q l,fill x q l,0,0⟩)
theorem read (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → S) :
    ray g x (polynomial a W)=sample a (fun q l => g (W q l)) x := by
  unfold polynomial sample
  rw [run_map]
  congr 1
  funext q l
  rw [map_add,show ray g x (C (W q l))=Jet.pure (g (W q l)) by simp [ray,Jet.const]]
  have V : ray g x (fill X q l)=atom (fill x q l) := by
    unfold fill
    split
    · rw [map_zero]; rfl
    · simp [ray]
  rw [V,pure_add_atom]
def slope (a : Probe) (W : Fin 3 → Fin 9 → R) (i : Fin 18) := (sample a W (axis i)).c1
theorem derivative (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → S) :
    (sample a (fun q l => g (W q l)) x).c1=∑ i,g (slope a W i)*x i := by
  obtain ⟨_,t,_,hr,hs⟩ := simultaneous g (polynomial a W)
  have at_axis (i : Fin 18) : slope a W i=t i := by
    have eq := (hr (axis i)).2.1
    rw [read] at eq
    simpa [slope,linear,axis,mul_ite] using eq
  rw [←read,(hs x).2.1]
  simp [at_axis,linear]
end U179
namespace U28
open U7 U25 U11
abbrev K := QuadraticAlgebra (ZMod 3) (-1) 0
def imag : K := ⟨0,1⟩
end U28
namespace U32
open U179 U25
abbrev K := U28.K
def W : Fin 3 → Fin 9 → K := cross U28.imag
def probes : Fin 18 → Probe := ![.divided 0,.divided 1,.divided 2,.divided 3,.raw 0 0 1 0,.raw 1 0 2 2,.raw 0 1 1 0,.raw 1 0 2 0,.raw 1 0 1 1,.raw 1 0 2 1,.raw 1 2 2 0,.raw 0 0 1 1,.raw 1 0 0 2,.raw 1 0 1 0,.raw 1 1 0 0,.raw 1 0 1 2,.raw 1 1 0 1,.raw 1 1 0 2]
def jac : Fin 18 → ℕ := ![34589775278665656,374710,37497992557729464,74172492254909223,0,0,0,16662269673,18744318747847296,15854481122167089,0,27599348667405762,18736657879686021,35285025195,31407,27591759858392559,8862638854805160,27591671137141759]
def tangents : Fin 5 → ℕ := ![43046883,139365566855408232,80986374373639896,34483733184,22876792455123]
def extract : Fin 5 → ℕ := ![43046721,779092507,2657210,6,86093604]
def operations : Fin 18 → ℕ := ![0,6329248524040284,0,120907805294739195,75058473978696249,14585228299202724,0,626994733249287,0,0,23914845,412065502047540,111943771208751785,632926011795714,88926893785004364,148848557932618123,824694260877481,18558730457164419]
def digit (v j : ℕ) : K := let s:=v/9^j % 9; ⟨((s % 3:ℕ):ZMod 3),((s/3:ℕ):ZMod 3)⟩
def checked (r : Fin 18) := ∀ i : Fin 18,slope (probes r) W i=digit (jac r) i
theorem identity : ∀ i j : Fin 18,
    (∑ r : Fin 18,digit (operations i) r*digit (jac r) j)+
    (∑ q : Fin 5,digit (tangents q) i*digit (extract q) j)=(if i=j then 1 else 0) := by
  decide +kernel
open U7 U11
open U65 U12
open U142 U180
open U143
open U68.IntegralReduction (combine)
open U14 (axis)
open U28 (imag)
variable {R : Type*} [CommRing R]
private def markSlope (i : R) (x : Fin 18 → R) : Fin 4 → R :=
  ![-(x 5+x 11+x 17)-i*(x 3+x 9+x 15),
    (1+i)*x 0+x 3+i*(x 4-x 5),
    x 1+x 2+x 3-i*x 5+(1+i)*x 6+x 7+x 8-x 9+i*(x 10+x 11)+
      x 12+x 13+x 14-x 15-x 16-x 17,
    -(x 1+x 2+x 7+x 8+x 13+x 14)+i*x 12+(1+i)*(x 16+x 17)]
private theorem projsum0 (a b : Jet R) : (a+b).c0=a.c0+b.c0 := rfl
private theorem projneg0 (a : Jet R) : (-a).c0= -a.c0 := rfl
private theorem projprod0 (a b : Jet R) : (a*b).c0=a.c0*b.c0 := rfl
private theorem proj0n0 : (0:Jet R).c0=0 := rfl
private theorem proj0n1 : (1:Jet R).c0=1 := rfl
private theorem proj0n2 : (2:Jet R).c0=2 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj0n5 : (5:Jet R).c0=5 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj0n16 : (16:Jet R).c0=16 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem projsum1 (a b : Jet R) : (a+b).c1=a.c1+b.c1 := rfl
private theorem projneg1 (a : Jet R) : (-a).c1= -a.c1 := rfl
private theorem projprod1 (a b : Jet R) : (a*b).c1=a.c0*b.c1+a.c1*b.c0 := rfl
private theorem proj1n0 : (0:Jet R).c1=0 := rfl
private theorem proj1n1 : (1:Jet R).c1=0 := rfl
private theorem proj1n2 : (2:Jet R).c1=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj1n5 : (5:Jet R).c1=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj1n16 : (16:Jet R).c1=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 14000 in
private theorem mark0 [CharP R 3] (i : R) (sq : i^2= -1) (x : Fin 18 → R) :
    (sample (.divided 0) (cross i) x).c1=markSlope i x 0 := by
  simp [sample,run,marked,U142.residual,reconstructH,basis,combine,physical,block,tailOf,contraction,
    qval,cofs,U143.derivative,Fin.sum_univ_three,fill,cross,
    markSlope,pow_two,sub_eq_add_neg,projsum0,projneg0,projprod0,proj0n0,proj0n1,proj0n2,proj0n5,proj0n16,projsum1,projneg1,projprod1,proj1n0,proj1n1,proj1n2,proj1n5,proj1n16]
  grobner
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 14000 in
private theorem mark1 [CharP R 3] (i : R) (sq : i^2= -1) (x : Fin 18 → R) :
    (sample (.divided 1) (cross i) x).c1=markSlope i x 1 := by
  change (sample (.divided (Fin.succ (0 : Fin 3))) (cross i) x).c1=markSlope i x 1
  simp only [sample,run,marked,U142.residual,Fin.cases_succ]
  simp [sample,run,marked,U142.residual,reconstructH,basis,combine,physical,block,tailOf,contraction,
    qval,cofs,U143.derivative,Fin.sum_univ_three,fill,cross,
    markSlope,pow_two,sub_eq_add_neg,projsum0,projneg0,projprod0,proj0n0,proj0n1,proj0n2,proj0n5,proj0n16,projsum1,projneg1,projprod1,proj1n0,proj1n1,proj1n2,proj1n5,proj1n16]
  grobner
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 14000 in
private theorem mark2 [CharP R 3] (i : R) (sq : i^2= -1) (x : Fin 18 → R) :
    (sample (.divided 2) (cross i) x).c1=markSlope i x 2 := by
  change (sample (.divided (Fin.succ (1 : Fin 3))) (cross i) x).c1=markSlope i x 2
  simp only [sample,run,marked,U142.residual,Fin.cases_succ]
  simp [sample,run,marked,U142.residual,reconstructH,basis,combine,physical,block,tailOf,contraction,
    qval,cofs,U143.derivative,Fin.sum_univ_three,fill,cross,
    markSlope,pow_two,sub_eq_add_neg,projsum0,projneg0,projprod0,proj0n0,proj0n1,proj0n2,proj0n5,proj0n16,projsum1,projneg1,projprod1,proj1n0,proj1n1,proj1n2,proj1n5,proj1n16]
  grobner
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 14000 in
private theorem mark3 [CharP R 3] (i : R) (sq : i^2= -1) (x : Fin 18 → R) :
    (sample (.divided 3) (cross i) x).c1=markSlope i x 3 := by
  change (sample (.divided (Fin.succ (2 : Fin 3))) (cross i) x).c1=markSlope i x 3
  simp only [sample,run,marked,U142.residual,Fin.cases_succ]
  simp [sample,run,marked,U142.residual,reconstructH,basis,combine,physical,block,tailOf,contraction,
    qval,cofs,U143.derivative,Fin.sum_univ_three,fill,cross,
    markSlope,pow_two,sub_eq_add_neg,projsum0,projneg0,projprod0,proj0n0,proj0n1,proj0n2,proj0n5,proj0n16,projsum1,projneg1,projprod1,proj1n0,proj1n1,proj1n2,proj1n5,proj1n16]
  grobner
private theorem sqi : imag^2= -1 := by decide +kernel
private theorem g0 : checked 0 := by
  letI : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide +kernel)
  have table : ∀ i : Fin 18,markSlope imag (axis i) 0=digit (jac 0) i := by decide +kernel
  intro i
  exact (mark0 imag sqi (axis i)).trans (table i)
private theorem g1 : checked 1 := by
  letI : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide +kernel)
  have table : ∀ i : Fin 18,markSlope imag (axis i) 1=digit (jac 1) i := by decide +kernel
  intro i
  exact (mark1 imag sqi (axis i)).trans (table i)
private theorem g2 : checked 2 := by
  letI : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide +kernel)
  have table : ∀ i : Fin 18,markSlope imag (axis i) 2=digit (jac 2) i := by decide +kernel
  intro i
  exact (mark2 imag sqi (axis i)).trans (table i)
private theorem g3 : checked 3 := by
  letI : CharP K 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide +kernel)
  have table : ∀ i : Fin 18,markSlope imag (axis i) 3=digit (jac 3) i := by decide +kernel
  intro i
  exact (mark3 imag sqi (axis i)).trans (table i)
private theorem projsum2 (a b : Jet R) : (a+b).c2=a.c2+b.c2 := rfl
private theorem projneg2 (a : Jet R) : (-a).c2= -a.c2 := rfl
private theorem projprod2 (a b : Jet R) : (a*b).c2=a.c0*b.c2+a.c1*b.c1+a.c2*b.c0 := rfl
private theorem proj0n24 : (24:Jet R).c0=24 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj1n24 : (24:Jet R).c1=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj2n2 : (2:Jet R).c2=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl
private theorem proj2n24 : (24:Jet R).c2=0 := by rw [← map_ofNat (Jet.const : R →+* Jet R)]; rfl

private def pairValue (s : R) (z w : Fin 9 → R) : R × R :=
  let T := fun j => s+tailOf (physical z) j
  let H := tailOf (physical w)
  let v := ![s+z 0,s+z 1,s+z 2]
  let n := s+z 6
  let D := U143.derivative T H
  (w 6*permTail T+n*D+cofForm (T+H) v-cofForm T v-cofForm H v,
   w 6*D+n*U143.derivative H T+cofForm H v)
set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
private theorem pairEq (s : R) (z w : Fin 9 → R) (a : w 0=0) (b : w 1=0) (c : w 2=0) :
    let y:=value (Jet.pure s) (fun j => ⟨z j,w j,0,0⟩)
    (y.c1,y.c2)=pairValue s z w := by
  have four (j : Jet R) : j^4=(j^2)^2 := by ring
  simp [value,pairValue,physical,block,tailOf,permTail,cofForm,U143.derivative,
    four,pow_two,sub_eq_add_neg,Jet.pure,a,b,c,projsum0,projneg0,projprod0,proj0n2,projsum1,projneg1,projprod1,proj1n2,projsum2,projneg2,projprod2,proj0n24,proj1n24,proj2n2,proj2n24]
  and_intros <;> grobner
private def sum3 (a b c : R) (w : Fin 3 → Fin 9 → R) (l : Fin 9) :=
  a*w 0 l+b*w 1 l+c*w 2 l
private theorem pureInt (n : ℤ) : (n:Jet R)=Jet.pure (n:R) := (map_intCast (Jet.const : R →+* Jet R) n).symm
private theorem sumEq (a b c : R) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) (l : Fin 9) :
    (∑ j : Fin 3, (![Jet.pure a,Jet.pure b,Jet.pure c] j) * (⟨W j l,fill x j l,0,0⟩ : Jet R))=
      ⟨sum3 a b c W l,sum3 a b c (fill x) l,0,0⟩ := by
  rw [Fin.sum_univ_three]
  change (⟨sum3 a b c W l,
    (a*fill x 0 l+0*W 0 l)+(b*fill x 1 l+0*W 1 l)+(c*fill x 2 l+0*W 2 l),
    (a*0+0*fill x 0 l+0*W 0 l)+(b*0+0*fill x 1 l+0*W 1 l)+(c*0+0*fill x 2 l+0*W 2 l),
    (a*0+0*0+0*fill x 0 l+0*W 0 l)+(b*0+0*0+0*fill x 1 l+0*W 1 l)+(c*0+0*0+0*fill x 2 l+0*W 2 l)⟩ : Jet R)=_
  simp [sum3]
def quick (p : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) : R × R :=
  match p with
  | .raw s a b c => pairValue s (sum3 a b c W) (sum3 a b c (fill x))
  | .divided _ => ((sample p W x).c1,(sample p W x).c2)
theorem quickEq (p : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    ((sample p W x).c1,(sample p W x).c2)=quick p W x := by
  cases p with
  | divided => rfl
  | raw s a b c =>
    simp only [sample,run,direct,pureInt,quick,sumEq]
    apply pairEq <;> simp [sum3,fill]

private theorem fastSlope (r i : Fin 18) :
    slope (probes r) W i=(quick (probes r) W (axis i)).1 :=
  congrArg Prod.fst (quickEq (probes r) W (axis i))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g4 : checked 4 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g5 : checked 5 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g6 : checked 6 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g7 : checked 7 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g8 : checked 8 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g9 : checked 9 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g10 : checked 10 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g11 : checked 11 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g12 : checked 12 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g13 : checked 13 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g14 : checked 14 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g15 : checked 15 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g16 : checked 16 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem g17 : checked 17 := by
  unfold checked
  simp only [fastSlope]
  decide +kernel
theorem all_slopes (r : Fin 18) : checked r := by
  fin_cases r
  exact g0
  exact g1
  exact g2
  exact g3
  exact g4
  exact g5
  exact g6
  exact g7
  exact g8
  exact g9
  exact g10
  exact g11
  exact g12
  exact g13
  exact g14
  exact g15
  exact g16
  exact g17
end U32
namespace U15
open MvPolynomial U7 U8
open U4 U179
variable {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
def tangent (g : R →+* S) (D : Fin d → Fin 18 → R) (x : Fin d → S) (i : Fin 18) :=
  ∑ m,g (D m i)*x m
noncomputable def polynomial (a : Probe) (W : Fin 3 → Fin 9 → R) (D : Fin d → Fin 18 → R) :
    MvPolynomial (Fin d) R := run a (fun q l => C (W q l)+∑ m,C (fill (D m) q l)*X m)
theorem read (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (D : Fin d → Fin 18 → R) (x : Fin d → S) :
    ray g x (polynomial a W D)=sample a (fun q l => g (W q l)) (tangent g D x) := by
  unfold polynomial sample
  rw [run_map]
  congr 1
  funext q l
  have onC (r : R) : ray g x (C r)=Jet.pure (g r) := by simp [ray,Jet.const]
  have onX (m : Fin d) : ray g x (X m)=atom (x m) := by simp [ray]
  simp only [map_add,map_sum,map_mul,onC,onX,combined,pure_add_atom]
  unfold fill tangent
  split <;> simp
noncomputable def mix {n : ℕ} (a : Fin n → Probe) (W : Fin 3 → Fin 9 → R) (D : Fin d → Fin 18 → R)
    (L : Fin n → R) : MvPolynomial (Fin d) R :=
  ∑ r,C (L r)*polynomial (a r) W D
theorem coeff2 {n : ℕ} (g : R →+* S) (a : Fin n → Probe) (W : Fin 3 → Fin 9 → R)
    (D : Fin d → Fin 18 → R) (L : Fin n → R) (x : Fin d → S) :
    (ray g x (mix a W D L)).c2=
      ∑ r,g (L r)*(sample (a r) (fun q l => g (W q l)) (tangent g D x)).c2 := by
  have onC (r : R) : ray g x (C r)=Jet.pure (g r) := by simp [ray,Jet.const]
  simp only [mix,map_sum,map_mul,onC,read,sum2,pure_mul2]
end U15
namespace U34
open U179 U15
open U32 (K W probes jac tangents digit)
def D (j : Fin 5) (i : Fin 18) := digit (tangents j) i
def positions : Fin 15 → ℕ := ![1,10,82,730,6562,9,90,738,6570,81,810,6642,729,7290,6561]
def x (k : Fin 15) (j : Fin 5) := digit (positions k) j
def weights : Fin 5 → ℕ := ![13122,354294,1062882,261331860222,141384563640]
def L (m : Fin 5) (r : Fin 18) := digit (weights m) r
def entries : Fin 18 → ℕ := ![0,0,0,0,14762,8483360798727,50900164792362,4605822,388660518,3101312529,2326471551,388660518,0,0,0,0,0,0]
theorem first_zero : ∀ m : Fin 5,∀ j : Fin 18,(∑ r,L m r*digit (jac r) j)=0 := by decide +kernel
end U34
namespace U34
open U179 U15
open U32 (K W probes digit)
def directions : Fin 15 → ℕ := ![43046883,139365566898455115,80986374416686779,34526780067,22876835501763,139365566855408232,3342280047513165,139365600176879949,139319813270498472,80986374373639896,80986311222626883,81009251166095019,34483733184,22911276188307,22876792455123]
def probes2 (r : Fin 18) (t : Fin 15) :=
  (sample (probes r) W (fun i => digit (directions t) i)).c2
def needed (r : Fin 18) (t : Fin 15) : Bool :=
  decide (4≤r.val ∧ r.val<7 ∨ 7≤r.val ∧ r.val<12 ∧ (t.val=5 ∨ t.val=6 ∨ t.val=9))
def agrees (r : Fin 18) := ∀ t,(if needed r t then probes2 r t else 0)=digit (entries r) t
theorem direction : ∀ t : Fin 15, ∀ i : Fin 18,tangent (RingHom.id K) D (x t) i=digit (directions t) i := by
  decide +kernel
private theorem fastSecond (r : Fin 18) (t : Fin 15) :
    probes2 r t=(U32.quick (probes r) W (fun i => digit (directions t) i)).2 :=
  congrArg Prod.snd (U32.quickEq (probes r) W (fun i => digit (directions t) i))
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q0 : agrees 0 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q1 : agrees 1 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q2 : agrees 2 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q3 : agrees 3 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q4 : agrees 4 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q5 : agrees 5 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q6 : agrees 6 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q7 : agrees 7 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q8 : agrees 8 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q9 : agrees 9 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q10 : agrees 10 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q11 : agrees 11 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q12 : agrees 12 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q13 : agrees 13 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q14 : agrees 14 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q15 : agrees 15 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q16 : agrees 16 := by unfold agrees; simp only [fastSecond]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
private theorem q17 : agrees 17 := by unfold agrees; simp only [fastSecond]; decide +kernel
theorem all_rows (r : Fin 18) : agrees r := by
  fin_cases r
  exact q0
  exact q1
  exact q2
  exact q3
  exact q4
  exact q5
  exact q6
  exact q7
  exact q8
  exact q9
  exact q10
  exact q11
  exact q12
  exact q13
  exact q14
  exact q15
  exact q16
  exact q17
end U34
namespace U195
open MvPolynomial U7 U8
open U4 U14
open U179 U15
variable {R S : Type*} [CommRing R] [CommRing S] {d n : ℕ}
def test (g : R →+* S) (p : Fin n → Probe) (W : Fin 3 → Fin 9 → R) (D : Fin d → Fin 18 → R)
    (L : Fin n → R) (x : Fin d → S) := ∑ r,g (L r)*(sample (p r) (fun q l => g (W q l)) (tangent g D x)).c2
private theorem check (g : R →+* S) (p : Fin n → Probe) (W : Fin 3 → Fin 9 → R)
    (D : Fin d → Fin 18 → R) (L : Fin n → R) (k : Fin d) (u : Fin d → S) :
    (ray g u (mix p W D L-(X k)^2)).c2=test g p W D L u-(u k)^2 := by
  simp only [map_sub,map_pow,show ray g u (X k)=atom (u k) by simp [ray],sub2,coeff2,test,atom_sq2]
theorem square (g : R →+* S) (two : IsUnit (2:S)) (p : Fin n → Probe) (W : Fin 3 → Fin 9 → R)
    (D : Fin d → Fin 18 → R) (L : Fin n → R) (k : Fin d)
    (single : ∀ i,test (RingHom.id R) p W D L (axis i)=(axis i k)^2)
    (pair : ∀ i j,i≠j → test (RingHom.id R) p W D L (axis i+axis j)=((axis i+axis j : Fin d → R) k)^2)
    (x : Fin d → S) : test g p W D L x=(x k)^2 := by
  let P := mix p W D L-(X k)^2
  have one (j) : (ray (RingHom.id R) (axis j) P).c2=0 := by dsimp only [P]; rw [check,single,sub_self]
  have both (i j) (ne : i≠j) : (ray (RingHom.id R) (axis i+axis j) P).c2=0 := by dsimp only [P]; rw [check,pair i j ne,sub_self]
  have z := second g two P one both x
  dsimp only [P] at z
  rw [check] at z
  exact sub_eq_zero.mp z
end U195
namespace U33
open U179 U15 U195
open U32 (K W probes digit)
open U34 (x D L entries all_rows needed probes2 directions direction)
open U14 (axis)
def pick : Fin 5 → Fin 5 := ![0,3,4,1,2]
def firstSlot : Fin 3 → Fin 5 := ![0,1,2]
def lastSlot : Fin 2 → Fin 5 := ![3,4]
def coord : Fin 2 → Fin 5 := ![1,2]
def embed {R : Type*} [Zero R] (u : Fin 2 → R) : Fin 5 → R := ![0,u 0,u 1,0,0]
def allowed (m : Fin 5) (t : Fin 15) := m.val<3 ∨ x t 0=0 ∧ x t 3=0 ∧ x t 4=0
private theorem numeric : ∀ (m : Fin 5) (t : Fin 15),
    (m.val<3 ∨ x t 0=0 ∧ x t 3=0 ∧ x t 4=0) →
    (∑ r : Fin 18,L m r*digit (entries r) t)=(x t (pick m))^2 ∧
    ∀ r,L m r=0 ∨ needed r t=true := by decide +kernel
theorem listed (m : Fin 5) (t : Fin 15) (ok : allowed m t) :
    test (RingHom.id K) probes W D (L m) (x t)=(x t (pick m))^2 := by
  obtain ⟨a,b⟩:=numeric m t ok
  unfold test
  simp only [RingHom.id_apply]
  rw [← a,funext (direction t)]
  apply Finset.sum_congr rfl
  intro r _
  rcases b r with z|z
  · simp [z]
  · have p:=all_rows r t
    rw [if_pos z] at p
    exact congrArg (L m r*·) p
private theorem axes5 : ∀ j : Fin 5,∃ t,axis j=x t := by decide +kernel
private theorem pairs5 : ∀ i j : Fin 5,i≠j → ∃ t,axis i+axis j=x t := by decide +kernel
private theorem axes2 : ∀ j : Fin 2,∃ t,embed (axis j)=x t := by decide +kernel
private theorem pairs2 : ∀ i j : Fin 2,i≠j → ∃ t,embed (axis i+axis j)=x t := by decide +kernel
variable {S : Type*} [CommRing S]
theorem first (g : K →+* S) (two : IsUnit (2:S)) (k : Fin 3) (u : Fin 5 → S) :
    test g probes W D (L (firstSlot k)) u=(u (pick (firstSlot k)))^2 := by
  have ok (t) : allowed (firstSlot k) t := Or.inl (by fin_cases k <;> decide)
  apply square g two
  · intro i; obtain ⟨t,e⟩ := axes5 i; rw [e]; exact listed _ _ (ok t)
  · intro i j ne; obtain ⟨t,e⟩ := pairs5 i j ne; rw [e]; exact listed _ _ (ok t)
theorem projected (g : K →+* S) (u : Fin 2 → S) : tangent g (D ∘ coord) u=tangent g D (embed u) := by
  funext i; simp [tangent,Fin.sum_univ_five,Fin.sum_univ_two,embed,coord]
theorem last (g : K →+* S) (two : IsUnit (2:S)) (k : Fin 2) (u : Fin 2 → S) :
    test g probes W D (L (lastSlot k)) (embed u)=(u k)^2 := by
  have check (v : Fin 2 → K) (t) (ev : embed v=x t) :
      test (RingHom.id K) probes W (D ∘ coord) (L (lastSlot k)) v=(v k)^2 := by
    have ok : allowed (lastSlot k) t := Or.inr (by simp [←ev,embed])
    have a := listed _ _ ok
    rw [←ev] at a
    have at_k : embed v (pick (lastSlot k))=v k := by fin_cases k <;> rfl
    simpa only [test,projected,at_k] using a
  have eq := square g two probes W (D ∘ coord) (L (lastSlot k)) k
    (fun j => by obtain ⟨t,e⟩ := axes2 j; exact check _ t e)
    (fun i j n => by obtain ⟨t,e⟩ := pairs2 i j n; exact check _ t e) u
  simpa only [test,projected] using eq
end U33
namespace U9
open U179
variable {R S : Type*} [CommRing R] [CommRing S]
private theorem collect {n m : ℕ} (b : Fin m → S) (a : Fin m → Fin n → S) (w : Fin n → S) :
    (∑ j,(∑ r,b r*a r j)*w j)=∑ r,b r*(∑ j,a r j*w j) := by
  simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]
theorem span {n d : ℕ} (g : R →+* S) (p : Fin n → Probe) (W : Fin 3 → Fin 9 → R)
    (J : Fin n → Fin 18 → R) (B : Fin 18 → Fin n → R) (K : Fin d → Fin 18 → R) (E : Fin d → Fin 18 → R)
    (checked : ∀ r j,slope (p r) W j=J r j)
    (relation : ∀ i j,(∑ r,B i r*J r j)+(∑ q,K q i*E q j)=(if i=j then 1 else 0))
    (w : Fin 18 → S) (zero : ∀ r,(sample (p r) (fun q l => g (W q l)) w).c1=0) :
    ∃ x : Fin d → S,∀ i,w i=∑ q,g (K q i)*x q := by
  have dead (r) : (∑ j,g (J r j)*w j)=0 := by
    simpa only [derivative,checked] using zero r
  have eq (i j) : (if i=j then (1:S) else 0)=(∑ r,g (B i r)*g (J r j))+(∑ q,g (K q i)*g (E q j)) := by
    simpa only [apply_ite,map_one,map_zero,map_add,map_sum,map_mul] using congrArg g (relation i j).symm
  refine ⟨fun q => ∑ j,g (E q j)*w j,fun i => ?_⟩
  calc w i=∑ j,(if i=j then (1:S) else 0)*w j := by simp [ite_mul]
       _=_ := by
         simp only [eq,add_mul,Finset.sum_add_distrib,collect,dead,mul_zero,Finset.sum_const_zero,zero_add]
end U9
namespace U19
open IsLocalRing Polynomial
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
private theorem peel (p : O[X]) (x : O) : p.eval x=p.coeff 0+x*p.divX.eval x := by
  calc _=(X*p.divX+C (p.coeff 0)).eval x := congrArg (fun q : O[X] => q.eval x) (X_mul_divX_add p).symm
       _=_ := by rw [eval_add,eval_mul,eval_X,eval_C,add_comm]
private theorem expansion (p : O[X]) (h : O) : ∃ z : O,p.eval h=
    p.coeff 0+h*p.coeff 1+h^2*p.coeff 2+h^3*p.coeff 3+h^4*z := by
  refine ⟨p.divX.divX.divX.divX.eval h,?_⟩
  rw [peel p h,peel p.divX h,peel p.divX.divX h,peel p.divX.divX.divX h]
  simp only [coeff_divX]
  ring
theorem consequences (h b c : O) (p : O[X]) (nz : h≠0) (small : residue O h=0)
    (three : (3:O)=h^3*b) (constant : p.coeff 0=3*c) (van : h^4∣p.eval h) :
    residue O (p.coeff 1)=0 ∧
    ((3:O)∣p.coeff 1 → residue O (p.coeff 2)=0) ∧
    ((3:O)∣p.coeff 1 → (3:O)∣p.coeff 2 → residue O (p.coeff 3)+residue O b*residue O c=0) := by
  obtain ⟨r,er⟩ := expansion p h
  obtain ⟨t,et⟩ := van
  rw [constant,three] at er
  have one : p.coeff 1=h*(-h*b*c-p.coeff 2-h*p.coeff 3+h^2*(t-r)) := by
    apply mul_left_cancel₀ nz
    linear_combination et-er
  constructor
  · rw [one,map_mul,small,zero_mul]
  constructor
  · rintro ⟨v,ev⟩
    rw [three] at ev
    have two : p.coeff 2=h*(-b*c-h*b*v-p.coeff 3+h*(t-r)) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nz)
      linear_combination et-er-h*ev
    rw [two,map_mul,small,zero_mul]
  · rintro ⟨v,ev⟩ ⟨w,ew⟩
    rw [three] at ev ew
    have out : p.coeff 3+b*c=h*(t-r-b*v-h*b*w) := by
      apply mul_left_cancel₀ (pow_ne_zero 3 nz)
      linear_combination et-er-h*ev-h^2*ew
    simpa only [map_add,map_mul,small,zero_mul] using congrArg (residue O) out
end U19
namespace U13
open Polynomial IsLocalRing U179 U7
open U4 U8
variable {R S : Type*} [CommRing R] [CommRing S]
def atScale (h : R) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) (q : Fin 3) (l : Fin 9) :=
  W q l+h*fill x q l
noncomputable def slice (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) : R[X] :=
  run a (fun q l => C (W q l)+X*C (fill x q l))
theorem eval (h : R) (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    (slice a W x).eval h=run a (atScale h W x) := by
  change evalRingHom h (run a _)=_
  rw [run_map]
  congr 1
  funext q l
  simp [atScale] <;> ring
theorem cut (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    Jet.cut (slice a W x)=sample a W x := by
  unfold slice sample
  rw [run_map]
  congr 1
  funext q l
  rw [map_add,map_mul,Jet.cut_C,Jet.cut_X,Jet.cut_C]
  have atom_eq (v : R) : Jet.param*Jet.pure v=atom v := by
    change (⟨0*v,0*0+1*v,0*0+1*0+0*v,0*0+1*0+0*0+0*v⟩:Jet R)=_
    simp [atom]
  rw [atom_eq,pure_add_atom]
theorem constant (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    (slice a W x).coeff 0=run a W := by
  rw [Polynomial.coeff_zero_eq_eval_zero,eval,show atScale 0 W x=W by funext q l; simp [atScale]]
theorem first (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    (slice a W x).coeff 1=(sample a W x).c1 := congrArg Jet.c1 (cut a W x)
theorem second (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    (slice a W x).coeff 2=(sample a W x).c2 := congrArg Jet.c2 (cut a W x)
end U13
namespace U18
open Matrix IsLocalRing U68.IntegralReduction
open U25 U180
open U179 U13
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F]
def admissible : Probe → Prop
  | .raw s _ _ _ => s=0 ∨ s=1
  | .divided _ => True
theorem from_frame (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (piv : ∀ q j : Fin 3,A q 0 j.succ=if q=j then 1 else 0) (h b : O)
    (three : (3:O)=h^3*b) (small : residue O (∑ i,A i 0 0)=1)
    (W : Fin 3 → Fin 9 → O) (x : Fin 18 → O) (lifted : ∀ q l,pack (A q) l=atScale h W x q l)
    (a : Probe) (usable : admissible a) : h^4∣(slice a W x).eval h := by
  let I : Ideal O := Ideal.span {h^4}
  let g := Ideal.Quotient.mk I
  have eq : (fun q => pack (A q))=atScale h W x := funext (fun q => funext (lifted q))
  obtain ⟨direct_ok,marked_ok⟩ := U180.from_level f inj A sy lv piv I h b
    (Ideal.subset_span (Set.mem_singleton _)) three small
  rw [eval,←eq]
  cases a with
  | raw s u v w =>
    change s=0 ∨ s=1 at usable
    have good : (s:O)=0 ∨ (s:O)=1 := by rcases usable with rfl|rfl <;> simp
    change h^4∣direct (s:O) ![(u:O),v,w] (fun q => pack (A q))
    rw [direct_ok _ _ good]; exact dvd_zero _
  | divided j =>
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    change g (marked j (fun q => pack (A q)))=0
    rw [U1.marked_map]; exact marked_ok j
end U18
namespace U66
theorem lift_root {F Γ:Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v:Valuation F Γ) (r:IsLocalRing.ResidueField v.valuationSubring) (hr:r^2+1=0) :
    ∃ i:v.valuationSubring, i^2+1=0 ∧ IsLocalRing.residue _ i=r := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:F) (n:=2) (by decide)
  have vz : v z ^ 2=1 := by rw [←v.map_pow,hz,v.map_neg,v.map_one]
  have le : v z ≤ 1 := by
    by_contra h
    have gt : 1 < v z := lt_of_not_ge h
    have more : 1 < v z * v z := calc
      1 < v z := gt
      _ = v z * 1 := (mul_one _).symm
      _ ≤ v z * v z := by gcongr
    simpa [←pow_two,vz] using more
  let a:v.valuationSubring:=⟨z,(v.mem_valuationSubring_iff _).mpr le⟩
  have ha:a^2+1=0 := by
    apply Subtype.ext
    change z^2+1=0
    linear_combination hz
  let π:=IsLocalRing.residue v.valuationSubring
  have rt:(π a)^2+1=0 := by simpa using congrArg π ha
  have pair:(r-π a)*(r+π a)=0 := by linear_combination hr-rt
  rcases mul_eq_zero.mp pair with pos|neg
  · exact ⟨a,ha,(sub_eq_zero.mp pos).symm⟩
  · exact ⟨-a,by linear_combination ha,by change π (-a)=r; rw [map_neg]; linear_combination -neg⟩
end U66
namespace U148
open Matrix IsLocalRing U68.IntegralReduction
open U68.DirectModel
open U25 U144
open U16 (free)
variable {F Γ : Type*} [Field F] [CharZero F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
def localModel {O : Type*} [CommRing O] [IsLocalRing O] (f : O →+* F) (W : Fin 3 → Fin 9 → O) :=
  ∃ N : Fin 3 → FourMatrix O,(∀ q i j,N q i j=N q j i) ∧
    (∀ z,translated (combine (mapped f N) z) 1=24) ∧ (∀ i j : Fin 3,N i 0 j.succ=if i=j then 1 else 0) ∧
    (∀ i j,residue O (pack (N i) j)=residue O (W i j)) ∧
    ∃ (h d b : O) (w : Fin 3 × Fin 6 → O),h≠0 ∧ residue O h=0 ∧ (∑ i,N i 0 0)-1=h*d ∧
      (3:O)=h^3*b ∧ residue O b=(residue O d)^3 ∧
      (∀ j,pack (N j.1) (free j.2)-W j.1 (free j.2)=h*w j) ∧ ∃ j,residue O (w j)≠0
end U148
namespace U178
open Matrix IsLocalRing U68.IntegralReduction
open U25
open U16 (free)
open U179 U13 U18
open U148
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F]
def front (i : Fin 3) : Fin 9 := ⟨i.val,by omega⟩
def flat (q : Fin 3) (j : Fin 6) : Fin 18 := ⟨6*q.val+j.val,by omega⟩
def coords (i : Fin 18) : Fin 3 × Fin 6 := (⟨i.val/6,by omega⟩,⟨i.val % 6,by omega⟩)
private theorem lifted (A : Fin 3 → FourMatrix O) (W : Fin 3 → Fin 9 → O) (h : O)
    (w : Fin 3 × Fin 6 → O) (piv : ∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0)
    (fixed : ∀ q j,W q (front j)=if q=j then 1 else 0)
    (parts : ∀ j,pack (A j.1) (free j.2)-W j.1 (free j.2)=h*w j) :
    ∀ q l,pack (A q) l=atScale h W (w ∘ coords) q l := by
  have top (q j) : pack (A q) (front j)=atScale h W (w ∘ coords) q (front j) := by
    have v : pack (A q) (front j)=A q 0 j.succ := by fin_cases j <;> rfl
    have zero : fill (w ∘ coords) q (front j)=0 := by fin_cases j <;> rfl
    simp [atScale,zero,fixed,piv,v]
  have other (q j) : pack (A q) (free j)=atScale h W (w ∘ coords) q (free j) := by
    have ev : fill (w ∘ coords) q (free j)=w (q,j) := by fin_cases q <;> fin_cases j <;> rfl
    rw [atScale,ev]
    linear_combination parts (q,j)
  intro q l
  fin_cases l
  exact top q 0
  exact top q 1
  exact top q 2
  exact other q 0
  exact other q 1
  exact other q 2
  exact other q 3
  exact other q 4
  exact other q 5
theorem from_model (f : O →+* F) (inj : Function.Injective f) (W : Fin 3 → Fin 9 → O)
    (fixed : ∀ q j,W q (front j)=if q=j then 1 else 0) (saw : localModel f W) :
    ∃ (h d b : O) (x : Fin 18 → O),h≠0 ∧ residue O h=0 ∧ (3:O)=h^3*b ∧
      residue O b=(residue O d)^3 ∧ (∃ i,residue O (x i)≠0) ∧
      ((∑ q,atScale h W x q 6)-1=h*d) ∧ ∀ a,admissible a → h^4∣(slice a W x).eval h := by
  obtain ⟨A,sy,lv,piv,_,h,d,b,w,nz,sh,tag,three,rb,parts,alive⟩ := saw
  have pack_eq := lifted A W h w piv fixed parts
  have small : residue O (∑ i,A i 0 0)=1 := by
    have e := congrArg (residue O) tag
    simp only [map_sub,map_mul,map_one,sh,zero_mul] at e
    exact sub_eq_zero.mp e
  refine ⟨h,d,b,w ∘ coords,nz,sh,three,rb,?_,?_,fun a => from_frame f inj A sy lv piv h b three small W _ pack_eq a⟩
  · obtain ⟨⟨q,j⟩,hj⟩ := alive
    refine ⟨flat q j,?_⟩
    have e : coords (flat q j)=(q,j) := by fin_cases q <;> fin_cases j <;> rfl
    simpa [Function.comp_apply,e] using hj
  · have eq (q) : A q 0 0=atScale h W (w ∘ coords) q 6 := pack_eq q 6
    simpa only [eq] using tag
end U178
namespace U5
open U7 U179
variable {R S : Type*} [CommRing R] [CommRing S]
def jetMap (g : R →+* S) : Jet R →+* Jet S where
  toFun a := ⟨g a.c0,g a.c1,g a.c2,g a.c3⟩
  map_zero' := by change (⟨g 0,g 0,g 0,g 0⟩:Jet S)=⟨0,0,0,0⟩; simp
  map_one' := by change (⟨g 1,g 0,g 0,g 0⟩:Jet S)=⟨1,0,0,0⟩; simp
  map_add' a b := by
    change (⟨g (a.c0+b.c0),g (a.c1+b.c1),g (a.c2+b.c2),g (a.c3+b.c3)⟩:Jet S)=_
    simp only [map_add]; rfl
  map_mul' a b := by
    change (⟨g (a.c0*b.c0),g (a.c0*b.c1+a.c1*b.c0),g (a.c0*b.c2+a.c1*b.c1+a.c2*b.c0),
      g (a.c0*b.c3+a.c1*b.c2+a.c2*b.c1+a.c3*b.c0)⟩:Jet S)=_
    simp only [map_add,map_mul]; rfl
theorem mapped (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    jetMap g (sample a W x)=sample a (fun q l => g (W q l)) (g ∘ x) := by
  unfold sample
  rw [run_map]
  congr 1
  funext q l
  change (⟨g _,g (fill x q l),g 0,g 0⟩:Jet S)=_
  unfold fill
  split <;> simp
theorem first (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x : Fin 18 → R) :
    g (sample a W x).c1=(sample a (fun q l => g (W q l)) (g ∘ x)).c1 :=
  congrArg Jet.c1 (mapped g a W x)
end U5
namespace U74
open Matrix IsLocalRing U179 U13
open U18 U178
variable {O K : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing K]
theorem span {n d : ℕ} (g : K →+* ResidueField O) (p : Fin n → Probe)
    (V : Fin 3 → Fin 9 → K) (W : Fin 3 → Fin 9 → O) (agrees : ∀ q l,g (V q l)=residue O (W q l))
    (J : Fin n → Fin 18 → K) (B : Fin 18 → Fin n → K) (D : Fin d → Fin 18 → K) (E : Fin d → Fin 18 → K)
    (checked : ∀ r j,slope (p r) V j=J r j)
    (relation : ∀ i j,(∑ r,B i r*J r j)+(∑ q,D q i*E q j)=(if i=j then 1 else 0))
    (h b : O) (w : Fin 18 → O) (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (constants : ∀ r,(3:O)∣run (p r) W) (van : ∀ r,h^4∣(slice (p r) W w).eval h) :
    ∃ x : Fin d → ResidueField O,∀ i,residue O (w i)=∑ q,g (D q i)*x q := by
  apply U9.span g p V J B D E checked relation ((residue O) ∘ w)
  intro r
  obtain ⟨c,hc⟩ := constants r
  have ret := U19.consequences h b c (slice (p r) W w) nz sh three
    ((constant (p r) W w).trans hc) (van r)
  have e : residue O (sample (p r) W w).c1=0 := by simpa only [first] using ret.1
  rw [U5.first] at e
  simpa only [agrees] using e
end U74
namespace U29
open  U28 U25
open U11 U14 U7
variable {S : Type*} [CommRing S]
theorem chart_hom [CharP S 3] (i : S) (root : i^2= -1) : ∃ g : K →+* S,g imag=i := by
  letI : Algebra (ZMod 3) S := (ZMod.castHom (by simp) S).toAlgebra
  have h : i*i=(-1:ZMod 3) • (1:S)+(0:ZMod 3) • i := by simpa [pow_two] using root
  let f : K →ₐ[ZMod 3] S := QuadraticAlgebra.lift ⟨i,h⟩
  refine ⟨f.toRingHom,?_⟩
  change (0:ZMod 3) • (1:S)+(1:ZMod 3) • i=i
  simp
end U29
namespace U30
open IsLocalRing U179 U25
open U178 U18
open U13 U148
open U28 (K imag)
open U32 (probes digit jac extract tangents operations)
variable {O F R S : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F] [CommRing R] [CommRing S]
theorem map_cross (f : R →+* S) (v : R) (q : Fin 3) (l : Fin 9) : f (cross v q l)=cross (f v) q l := by
  fin_cases q <;> fin_cases l <;> simp [cross,map_ofNat]
abbrev G := QuadraticAlgebra ℤ (-1) 0
def gauss : G := ⟨0,1⟩
def carry (r : Fin 18) : G := let a := run (probes r) (cross gauss); ⟨a.re/3,a.im/3⟩
private theorem integers : ∀ r : Fin 18,run (probes r) (cross gauss)=3*carry r := by decide +kernel
theorem constants (i : R) (root : i^2= -1) (r : Fin 18) : (3:R)∣run (probes r) (cross i) := by
  have h : i*i=(-1:ℤ) • (1:R)+(0:ℤ) • i := by simpa [pow_two] using root
  let f : G →+* R := (QuadraticAlgebra.lift ⟨i,h⟩).toRingHom
  have v : f gauss=i := by change (0:ℤ) • (1:R)+(1:ℤ) • i=i; simp
  refine ⟨f (carry r),?_⟩
  have eq := congrArg f (integers r)
  rw [run_map] at eq
  simpa only [map_cross,v,map_mul,map_ofNat] using eq
private theorem legal : ∀ r : Fin 18,admissible (probes r) := by intro r; fin_cases r <;> simp [probes,admissible]
theorem from_model (f : O →+* F) (inj : Function.Injective f) (i : O) (root : i^2+1=0) (saw : localModel f (cross i)) :
    ∃ (g : K →+* ResidueField O) (h d b : O) (w : Fin 18 → O) (x : Fin 5 → ResidueField O),
      g imag=residue O i ∧ h≠0 ∧ residue O h=0 ∧ (3:O)=h^3*b ∧ residue O b=(residue O d)^3 ∧
      (∃ j,residue O (w j)≠0) ∧ ((∑ q,atScale h (cross i) w q 6)-1=h*d) ∧
      (∀ r,h^4∣(slice (probes r) (cross i) w).eval h) ∧
      ∀ j,residue O (w j)=∑ q,g (digit (tangents q) j)*x q := by
  have ri : i^2= -1 := by linear_combination root
  have rv : (residue O i)^2= -1 := by simpa using congrArg (residue O) ri
  obtain ⟨g,gi⟩ := U29.chart_hom (residue O i) rv
  have pivot (q j) : cross i q (front j)=(if q=j then 1 else 0) := by fin_cases q <;> fin_cases j <;> rfl
  obtain ⟨h,d,b,w,nz,sh,three,rb,nw,tag,all⟩ := U178.from_model f inj _ pivot saw
  have ev (r) := all (probes r) (legal r)
  obtain ⟨x,hx⟩ := U74.span g probes U32.W (cross i)
    (fun q l => by change g (cross imag q l)=residue O (cross i q l); rw [map_cross,map_cross,gi])
    (fun r j => digit (jac r) j) (fun j r => digit (operations j) r) (fun q j => digit (tangents q) j)
    (fun q j => digit (extract q) j) U32.all_slopes U32.identity
    h b w nz sh three (constants i ri) ev
  exact ⟨g,h,d,b,w,x,gi,nz,sh,three,rb,nw,tag,ev,hx⟩
end U30
namespace U21
open Polynomial IsLocalRing U19
variable {R : Type*} [CommRing R] {n : ℕ}
noncomputable def mix (p : Fin n → R[X]) (L M : Fin n → R) : R[X] :=
  ∑ i,(C (L i)*p i+X*(C (M i)*p i))
theorem zero (p : Fin n → R[X]) (L M : Fin n → R) :
    (mix p L M).coeff 0=∑ i,L i*(p i).coeff 0 := by
  simp [mix,finsetSum_coeff,coeff_C_mul,coeff_X_mul_zero]
theorem succ (p : Fin n → R[X]) (L M : Fin n → R) (d : ℕ) :
    (mix p L M).coeff (d+1)=∑ i,(L i*(p i).coeff (d+1)+M i*(p i).coeff d) := by
  simp [mix,finsetSum_coeff,coeff_C_mul,coeff_X_mul]
theorem divisible (h : R) (p : Fin n → R[X]) (L M : Fin n → R) (van : ∀ i,h^4∣(p i).eval h) :
    h^4∣(mix p L M).eval h := by
  simp only [mix,eval_finsetSum,eval_add,eval_mul,eval_C,eval_X]
  exact Finset.dvd_sum (fun i _ => dvd_add (dvd_mul_of_dvd_right (van i) _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (van i) _) _))
theorem coefficients [IsDomain R] [IsLocalRing R] (h b : R) (nz : h≠0) (sh : residue R h=0)
    (three : (3:R)=h^3*b) (p : Fin n → R[X]) (L M c : Fin n → R)
    (cts : ∀ i,(p i).coeff 0=3*c i) (van : ∀ i,h^4∣(p i).eval h) :
    let a := fun d => ∑ i,(L i*(p i).coeff (d+1)+M i*(p i).coeff d)
    ((3:R)∣a 0 → residue R (a 1)=0) ∧
    ((3:R)∣a 0 → (3:R)∣a 1 → residue R (a 2)+residue R b*residue R (∑ i,L i*c i)=0) := by
  have const : (mix p L M).coeff 0=3*∑ i,L i*c i := by
    rw [zero,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [cts]; ring
  have vars := (consequences h b _ (mix p L M) nz sh three const (divisible h p L M van)).2
  simpa only [succ p L M 0,succ p L M 1,succ p L M 2] using vars
end U21
namespace U17
open IsLocalRing U7 U5
open U13 U179
variable {O K : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing K] {n : ℕ}
private theorem contracted {S : Type*} [CommRing S] (g : K →+* S) (J : Fin n → Fin 18 → K)
    (L : Fin n → K) (zero : ∀ j,(∑ r,L r*J r j)=0) (x : Fin 18 → S) :
    (∑ r,g (L r)*(∑ j,g (J r j)*x j))=0 := by
  simp only [Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,←map_sum,zero,map_zero,zero_mul,Finset.sum_const_zero]
theorem vanishing (p : Fin n → Probe) (V : Fin 3 → Fin 9 → K) (W : Fin 3 → Fin 9 → O)
    (g : K →+* ResidueField O) (s : K →+* O ⧸ Ideal.span {(3:O)})
    (agree : ∀ q l,g (V q l)=residue O (W q l))
    (mod3 : ∀ q l,s (V q l)=Ideal.Quotient.mk (Ideal.span {(3:O)}) (W q l))
    (J : Fin n → Fin 18 → K) (checked : ∀ r j,slope (p r) V j=J r j)
    (L : Fin n → K) (lifts : Fin n → O) (redL : ∀ r,residue O (lifts r)=g (L r))
    (modL : ∀ r,Ideal.Quotient.mk (Ideal.span {(3:O)}) (lifts r)=s (L r))
    (zero : ∀ j,(∑ r,L r*J r j)=0) (h b : O) (w : Fin 18 → O)
    (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (constants : ∀ r,(3:O)∣run (p r) W) (van : ∀ r,h^4∣(slice (p r) W w).eval h) :
    (∑ r,g (L r)*(sample (p r) (fun q l => g (V q l)) ((residue O) ∘ w)).c2)=0 := by
  let I : Ideal O := Ideal.span {(3:O)}
  let ρ := Ideal.Quotient.mk I
  let P := fun r => slice (p r) W w
  have killed : (3:O)∣∑ r,lifts r*(P r).coeff 1 := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    change ρ (∑ r,lifts r*(P r).coeff 1)=0
    simp only [map_sum,map_mul,P,U13.first,U5.first]
    have agree3 : (fun q l => ρ (W q l))=fun q l => s (V q l) := funext (fun q => funext (fun l => (mod3 q l).symm))
    have mL (r) : ρ (lifts r)=s (L r) := modL r
    simp only [mL,agree3,derivative,checked]
    exact contracted s J L zero _
  choose c hc using constants
  have mix := (U21.coefficients h b nz sh three P lifts (fun _ => 0) c
    (fun r => (constant _ _ _).trans (hc r)) van).1
  simp only [zero_mul,add_zero] at mix
  have obs := mix killed
  have same (r) : residue O ((P r).coeff 2)=(sample (p r) (fun q l => g (V q l)) ((residue O) ∘ w)).c2 := by
    rw [show (P r).coeff 2=(sample (p r) W w).c2 from second _ _ _]
    have e : residue O (sample (p r) W w).c2=(sample (p r) (fun q l => residue O (W q l)) ((residue O) ∘ w)).c2 :=
      congrArg Jet.c2 (mapped (residue O) (p r) W w)
    simpa only [agree] using e
  simpa only [map_sum,map_mul,redL,same] using obs
end U17
namespace U35
open IsLocalRing U28
variable {O S : Type*} [CommRing O] [CommRing S]
def intLift (i : O) (u : K) : O := (u.re.val:O)+(u.im.val:O)*i
private theorem digits : ∀ a b : ZMod 3,(a.val:K)+(b.val:K)*imag=(⟨a,b⟩:K) := by decide +kernel
theorem agrees (g : K →+* S) (f : O →+* S) (i : O) (root : g imag=f i) (u : K) :
    f (intLift i u)=g u := by
  obtain ⟨a,b⟩ := u
  have eq := congrArg g (digits a b)
  simpa only [intLift,map_add,map_mul,map_natCast,root] using eq
theorem maps [IsLocalRing O] [CharP (ResidueField O) 3] (i : O) (root : i^2= -1) :
    ∃ s : K →+* O ⧸ Ideal.span {(3:O)},s imag=Ideal.Quotient.mk _ i := by
  let I := Ideal.span {(3:O)}
  let f := Ideal.Quotient.mk I
  rcases subsingleton_or_nontrivial (O ⧸ I) with sub|nt
  · letI : Subsingleton (O ⧸ I) := sub
    let s : K →+* O ⧸ I := {
      toFun := fun _ => 0
      map_zero' := rfl
      map_one' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }
    exact ⟨s,Subsingleton.elim _ _⟩
  · letI : Nontrivial (O ⧸ I) := nt
    have zero : (3:O ⧸ I)=0 := by
      rw [←map_ofNat f 3]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    letI : CharP (O ⧸ I) 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr zero
    apply U29.chart_hom
    simpa only [map_pow,map_neg,map_one] using congrArg f root
end U35
namespace U31
open IsLocalRing U179 U25
open U148 U33
open U32 (K W probes jac digit)
open U34 (D L)
open U28 (imag)
open U15 (tangent)
open U195 (test)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
theorem impossible (f : O →+* F) (inj : Function.Injective f) (i : O) (root : i^2+1=0) (seen : localModel f (cross i)) : False := by
  let k := ResidueField O
  have ri : i^2= -1 := by linear_combination root
  obtain ⟨g,h,d,b,w,x,gi,nz,sh,three,_,nw,_,van,hx⟩ := U30.from_model f inj i root seen
  obtain ⟨s,si⟩ := U35.maps i ri
  let ρ := Ideal.Quotient.mk (Ideal.span {(3:O)})
  have agree (q l) : g (W q l)=residue O (cross i q l) := by
    change g (cross imag q l)=_
    rw [U30.map_cross,U30.map_cross,gi]
  have mod3 (q l) : s (W q l)=ρ (cross i q l) := by
    change s (cross imag q l)=_
    rw [U30.map_cross,U30.map_cross,si]
  have direction : (residue O) ∘ w=tangent g D x := funext hx
  have zero (m : Fin 5) : test g probes W D (L m) x=0 := by
    let lifts := fun r => U35.intLift i (L m r)
    have e := U17.vanishing probes W (cross i) g s agree mod3
      (fun r j => digit (jac r) j) U32.all_slopes (L m) lifts
      (fun r => U35.agrees g (residue O) i gi (L m r))
      (fun r => U35.agrees s ρ i si (L m r))
      (U34.first_zero m) h b w nz sh three
      (U30.constants i ri) van
    simpa only [direction,test] using e
  have two : IsUnit (2:ResidueField O) := by
    have eq : (2:ResidueField O)= -1 := by linear_combination CharP.cast_eq_zero (ResidueField O) 3
    rw [eq]; exact isUnit_one.neg
  have erase {z : ResidueField O} (a : z^2=0) : z=0 := by by_contra n; exact pow_ne_zero 2 n a
  have a (j : Fin 3) : x (pick (firstSlot j))=0 := erase ((first g two j x).symm.trans (zero _))
  let u : Fin 2 → ResidueField O := ![x 1,x 2]
  have rest : x=embed u := by
    funext j; fin_cases j
    exact a 0
    rfl
    rfl
    exact a 1
    exact a 2
  have b0 (j : Fin 2) : u j=0 := by
    have eq := zero (lastSlot j)
    rw [rest] at eq
    exact erase ((last g two j u).symm.trans eq)
  have none : x=0 := by rw [rest]; funext j; fin_cases j <;> simp [embed,b0]
  obtain ⟨j,nj⟩ := nw
  apply nj
  simpa [none] using hx j
end U31
namespace U133
open U179 U25
abbrev K := ZMod 3
def W : Fin 3 → Fin 9 → K := n0
def probes : Fin 18 → Probe := ![.divided 1,.divided 2,.raw 1 0 0 1,.raw 1 0 0 2,.raw 1 0 1 0,.raw 1 0 2 0,.raw 1 1 0 0,.raw 1 2 0 0,.raw 1 0 1 1,.raw 1 0 1 2,.raw 1 0 2 1,.raw 1 0 2 2,.raw 1 1 0 1,.raw 1 1 0 2,.raw 1 1 1 0,.raw 1 1 2 0,.raw 1 2 0 1,.raw 0 0 2 0]
def jac : Fin 18 → ℕ := ![200746322,200569256,0,187598673,411885,244944,241,336,294290010,360061848,351004752,331009740,121700218,359785936,257690,89179,350751408,0]
def tangents : Fin 6 → ℕ := ![28,21,20412,15309,14880348,11160261]
def extract : Fin 6 → ℕ := ![1,3,729,2187,531441,1594323]
def operations : Fin 18 → ℕ := ![0,0,185113,14506755,29144696,14509671,0,0,14796918,446634,446229,29144691,0,0,524934,29125386,14514768,197154]
def digit (v j : ℕ) : K := ((v/3^j % 3:ℕ):ZMod 3)
def checked (r : Fin 18) := ∀ i : Fin 18,slope (probes r) W i=digit (jac r) i
private theorem readSlope (r i : Fin 18) :
    slope (probes r) W i=(U32.quick (probes r) W (U14.axis i)).1 :=
  congrArg Prod.fst (U32.quickEq (probes r) W (U14.axis i))
theorem identity : ∀ i j : Fin 18,
    (∑ r : Fin 18,digit (operations i) r*digit (jac r) j)+
    (∑ q : Fin 6,digit (tangents q) i*digit (extract q) j)=(if i=j then 1 else 0) := by
  decide +kernel
end U133
namespace U133
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 14000 in
theorem first_polar_gradient : checked 0 := by unfold checked; decide +kernel
end U133
namespace U133
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient1 : checked 1 := by unfold checked; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient2 : checked 2 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient3 : checked 3 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient4 : checked 4 := by unfold checked; simp only [readSlope]; decide +kernel
end U133
namespace U133
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient5 : checked 5 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient6 : checked 6 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient7 : checked 7 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient8 : checked 8 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient9 : checked 9 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient10 : checked 10 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient11 : checked 11 := by unfold checked; simp only [readSlope]; decide +kernel
end U133
namespace U133
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient12 : checked 12 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient13 : checked 13 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient14 : checked 14 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient15 : checked 15 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient16 : checked 16 := by unfold checked; simp only [readSlope]; decide +kernel
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem gradient17 : checked 17 := by unfold checked; simp only [readSlope]; decide +kernel
theorem all_slopes (r : Fin 18) : checked r := by
  fin_cases r
  exact first_polar_gradient
  exact gradient1
  exact gradient2
  exact gradient3
  exact gradient4
  exact gradient5
  exact gradient6
  exact gradient7
  exact gradient8
  exact gradient9
  exact gradient10
  exact gradient11
  exact gradient12
  exact gradient13
  exact gradient14
  exact gradient15
  exact gradient16
  exact gradient17
end U133
namespace U135
open U179 U15
open U133 (K W probes jac tangents digit)
def D (j : Fin 6) (i : Fin 18) := digit (tangents j) i
def positions : Fin 21 → ℕ := ![1,4,10,28,82,244,3,12,30,84,246,9,36,90,252,27,108,270,81,324,243]
def x (t : Fin 21) (j : Fin 6) := digit (positions t) j
def directions : Fin 21 → ℕ := ![28,49,20440,15337,14880376,11160289,21,20433,15330,14880369,11160282,20412,35721,14900760,11180673,15309,14895657,11175570,14880348,26040609,11160261]
def weights : Fin 3 → ℕ := ![130780015,129140163,244571834]
def L (m : Fin 3) (r : Fin 18) := digit (weights m) r
def entries : Fin 18 → ℕ := ![110814,245000916,0,0,187073820,187073820,88212,88212,4840961949,4711821786,4711821786,4840961949,4783057455,4782998406,0,187148910,4782998406,187073820]
def checked (r : Fin 18) := ∀ t : Fin 21,
  (sample (probes r) W (fun i => digit (directions t) i)).c2=digit (entries r) t
theorem direction : ∀ t : Fin 21,∀ i : Fin 18,tangent (RingHom.id K) D (x t) i=digit (directions t) i := by decide +kernel
theorem first_zero : ∀ m : Fin 3,∀ j : Fin 18,(∑ r,L m r*digit (jac r) j)=0 := by decide +kernel
end U135
namespace U69
open U143 U65 U11 U12
open U142 U180 U179 U7
open U68.IntegralReduction (combine)
variable {R : Type*} [CommRing R]
abbrev V (R : Type*) := Fin 3 → R
def sm (A : V R) := A 0 + A 1 + A 2
def at3 (A X : V R) := A 0*X 0 + A 1*X 1 + A 2*X 2
def row (x y z l u : R) : Fin 9 → R :=
  ![x,y,z,2*x-y+l,z+u,z-u,2*x-y+l,y,x]
def B (L U : V R) (i : Fin 3) :=
  let X := U12.basis (R:=R) i
  row (X 0) (X 1) (X 2) (L i) (U i)
def rr (L X : V R) := 2*X 0-X 1+at3 L X
def T (L U X : V R) : Tail R :=
  ![X 1,X 0,0,rr L X,X 2+at3 U X,X 2-at3 U X]
def w (L U : V R) : V R := fun i => sm U*L i-sm L*U i
def pair (W : V R) (T : Tail R) (U : V R) :=
  W 0*(T 0*U 0+T 3*U 1+T 4*U 2)+
  W 1*(T 3*U 0+T 1*U 1+T 5*U 2)+
  W 2*(T 4*U 0+T 5*U 1+T 2*U 2)
def rawVal (s x y l u : R) := u^2*((x-y)^2+(s-x-y)*l+l^2)+s*l^3
def markVal (L U : V R) (j : Fin 3) :=
  -sm U*U j+pair (w L U) (T L U (U12.basis j)) U

variable [CharP R 3]
set_option maxHeartbeats 1500000 in
private theorem raw_eq (s : R) (X L U : V R) :
    direct s X (B L U)=rawVal s (X 0) (X 1) (at3 L X) (at3 U X) := by
  have lin : (fun j => ∑ q,X q*B L U q j)=row (X 0) (X 1) (X 2) (at3 L X) (at3 U X) := by
    funext j
    fin_cases j <;> simp [B,row,at3,basis,Fin.sum_univ_three] <;> ring
  have eq (x y z l u : R) : value s (row x y z l u)=rawVal s x y l u := by
    simp [value,row,physical,block,tailOf,permTail,cofForm,rawVal]
    grobner
  rw [direct,lin,eq]
set_option maxHeartbeats 1300000 in
private theorem matrixAt (L U X : V R) :
    combine (fun q => physical (B L U q)) X=block (rr L X) X (T L U X) := by
  have ph (x y z l u : R) : physical (row x y z l u)=
      block (2*x-y+l) ![x,y,z] ![y,x,0,2*x-y+l,z+u,z-u] := by
    simp [physical,row]
    congr 1 <;> simp <;> grobner
  refine Matrix.ext ?_
  simp [everyFour,combine,B,ph,block,T,rr,at3,basis,Fin.sum_univ_three]
  and_intros <;> grobner
private def q0 (b d : R) (W U X : V R) :=
  X 0*X 1+b*(X 2)^2+d*(X 0-X 1)*X 2+at3 W X*at3 U X
private theorem qAt (L U : V R) :
    qval ![0,0,-1,sm L,sm U,-sm U] (rr L) (T L U)=q0 (sm L) (sm U) (w L U) U := by
  have pol (x y z l u b d : R) :
      -16*(2*x-y+l)^2-U143.derivative ![y,x,0,2*x-y+l,z+u,z-u] ![0,0,-1,b,d,-d]=
        x*y+b*z^2+d*(x-y)*z+(d*l-b*u)*u := by
    simp [U143.derivative]
    grobner
  funext X
  have aw : at3 (w L U) X=sm U*at3 L X-sm L*at3 U X := by unfold at3 w; ring
  unfold qval q0
  rw [aw]
  exact pol _ _ _ _ _ _ _
set_option maxHeartbeats 1200000 in
private theorem contractAt (b d : R) (W U : V R) (H : Tail R) :
    contraction (reconstructH (q0 b d W U)) H=
      H 3+b*H 2+d*(H 4-H 5)+pair W H U := by
  simp [contraction,reconstructH,q0,basis,at3,pair]
  grobner
set_option maxHeartbeats 1200000 in
private theorem markAt (j : Fin 3) (L U : V R) :
    marked j.succ (B L U)=markVal L U j := by
  let A := fun q => physical (B L U q)
  have hn : (fun X => combine A X 0 0)=rr L := by
    funext X
    rw [show combine A X=_ from matrixAt L U X]
    rfl
  have hv : (fun X => tailOf (combine A X))=T L U := by
    funext X
    rw [show combine A X=_ from matrixAt L U X]
    funext n; fin_cases n <;> rfl
  have ht : (fun i => tailOf (combine A (fun _ => 1)) i-1)=
      ![0,0,-1,sm L,sm U,-sm U] := by
    rw [show combine A (fun _ => 1)=_ from matrixAt L U _]
    funext i; fin_cases i <;> simp [tailOf,block,T,rr,sm,at3] <;> grobner
  simp only [marked,U142.residual,Fin.cases_succ]
  change contraction (reconstructH (qval (fun i => tailOf (combine A (fun _ => 1)) i-1)
    (fun X => combine A X 0 0) (fun X => tailOf (combine A X))))
    (tailOf (combine A (basis j)))-16*combine A (basis j) 0 0=_
  rw [ht,hn,hv,qAt,contractAt,show tailOf (combine A (basis j))=_ from congrFun hv (basis j),
    show combine A (basis j) 0 0=_ from congrFun hn (basis j)]
  have au : at3 U (basis j)=U j := by fin_cases j <;> simp [at3,basis]
  simp [markVal,T,au]
  grobner
def fast (p : Probe) (L U : V R) : R :=
  match p with
  | .raw s x y z => rawVal s x y (at3 L ![(x:R),y,z]) (at3 U ![(x:R),y,z])
  | .divided j => if j=1 then markVal L U 0 else if j=2 then markVal L U 1 else marked j (B L U)
private theorem fast_eq (p : Probe) (L U : V R) : run p (B L U)=fast p L U := by
  cases p with
  | raw s x y z => exact raw_eq _ ![(x:R),y,z] _ _
  | divided j =>
    fin_cases j
    · rfl
    · exact markAt 0 L U
    · exact markAt 1 L U
    · rfl
open U133 (K digit)
abbrev J := Jet K
def left (n : ℕ) (i : Fin 3) : J := ⟨0,digit n (6*i.val),0,0⟩
def right (n : ℕ) (i : Fin 3) : J := ⟨0,digit n (6*i.val+1),0,0⟩
theorem atJet (p : Probe) (L U : V J) : run p (B L U)=fast p L U := by
  letI : Nontrivial J := ⟨0,1,by decide +kernel⟩
  letI : CharP J 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by decide +kernel)
  exact fast_eq p L U
end U69
namespace U135
open U179 U69
open U133 (W probes digit)
set_option maxRecDepth 14000 in
private theorem input2 : ∀ (t : Fin 21) (q : Fin 3) (l : Fin 9),
    (⟨W q l,fill (fun i => digit (directions t) i) q l,0,0⟩ : J)=
      B (left (directions t)) (right (directions t)) q l := by decide +kernel
set_option maxRecDepth 14000 in
private theorem table2 : ∀ (r : Fin 18) (t : Fin 21),
    (fast (probes r) (left (directions t)) (right (directions t))).c2=digit (entries r) t := by decide +kernel
theorem all_rows (r : Fin 18) : checked r := by
  intro t
  have h := funext (fun q => funext (input2 t q))
  rw [sample,h,atJet]
  exact table2 r t
end U135
namespace U0
open MvPolynomial U7 U4
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
def step (x y : S) : Jet S := ⟨0,x,y,0⟩
noncomputable def bend (g : R →+* S) (x y : Fin n → S) : MvPolynomial (Fin n) R →+* Jet S :=
  eval₂Hom (Jet.const.comp g) (fun i => step (x i) (y i))
theorem coefficients (g : R →+* S) (v w : Fin n → S) (p : MvPolynomial (Fin n) R) :
    (bend g v w p).c0=(ray g v p).c0 ∧ (bend g v w p).c1=(ray g v p).c1 ∧
    (bend g v w p).c2=(ray g v p).c2+(ray g w p).c1 ∧
    (bend g v w p).c3=(ray g v p).c3+(ray g (v+w) p).c2-(ray g v p).c2-(ray g w p).c2 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [bend,step,ray,Jet.const,Jet.pure]
  | add p q hp hq =>
    obtain ⟨p0,p1,p2,p3⟩ := hp
    obtain ⟨q0,q1,q2,q3⟩ := hq
    simp only [map_add]
    change _+_=_+_ ∧ _+_=_+_ ∧ _+_=_+_+(_+_) ∧ _+_=_+_+(_+_)-(_+_)-(_+_)
    rw [p0,p1,p2,p3,q0,q1,q2,q3]; constructor <;> try rfl
    exact ⟨rfl,by ring,by ring⟩
  | mul_X p i hp =>
    obtain ⟨p0,p1,p2,_⟩ := hp
    obtain ⟨c,l,_,_,hs⟩ := simultaneous g p
    have a0 : (ray g v p).c0=(ray g w p).c0 := (hs v).1.trans (hs w).1.symm
    have a1 : (ray g (v+w) p).c1=(ray g v p).c1+(ray g w p).c1 := by
      simp [fun x => (hs x).2.1,linear,mul_add,Finset.sum_add_distrib]
    have X0 (u : Fin n → S) : ray g u (X i)=atom (u i) := by simp [ray]
    simp only [map_mul,X0,show bend g v w (X i)=step (v i) (w i) by simp [bend]]
    change _*0=_*0 ∧ _*(v i)+_*0=_*(v i)+_*0 ∧
      _*(w i)+_*(v i)+_*0=(_*0+_*(v i)+_*0)+(_*(w i)+_*0) ∧
      _*0+_*(w i)+_*(v i)+_*0=(_*0+_*0+_*(v i)+_*0)+(_*0+_*((v+w) i)+_*0)-
        (_*0+_*(v i)+_*0)-(_*0+_*(w i)+_*0)
    simp only [mul_zero,add_zero,zero_add,p0,p1,p2,a0,a1,Pi.add_apply]
    exact ⟨trivial,trivial,by ring,by ring⟩
end U0
namespace U20
open Polynomial U7 U0 U179
open U13
variable {R S : Type*} [CommRing R] [CommRing S]
def curve (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → R) : Jet R :=
  run a (fun q l => ⟨W q l,fill x q l,fill y q l,0⟩)
noncomputable def path (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → R) : R[X] :=
  run a (fun q l => C (W q l)+X*C (fill x q l)+X^2*C (fill y q l))
theorem eval_path (h : R) (a : Probe) (W : Fin 3 → Fin 9 → R) (x y w : Fin 18 → R)
    (hw : ∀ i,w i=x i+h*y i) : (path a W x y).eval h=(slice a W w).eval h := by
  rw [U13.eval h a W w]
  change evalRingHom h (run a _)=_
  rw [run_map]
  congr 1; funext q l
  have hf : fill w q l=fill x q l+h*fill y q l := by unfold fill; split <;> simp [hw]
  simp [atScale,hf] <;> ring
theorem cut_path (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → R) :
    Jet.cut (path a W x y)=curve a W x y := by
  unfold path curve; rw [run_map]; congr 1; funext q l
  simp only [map_add,map_mul,map_pow,Jet.cut_C,Jet.cut_X,pow_two]
  have add (u v : Jet R) : u+v=⟨u.c0+v.c0,u.c1+v.c1,u.c2+v.c2,u.c3+v.c3⟩ := rfl
  have mul (u v : Jet R) : u*v=⟨u.c0*v.c0,u.c0*v.c1+u.c1*v.c0,
    u.c0*v.c2+u.c1*v.c1+u.c2*v.c0,u.c0*v.c3+u.c1*v.c2+u.c2*v.c1+u.c3*v.c0⟩ := rfl
  simp [add,mul,Jet.pure,Jet.param]
theorem read_bend (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → S) :
    bend g x y (U179.polynomial a W)=curve a (fun q l => g (W q l)) x y := by
  unfold U179.polynomial curve; rw [run_map]; congr 1; funext q l
  have e : bend g x y (fill MvPolynomial.X q l)=step (fill x q l) (fill y q l) := by
    unfold fill; split
    · rw [map_zero]; rfl
    · simp [bend]
  rw [map_add,show bend g x y (MvPolynomial.C (W q l))=Jet.pure (g (W q l)) by simp [bend,Jet.const],e]
  change (⟨g (W q l)+0,0+fill x q l,0+fill y q l,0+0⟩:Jet S)=_; simp
theorem coefficients (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → R) :
    (curve a W x y).c0=(sample a W x).c0 ∧ (curve a W x y).c1=(sample a W x).c1 ∧
    (curve a W x y).c2=(sample a W x).c2+(sample a W y).c1 ∧
    (curve a W x y).c3=(sample a W x).c3+(sample a W (x+y)).c2-(sample a W x).c2-(sample a W y).c2 := by
  simpa only [read_bend,U179.read,RingHom.id_apply] using
    U0.coefficients (RingHom.id R) x y (U179.polynomial a W)
theorem natural (g : R →+* S) (a : Probe) (W : Fin 3 → Fin 9 → R) (x y : Fin 18 → R) :
    U5.jetMap g (curve a W x y)=curve a (fun q l => g (W q l)) (g ∘ x) (g ∘ y) := by
  unfold curve; rw [run_map]; congr 1; funext q l
  change (⟨g _,g (fill x q l),g (fill y q l),g 0⟩:Jet S)=_
  unfold fill; split <;> simp
end U20
namespace U2
open MvPolynomial U7 U4
variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
def triple (g : R →+* S) (t : Fin n → Fin n → Fin n → R) (x : Fin n → S) :=
  ∑ i,∑ j,∑ k,g (t i j k)*x i*x j*x k
private theorem times_X (f : R →+* S) (p : MvPolynomial (Fin n) R)
    (b : Fin n → Fin n → R) (i : Fin n) (x : Fin n → S)
    (ok : (ray f x p).c2=bilinear f b x x) :
    (ray f x (p*X i)).c3=triple f (fun j k l => if l=i then b j k else 0) x := by
  rw [map_mul,show ray f x (X i)=atom (x i) by simp [ray]]
  change _*0+_*0+_*x i+_*0=_
  simp only [mul_zero,zero_add,add_zero,ok,bilinear,triple,Finset.sum_mul,
    apply_ite,map_zero,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
theorem simultaneous3 (g : R →+* S) (p : MvPolynomial (Fin n) R) :
    ∃ t : Fin n → Fin n → Fin n → R,
      (∀ x,(ray (RingHom.id R) x p).c3=triple (RingHom.id R) t x) ∧
       ∀ x,(ray g x p).c3=triple g t x := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun _ _ _ => 0,?_,?_⟩ <;> intro x <;> simp [ray,Jet.const,Jet.pure,triple]
  | add p q hp hq =>
    obtain ⟨t,a,b⟩ := hp
    obtain ⟨u,c,d⟩ := hq
    refine ⟨fun i j k => t i j k+u i j k,?_,?_⟩ <;> intro x <;> rw [map_add]
    · change _+_=_
      rw [a,c]; simp [triple,add_mul,Finset.sum_add_distrib]
    · change _+_=_
      rw [b,d]; simp [triple,add_mul,Finset.sum_add_distrib]
  | mul_X p i _ =>
    obtain ⟨_,_,b,r,s⟩ := simultaneous g p
    exact ⟨_,fun x => times_X _ p b i x (r x).2.2,fun x => times_X _ p b i x (s x).2.2⟩
def parts (t : Fin 3 → Fin 3 → Fin 3 → R) : Fin 10 → R :=
  ![t 0 0 0,t 1 1 1,t 2 2 2,t 0 0 1+t 0 1 0+t 1 0 0,t 0 1 1+t 1 0 1+t 1 1 0,
    t 0 0 2+t 0 2 0+t 2 0 0,t 0 2 2+t 2 0 2+t 2 2 0,
    t 1 1 2+t 1 2 1+t 2 1 1,t 1 2 2+t 2 1 2+t 2 2 1,
    t 0 1 2+t 0 2 1+t 1 0 2+t 1 2 0+t 2 0 1+t 2 1 0]
def cubic (a : Fin 10 → R) (v : Fin 3 → R) : R :=
  let x:=v 0
  let y:=v 1
  let z:=v 2
  a 0*x^3+a 1*y^3+a 2*z^3+a 3*x^2*y+a 4*x*y^2+a 5*x^2*z+a 6*x*z^2+
    a 7*y^2*z+a 8*y*z^2+a 9*x*y*z
theorem collect (g : R →+* S) (t : Fin 3 → Fin 3 → Fin 3 → R) (x : Fin 3 → S) :
    triple g t x=cubic (g ∘ parts t) x := by
  simp [triple,cubic,parts,Fin.sum_univ_three,Function.comp_apply]; ring
end U2
namespace U3
open MvPolynomial U4 U2
variable {R S : Type*} [CommRing R] [CommRing S]
def tests : Fin 10 → Fin 3 → R :=
  ![![1,0,0],![0,1,0],![0,0,1],![1,1,0],![1,-1,0],![1,0,1],![1,0,-1],
    ![0,1,1],![0,1,-1],![1,1,1]]
theorem determines (unit : IsUnit (2:R)) (a : Fin 10 → R) (van : ∀ t,cubic a (tests t)=0) : a=0 := by
  have z0 : a 0=0 := by simpa [cubic,tests] using van 0
  have z1 : a 1=0 := by simpa [cubic,tests] using van 1
  have z2 : a 2=0 := by simpa [cubic,tests] using van 2
  have rhs := van 9
  have cross (p q : R) (add : p+q=0) (sub : -p+q=0) : p=0 ∧ q=0 := by
    have pz : p=0 := by apply unit.mul_left_cancel; linear_combination add-sub
    exact ⟨pz,by simpa [pz] using add⟩
  obtain ⟨z3,z4⟩ := cross (a 3) (a 4)
    (by simpa [cubic,tests,z0,z1,z2] using van 3) (by simpa [cubic,tests,z0,z1,z2] using van 4)
  obtain ⟨z5,z6⟩ := cross (a 5) (a 6)
    (by simpa [cubic,tests,z0,z1,z2] using van 5) (by simpa [cubic,tests,z0,z1,z2] using van 6)
  obtain ⟨z7,z8⟩ := cross (a 7) (a 8)
    (by simpa [cubic,tests,z0,z1,z2] using van 7) (by simpa [cubic,tests,z0,z1,z2] using van 8)
  have z9 : a 9=0 := by simpa [cubic,tests,z0,z1,z2,z3,z4,z5,z6,z7,z8] using rhs
  funext j
  fin_cases j <;> assumption
theorem third (g : R →+* S) (unit : IsUnit (2:R)) (p : MvPolynomial (Fin 3) R)
    (van : ∀ j,(ray (RingHom.id R) (tests j) p).c3=0) (x : Fin 3 → S) : (ray g x p).c3=0 := by
  obtain ⟨t,hr,hs⟩ := simultaneous3 g p
  have zero : parts t=0 := determines unit _ (fun j => by
    have eq := (hr (tests j)).symm.trans (van j)
    simpa [collect] using eq)
  rw [hs,collect,zero]
  simp [cubic]
end U3
namespace U119
open U133 (K W digit probes jac)
open U135 (D)
open U20 (curve)
def weights : Fin 2 → ℕ := ![9,9016090]
def L (m : Fin 2) (r : Fin 18) := digit (weights m) r
def P (j : Fin 3) := D (![0,2,4] j)
def normalTable : Fin 6 → ℕ := ![0,0,0,0,0,0]
def ys : Fin 10 → ℕ := ![0,0,0,0,0,0,0,0,0,0]
def xs : Fin 10 → ℕ := ![28,20412,14880348,20440,40852,14880376,29760724,14900760,29781108,14900788]
def cvalues : Fin 18 → ℕ := ![0,0,36702,51534,28623,57003,20764,41528,45642,14547,8412,23244,55279,12520,49144,18637,16265,0]
def normal {S : Type*} [CommRing S] (g : K →+* S) (u : Fin 3 → S) (i : Fin 18) : S :=
  let a := fun j => g (digit (normalTable j) i)
  a 0*u 0*u 0+a 1*u 0*u 1+a 2*u 0*u 2+a 3*u 1*u 1+a 4*u 1*u 2+a 5*u 2*u 2
def checked (r : Fin 18) := ∀ t : Fin 10,
  (curve (probes r) W (fun i => digit (xs t) i) (fun i => digit (ys t) i)).c3=digit (cvalues r) t
theorem killed : ∀ m : Fin 2,∀ j : Fin 18,(∑ r,L m r*digit (jac r) j)=0 := by decide +kernel
theorem normal_values : ∀ t : Fin 10,∀ i : Fin 18,
    normal (RingHom.id K) (U3.tests t) i=digit (ys t) i := by decide +kernel
theorem straight_values : ∀ t : Fin 10,∀ i : Fin 18,
    U15.tangent (RingHom.id K) P (U3.tests t) i=digit (xs t) i := by decide +kernel
end U119
namespace U130
open IsLocalRing U179 U25
open U178 U18
open U13 U148
open U133 (probes digit jac extract tangents operations)
variable {O F R S : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
  [Field F] [CharZero F] [CommRing R] [CommRing S]
theorem map_n0 (f : R →+* S) (q : Fin 3) (l : Fin 9) : f (n0 q l)=n0 q l := by
  fin_cases q <;> fin_cases l <;> simp [n0,map_ofNat]
def carry (r : Fin 18) : ℤ := (run (probes r) (n0 : Fin 3 → Fin 9 → ℤ))/3
private theorem integers : ∀ r : Fin 18,run (probes r) (n0 : Fin 3 → Fin 9 → ℤ)=3*carry r := by decide +kernel
theorem constants (r : Fin 18) : run (probes r) (n0 : Fin 3 → Fin 9 → R)=3*(carry r:R) := by
  have eq := congrArg (Int.castRingHom R) (integers r)
  rw [run_map] at eq
  simpa only [map_n0,map_mul,map_ofNat,show (Int.castRingHom R) (carry r)=(carry r:R) from rfl] using eq
end U130
namespace U10
open Polynomial IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
private theorem peel (p : O[X]) (h : O) : p.eval h=p.coeff 0+h*p.divX.eval h := by
  calc _=(X*p.divX+C (p.coeff 0)).eval h := congrArg (fun q : O[X] => q.eval h) (X_mul_divX_add p).symm
       _=_ := by rw [eval_add,eval_mul,eval_X,eval_C,add_comm]
theorem first_division (h b : O) (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (p : O[X]) (origin : (3:O)∣p.coeff 0) (van : h^4∣p.eval h) :
    ∃ v : O,p.coeff 1=h*v ∧ residue O v= -residue O (p.coeff 2) := by
  obtain ⟨c,hc⟩ := origin
  obtain ⟨r,hr⟩ := van
  have eq := peel p h
  rw [peel p.divX h,peel p.divX.divX h] at eq
  simp only [coeff_divX] at eq
  let v := -p.coeff 2+h*(h*r-b*c-p.divX.divX.divX.eval h)
  refine ⟨v,?_,by simp [v,sh]⟩
  apply mul_left_cancel₀ nz
  rw [hc,three] at eq; dsimp [v]
  linear_combination hr-eq
end U10
namespace U131
open IsLocalRing U25 U13
open U179 U15
open U133 (K W jac digit probes operations tangents extract)
open U135 (D)
variable {R O : Type*} [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O]
theorem prime_map (zero : (3:R)=0) : Nonempty (ZMod 3 →+* R) := by
  rcases subsingleton_or_nontrivial R with s|n
  · letI : Subsingleton R := s
    exact ⟨{
      toFun := fun _ => 0
      map_zero' := rfl
      map_one' := Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _ }⟩
  · letI : Nontrivial R := n
    letI : CharP R 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr zero
    exact ⟨ZMod.castHom (by simp : 3∣3) R⟩
theorem cast_value (g : K →+* R) (a : K) : g a=(a.val:R) := by
  simpa only [map_natCast] using (congrArg g (ZMod.natCast_zmod_val a)).symm
def dir (x : Fin 6 → R) (i : Fin 18) : R := ∑ j,((D j i).val:R)*x j
theorem split (h b : O) (w : Fin 18 → O) (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (van : ∀ r,h^4∣(slice (probes r) n0 w).eval h) :
    ∃ (x : Fin 6 → O) (y : Fin 18 → O),∀ i,w i=dir x i+h*y i := by
  let I := Ideal.span {h}
  let ρ := Ideal.Quotient.mk I
  have z : ρ h=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have three0 : (3:O ⧸ I)=0 := by rw [←map_ofNat ρ 3,three,map_mul,map_pow,z]; simp
  obtain ⟨g⟩ := prime_map three0
  have J0 (r) : (sample (probes r) (fun q l => g (W q l)) (ρ ∘ w)).c1=0 := by
    obtain ⟨v,e,_⟩ := U10.first_division h b nz sh three (slice (probes r) n0 w)
      ⟨_,(constant _ _ _).trans (U130.constants r)⟩ (van r)
    have reduced := congrArg ρ e
    rw [first,U5.first,map_mul,z,zero_mul] at reduced
    simpa only [W,U130.map_n0] using reduced
  obtain ⟨a,ha⟩ := U9.span g probes W (fun r i => digit (jac r) i)
    (fun i r => digit (operations i) r) D (fun j i => digit (extract j) i)
    U133.all_slopes U133.identity (ρ ∘ w) J0
  choose x hx using fun j => Ideal.Quotient.mk_surjective (a j)
  have hx' (j) : ρ (x j)=a j := hx j
  have all (i) : h∣(w i-dir x i) := by
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    change ρ (w i-dir x i)=0
    rw [map_sub,sub_eq_zero]
    simpa only [dir,map_sum,map_mul,map_natCast,hx',cast_value,Function.comp_apply] using ha i
  choose y hy using all
  exact ⟨x,y,fun i => by linear_combination hy i⟩
end U131
namespace U134
open U179 U15 U195
open U133 (K W probes digit)
open U135 (x D L entries all_rows directions direction)
open U14 (axis)
def pick : Fin 3 → Fin 6 := ![1,3,5]
def keep : Fin 4 → Fin 6 := ![0,2,4,5]
def embed {R : Type*} [Zero R] (u : Fin 4 → R) : Fin 6 → R := ![u 0,0,u 1,0,u 2,u 3]
def allowed (m : Fin 3) (t : Fin 21) := m.val<2 ∨ x t 1=0 ∧ x t 3=0
private theorem numeric : ∀ (m : Fin 3) (t : Fin 21), (m.val<2 ∨ x t 1=0 ∧ x t 3=0) →
    (∑ r : Fin 18,L m r*digit (entries r) t)=(x t (pick m))^2 := by decide +kernel
theorem listed (m : Fin 3) (t : Fin 21) (ok : allowed m t) :
    test (RingHom.id K) probes W D (L m) (x t)=(x t (pick m))^2 := by
  unfold test
  simp only [RingHom.id_apply,funext (direction t)]
  exact (Finset.sum_congr rfl (fun r _ => congrArg (L m r*·) (all_rows r t))).trans (numeric m t ok)
private theorem axes6 : ∀ i : Fin 6,∃ t,axis i=x t := by decide +kernel
private theorem pairs6 : ∀ i j : Fin 6,i≠j → ∃ t,axis i+axis j=x t := by decide +kernel
private theorem axes4 : ∀ i : Fin 4,∃ t,embed (axis i)=x t := by decide +kernel
private theorem pairs4 : ∀ i j : Fin 4,i≠j → ∃ t,embed (axis i+axis j)=x t := by decide +kernel
variable {S : Type*} [CommRing S]
theorem first (g : K →+* S) (two : IsUnit (2:S)) (m : Fin 3) (hm : m.val<2) (u : Fin 6 → S) :
    test g probes W D (L m) u=(u (pick m))^2 := by
  apply square g two
  · intro i; obtain ⟨t,e⟩ := axes6 i; rw [e]; exact listed _ _ (Or.inl hm)
  · intro i j ne; obtain ⟨t,e⟩ := pairs6 i j ne; rw [e]; exact listed _ _ (Or.inl hm)
theorem projected (g : K →+* S) (u : Fin 4 → S) : tangent g (D ∘ keep) u=tangent g D (embed u) := by
  funext i; simp [tangent,Fin.sum_univ_succ,embed,keep]
theorem last (g : K →+* S) (two : IsUnit (2:S)) (u : Fin 4 → S) :
    test g probes W D (L 2) (embed u)=(u 3)^2 := by
  have check (v : Fin 4 → K) (t) (ev : embed v=x t) :
      test (RingHom.id K) probes W (D ∘ keep) (L 2) v=(v 3)^2 := by
    have ok : allowed 2 t := Or.inr (by simp [←ev,embed])
    have a := listed _ _ ok
    rw [←ev] at a
    simpa only [test,projected,show embed v (pick 2)=v 3 from rfl] using a
  have eq := square g two probes W (D ∘ keep) (L 2) 3
    (fun j => by obtain ⟨t,e⟩ := axes4 j; exact check _ t e)
    (fun i j n => by obtain ⟨t,e⟩ := pairs4 i j n; exact check _ t e) u
  simpa only [test,projected] using eq
end U134
namespace U125
open IsLocalRing U25 U179 U13
open U133 (K W probes jac digit)
open U135 (D L)
open U131 (cast_value)
open U15 (tangent)
open U195 (test)
open U134 (first last embed)
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [CharP (ResidueField O) 3]
theorem erase (h b : O) (w : Fin 18 → O) (x : Fin 6 → ResidueField O)
    (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (van : ∀ r,h^4∣(slice (probes r) n0 w).eval h)
    (g : K →+* ResidueField O) (direction : (residue O) ∘ w=tangent g D x) :
    x 1=0 ∧ x 3=0 ∧ x 5=0 := by
  let I := Ideal.span {(3:O)}
  let ρ := Ideal.Quotient.mk I
  have eq3 : (3:O ⧸ I)=0 := by
    rw [←map_ofNat ρ 3]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨s⟩ := U131.prime_map eq3
  have obs (m : Fin 3) : test g probes W D (L m) x=0 := by
    let lift := fun r => ((L m r).val:O)
    have e := U17.vanishing probes W n0 g s
      (fun q l => (U130.map_n0 g q l).trans (U130.map_n0 (residue O) q l).symm)
      (fun q l => (U130.map_n0 s q l).trans (U130.map_n0 ρ q l).symm)
      (fun r j => digit (jac r) j) U133.all_slopes (L m) lift
      (fun r => (map_natCast _ _).trans (cast_value g _).symm) (fun r => (map_natCast _ _).trans (cast_value s _).symm)
      (U135.first_zero m) h b w nz sh three (fun r => ⟨_,U130.constants r⟩) van
    simpa only [direction,test] using e
  have two : IsUnit (2:ResidueField O) := by
    have e : (2:ResidueField O)= -1 := by linear_combination CharP.cast_eq_zero (ResidueField O) 3
    rw [e]; exact isUnit_one.neg
  have kill {z : ResidueField O} (p : z^2=0) : z=0 := by by_contra ne; exact pow_ne_zero 2 ne p
  have a : x 1=0 := kill ((U134.first g two 0 (by decide) x).symm.trans (obs 0))
  have b' : x 3=0 := kill ((U134.first g two 1 (by decide) x).symm.trans (obs 1))
  let u : Fin 4 → ResidueField O := ![x 0,x 2,x 4,x 5]
  have eq : x=embed u := by funext j; fin_cases j <;> first | rfl | exact a | exact b'
  exact ⟨a,b',kill ((last g two u).symm.trans (eq ▸ obs 2))⟩
end U125
namespace U121
open U14 (axis)
open U15 U4 U179
open U133 (K W probes digit jac all_slopes)
open U135 (D x entries directions all_rows direction)
open U119 (P L)
open U195 (test)
variable {S : Type*} [CommRing S]
theorem two (g : K →+* S) : IsUnit (2:S) := by
  have e := congrArg g (by decide : (2:K)= -1)
  rw [show (2:S)= -1 by simpa only [map_ofNat,map_neg,map_one] using e]
  exact isUnit_one.neg
private theorem axes : ∀ i : Fin 6,∃ t,axis i=x t := by decide +kernel
private theorem pairs : ∀ i j : Fin 6,i≠j → ∃ t,axis i+axis j=x t := by decide +kernel
private theorem zeros : ∀ (m : Fin 2) (t : Fin 21),(∑ r,L m r*digit (entries r) t)=0 := by decide +kernel
theorem weighted (g : K →+* S) (m : Fin 2) (u : Fin 6 → S) : test g probes W D (L m) u=0 := by
  let p := mix probes W D (L m)
  have listed (t) : (ray (RingHom.id K) (x t) p).c2=0 := by
    rw [show p=mix probes W D (L m) from rfl,coeff2]
    simp only [RingHom.id_apply,funext (direction t)]
    exact (Finset.sum_congr rfl (fun r _ => congrArg (L m r*·) (all_rows r t))).trans (zeros m t)
  exact (coeff2 g probes W D (L m) u).symm.trans
    (U14.second g (two g) p
      (fun i => by obtain ⟨t,e⟩ := axes i; rw [e]; exact listed t)
      (fun i j n => by obtain ⟨t,e⟩ := pairs i j n; rw [e]; exact listed t) u)
def embed {R : Type*} [Zero R] (u : Fin 3 → R) : Fin 6 → R := ![u 0,0,u 1,0,u 2,0]
theorem project (g : K →+* S) (u : Fin 3 → S) : tangent g D (embed u)=tangent g P u := by
  funext i; simp [tangent,P,embed,Fin.sum_univ_succ]
private theorem singles : ∀ i : Fin 3,∃ t,embed (axis i)=x t := by decide +kernel
private theorem doubles : ∀ i j : Fin 3,i≠j → ∃ t,embed (axis i+axis j)=x t := by decide +kernel
private theorem zero3 : ∀ (r : Fin 18) (t : Fin 21),x t 1=0 → x t 3=0 → x t 5=0 → digit (entries r) t=0 := by decide +kernel
theorem each (g : K →+* S) (r : Fin 18) (u : Fin 3 → S) : (sample (probes r) (fun q l => g (W q l)) (tangent g P u)).c2=0 := by
  let p := U15.polynomial (probes r) W P
  have listed (v : Fin 3 → K) (t : Fin 21) (e : embed v=x t) : (ray (RingHom.id K) v p).c2=0 := by
    have z := zero3 r t (by rw [←e]; rfl) (by rw [←e]; rfl) (by rw [←e]; rfl)
    rw [show p=U15.polynomial (probes r) W P from rfl,U15.read,←project,e,funext (direction t)]
    exact (all_rows r t).trans z
  exact (congrArg U7.Jet.c2 (U15.read g (probes r) W P u)).symm.trans
    (U14.second g (two g) p
      (fun i => by obtain ⟨t,e⟩ := singles i; exact listed _ t e)
      (fun i j n => by obtain ⟨t,e⟩ := doubles i j n; exact listed _ t e) u)
private theorem jac0 : ∀ (r : Fin 18) (j : Fin 6),(∑ i : Fin 18,digit (jac r) i*D j i)=0 := by decide +kernel
private theorem slopes (r i : Fin 18) : slope (probes r) W i=digit (jac r) i := all_slopes r i
theorem first (g : K →+* S) (r : Fin 18) (u : Fin 6 → S) :
    (sample (probes r) (fun q l => g (W q l)) (tangent g D u)).c1=0 := by
  rw [derivative]; simp only [slopes,tangent,Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,←map_sum,jac0,map_zero,zero_mul,Finset.sum_const_zero]
theorem killed (g : K →+* S) (m : Fin 2) (y : Fin 18 → S) :
    (∑ r,g (L m r)*(sample (probes r) (fun q l => g (W q l)) y).c1)=0 := by
  simp only [derivative,slopes,Finset.mul_sum,←mul_assoc,←map_mul]
  rw [Finset.sum_comm]
  simp only [←Finset.sum_mul,←map_sum,U119.killed,map_zero,zero_mul,Finset.sum_const_zero]
end U121
namespace U124
open U133 (K W probes)
open U131 (dir cast_value)
open U130 (map_n0)
open U135 (D)
open U15 (tangent)
open U20 U7 U25
variable {R S : Type*} [CommRing R] [CommRing S]
def cutValue (r : Fin 18) (v z : Fin 18 → S) := curve (probes r) (n0 : Fin 3 → Fin 9 → S) v z
noncomputable def source (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :=
  path (probes r) n0 (dir x) y
theorem map_dir (g : K →+* S) (f : R →+* S) (x : Fin 6 → R) :
    f ∘ dir x=tangent g D (f ∘ x) := by
  funext i; simp only [Function.comp_apply,dir,tangent,map_sum,map_mul,map_natCast,cast_value]
theorem natural (g : K →+* S) (f : R →+* S) (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :
    U5.jetMap f (Jet.cut (source r x y))=
      cutValue r (tangent g D (f ∘ x)) (f ∘ y) := by
  rw [source,cut_path,U20.natural,map_dir g f x]
  simp only [cutValue,map_n0]
theorem constant (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :
    (source r x y).coeff 0=3*(U130.carry r:R) := by
  have a := congrArg Jet.c0 (cut_path (probes r) (n0 : Fin 3 → Fin 9 → R) (dir x) y)
  have b := (coefficients (probes r) (n0 : Fin 3 → Fin 9 → R) (dir x) y).1
  have c := congrArg Jet.c0 (U13.cut (probes r) (n0 : Fin 3 → Fin 9 → R) (dir x))
  exact (a.trans (b.trans c.symm)).trans ((U13.constant _ _ _).trans (U130.constants r))
theorem first (g : K →+* S) (f : R →+* S) (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :
    f ((source r x y).coeff 1)=0 := by
  have e := congrArg Jet.c1 (natural g f r x y)
  exact e.trans ((coefficients (probes r) _ _ _).2.1.trans (by
    simpa only [W,map_n0] using U121.first g r (f ∘ x)))
theorem second (g : K →+* S) (f : R →+* S) (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :
    f ((source r x y).coeff 2)=
      (U179.sample (probes r) (fun q l => g (W q l)) (tangent g D (f ∘ x))).c2+
      (U179.sample (probes r) (fun q l => g (W q l)) (f ∘ y)).c1 := by
  have e := congrArg Jet.c2 (natural g f r x y)
  exact e.trans (by simpa only [cutValue,W,map_n0] using (coefficients (probes r) (n0 : Fin 3 → Fin 9 → S) (tangent g D (f ∘ x)) (f ∘ y)).2.2.1)
theorem third (g : K →+* S) (f : R →+* S) (r : Fin 18) (x : Fin 6 → R) (y : Fin 18 → R) :
    f ((source r x y).coeff 3)=(curve (probes r) (fun q l => g (W q l)) (tangent g D (f ∘ x)) (f ∘ y)).c3 := by
  have e : f ((source r x y).coeff 3)=(cutValue r (tangent g D (f ∘ x)) (f ∘ y)).c3 :=
    congrArg Jet.c3 (natural g f r x y)
  simpa only [cutValue,W,map_n0] using e
end U124
namespace U6
open U7 U4 U0
variable {R : Type*} [CommRing R]
def quad (v : R) : Jet R := ⟨0,0,v,0⟩
theorem atom_add (a b : R) : atom a+atom b=atom (a+b) := by
  change (⟨0+0,a+b,0+0,0+0⟩:Jet R)=_; simp [atom]
theorem atom_sub (a b : R) : atom a-atom b=atom (a-b) := by
  rw [sub_eq_add_neg]; change (⟨0+-0,a + -b,0 + -0,0 + -0⟩:Jet R)=_; simp [atom,sub_eq_add_neg]
theorem quad_add (a b : R) : quad a+quad b=quad (a+b) := by
  change (⟨0+0,0+0,a+b,0+0⟩:Jet R)=_; simp [quad]
theorem atom_prod (c a b : R) : Jet.pure c*atom a*atom b=quad (c*a*b) := by
  change (⟨(c*0)*0,(c*0)*b+(c*a+0*0)*0,(c*0)*0+(c*a+0*0)*b+(c*0+0*a+0*0)*0,
    (c*0)*0+(c*a+0*0)*0+(c*0+0*a+0*0)*b+_*0⟩:Jet R)=_
  simp [quad]
theorem affine (c a b : R) : Jet.pure c+atom a+quad b=⟨c,a,b,0⟩ := by
  change (⟨c+0+0,0+a+0,0+0+b,0+0+0⟩:Jet R)=_; simp
theorem pure3 (v : R) (t : Jet R) : (Jet.pure v*t).c3=v*t.c3 := by
  change v*t.c3+0*t.c2+0*t.c1+0*t.c0=_; ring
theorem sum3 {n : ℕ} (s : Finset (Fin n)) (f : Fin n → Jet R) : (∑ i ∈ s,f i).c3=∑ i∈s,(f i).c3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | insert i s fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh,show (f i+∑ q∈s,f q).c3=(f i).c3+(∑ q∈s,f q).c3 from rfl,ih]
theorem cube (x : R) : (atom x^3).c3=x^3 := by
  rw [pow_succ,pow_two]
  change _*0+_*0+(0*0+x*x+0*0)*x+_*0=_
  ring
end U6
namespace U120
open MvPolynomial U7 U4 U6
open U179
open U15 (tangent)
open U20 (curve)
open U119 (P normal normalTable)
open U133 (K W digit probes)
variable {S : Type*} [CommRing S]
noncomputable def polynomial (r : Fin 18) : MvPolynomial (Fin 3) K :=
  run (probes r) (fun q l => C (W q l)+fill (tangent C P X) q l+fill (normal C X) q l)
theorem read (g : K →+* S) (u : Fin 3 → S) (r : Fin 18) :
    ray g u (polynomial r)=curve (probes r) (fun q l => g (W q l)) (tangent g P u) (normal g u) := by
  unfold polynomial curve; rw [run_map]; congr 1; funext q l
  have onC (a : K) : ray g u (C a)=Jet.pure (g a) := by simp [ray,Jet.const]
  have onX (i : Fin 3) : ray g u (X i)=atom (u i) := by simp [ray]
  have A (i) : ray g u (tangent C P X i)=atom (tangent g P u i) := by
    simp only [tangent,map_sum,map_mul,onC,onX,U8.combined]
  have B (i) : ray g u (normal C X i)=quad (normal g u i) := by
    simp only [normal,map_add,map_mul,onC,onX,atom_prod,quad_add]
  simp only [map_add,onC]
  unfold fill
  split
  · simp only [map_zero,add_zero]; rfl
  · rw [A,B,affine]
def rad {R : Type*} [CommRing R] (m : Fin 2) (u : Fin 3 → R) : R := ![u 2,u 0-u 1] m
def total {R : Type*} [CommRing R] (u : Fin 3 → R) := u 0+u 1+u 2
def value (g : K →+* S) (m : Fin 2) (u : Fin 3 → S) :=
  ∑ r,g (U119.L m r)*(curve (probes r) (fun q l => g (W q l)) (tangent g P u) (normal g u)).c3
private noncomputable def F (m : Fin 2) (c : K) : MvPolynomial (Fin 3) K := (∑ r,C (U119.L m r)*polynomial r)+
    C c*(total X)^3-(rad m X)^3
private theorem identity (m : Fin 2) (c : K) (f : K →+* S) (v : Fin 3 → S) :
      (ray f v (F m c)).c3=value f m v+f c*(total v)^3-(rad m v)^3 := by
    have onC (a : K) : ray f v (C a)=Jet.pure (f a) := by simp [ray,Jet.const]
    have onX (j : Fin 3) : ray f v (X j)=atom (v j) := by simp [ray]
    have tot : ray f v (total X)=atom (total v) := by simp [total,map_add,onX,atom_add]
    have rr : ray f v (rad m X)=atom (rad m v) := by fin_cases m <;> simp [rad,map_sub,onX,atom_sub]
    simp only [F,map_sub,map_add,map_mul,map_pow,map_sum,tot,rr,onC,read]
    rw [sub_eq_add_neg]
    change _+_+-_=_
    rw [sum3,pure3,cube,cube]
    simp only [pure3,value,sub_eq_add_neg]
theorem interpolated (g : K →+* S) (m : Fin 2) (c : K)
    (data : ∀ t : Fin 10, let v : Fin 3 → K := U3.tests t
      value (RingHom.id K) m v+c*(total v)^3=(rad m v)^3) (u : Fin 3 → S) :
    value g m u+g c*(total u)^3=(rad m u)^3 := by
  have h := U3.third g (by decide : IsUnit (2:K)) (F m c) (fun t => by
    rw [identity,sub_eq_zero]; exact data t) u
  exact sub_eq_zero.mp ((identity m c g u).symm.trans h)
end U120
namespace U119
open U179 U69
open U133 (W probes digit)
open U20 (curve)
set_option maxRecDepth 14000 in
private theorem input3 : ∀ (t : Fin 10) (q : Fin 3) (l : Fin 9),
    (⟨W q l,fill (fun i => digit (xs t) i) q l,fill (fun i => digit (ys t) i) q l,0⟩ : J)=
      B (left (xs t)) 0 q l := by decide +kernel
set_option maxRecDepth 14000 in
private theorem table3 : ∀ (r : Fin 18) (t : Fin 10),
    (fast (probes r) (left (xs t)) 0).c3=digit (cvalues r) t := by decide +kernel
theorem weighted (m : Fin 2) (r : Fin 18) (t : Fin 10) :
    L m r*(curve (probes r) W (fun i => digit (xs t) i) (fun i => digit (ys t) i)).c3=L m r*digit (cvalues r) t := by
  have h := funext (fun q => funext (input3 t q))
  rw [curve,h,atJet,table3]
end U119
namespace U117
open U120 U119 U3
open U133 (K W probes digit)
open U130 (carry)
variable {S : Type*} [CommRing S]
def carrySum (m : Fin 2) : K := ∑ r,L m r*(carry r:K)
private theorem numeric : ∀ (m : Fin 2) (t : Fin 10),
    (∑ r,L m r*digit (cvalues r) t)+carrySum m*(total (tests t))^3=(rad m (tests t))^3 := by
  decide +kernel
theorem identities (g : K →+* S) (m : Fin 2) (v : Fin 3 → S) :
    value g m v+g (carrySum m)*(total v)^3=(rad m v)^3 := by
  apply interpolated
  intro t
  dsimp only
  have eq : value (RingHom.id K) m (tests t)=∑ r,L m r*digit (cvalues r) t := by
    simp only [value,RingHom.id_apply,funext (straight_values t),funext (normal_values t)]
    exact Finset.sum_congr rfl (fun r _ => weighted m r t)
  rw [eq]
  exact numeric m t
end U117
namespace U122
open U133 (K W probes digit)
open U119 (L P normal normalTable)
open U121 (embed project weighted)
open U135 (D)
open U15 (tangent)
open U20 U179
open U120 (value)
variable {S : Type*} [CommRing S]
private theorem tab : ∀ (j : Fin 6) (i : Fin 18), digit (normalTable j) i=0 := by decide +kernel
theorem no_normal (g : K →+* S) (u : Fin 3 → S) : normal g u=0 := by
  funext i; simp [normal,tab]
private theorem add (g : K →+* S) (u v : Fin 6 → S) : tangent g D (u+v)=tangent g D u+tangent g D v := by
  funext i; simp [tangent,mul_add,Finset.sum_add_distrib]
private theorem reduce (g : K →+* S) (m : Fin 2) (u z : Fin 6 → S) :
    (∑ r,g (L m r)*(curve (probes r) (fun q l => g (W q l)) (tangent g D u) (tangent g D z)).c3)=
    ∑ r,g (L m r)*(sample (probes r) (fun q l => g (W q l)) (tangent g D u)).c3 := by
  have eq (r) := (coefficients (probes r) (fun q l => g (W q l)) (tangent g D u) (tangent g D z)).2.2.2
  simp only [eq,←add,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  have zero (v) := weighted g m v
  dsimp only [U195.test] at zero
  rw [zero,zero,zero]; ring
theorem independent (g : K →+* S) (m : Fin 2) (u : Fin 3 → S) (z : Fin 6 → S) :
    (∑ r,g (L m r)*(curve (probes r) (fun q l => g (W q l)) (tangent g P u) (tangent g D z)).c3)=value g m u := by
  have e : tangent g D (0:Fin 6 → S)=0 := by funext i; simp [tangent]
  unfold value
  rw [no_normal,←project,reduce,←e,reduce]
end U122
namespace U123
open IsLocalRing U25 U13 U20
open U133 (K W probes jac digit operations extract all_slopes)
open U135 (D)
open U119 (P L)
open U121 (project embed)
open U124 (source)
open U130 (carry)
open U131 (dir cast_value)
open U15 (tangent)
open U120 (value)
open U117 (carrySum)
open U179 (sample)
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
theorem obstruction (g : K →+* ResidueField O) (h b : O) (w : Fin 18 → O)
    (x : Fin 6 → O) (y : Fin 18 → O) (v : Fin 3 → ResidueField O) (nz : h≠0) (sh : residue O h=0)
    (three : (3:O)=h^3*b) (van : ∀ r,h^4∣(slice (probes r) n0 w).eval h)
    (parts : ∀ i,w i=dir x i+h*y i) (small : residue O ∘ x=embed v) (m : Fin 2) :
    value g m v+residue O b*g (carrySum m)=0 := by
  let p := fun r => source r x y
  let lift := fun r => ((L m r).val:O)
  let I := Ideal.span {(3:O)}
  let ρ := Ideal.Quotient.mk I
  have quot : (3:O ⧸ I)=0 := by
    rw [←map_ofNat ρ 3]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨s⟩ := U131.prime_map quot
  have dvd (a : O) (eq : ρ a=0) : (3:O)∣a := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
  have one (r) : (3:O)∣(p r).coeff 1 := dvd _ (U124.first s ρ r x y)
  have realVan (r) : h^4∣(p r).eval h := by
    change h^4∣(path _ _ _ _).eval h
    rw [eval_path h (probes r) n0 (dir x) y w parts]; exact van r
  have cts (r) : (p r).coeff 0=3*(carry r:O) := U124.constant r x y
  have redY (r) : (sample (probes r) (fun q l => g (W q l)) (residue O ∘ y)).c1=0 := by
    have clear := (U19.consequences h b (carry r:O) (p r) nz sh three (cts r) (realVan r)).2.1 (one r)
    have red := U124.second g (residue O) r x y
    rw [small,project,U121.each,zero_add] at red
    exact red.symm.trans clear
  obtain ⟨z,eq⟩ := U9.span g probes W (fun r i => digit (jac r) i)
    (fun i r => digit (operations i) r) D (fun j i => digit (extract j) i) all_slopes
    U133.identity (residue O ∘ y) redY
  have agree : residue O ∘ y=tangent g D z := funext eq
  have sL (r) : ρ (lift r)=s (L m r) := (map_natCast ρ _).trans (cast_value s _).symm
  have gL (r) : residue O (lift r)=g (L m r) := (map_natCast _ _).trans (cast_value g _).symm
  have two : (3:O)∣∑ r,lift r*(p r).coeff 2 := by
    apply dvd
    simp only [map_sum,map_mul,sL,p,U124.second s ρ,mul_add,Finset.sum_add_distrib]
    exact (congrArg₂ (·+·) (U121.weighted s m (ρ ∘ x))
      (U121.killed s m (ρ ∘ y))).trans (add_zero _)
  have mix := (U21.coefficients h b nz sh three p lift (fun _ => 0)
    (fun r => (carry r:O)) cts realVan).2
  simp only [zero_mul,add_zero] at mix
  have all := mix (Finset.dvd_sum (fun r _ => dvd_mul_of_dvd_right (one r) _)) two
  have c : residue O (∑ r,lift r*(carry r:O))=g (carrySum m) := by simp only [carrySum,map_sum,map_mul,gL,map_intCast]
  have mapped (r) : residue O ((p r).coeff 3)=(curve (probes r) (fun q l => g (W q l)) (tangent g P v) (tangent g D z)).c3 := by
    rw [show p r=source r x y from rfl,U124.third g,small,project,agree]
  rw [c] at all
  simpa only [map_sum,map_mul,gL,mapped,U122.independent] using all
end U123
namespace U118
open IsLocalRing U25 U13
open U15 (tangent)
open U120 (total)
open U119 (P)
open U133 (K)
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
private theorem tag_cols : ∀ j : Fin 3,P j 3+P j 9+P j 15=1 := by decide +kernel
theorem read (g : K →+* ResidueField O) (h d : O) (w : Fin 18 → O) (u : Fin 3 → ResidueField O)
    (nz : h≠0) (tag : (∑ q,atScale h n0 w q 6)-1=h*d) (dir : residue O ∘ w=tangent g P u) :
    residue O d=total u := by
  have raw : w 3+w 9+w 15=d := by
    apply mul_left_cancel₀ nz
    rw [Fin.sum_univ_three] at tag
    change (2+h*w 3)+(-1+h*w 9)+(0+h*w 15)-1=h*d at tag
    linear_combination tag
  have e (i) : residue O (w i)=∑ j,g (P j i)*u j := congrFun dir i
  rw [←raw,map_add,map_add,e,e,e,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  simp only [←add_mul,←map_add,tag_cols,map_one,one_mul,Fin.sum_univ_three,total]
end U118
namespace U128
open IsLocalRing U25 U13
open U119 (P)
open U133 (K W probes)
open U15 (tangent)
open U135 (D)
open U121 (project embed)
open U120 (rad total)
open U148 (localModel)
variable {O F : Type*} [CommRing O] [IsDomain O] [Field F] [CharZero F]
section
variable [IsLocalRing O] [CharP (ResidueField O) 3]
theorem line (g : K →+* ResidueField O) (h d b : O) (w : Fin 18 → O) (nz : h≠0) (sh : residue O h=0)
    (three : (3:O)=h^3*b) (rb : residue O b=(residue O d)^3)
    (tag : (∑ q,atScale h n0 w q 6)-1=h*d) (van : ∀ r,h^4∣(slice (probes r) n0 w).eval h) :
    ∃ c : ResidueField O,residue O ∘ w=tangent g P ![c,c,0] := by
  obtain ⟨x,y,parts⟩ := U131.split h b w nz sh three van
  have direction : residue O ∘ w=tangent g D (residue O ∘ x) := by
    rw [←U124.map_dir g (residue O)]
    funext i; simp only [Function.comp_apply,parts,map_add,map_mul,sh,zero_mul,add_zero]
  obtain ⟨e1,e3,e5⟩ := U125.erase h b w (residue O ∘ x) nz sh three van g direction
  let v : Fin 3 → ResidueField O := ![residue O (x 0),residue O (x 2),residue O (x 4)]
  have small : residue O ∘ x=embed v := by
    funext j; fin_cases j <;> first | rfl | exact e1 | exact e3 | exact e5
  have projected : residue O ∘ w=tangent g P v := direction.trans ((congrArg (tangent g D) small).trans (project _ _))
  have mark := U118.read g h d w v nz tag projected
  have zeros (m : Fin 2) : rad m v=0 := by
    have a := U123.obstruction g h b w x y v nz sh three van parts small m
    rw [rb,mark,mul_comm ((total v)^3)] at a
    have e := (U117.identities g m v).symm.trans a
    by_contra ne
    exact pow_ne_zero 3 ne e
  have first : v 0=v 1 := sub_eq_zero.mp (zeros 1)
  have last : v 2=0 := zeros 0
  refine ⟨v 0,projected.trans (congrArg (tangent g P) ?_)⟩
  funext j; fin_cases j <;> first | rfl | exact first.symm | exact last
end
variable [ValuationRing O] [CharP (ResidueField O) 3]
end U128
namespace U193
open IsLocalRing U109
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
theorem fixed_scale (h b δ : O) (hn : h≠0) (dn : δ≠0) (three : (3:O)=h^3*b)
    (small : residue O δ=0) (tag : δ^4+16*δ^3+72*δ^2+96*δ+24=0) :
    ∃ d : O,δ=h*d ∧ residue O b=(residue O d)^3 := by
  obtain ⟨κ,e,_,root,inv,weight⟩ := integral_constants δ small tag
  obtain ⟨d,hd⟩ := (U26.common_constant ⊤ h b δ κ
    (by trivial) three small dn tag root).1
  obtain ⟨b',hb',rb'⟩ := scaled_three root inv weight hd
  have same : b=b' := mul_left_cancel₀ (pow_ne_zero 3 hn) (three.symm.trans hb')
  exact ⟨d,hd,same ▸ rb'⟩
end U193
namespace U127
open IsLocalRing U68.IntegralReduction
open U25 U13 U18
open U119 (P)
open U133 (K probes)
open U15 (tangent)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
private theorem legal : ∀ r : Fin 18,admissible (probes r) := by intro r; fin_cases r <;> simp [probes,admissible]
theorem line (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (piv : ∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0)
    (h b : O) (nz : h≠0) (sh : residue O h=0) (three : (3:O)=h^3*b)
    (w : Fin 18 → O) (shape : ∀ q l,pack (A q) l=atScale h n0 w q l) (g : K →+* ResidueField O) :
    ∃ c : ResidueField O,residue O ∘ w=tangent g P ![c,c,0] := by
  let δ := (∑ i,A i 0 0)-1
  have diag (q) : A q 0 0=atScale h n0 w q 6 := shape q 6
  have small : residue O (∑ i,A i 0 0)=1 := by
    simp only [diag,atScale,map_sum,map_add,map_mul,sh,zero_mul,add_zero]
    simp [n0,Fin.sum_univ_three,map_ofNat] <;> ring
  have smallδ : residue O δ=0 := by simp [δ,small]
  have tag := U16.tag_of_pivot f inj A sy lv piv
  have poly : δ^4+16*δ^3+72*δ^2+96*δ+24=0 := by
    dsimp [δ]; unfold U72.Tag at tag; linear_combination tag
  have dn : δ≠0 := by
    intro e; rw [e] at poly
    have bad : (24:O)=0 := by simpa using poly
    have no : (24:F)≠0 := by norm_num
    exact no (by simpa only [map_ofNat,map_zero] using congrArg f bad)
  obtain ⟨d,hd,rb⟩ := U193.fixed_scale h b δ nz dn three smallδ poly
  apply U128.line g h d b w nz sh three rb
  · simpa only [δ,diag] using hd
  · intro r; exact from_frame f inj A sy lv piv h b three small n0 w shape (probes r) (legal r)
end U127
namespace U129
open IsLocalRing U68.IntegralReduction
open U25 U13 U179
open U178 (coords flat front)
open U16 (free)
open U148 (localModel)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
theorem marked (f : O →+* F) (saw : localModel f n0) :
    ∃ (A : Fin 3 → FourMatrix O) (h b : O) (w : Fin 18 → O),
      (∀ q i j,A q i j=A q j i) ∧ (∀ z,translated (combine (mapped f A) z) 1=24) ∧
      (∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0) ∧ h≠0 ∧ residue O h=0 ∧ (3:O)=h^3*b ∧
      (∀ q l,pack (A q) l=atScale h n0 w q l) ∧ (∃ i,residue O (w i)≠0) := by
  obtain ⟨A,sy,law,piv,_,h,d,b,r,nz,sh,_,three,_,parts,alive⟩ := saw
  let w := r ∘ coords
  have top (q j) : pack (A q) (front j)=atScale h n0 w q (front j) := by
    have fixed : n0 q (front j)=(if q=j then (1:O) else 0) := by fin_cases q <;> fin_cases j <;> rfl
    have zero : fill w q (front j)=0 := by fin_cases j <;> rfl
    have e : pack (A q) (front j)=A q 0 j.succ := by fin_cases j <;> rfl
    simp only [atScale,zero,mul_zero,add_zero,fixed,e,piv]
  have other (q j) : pack (A q) (free j)=atScale h n0 w q (free j) := by
    have v : fill w q (free j)=r (q,j) := by fin_cases q <;> fin_cases j <;> rfl
    rw [atScale,v]; linear_combination parts (q,j)
  refine ⟨A,h,b,w,sy,law,piv,nz,sh,three,?_,?_⟩
  · intro q l
    fin_cases l
    exact top q 0
    exact top q 1
    exact top q 2
    exact other q 0
    exact other q 1
    exact other q 2
    exact other q 3
    exact other q 4
    exact other q 5
  · obtain ⟨⟨q,j⟩,a⟩ := alive
    use flat q j
    have c : coords (flat q j)=(q,j) := by fin_cases q <;> fin_cases j <;> rfl
    simpa [w,c] using a
end U129
namespace U196
open IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
def ideal (h : O) : Ideal O := by
  refine { carrier := {a | ∃ z : O,residue O z=0 ∧ a=h*z}, zero_mem' := ⟨0,map_zero _,(mul_zero h).symm⟩, add_mem' := ?_, smul_mem' := ?_ }
  · rintro a b ⟨z,hz,rfl⟩ ⟨w,hw,rfl⟩
    exact ⟨z+w,by simp [hz,hw],(mul_add _ _ _).symm⟩
  · rintro c a ⟨z,hz,rfl⟩
    exact ⟨c*z,by simp [hz],by simp only [smul_eq_mul]; ring⟩
theorem read (h z : O) (hn : h≠0) :
    Ideal.Quotient.mk (ideal h) (h*z)=0 ↔ residue O z=0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨w,hw,e⟩
    exact mul_left_cancel₀ hn e ▸ hw
  · exact fun hz => ⟨z,hz,rfl⟩
theorem equal (h x y : O) (hn : h≠0) :
    Ideal.Quotient.mk (ideal h) (h*x)=Ideal.Quotient.mk (ideal h) (h*y) ↔ residue O x=residue O y := by
  rw [←sub_eq_zero,←map_sub,←mul_sub,read h _ hn,map_sub,sub_eq_zero]
theorem square (h x : O) (sh : residue O h=0) :
    (Ideal.Quotient.mk (ideal h) (h*x))^2=0 := by
  rw [←map_pow,Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨h*x^2,by simp [sh],by ring⟩
theorem three (h b : O) (sh : residue O h=0) (law : (3:O)=h^3*b) :
    (3:O ⧸ ideal h)=0 := by
  rw [←map_ofNat (Ideal.Quotient.mk (ideal h)) 3,Ideal.Quotient.eq_zero_iff_mem,law]
  exact ⟨h^2*b,by simp [sh],by ring⟩
end U196
namespace U139
open IsLocalRing U196
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O]
noncomputable def toResidue (h : O) (sh : residue O h=0) : O ⧸ ideal h →+* ResidueField O :=
  Ideal.Quotient.lift _ (residue O) (by
    rintro a ⟨b,_,rfl⟩
    simp [sh])
theorem factor (h : O) (sh : residue O h=0) (a : O) :
    toResidue h sh (Ideal.Quotient.mk (ideal h) a)=residue O a := rfl
theorem characteristic (h b : O) (sh : residue O h=0) (law : (3:O)=h^3*b) : CharP (O ⧸ ideal h) 3 := by
  let k := toResidue h sh
  have neq : (0:O ⧸ ideal h)≠1 := by
    intro z
    exact zero_ne_one (by simpa only [map_zero,map_one] using congrArg k z : (0:ResidueField O)=1)
  letI : Nontrivial (O ⧸ ideal h) := ⟨⟨0,1,neq⟩⟩
  exact (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (three h b sh law)
end U139
namespace U126
open Matrix U68.IntegralReduction
open U11 U25
variable {R : Type*} [CommRing R]
def line (a b c : R) (q : Fin 3) (l : Fin 9) : R :=
  n0 q l+![a,b,c] q*(![0,0,0,1,0,0,1,0,0] l)
def change (t : R) : Fin 3 → Fin 3 → R := ![![1,-1,0],![0,-1-t,0],![0,0,1]]
end U126
namespace U136
open IsLocalRing U68.IntegralReduction U25
open U13 U179
open U15 (tangent)
open U119 (P)
open U133 (K)
open U178 (coords flat front)
open U16 (free)
open U126 (line)
open U196 (ideal)
variable {O R S : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [CommRing R] [CommRing S]
def mask (u : Fin 3 → R) (i : Fin 18) : R := if i.val % 6=0 ∨ i.val % 6=3 then u (coords i).1 else 0
private theorem table : ∀ (j : Fin 3) (i : Fin 18),P j i=
    (if i.val % 6=0 ∨ i.val % 6=3 then (if j=(coords i).1 then 1 else 0) else 0) := by decide +kernel
theorem tangent_mask (g : K →+* S) (u : Fin 3 → S) : tangent g P u=mask u := by
  funext i
  by_cases h : i.val % 6=0 ∨ i.val % 6=3 <;> simp [tangent,mask,table,h,apply_ite,ite_mul]
theorem mask_map (f : R →+* S) (u : Fin 3 → R) : f ∘ mask u=mask (f ∘ u) := by
  funext i; by_cases h : i.val % 6=0 ∨ i.val % 6=3 <;> simp [mask,h]
private theorem model (h : R) (u : Fin 3 → R) (q : Fin 3) (l : Fin 9) :
    atScale h n0 (mask u) q l=line (h*u 0) (h*u 1) (h*u 2) q l := by
  fin_cases q <;> fin_cases l <;> simp [atScale,line,fill,mask,coords]
private theorem map_line (f : R →+* S) (a b c : R) (q : Fin 3) (l : Fin 9) :
    f (line a b c q l)=line (f a) (f b) (f c) q l := by
  fin_cases q <;> fin_cases l <;> simp [line,U130.map_n0]
theorem shape (h : O) (nz : h≠0) (u : Fin 3 → O) (w : Fin 18 → O) (read : residue O ∘ w=mask (residue O ∘ u)) :
    let ρ := Ideal.Quotient.mk (ideal h)
    ∀ q l,ρ (atScale h n0 w q l)=line (ρ (h*u 0)) (ρ (h*u 1)) (ρ (h*u 2)) q l := by
  let ρ := Ideal.Quotient.mk (ideal h)
  dsimp only
  intro q l
  rw [←map_line,←model]
  simp only [atScale,map_add]
  congr 1
  unfold fill
  split
  · rfl
  · apply (U196.equal h _ _ nz).mpr
    exact congrFun (read.trans (mask_map (residue O) u).symm) _
theorem recover (h : O) (u : Fin 3 → O) (N : Fin 3 → FourMatrix O)
    (piv : ∀ i j : Fin 3,N i 0 j.succ=if i=j then 1 else 0)
    (seen : let ρ := Ideal.Quotient.mk (ideal h)
      ∀ q l,ρ (pack (N q) l)=line (ρ (h*u 0)) (ρ (h*u 1)) (ρ (h*u 2)) q l) :
    ∃ w : Fin 18 → O,(∀ q l,pack (N q) l=atScale h n0 w q l) ∧ residue O ∘ w=mask (residue O ∘ u) := by
  let ρ := Ideal.Quotient.mk (ideal h)
  have error (i : Fin 18) : ∃ v : O,residue O v=0 ∧
      pack (N (coords i).1) (free (coords i).2)-atScale h n0 (mask u) (coords i).1 (free (coords i).2)=h*v := by
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=ideal h)).mp
    rw [map_sub,sub_eq_zero,model,map_line]; exact seen _ _
  choose a za ea using error
  let w := fun i => mask u i+a i
  have freeEq (q j) : pack (N q) (free j)=atScale h n0 w q (free j) := by
    have z := ea (flat q j)
    have idc : coords (flat q j)=(q,j) := by fin_cases q <;> fin_cases j <;> rfl
    have filt (b : Fin 18 → O) : fill b q (free j)=b (flat q j) := by fin_cases q <;> fin_cases j <;> rfl
    simp only [idc,atScale,filt] at z ⊢
    dsimp only [w]; linear_combination z
  have top (q j) : pack (N q) (front j)=atScale h n0 w q (front j) := by
    have spread : fill w q (front j)=0 := by fin_cases j <;> rfl
    have nd : n0 q (front j)=(if q=j then (1:O) else 0) := by fin_cases q <;> fin_cases j <;> rfl
    have e : pack (N q) (front j)=N q 0 j.succ := by fin_cases j <;> rfl
    simp only [atScale,spread,mul_zero,add_zero,nd,e,piv]
  refine ⟨w,?_,?_⟩
  · intro q l
    fin_cases l
    exact top q 0
    exact top q 1
    exact top q 2
    exact freeEq q 0
    exact freeEq q 1
    exact freeEq q 2
    exact freeEq q 3
    exact freeEq q 4
    exact freeEq q 5
  · rw [←mask_map]
    funext i; simp [w,za]
end U136
namespace U137
open Matrix IsLocalRing U68.IntegralReduction
open U25 U144 U126
variable {O F T : Type*} [CommRing O] [IsLocalRing O] [Field F] [CommRing T]
def ix : Fin 9 → Fin 9 := ![0,3,4,1,2,5,7,6,8]
def flip := Equiv.swap 0 (1:Fin 4)
theorem packed (M : FourMatrix O) (sy : ∀ i j,M i j=M j i) (l : Fin 9) :
    pack (M.submatrix flip flip) l=pack M (ix l) := by
  fin_cases l <;> simp [pack,ix,flip,Equiv.swap_apply_def] <;> exact sy _ _
theorem comb (g : O →+* T) (B : Fin 3 → FourMatrix O) (a : Fin 3 → O) (l : Fin 9) :
    g (pack (combine B a) l)=∑ i,g (a i)*g (pack (B i) l) := by
  fin_cases l <;> simp [pack,combine,map_sum,map_mul]
theorem row [CharP T 3] (t : T) (nil : t^2=0) (i : Fin 3) (l : Fin 9) :
    (∑ j,change t i j*line t t 0 j (ix l))=line 0 (-t) 0 i l := by
  fin_cases i <;> fin_cases l <;> simp [change,line,n0,ix,Fin.sum_univ_three] <;>
    ring_nf <;> try simp only [nil,mul_zero,zero_mul,add_zero,zero_add]
  all_goals reduce_mod_char! <;> ring
end U137
namespace U138
open Matrix IsLocalRing U68.IntegralReduction
open U25 U144 U126
variable {O F T : Type*} [CommRing O] [IsLocalRing O] [Field F] [CommRing T]
open U137 (ix flip packed comb row)
theorem normalize [CharP T 3] (f : O →+* F) (g : O →+* T) (k : T →+* ResidueField O)
    (factor : ∀ a,k (g a)=residue O a) (A : Fin 3 → FourMatrix O) (sy : ∀ q i j,A q i j=A q j i)
    (law : ∀ z,translated (combine (mapped f A) z) 1=24) (t : T) (nil : t^2=0)
    (shape : ∀ q l,g (pack (A q) l)=line t t 0 q l) :
    ∃ N : Fin 3 → FourMatrix O,(∀ q i j,N q i j=N q j i) ∧
      (∀ z,translated (combine (mapped f N) z) 1=24) ∧
      (∀ i j : Fin 3,N i 0 j.succ=if i=j then 1 else 0) ∧
      ∀ q l,g (pack (N q) l)=line 0 (-t) 0 q l := by
  classical
  let B := rows A flip
  let S : Matrix (Fin 3) (Fin 3) O := of fun j q => B q 0 j.succ
  let C : Matrix (Fin 3) (Fin 3) T := of fun q j => change t j q
  have ev (q l) : g (pack (B q) l)=line t t 0 q (ix l) := by
    rw [show pack (B q) l=pack (A q) (ix l) from packed _ (sy q) l,shape]
  let front (j : Fin 3) : Fin 9 := ⟨j.val,by omega⟩
  have first (q j : Fin 3) : B q 0 j.succ=pack (B q) (front j) := by fin_cases j <;> rfl
  have pivT (i j : Fin 3) : line (0:T) (-t) 0 i (front j)=if j=i then 1 else 0 := by
    fin_cases i <;> fin_cases j <;> simp [front,line,n0]
  have right : S.map g*C=1 := by
    ext i j
    change (∑ q,g (B q 0 i.succ)*change t j q)=_
    calc _=∑ q,change t j q*line t t 0 q (ix (front i)) := by
           apply Finset.sum_congr rfl
           intro q _
           rw [first q i,ev,mul_comm]
         _=line 0 (-t) 0 j (front i) := row t nil j (front i)
         _=_ := (pivT j i).trans Matrix.one_apply.symm
  have unit : IsUnit S.det := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro hz
    have bad := congrArg k (congrArg Matrix.det right)
    have detg : (S.map g).det=g S.det := (RingHom.map_det g S).symm
    rw [Matrix.det_mul,detg,det_one,map_mul,factor,hz,zero_mul,map_one] at bad
    exact zero_ne_one bad
  let D := S⁻¹
  have inv : S*D=1 := mul_nonsing_inv _ unit
  have left : D*S=1 := nonsing_inv_mul _ unit
  have same : D.map g=C := by
    have le : D.map g*S.map g=1 := by
      change g.mapMatrix D*g.mapMatrix S=1
      rw [←map_mul,left,map_one]
    calc D.map g=D.map g*(S.map g*C) := by rw [right,mul_one]
         _=C := by rw [←mul_assoc,le,one_mul]
  let N := fun i : Fin 3 => combine B (fun q => D q i)
  refine ⟨N,?_,?_,?_,?_⟩
  · intro q i j
    simp only [N,combine,B,rows,Matrix.of_apply,Matrix.submatrix_apply,fun q => sy q (flip i) (flip j)]
  · intro z
    have mat : combine (mapped f N) z=combine (mapped f B) ((D.map f) *ᵥ z) := by
      ext i j
      simp [N,combine,mapped,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
    rw [mat]; exact rows_level f A law flip _
  · intro i j
    have atij := congrFun (congrFun inv j) i
    simpa [N,S,Matrix.mul_apply,combine,Matrix.one_apply,eq_comm,mul_comm] using atij
  · intro q l
    have coef (i) : g (D i q)=change t q i := congrFun (congrFun same i) q
    simpa only [N,comb,coef,ev] using row t nil q l
end U138
namespace U132
open IsLocalRing U25 U13
open U148 (localModel)
open U133 (K)
open U136 (mask tangent_mask)
open U196 (ideal)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
theorem impossible (f : O →+* F) (inj : Function.Injective f) (saw : localModel f n0) : False := by
  obtain ⟨A,h,b,w,sy,law,piv,nz,sh,three,packed,alive⟩ := U129.marked f saw
  let g : K →+* ResidueField O := ZMod.castHom (by simp : 3∣3) (ResidueField O)
  obtain ⟨c,read⟩ := U127.line f inj A sy law piv h b nz sh three w packed g
  rw [tangent_mask] at read
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective c
  have hrc : residue O r=c := hr
  let ρ := Ideal.Quotient.mk (ideal h)
  let t := ρ (h*r)
  have old : residue O ∘ (![r,r,0]:Fin 3 → O)=![c,c,0] := by
    funext i; fin_cases i <;> simp [Function.comp_apply,hrc]
  have chart (q l) : ρ (pack (A q) l)=U126.line t t 0 q l := by
    rw [packed]
    have e := U136.shape h nz ![r,r,0] w (by rw [old]; exact read) q l
    simpa [t,ρ] using e
  letI : CharP (O ⧸ ideal h) 3 := U139.characteristic h b sh three
  obtain ⟨N,sym,lev,pivot,seen⟩ := U138.normalize f ρ
    (U139.toResidue h sh) (U139.factor h sh) A sy law t
    (U196.square h r sh) chart
  have seen' (q l) := seen q l
  obtain ⟨v,coeff,after⟩ := U136.recover h ![0,-r,0] N pivot
    (by dsimp only; intro q l; simpa [t,ρ] using seen' q l)
  obtain ⟨d,again⟩ := U127.line f inj N sym lev pivot h b nz sh three v coeff g
  rw [tangent_mask] at again
  have shape := after.symm.trans again
  have p : (0:ResidueField O)=d := by simpa [mask,U178.coords,Function.comp_apply] using congrFun shape 0
  have q : -c=d := by simpa [mask,U178.coords,Function.comp_apply,hrc] using congrFun shape 6
  have z : c=0 := by linear_combination p-q
  obtain ⟨j,n⟩ := alive
  apply n
  have tuple : (![c,c,0]:Fin 3 → ResidueField O)=0 := by rw [z]; funext i; fin_cases i <;> rfl
  have blank : mask (![c,c,0]:Fin 3 → ResidueField O)=0 := by
    rw [tuple]; funext i; simp [mask]
  exact congrFun (read.trans blank) j
end U132
namespace U140
open Matrix IsLocalRing U68.IntegralReduction
def inFrame {R : Type*} [CommRing R] (A : Fin 3 → FourMatrix R) (M : FourMatrix R) :=
  ∃ v : Fin 3 → R,M=combine A v
theorem span_mix {R : Type*} [CommRing R] (A B : Fin 3 → FourMatrix R) (v : Fin 3 → R)
    (inside : ∀ i,inFrame A (B i)) : inFrame A (combine B v) := by
  choose w hw using inside
  refine ⟨fun j => ∑ i,v i*w i j,?_⟩
  ext i j
  simp [combine,hw,Fin.sum_univ_three]
  ring
end U140
namespace U184
open IsLocalRing U68.IntegralReduction U67
open scoped Matrix
open U115 (Matches)
variable {R S : Type*} [CommRing R] [CommRing S]
abbrev Frame (k : Type*) := Fin 3 → Fin 9 → k
def phys (w : Fin 9 → R) := physical (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
def jet (d : Fin 3) (w : Fin 9 → R) : R :=
  ![jet2 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8),
    jet3 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8),
    jet4 (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)] d
def rowOrder : Fin 4 → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,2,3],![2,0,1,3],![3,0,1,2]]
def rowFrame (W : Frame R) (row : Fin 4) : Matrix (Fin 4) (Fin 3) R :=
  fun j r => phys (W r) row (rowOrder row j)
def transform (M:FourMatrix R) : FourMatrix R := hadamard*M*hadamard
def coordinates (M:FourMatrix R) : Fin 9 → R :=
  let B := transform M
  ![B 0 1,B 0 2,B 0 3,B 1 1,B 2 2,B 3 3,B 2 3,B 1 3,B 1 2]
theorem Ht : (hadamard : FourMatrix R).transpose=hadamard := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
theorem HH : (hadamard : FourMatrix R)*hadamard=(4:R) • (1:FourMatrix R) := by
  refine Matrix.ext ?_; simp [everyFour,Matrix.mul_apply,hadamard,Fin.sum_univ_four,Matrix.one_apply] <;> and_intros <;> ring
theorem recover (M:FourMatrix R) (sy:∀ i j,M i j=M j i) (tan:(∑ j,∑ i,M i j)=0) :
    phys (coordinates M)=(16:R) • M := by
  let B := transform M
  have hM : M.transpose=M := by ext a b; exact sy b a
  have sym : B.transpose=B := by simp only [B,transform,Matrix.transpose_mul,Ht,hM,Matrix.mul_assoc]
  have origin : B 0 0=0 := by
    rw [←tan]
    simp only [B,transform,Matrix.mul_apply]
    simp [hadamard,Fin.sum_univ_four]
  have bs : block (B 0 1) (B 0 2) (B 0 3) (B 1 1) (B 2 2) (B 3 3) (B 2 3) (B 1 3) (B 1 2)=B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,origin] <;>
      first | exact congrFun (congrFun sym _ ) _ | exact (congrFun (congrFun sym _) _).symm
  change hadamard*(block (B 0 1) (B 0 2) (B 0 3) (B 1 1) (B 2 2) (B 3 3) (B 2 3) (B 1 3) (B 1 2))*hadamard.transpose=_
  rw [bs,Ht]
  calc
    _ = (hadamard*hadamard)*M*(hadamard*hadamard) := by simp only [B,transform,Matrix.mul_assoc]
    _ = _ := by
      rw [HH]
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,smul_smul]
      norm_num
theorem phys_map (φ:R →+* S) (w:Fin 9 → R) :
    (phys w).map φ=phys (fun j=>φ (w j)) := by
  unfold phys
  rw [entries_eq,entries_eq]
  refine Matrix.ext ?_; simp [everyFour,symmetric,map_ofNat]
set_option maxHeartbeats 1200000 in
theorem phys_linear (W:Frame R) (a b c:R) :
    phys (fun j=>a*W 0 j+b*W 1 j+c*W 2 j)=a • phys (W 0)+b • phys (W 1)+c • phys (W 2) := by
  let blk (w : Fin 9 → R) := block (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
  have lin : blk (fun j=>a*W 0 j+b*W 1 j+c*W 2 j) =
      a • blk (W 0)+b • blk (W 1)+c • blk (W 2) := by
    refine Matrix.ext ?_; simp [everyFour,blk,block,smul_eq_mul]
  let conj (M : FourMatrix R) := U67.hadamard * M * U67.hadamard.transpose
  have add (A B C : FourMatrix R) :
      conj (a • A+b • B+c • C)=a • conj A+b • conj B+c • conj C := by
    simp only [conj,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  exact (congrArg conj lin).trans (add (blk (W 0)) (blk (W 1)) (blk (W 2)))
def mix (W : Frame R) (z : Fin 3 → R) (j : Fin 9) := z 0*W 0 j+z 1*W 1 j+z 2*W 2 j
structure ResidualData {k : Type*} [Field k] (W : Frame k) : Prop where
  independent : Function.Injective (mix W)
  equations : ∀ z : Fin 3 → k, ∀ d : Fin 3, jet d (mix W z)=0
  marked : ∀ i, ∃ x≠0, Matches 0 (rowFrame W i *ᵥ x)
theorem phys_mix (W : Frame R) (z : Fin 3 → R) :
    phys (mix W z)=combine (fun r => phys (W r)) z := by
  change phys (fun j => z 0*W 0 j+z 1*W 1 j+z 2*W 2 j)=_
  rw [phys_linear]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,combine,Matrix.of_apply,Fin.sum_univ_three] <;> ring
end U184
namespace U185
open Matrix Polynomial U184 U67
open U68.IntegralReduction
variable {k : Type*} [Field k] [CharP k 3] [Infinite k]
theorem forced_zero (v : Fin 9 → k) (level : ∀ t,(shift (phys v) t).permanent=0) : ∀ d,jet d v=0 := by
  let P : k[X] := monomial 2 (jet 0 v)+monomial 3 (jet 1 v)-monomial 4 (jet 2 v)
  have three : (3:k)=0 := CharP.cast_eq_zero k 3
  have s16 : (16:k)=1 := by linear_combination 5*three
  have s64 : (64:k)=1 := by linear_combination 21*three
  have s8 : (8:k)= -1 := by linear_combination 3*three
  have s24 : (24:k)=0 := by linear_combination 8*three
  have zero : P=0 := by
    apply Polynomial.funext; intro t
    have h := (permanent_expansion (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) t).symm.trans (level t)
    rw [s16,s64,s8,s24] at h
    simpa [P,eval_monomial,jet,mul_comm,sub_eq_add_neg] using h
  have atD (i : ℕ) := congrArg (fun p : k[X] => p.coeff i) zero
  intro d; fin_cases d
  · simpa [P,coeff_monomial] using atD 2
  · simpa [P,coeff_monomial] using atD 3
  · simpa [P,coeff_monomial] using atD 4
theorem from_level (W : Frame k) (A : Fin 3 → FourMatrix k) (recover : ∀ r,phys (W r)=A r)
    (red : ∀ s z,(Matrix.of fun i j => s+combine A z i j).permanent=0) (z : Fin 3 → k) :
    ∀ d,jet d (mix W z)=0 := by
  apply forced_zero
  intro t
  have eq : shift (phys (mix W z)) t=Matrix.of fun i j => 1+combine A (fun r => t*z r) i j := by
    rw [phys_mix,funext recover]; ext i j; simp [shift,combine,Finset.mul_sum,mul_assoc]
  exact (congrArg Matrix.permanent eq).trans (red 1 _)
end U185
namespace U186
open Matrix IsLocalRing U68.IntegralReduction
open U184
open U115 U112 U110
open U192 (zeroDirection)
variable {O F : Type*} [CommRing O] [IsLocalRing O] [CharP (ResidueField O) 3] [Field F] [CharZero F]
def frame (A : Fin 3 → FourMatrix O) : Frame (ResidueField O) := fun r j => residue O (coordinates (A r) j)
theorem physical (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24) (r : Fin 3) :
    phys (frame A r)=mapped (residue O) A r := by
  have scale : (16:ResidueField O)=1 := by linear_combination 5*CharP.cast_eq_zero (ResidueField O) 3
  change phys (fun j => residue O (coordinates (A r) j))=_
  have e : combine A (Pi.single r 1)=A r := by
    ext i j
    simp [combine,Pi.single_apply,ite_mul]
  have tr := U141.integral_trace f inj A sy lv (Pi.single r 1)
  dsimp only at tr
  rw [e] at tr
  have sum : (∑ j,∑ i,A r i j)=0 := by
    simp only [Fin.sum_univ_four,sy r 1 0,sy r 2 0,sy r 3 0,sy r 2 1,sy r 3 1,sy r 3 2]
    linear_combination tr
  rw [←phys_map,recover (A r) (sy r) sum]
  ext i j; simp [mapped,Matrix.smul_apply,smul_eq_mul,map_ofNat,scale]
theorem read_row (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (x : Fin 3 → ResidueField O) (i j : Fin 4) :
    (rowFrame (frame A) i *ᵥ x) j=combine (mapped (residue O) A) x i (rowOrder i j) := by
  simp [rowFrame,mulVec,dotProduct,combine,physical f inj A sy lv,mul_comm]
private theorem reordered {k : Type*} [Field k] (i : Fin 4) (a : Fin 4 → k)
    (ok : Matches 0 (fun j => a (Equiv.swap 0 i j))) : Matches 0 (fun j => a (rowOrder i j)) := by
  fin_cases i <;> simp [Matches,rowOrder,Equiv.swap_apply_def] at ok ⊢ <;> grind
theorem from_marks [Infinite (ResidueField O)] (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (p : Fin 3 → Fin 4 × Fin 4) (piv : ∀ i j,A i (p j).1 (p j).2=if i=j then 1 else 0)
    (red : ∀ s z,(Matrix.of fun i j => s+combine (mapped (residue O) A) z i j).permanent=0)
    (marks : ∀ i,residue O (zeroMark A i)=0) : ResidualData (frame A) := by
  let g := residue O
  have val (x : Fin 3 → ResidueField O) (j : Fin 3) : phys (mix (frame A) x) (p j).1 (p j).2=x j := by
    rw [phys_mix,funext (physical f inj A sy lv)]
    simp [combine,mapped,piv,apply_ite,mul_ite]
  refine ⟨fun x y same => funext fun j => (val x j).symm.trans
    ((congrArg (fun w => phys w (p j).1 (p j).2) same).trans (val y j)),
    U185.from_level _ _ (physical f inj A sy lv) red,?_⟩
  intro i
  have h := marks i
  change g (flag (0:O)*rowBlock A i).det=0 at h
  rw [RingHom.map_det] at h
  have mflag : (flag (0:O)).map g=flag (0:ResidueField O) := by ext a b; fin_cases a <;> fin_cases b <;> simp [flag]
  change ((flag (0:O)*rowBlock A i).map g).det=0 at h
  rw [Matrix.map_mul,mflag] at h
  obtain ⟨x,nx,ok⟩ := (det_test ((rowBlock A i).map g) 0).mpr h
  refine ⟨x,nx,?_⟩
  let a := fun j => combine (mapped g A) x i j
  have eval : (rowBlock A i).map g *ᵥ x=fun j => a (Equiv.swap 0 i j) := by
    funext j; simp [a,rowBlock,mapped,mulVec,dotProduct,combine,mul_comm]
  rw [eval] at ok
  rw [show rowFrame (frame A) i *ᵥ x=fun j => a (rowOrder i j) from funext (read_row f inj A sy lv x i)]
  exact reordered i a ok
theorem sparse (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (i : Fin 4) (z : zeroDirection A i) : ∃ x≠0,rowFrame (frame A) i *ᵥ x=0 := by
  obtain ⟨x,n,rows⟩ := z
  exact ⟨x,n,funext fun j => (read_row f inj A sy lv x i j).trans (rows _)⟩
end U186
namespace U188
open Matrix U184
variable {k : Type*} [Field k]
def occurs (W T : Frame k) : Prop := ∃ e : Equiv.Perm (Fin 4),∀ i,∃ x : Fin 3 → k,
  (phys (mix W x)).submatrix e e=phys (T i)
def center : Frame k := ![![1,0,2,0,1,2,0,1,2],![0,1,2,0,2,1,0,2,1],![0,0,0,1,1,1,1,1,1]]
end U188
namespace U183
open Matrix U184 U115
variable {k : Type*} [Field k]
noncomputable def mark (W : Frame k) (i : Fin 4) : k := (flag (0:k)*rowFrame W i).det
structure Tests (W : Frame k) : Prop where
  equations : ∀ z d,jet d (mix W z)=0
  marks : ∀ i,mark W i=0
end U183
namespace U189
open Matrix U184 U183
open U67 (shift permanent_expansion)
open U140 (inFrame span_mix)
open U144 (rows combine_rows)
open U115 (Matches flag det_test)
open U188 (occurs)
open U68.IntegralReduction
variable {k : Type*} [Field k]
theorem mix_in {W T : Frame k} (e : Equiv.Perm (Fin 4))
    (inc : ∀ i,∃ x : Fin 3 → k,(phys (mix W x)).submatrix e e=phys (T i))
    (z : Fin 3 → k) : ∃ x : Fin 3 → k,(phys (mix W x)).submatrix e e=phys (mix T z) := by
  let A := fun i => phys (W i)
  let B := fun i => phys (T i)
  have h (i) : inFrame (rows A e) (B i) := by
    obtain ⟨x,h⟩ := inc i
    exact ⟨x,by simpa [combine_rows,A,B,phys_mix] using h.symm⟩
  obtain ⟨x,hx⟩ := span_mix _ _ z h
  exact ⟨x,by simpa [combine_rows,A,B,phys_mix] using hx.symm⟩
private theorem spokes (i : Fin 4) (v : Fin 4 → k) :
    Matches 0 (fun j => v (rowOrder i j)) ↔ v i=0 ∧ ∀ a≠i,∀ b≠i,v a=v b := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨?_,?_⟩
    · fin_cases i <;> simpa [rowOrder] using hc
    · intro a na b nb
      fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all [rowOrder] <;> grind
  · rintro ⟨z,h⟩
    fin_cases i <;> simp [Matches,rowOrder] <;>
      exact ⟨h _ (by decide) _ (by decide),h _ (by decide) _ (by decide),z⟩
private theorem row_at (W : Frame k) (i : Fin 4) (x : Fin 3 → k) :
    rowFrame W i *ᵥ x = fun j => phys (mix W x) i (rowOrder i j) := by
  funext j; simp [rowFrame,phys_mix,combine,mulVec,dotProduct,mul_comm]
theorem tests [CharP k 3] [Infinite k] {W T : Frame k} (h : ResidualData W) (inside : occurs W T) :
    Tests T := by
  obtain ⟨e,inc⟩ := inside
  constructor
  · intro z
    obtain ⟨x,hx⟩ := mix_in e inc z
    apply U185.forced_zero
    intro t
    let v := mix W x
    let X := shift (phys v) t
    have re : shift (phys (mix T z)) t=(X.submatrix e id).submatrix id e := by rw [←hx]; rfl
    rw [re,Matrix.permanent_permute_rows,Matrix.permanent_permute_cols]
    change (shift (phys v) t).permanent=0
    have eq := permanent_expansion (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) t
    change (shift (phys v) t).permanent=24+16*t^2*jet 0 v+64*t^3*jet 1 v+8*t^4*jet 2 v at eq
    have van (d : Fin 3) : jet d v=0 := h.equations x d
    rw [eq,van,van,van]
    simp <;> reduce_mod_char!
  · intro i
    choose w hw using inc
    let R : Matrix (Fin 4) (Fin 3) k := fun j r => phys (W r) (e i) (e (rowOrder i j))
    let D : Matrix (Fin 3) (Fin 3) k := fun j r => w r j
    have factor : rowFrame T i=R*D := by
      ext j r
      change phys (T r) i (rowOrder i j)=∑ x,R j x*D x r
      rw [←hw r,phys_mix]
      simp [R,D,Matrix.mul_apply,combine,mul_comm]
    have singular : (flag (0:k)*R).det=0 := by
      apply (det_test R 0).mp
      obtain ⟨x,nx,m⟩ := h.marked (e i)
      rw [row_at] at m
      obtain ⟨diag,equal⟩ := (spokes _ _).mp m
      refine ⟨x,nx,?_⟩
      have read : R *ᵥ x=fun j => phys (mix W x) (e i) (e (rowOrder i j)) := by
        funext j; simp [R,mulVec,dotProduct,phys_mix,combine,mul_comm]
      rw [read]
      exact (spokes i (fun j => phys (mix W x) (e i) (e j))).mpr
        ⟨diag,fun a na b nb => equal _ (fun v => na (e.injective v)) _ (fun v => nb (e.injective v))⟩
    simp [mark,factor,←Matrix.mul_assoc,Matrix.det_mul,singular]
end U189
namespace U191
open Matrix U184 U188 U189
open U67 (entries_eq symmetric)
variable {k : Type*} [Field k]
def permutation : Fin 4 → Equiv.Perm (Fin 4) :=
  ![1,Equiv.swap 0 1 * Equiv.swap 2 3,Equiv.swap 0 2 * Equiv.swap 1 3,Equiv.swap 0 3 * Equiv.swap 1 2]
def signs (n : Fin 4) : Fin 3 → k := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]] n
def act (n : Fin 4) (w : Fin 9 → k) : Fin 9 → k :=
  let t := signs (k:=k) n
  ![t 0*w 0,t 1*w 1,t 2*w 2,w 3,w 4,w 5,t 0*w 6,t 1*w 7,t 2*w 8]
theorem square (n : Fin 4) (w : Fin 9 → k) : act n (act n w)=w := by
  apply funext; fin_cases n <;> simp [everyNine,act,signs]
theorem mix_act (n : Fin 4) (W : Frame k) (z : Fin 3 → k) :
    mix (fun i => act n (W i)) z=act n (mix W z) := by
  funext j; fin_cases j <;> simp [act,mix] <;> ring
set_option maxHeartbeats 1600000 in
theorem physical (n : Fin 4) (w : Fin 9 → k) :
    (phys w).submatrix (permutation n) (permutation n)=phys (act n w) := by
  fin_cases n <;> refine Matrix.ext ?_ <;>
    simp [everyFour,act,signs,phys,entries_eq,symmetric,permutation,Equiv.swap_apply_def] <;> and_intros <;> grobner
theorem identity_mem (W : Frame k) (r : Fin 3) :
    mix W (Pi.single r 1)=W r := by
  funext j; fin_cases r <;> simp [mix,Pi.single_apply]
theorem trans {A B T : Frame k} (ab : occurs A B) (bt : occurs B T) : occurs A T := by
  obtain ⟨e,h⟩ := ab
  obtain ⟨f,g⟩ := bt
  refine ⟨f.trans e,fun i => ?_⟩
  obtain ⟨y,hy⟩ := g i
  obtain ⟨x,hx⟩ := mix_in e h y
  refine ⟨x,?_⟩
  change ((phys (mix A x)).submatrix e e).submatrix f f=_
  rw [hx,hy]
end U191
namespace U187
open Matrix U184 U67
open U191 (signs)
open U68.IntegralReduction (combine)
variable {k : Type*} [Field k] [CharP k 3]
def head (w : Fin 9 → k) : Fin 3 → k := ![w 0,w 1,w 2]
def block (w : Fin 9 → k) : Matrix (Fin 3) (Fin 3) k := !![w 3,w 8,w 7;w 8,w 4,w 6;w 7,w 6,w 5]
set_option maxHeartbeats 650000 in
private theorem read (w : Fin 9 → k) (i : Fin 4) :
    let r := head w+(block w *ᵥ signs i)
    (fun j => phys w i j) ᵥ* U67.hadamard=![head w ⬝ᵥ signs i,r 0,r 1,r 2] := by
  fin_cases i <;> apply funext <;>
    simp [everyFour,head,block,U191.signs,phys,entries_eq,symmetric,U67.hadamard,vecMul,
      dotProduct,Matrix.mulVec,Fin.sum_univ_four,Fin.sum_univ_three] <;> and_intros <;> grobner
theorem zero_row (w : Fin 9 → k) (i : Fin 4) (z : ∀ j,phys w i j=0) :
    head w= -(block w *ᵥ signs i) ∧ signs i ⬝ᵥ (block w *ᵥ signs i)=0 := by
  have h := read w i
  rw [show (fun j => phys w i j)=(0:Fin 4 → k) from funext z,zero_vecMul] at h
  have q : head w ⬝ᵥ signs i=0 := (congrFun h 0).symm
  have rhs : head w+block w *ᵥ signs i=0 := by
    funext j; fin_cases j
    all_goals first | exact (congrFun h 1).symm | exact (congrFun h 2).symm | exact (congrFun h 3).symm
  have left := eq_neg_of_add_eq_zero_left rhs
  rw [left,neg_dotProduct,neg_eq_zero] at q
  exact ⟨left,(dotProduct_comm _ _).trans q⟩
theorem witness {W : Frame k} {x : Fin 3 → k} (i : Fin 4) (z : rowFrame W i *ᵥ x=0) :
    ∀ j,phys (mix W x) i j=0 := by
  have each (j : Fin 4) : phys (mix W x) i (rowOrder i j)=0 := by
    have eq := congrFun z j
    simpa [rowFrame,phys_mix,combine,Matrix.mulVec,dotProduct,mul_comm] using eq
  intro j
  fin_cases i <;> fin_cases j <;> first | exact each 0 | exact each 1 | exact each 2 | exact each 3
end U187
namespace U100
def sectionVec {R : Type*} [Mul R] [Add R] [Neg R] [Sub R] (o x y z u v : R) : Fin 9 → R :=
  let p := o*v-u*x
  let q := o*v-u*y
  let t := o*v-u*z
  let b := y*v-z*v
  let c := z*v-x*v
  let e := x*v-y*v
  let X := -(p+b)
  let Y := -(q+c)
  let Z := -(t+e)
  let U := b-p
  let V := c-q
  let W := e-t
  ![-(X+W+V),-(W+Y+U),-(V+U+Z),X,Y,Z,U,V,W]
end U100
namespace U83
open Matrix U184
variable {k : Type*} [Field k] [CharP k 3]
def imageMap (W : Frame k) : (Fin 3 → k) →ₗ[k] (Fin 9 → k) where
  toFun := mix W
  map_add' x y := by funext j; simp [mix]; ring
  map_smul' t x := by funext j; simp [mix,smul_eq_mul]; ring
end U83
namespace U82
open Matrix U184 U83
open U183 (mark)
variable {k : Type*} [Field k] [CharP k 3]
theorem marks [Infinite k] {W : Frame k} (d : ResidualData W) (l b w : Fin 9 → k)
    (hl : l∈(imageMap W).range) (hb : b∈(imageMap W).range) (hw : w∈(imageMap W).range)
    (n : Fin 4) : mark ![l,b,w] n=0 := by
  apply (U189.tests d (T:=![l,b,w]) ?_).marks n
  refine ⟨1,fun j => ?_⟩
  have mem : (![l,b,w] : Frame k) j∈(imageMap W).range := by
    fin_cases j
    · exact hl
    · exact hb
    · exact hw
  obtain ⟨x,h⟩ := mem
  refine ⟨x,?_⟩
  change phys (mix W x)=_
  rw [show mix W x=(![l,b,w] : Frame k) j from h]
end U82
namespace U76
open Matrix Module
variable {k : Type*} [Field k] [CharP k 3]
abbrev M (k : Type*) := Matrix (Fin 3) (Fin 3) k
theorem small (B K : M k) (sym : Kᵀ=K) (nz : K.det≠0)
    (iso : ∀ x,(B *ᵥ x) ⬝ᵥ (K *ᵥ (B *ᵥ x))=0) : 2 ≤ finrank k B.mulVecLin.ker := by
  have pair (x y) : (B *ᵥ x) ⬝ᵥ (K *ᵥ (B *ᵥ y))=0 := by
    have e := iso (x+y)
    have flip : (B *ᵥ y) ⬝ᵥ (K *ᵥ (B *ᵥ x))=(B *ᵥ x) ⬝ᵥ (K *ᵥ (B *ᵥ y)) := by
      rw [dotProduct_mulVec,← mulVec_transpose,sym,dotProduct_comm]
    simp only [mulVec_add,add_dotProduct,dotProduct_add,iso,flip] at e
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -e
  have z : Bᵀ*K*B=0 := by
    ext i j
    have h : (Pi.single i 1) ⬝ᵥ ((Bᵀ*K*B) *ᵥ (Pi.single j 1))=0 := by
      rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
      exact pair _ _
    rw [single_dotProduct,one_mul,mulVec_single_one] at h
    exact h
  have r := rank_mul_ge (Bᵀ*K) B
  rw [rank_mul_eq_left_of_det_ne_zero K Bᵀ nz,rank_transpose,z,rank_zero,Fintype.card_fin] at r
  have d := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at d
  unfold Matrix.rank at r
  omega
theorem common (B C : M k) (h : 2 ≤ finrank k B.mulVecLin.ker)
    (j : 2 ≤ finrank k C.mulVecLin.ker) : ∃ x≠0,B *ᵥ x=0 ∧ C *ᵥ x=0 := by
  let S := B.mulVecLin.ker
  let T := C.mulVecLin.ker
  change 2 ≤ finrank k S at h
  change 2 ≤ finrank k T at j
  have d := Submodule.finrank_sup_add_finrank_inf_eq S T
  have b := (S ⊔ T).finrank_le
  rw [Module.finrank_fin_fun] at b
  have pos : 0 < finrank k ↥(S ⊓ T) := by omega
  obtain ⟨x,nx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
  exact ⟨x,fun e => nx (Subtype.ext e),x.property.1,x.property.2⟩
end U76
namespace U107
open Matrix U184
open U67 (symmetric h4 entries_eq primitive4 shift permanent_expansion)
open U143 (block Tail permTail cofForm permanent_block)
open U76 (M)
variable {k : Type*} [Field k]
abbrev Mat (k : Type*) := Matrix (Fin 4) (Fin 4) k
def tail (A : Mat k) : Tail k := ![A 1 1,A 2 2,A 3 3,A 1 2,A 1 3,A 2 3]
def diff (A : Mat k) (i : Fin 3) := A 0 i.succ-A 0 0
def K (t : Tail k) : M k :=
  let a := t 1*t 2+t 5^2
  let b := t 0*t 2+t 4^2
  let c := t 0*t 1+t 3^2
  let d := t 3*t 2+t 4*t 5
  let e := t 4*t 1+t 3*t 5
  let f := t 5*t 0+t 3*t 4
  !![a,d,e;d,b,f;e,f,c]
theorem sym (t : Tail k) : (K t)ᵀ=K t := by ext i j; fin_cases i <;> fin_cases j <;> rfl
private theorem dot (t : Tail k) (b : Fin 3 → k) : b ⬝ᵥ (K t *ᵥ b)=cofForm t b := by
  simp [K,cofForm,mulVec,dotProduct,Fin.sum_univ_three]
  ring
private theorem fourth (a b c d e f g h i j : k) :
    (symmetric a b c d e f g h i j).permanent=h4 a b c d e f g h i j := by
  change (block a ![b,c,d] ![e,h,j,f,g,i]).permanent=_
  rw [permanent_block]
  simp [h4,permTail,cofForm]
  ring
theorem homogeneous [CharP k 3] {W : Frame k} (d : ResidualData W) (x : Fin 3 → k) (s : k) :
    (Matrix.of fun i j => s+phys (mix W x) i j).permanent=0 := by
  let v := mix W x
  have van (j) : jet j v=0 := d.equations x j
  by_cases z : s=0
  · subst s
    simp only [zero_add]
    change (phys v).permanent=0
    rw [phys,entries_eq,fourth,primitive4]
    change 8*jet 2 v=0
    rw [van,mul_zero]
  · have h := permanent_expansion (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) s⁻¹
    change (shift (phys v) s⁻¹).permanent=24+16*s⁻¹^2*jet 0 v+64*s⁻¹^3*jet 1 v+8*s⁻¹^4*jet 2 v at h
    have e : (shift (phys v) s⁻¹).permanent=0 := by
      rw [h,van,van,van]
      simp <;> reduce_mod_char!
    have eq : (Matrix.of fun i j => s+phys (mix W x) i j)=s • shift (phys v) s⁻¹ := by
      ext i j
      change s+phys v i j=s*(1+s⁻¹*phys v i j)
      rw [mul_add,mul_one,← mul_assoc,mul_inv_cancel₀ z,one_mul]
    rw [eq]
    calc
      _ = s^4*(shift (phys v) s⁻¹).permanent := by
        simp [Matrix.permanent,Finset.prod_mul_distrib,Finset.mul_sum]
      _ = 0 := by rw [e,mul_zero]
private theorem second [CharP k 3] (a t : Tail k) (b : Fin 3 → k)
    (h : ∀ s : k,(block 0 b (a+s • t)).permanent=0) : b ⬝ᵥ (K t *ᵥ b)=0 := by
  have f := h 1
  have g := h (-1)
  have l := h 0
  simp only [permanent_block,zero_mul,zero_add,cofForm,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at f g l
  rw [dot,cofForm]
  linear_combination (norm := ring_nf <;> reduce_mod_char!) -f-g-l
theorem zero [CharP k 3] (X Y : Mat k) (sx : ∀ i j,X i j=X j i) (sy : ∀ i j,Y i j=Y j i)
    (zx : ∀ i,X 0 i=0)
    (van : ∀ s : k,(Matrix.of fun i j => -Y 0 0+(Y i j+s*X i j)).permanent=0) :
    diff Y ⬝ᵥ (K (tail X) *ᵥ diff Y)=0 := by
  apply second (fun i => tail Y i-Y 0 0)
  intro s
  refine Eq.trans ?_ (van s)
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tail,block,diff,smul_eq_mul,zx,sx 1 0,sx 2 0,sx 3 0,sx 2 1,sx 3 1,sx 3 2,
      sy 1 0,sy 2 0,sy 3 0,sy 2 1,sy 3 1,sy 3 2] <;> ring
end U107
namespace U78
open Matrix U184 U107
open U191 (permutation)
open U68.IntegralReduction (combine)
open U67 (entries_eq symmetric)
variable {k : Type*} [Field k] [CharP k 3]
def atRow (n : Fin 4) (w : Fin 9 → k) := (phys w).submatrix (permutation n) (permutation n)
def cofactor (n : Fin 4) (w : Fin 9 → k) := K (tail (atRow n w))
def B (W : Frame k) (n : Fin 4) : Matrix (Fin 3) (Fin 3) k := fun i j => diff (atRow n (W j)) i
theorem symmetric_phys (w : Fin 9 → k) (i j : Fin 4) : phys w i j=phys w j i := by
  rw [phys,entries_eq]
  fin_cases i <;> fin_cases j <;> rfl
end U78
namespace U103
open U100 (sectionVec)
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R] [Pow R ℕ] [OfNat R 1]
def p (g : R) := g^3-g
def a (g : R) := (p g)^2
def d (g : R) := 1+a g
def za (g : R) := -g^5+g^3-g
def zb (g : R) := g^9-g^5+g^3+g
def L (g z : R) := sectionVec (-z-g) 1 g (-g) (p g) 1
def e (g i j l : R) := j-l-(g^3+g)*(i+j+l)
def b (g i j l : R) := p g*i+(g^6-g^4+1)*(j-l)+(g^9+g^7-g^3)*(i+j+l)
def n (g y : R) := (g^6+g^2+1)*y+g^6-g^4+1
def m (g y : R) := (g^3+g)*y-p g
def base (r : Bool) (g : R) : Fin 9 → R :=
  if r then ![1,1,1,p g+1,1-p g,1,p g-1,-1-p g,-1]
  else ![-1,-1,-1,1,g,-g,1,g,-g]
def lift (r : Bool) (g s i j l t : R) : Fin 9 → R :=
  fun q => s*base r g q+![i,j,l,t,t,t,t,t,t] q
def Y (r : Bool) (g i j l t : R) := lift r g 1 i j l t
def W (r : Bool) (g y t : R) :=
  lift r g (a g) (n g y) (n g y-y-m g y) (n g y-y+m g y) t
def T (r : Bool) (g y : R) :=
  -d g*y^2 + if r then (g^12-g^10+g^6-g^2+1)*y+g^10-g^9-g^4+g^3-1
             else (-g^12+g^10+g^6-g^4+1)*y-g^12+g^10-g^8+g^4-1
def weights (r : Bool) (x y : R) : R × R × R :=
  if r then
    let P := -x^4*y^3+x*y^6+x^3*y^3+x^2*y^4-x*y^5+y^6+x^4*y-x^2*y^3+x*y^4+y^5+
      x^4-x^3*y+x^3-x*y^2-y^3-x*y+y^2-x-y
    let Q := x^4*y^3-x^3*y^4+x^6+x^5*y+x^2*y^4-x^4*y+x*y^4+x^2*y^2-y^4+x*y-y^2
    (-P,Q,-x^3*y+x*y^3-y^4+y^3+x^2-y^2+1)
  else
    let v := y-1
    let P := -x^2*v^3+x^2*v^2-v^4+x*v^2+v^3+x^2-x*v-1
    let Q := -x^2*v^4-x*v^5-v^5-x^3*v-x*v^3+v^4+v^3-x-1
    (x^3*P,-x^3*Q,x^3*(v^3+x*v-v^2))
def last (J : Fin 3 → (Fin 9 → R) → R) (r : Bool) (g y : R) :=
  let v := W r g y (T r g y)
  let w := weights r (a g) y
  p g*d g*(w.1*J 1 v+w.2.2*J 2 v)+w.2.1*(J 2 (fun q => L g (zb g) q+v q)-J 2 v)
end U103
namespace U102
open Matrix U184 U103
open U107 (K tail)
open U100 (sectionVec)
open U67 (entries_eq symmetric)
variable {k : Type*} [Field k] [CharP k 3]
def infinity (t : k) : Fin 9 → k := ![0,0,0,t,t+1,t-1,t,t+1,t-1]
def det (w : Fin 9 → k) := (K (tail (phys w))).det
theorem atL (g z : k) :
    tail (phys (L g z))=
      ![-g^3-g+z,g^4+g^3-g^2+z,-g^4+g^3+g^2+z,
        -g^4+g^3+g^2+g+z-1,g^4+g^3-g^2+g+z+1,-g^3+z] := by
  funext i; fin_cases i <;> apply sub_eq_zero.mp <;>
    simp [tail,phys,entries_eq,symmetric,L,sectionVec,p] <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 1400000 in
theorem finite (g z : k) : det (L g z)=(z-za g)^3*(z-zb g) := by
  rw [det,atL]
  apply sub_eq_zero.mp
  simp [K,Matrix.det_fin_three,za,zb]
  ring_nf
  reduce_mod_char!
theorem infinite (t : k) : det (infinity t)= -1 := by
  apply sub_eq_zero.mp
  simp [det,K,tail,phys,entries_eq,symmetric,infinity,Matrix.det_fin_three]
  ring_nf
  reduce_mod_char!
theorem roots (g z : k) (h : det (L g z)=0) : z=za g ∨ z=zb g := by
  rw [finite] at h
  exact (mul_eq_zero.mp h).imp (fun e => sub_eq_zero.mp ((pow_eq_zero_iff (n:=3) (by decide)).mp e)) sub_eq_zero.mp
end U102
namespace U105
open Matrix U184 U83
open U107 (diff K tail)
open U103
open U100 (sectionVec)
open U67 (entries_eq symmetric)
open U68.IntegralReduction (combine)
variable {k : Type*} [Field k] [CharP k 3]
theorem isotropic {U : Frame k} (data : ResidualData U) {x y : Fin 9 → k}
    (hx : x∈(imageMap U).range) (hy : y∈(imageMap U).range) (zx : ∀ i,phys x 0 i=0) :
    diff (phys y) ⬝ᵥ (K (tail (phys x)) *ᵥ diff (phys y))=0 := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨w,hw⟩ := hy
  change mix U v=x at hv
  change mix U w=y at hw
  subst x; subst y
  apply U107.zero _ _ (U78.symmetric_phys _) (U78.symmetric_phys _) zx
  intro s
  let c := -phys (mix U w) 0 0
  refine Eq.trans ?_ (U107.homogeneous data (w+s • v) c)
  congr 1
  ext i j
  simp [c,phys_mix,combine,smul_eq_mul,Fin.sum_univ_three]
  ring
theorem zeroL (g z : k) (i : Fin 4) : phys (L g z) 0 i=0 := by
  fin_cases i <;> simp [phys,entries_eq,symmetric,L,sectionVec,p] <;> ring_nf <;> reduce_mod_char!
private theorem spoke (r : Bool) (g i j l t : k) :
    diff (phys (Y r g i j l t))=![j+l,i+l,i+j] := by
  funext q
  cases r <;> fin_cases q <;> apply sub_eq_zero.mp <;>
    simp [diff,phys,entries_eq,symmetric,Y,lift,base,p] <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 1300000 in
theorem mixed {U : Frame k} (data : ResidualData U) (r : Bool) (g i j l t : k)
    (hx : L g (zb g)∈(imageMap U).range) (hy : Y r g i j l t∈(imageMap U).range) :
    d g*e g i j l*b g i j l=0 := by
  have z := isotropic data hx hy (zeroL _ _)
  rw [spoke,U102.atL] at z
  refine Eq.trans ?_ z
  apply sub_eq_zero.mp
  simp [K,mulVec,dotProduct,Fin.sum_univ_three,zb,d,a,p,e,b]
  ring_nf
  reduce_mod_char!
end U105
namespace U79
variable {R : Type*} [Mul R] [Add R] [Sub R] [Neg R] [OfNat R 1]
def plus (p q : Fin 9 → R) := fun j => p j+q j
def minus (p q : Fin 9 → R) := fun j => p j-q j
variable (J : Fin 3 → (Fin 9 → R) → R)
def ec (p q : Fin 9 → R) := -J 1 (plus p q)-J 1 (minus p q)-J 1 p
def ef (p q : Fin 9 → R) := -J 2 (plus p q)-J 2 (minus p q)-J 2 p-J 2 q
def odd (p q : Fin 9 → R) := J 2 (minus p q)-J 2 (plus p q)
end U79
namespace U106
open U103
open U79 (ec plus minus)
open U100 (sectionVec)
open U184 (jet)
open U77 (cube form blockValue)
open U67 (primitive4 h4)
variable {k : Type*} [Field k] [CharP k 3]
private theorem compact (w : Fin 9 → k) : jet 1 w=
    cube (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := by
  apply sub_eq_zero.mp
  simp [jet,U67.jet3,cube]
  grind only
private def polar9 (P Q : Fin 9 → k) :=
  let a:=Q 0; let b:=Q 1; let c:=Q 2
  let x:=Q 3; let y:=Q 4; let z:=Q 5
  let u:=Q 6; let v:=Q 7; let w:=Q 8
  let S:=x+y+z; let H:=a*u+b*v+c*w
  P 0*((b-v)*(c-w)-b*c-x*(a+u)+S*u)+
  P 1*((a-u)*(c-w)-a*c-y*(b+v)+S*v)+
  P 2*((a-u)*(b-v)-a*b-z*(c+w)+S*w)+
  P 3*(y*z+(a+u)^2+H)+P 4*(x*z+(b+v)^2+H)+P 5*(x*y+(c+w)^2+H)+
  P 6*(S*a-x*(a+u)-(b-v)*(c-w))+
  P 7*(S*b-y*(b+v)-(a-u)*(c-w))+
  P 8*(S*c-z*(c+w)-(a-u)*(b-v))
set_option maxHeartbeats 1800000 in
private theorem readPolar (P Q : Fin 9 → k) : ec jet P Q=polar9 P Q := by
  simp only [ec,compact,cube,plus,minus,polar9]
  grobner
set_option maxHeartbeats 1500000 in
private theorem along (r : Bool) (g z i j l t : k) :
    ec jet (Y r g i j l t) (L g z)=d g+(z-za g)*e g i j l := by
  rw [readPolar]
  cases r <;> simp [polar9,Y,lift,base,L,sectionVec,za,e,d,a,p] <;> grobner
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
theorem alpha (r : Bool) (g i j l t : k) :
    ec jet (Y r g i j l t) (L g (za g))=d g := by
  rw [along,sub_self,zero_mul,add_zero]
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1500000 in
theorem beta (r : Bool) (g i j l t : k) :
    ec jet (Y r g i j l t) (L g (zb g))=d g*(1+p g*e g i j l) := by
  rw [along]
  unfold za zb d a p
  grobner
private theorem fourth (w : Fin 9 → k) : jet 2 w=
    form (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) := rfl
set_option maxRecDepth 18000 in
set_option maxHeartbeats 2100000 in
theorem solveT (r : Bool) (g y t : k) :
    ec jet (L g (zb g)) (W r g y (a g*t))= -p g*(a g*t-T r g y) := by
  rw [readPolar]
  cases r <;> simp [polar9,L,sectionVec,zb,W,T,lift,base,n,m,d,a,p] <;> grobner
variable {R : Type*} [Add R] [Sub R] [Mul R] [Neg R]
def quad (x y z a b c h v u : R) :=
  let s:=x+y+z; let m:=y-z; let l:=b+c-u
  x*(x*(a+b+c-h-v-u)+s*(h+v+l)-m*(c-b+v-h))+s*(s*l+m*(c-b))+m*m*(b+c+u)
def row (x y z a b c h v u : R) :=
  x*(a+b+c-h-v-u)-(x+y+z)*(h+v+b+c-u)+(y-z)*(v-h-b+c)
def core (j : Fin 3) (e X Y Z t b c h v u : R) :=
  let a:=b*c+u*u; let d:=v*v; let g:=h*h
  let r:=h*c+v*u; let k:=v*b+h*u; let j0:=h*v
  let S:=b+c-h-v-u; let H:=a+d+g-r-k-j0
  let U:=b*d+c*g-h*v*u+t*(H-t*S)
  let B:=quad X Y Z (b+c-u) (c-v) (b-h) (h+c+v+u) (v+b+h+u) (u+h+v)
  let V:=(X+Y+Z)*(X+Y+Z)
  if j=1 then U+e*(H+t*S)-row X Y Z a d g r k j0+B+
    t*(V-row X Y Z (b+c-u) (c-v) (b-h) (h+c+v+u) (v+b+h+u) (u+h+v))
  else -(e*U+quad X Y Z a d g r k j0+t*(B-t*V))
def center (j : Fin 3) (i m n x y z o f w : R) :=
  let p:=x-o; let q:=y-f; let s:=z-w; let l:=x+y+z
  let e:=p+q+s-i-m-n
  let X:= -l-i-p; let Y:= -l-m-q; let Z:= -l-n-s
  let t:=e-(m+f)-(n+w)
  let b:=m+f-(i+o); let c:=n+w-(i+o)
  let h:=e-s+c; let v:=e-q+b; let u:=e-p
  core j e X Y Z t b c h v u
set_option maxHeartbeats 1100000 in
private theorem shift (e X Y Z t b c h v u : k) :
    core 2 e X Y Z t b c h v u=blockValue e X Y Z t (h+t) (v+t) (b+t) (u+t) (c+t) := by
  simp [core,quad,blockValue]
  grind only
private theorem quartic (i m n x y z o f w : k) :
    center 2 i m n x y z o f w=form i m n x y z o f w := by
  simp only [center,shift,form]
  congr 1 <;> grind only
private def fv0 (a y : k) := -y^4+y^3+(-1+a+a*a)*y*y+a*a*(y+1)
private def bv0 (a y : k) := y^4+(a+1)*(y^3+y^2+1)
private def cv0 (a y : k) := (1+a)*y^6+(1+a-a*a)*y^5+(1-a*a+a^3)*y^4+(1-a+a*a-a^3)*y^3+(-1+a^3)*y*y+(-a+a*a+a^3)*y-a*a+a^3
private theorem weight0 (p a y : k) :
    let d:=1+a
    let w:=weights false a y
    p*d*(w.1*(d*fv0 a y)+w.2.2*(d*cv0 a y))+w.2.1*((d*cv0 a y)+(-p*d^2*bv0 a y)-(d*cv0 a y))=p*a^4*d^4 := by
  simp [weights,fv0,bv0,cv0]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value00 (g y : k) : jet 1 (W false g y (T false g y))=((d g)*fv0 (a g) y) := by
  simp [compact,cube,W,T,lift,base,n,m,d,a,p,fv0,bv0,cv0]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value01 (g y : k) : jet 2 (W false g y (T false g y))=(d g)*cv0 (a g) y := by
  rw [fourth,← quartic]
  simp [center,core,quad,W,T,lift,base,n,m,d,a,p,fv0,bv0,cv0]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value02 (g y : k) : jet 2 (fun q => L g (zb g) q+W false g y (T false g y) q)=(d g)*cv0 (a g) y+(-(p g)*(d g)^2*bv0 (a g) y) := by
  rw [fourth,← quartic]
  simp [center,core,quad,L,sectionVec,zb,W,T,lift,base,n,m,d,a,p,fv0,bv0,cv0]
  grind only
private def fv1 (a y : k) := -a^3*y^2+a*y^4+a^4+a^2*y^2-a*y^3+y^4-a^3-a^2*y+a*y^2-y^3-a^2+y^2
private def bv1 (a y : k) := a^2*y^3-a*y^4-y^4-a^2*y-y^3-a^2-y^2+a-1
private def cv1 (a y : k) := a^4*y^4+a^3*y^5+a^2*y^6+a^2*y^5-a*y^6+a^4*y^2+a^2*y^4+a*y^5+y^6+a^4*y-a^3*y^2+y^5-a^2*y^2+y^4-a^3+a^2*y-a*y^2+y^3+a*y-y^2
private theorem weight1 (p a y : k) :
    let d:=1+a
    let w:=weights true a y
    p*d*(w.1*(-fv1 a y)+w.2.2*(cv1 a y))+w.2.1*((cv1 a y)+(p*d*bv1 a y)-(cv1 a y))=p*a^4*d^4 := by
  simp [weights,fv1,bv1,cv1]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value10 (g y : k) : jet 1 (W true g y (T true g y))=(-fv1 (a g) y) := by
  simp [compact,cube,W,T,lift,base,n,m,d,a,p,fv1,bv1,cv1]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value11 (g y : k) : jet 2 (W true g y (T true g y))=cv1 (a g) y := by
  rw [fourth,← quartic]
  simp [center,core,quad,W,T,lift,base,n,m,d,a,p,fv1,bv1,cv1]
  grind only
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
private theorem value12 (g y : k) : jet 2 (fun q => L g (zb g) q+W true g y (T true g y) q)=cv1 (a g) y+((p g)*(d g)*bv1 (a g) y) := by
  rw [fourth,← quartic]
  simp [center,core,quad,L,sectionVec,zb,W,T,lift,base,n,m,d,a,p,fv1,bv1,cv1]
  grind only
theorem unit (r : Bool) (g y : k) : last jet r g y=p g*(a g)^4*(d g)^4 := by
  cases r
  · simp only [last,value00,value01,value02]
    exact weight0 (p g) (a g) y
  · simp only [last,value10,value11,value12]
    exact weight1 (p g) (a g) y
end U106
namespace U80
open U79
open U184 (jet)
variable {k : Type*} [Field k] [CharP k 3]
structure Laws (P : Submodule k (Fin 9 → k)) : Prop where
  vanish : ∀ w∈P,∀ i,jet i w=0
variable {P : Submodule k (Fin 9 → k)}
theorem Laws.tests (h : Laws P) {p q : Fin 9 → k} (hp : p∈P) (hq : q∈P) :
    ec jet p q=0 ∧ ef jet p q=0 ∧ odd jet p q=0 := by
  have a := h.vanish _ (P.add_mem hp hq)
  have b := h.vanish _ (P.sub_mem hp hq)
  change ∀ i,jet i (plus p q)=0 at a
  change ∀ i,jet i (minus p q)=0 at b
  simp [ec,ef,odd,a,b,h.vanish _ hp,h.vanish _ hq]
end U80
namespace U104
open U103 U106
open U80 (Laws)
open U79 (ec ef odd)
open U184 (jet)
variable {k : Type*} [Field k] [CharP k 3]
private theorem recover (g i j l : k) (np : p g≠0) (he : 1+p g*e g i j l=0)
    (hb : b g i j l=0) :
    let y := a g*(i+j+l)
    a g*i=n g y ∧ a g*j=n g y-y-m g y ∧ a g*l=n g y-y+m g y := by
  let y := a g*(i+j+l)
  have diff : a g*j-a g*l=m g y := by
    dsimp [y,m,a]
    unfold e at he
    linear_combination p g*he
  have eq : p g*n g y+(g^6-g^4+1)*m g y+(g^9+g^7-g^3)*y=0 := by
    unfold n m p
    ring_nf
    reduce_mod_char!
  have first : a g*i=n g y := by
    apply mul_left_cancel₀ np
    unfold b at hb
    dsimp only [y] at diff eq ⊢
    linear_combination a g*hb-(g^6-g^4+1)*diff-eq
  have sum : a g*i+a g*j+a g*l=y := by dsimp [y]; ring
  refine ⟨first,?_,?_⟩
  · change a g*j=n g y-y-m g y
    linear_combination (norm := ring_nf <;> reduce_mod_char!) first-sum-diff
  · change a g*l=n g y-y+m g y
    linear_combination (norm := ring_nf <;> reduce_mod_char!) first-sum+diff
open U184 (Frame ResidualData)
open U83 (imageMap)
theorem force {U : Frame k} (data : ResidualData U)
    (r : Bool) (g z i j l t : k) (hz : z=za g ∨ z=zb g)
    (hx : L g z∈(imageMap U).range) (hy : Y r g i j l t∈(imageMap U).range) : d g=0 := by
  let P := (imageMap U).range
  have law : Laws P := ⟨by rintro w ⟨x,rfl⟩ q; exact data.equations x q⟩
  obtain ⟨c,f,_⟩ := law.tests hy hx
  rcases hz with rfl|rfl
  · rw [alpha] at c
    exact c
  by_contra nd
  have mix := U105.mixed data r g i j l t hx hy
  rw [beta] at c
  have he := (mul_eq_zero.mp c).resolve_left nd
  have np : p g≠0 := by intro z; simp [z] at he
  have ne : e g i j l≠0 := by intro z; simp [z] at he
  have hb := (mul_eq_zero.mp mix).resolve_left (mul_ne_zero nd ne)
  let y := a g*(i+j+l)
  have hw : W r g y (a g*t)∈P := by
    obtain ⟨h1,h2,h3⟩ := recover g i j l np he hb
    have eq : a g • Y r g i j l t=W r g y (a g*t) := by
      change a g*i=n g y at h1
      change a g*j=n g y-y-m g y at h2
      change a g*l=n g y-y+m g y at h3
      unfold W
      rw [← h2,← h3,← h1]
      funext q; fin_cases q <;> simp [Y,lift,smul_eq_mul] <;> ring
    rw [← eq]
    exact P.smul_mem _ hy
  have ct := (law.tests hx hw).1
  rw [solveT] at ct
  have ht := sub_eq_zero.mp ((mul_eq_zero.mp ct).resolve_left (neg_ne_zero.mpr np))
  rw [ht] at hw
  have cert := U106.unit r g y
  have plus : (fun q => L g (zb g) q+W r g y (T r g y) q)∈P := P.add_mem hx hw
  simp only [last,law.vanish _ hw,law.vanish _ plus,sub_self,mul_zero,add_zero] at cert
  exact mul_ne_zero (mul_ne_zero np (pow_ne_zero 4 (pow_ne_zero 2 np))) (pow_ne_zero 4 nd) cert.symm
end U104
namespace U101
open U103
open U102 (det roots)
open U184 (Frame ResidualData)
open U83 (imageMap)
variable {k : Type*} [Field k] [CharP k 3]
theorem cases_of_det {U : Frame k} (data : ResidualData U)
    (r : Bool) (g z i j l t : k) (hz : det (L g z)=0)
    (hx : L g z∈(imageMap U).range) (hy : Y r g i j l t∈(imageMap U).range) :
    d g=0 ∧ z=za g ∧
      ((g^2= -1 ∧ g≠0 ∧ p g=g ∧ z=0) ∨ g^2+g-1=0 ∨ g^2-g-1=0) := by
  have rz := roots g z hz
  have h := U104.force data r g z i j l t rz hx hy
  have eq : zb g=za g := by
    unfold d a p at h
    unfold za zb
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (g^3-g)*h
  have a0 : z=za g := rz.elim id (fun w => w.trans eq)
  refine ⟨h,a0,?_⟩
  have f : (g^2+1)*((g^2+g-1)*(g^2-g-1))=0 := by
    unfold d a p at h
    linear_combination (norm := ring_nf <;> reduce_mod_char!) h
  rcases mul_eq_zero.mp f with e|e
  · refine Or.inl ⟨eq_neg_of_add_eq_zero_left e,by intro w; simp [w] at e,?_,?_⟩
    · unfold p
      linear_combination (norm := ring_nf <;> reduce_mod_char!) g*e
    · rw [a0,za]
      linear_combination (norm := ring_nf <;> reduce_mod_char!) (-g^3-g)*e
  · exact Or.inr (mul_eq_zero.mp e)
end U101
namespace U57
open Matrix U184 U83
open U103
open U100 (sectionVec)
open U102 (det)
variable {k : Type*} [Field k] [CharP k 3]
def constantBlock (w : Fin 9 → k) :=
  w 3=w 8 ∧ w 4=w 8 ∧ w 5=w 8 ∧ w 6=w 8 ∧ w 7=w 8
private theorem pick (W : Frame k) :
    ∃ x≠0,let w:=mix W x
          w 3-w 6=w 5-w 8 ∧ w 4-w 7=w 5-w 8 := by
  let A : Matrix (Fin 3) (Fin 3) k := fun i j =>
    ![W j 3-W j 6-(W j 5-W j 8),W j 4-W j 7-(W j 5-W j 8),0] i
  obtain ⟨x,nx,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (show A.det=0 by rw [Matrix.det_fin_three]; simp [A])
  have a:=congrFun e 0
  have b:=congrFun e 1
  simp [A,mulVec,dotProduct,Fin.sum_univ_three] at a b
  refine ⟨x,nx,?_,?_⟩
  · unfold mix; linear_combination a
  · unfold mix; linear_combination b
private theorem solve (w : Fin 9 → k) (g z : k) (a : w 3-w 6=w 5-w 8) (b : w 4-w 7=w 5-w 8)
    (q : jet 0 w=0) (l : jet 0 (L g z)=0) (m : jet 0 (w+L g z)=0) :
    let A:=w 6+w 7-2*w 8
    let B:=w 8-w 5
    A*B=0 ∧ w 7-w 8= -p g*B-g*A := by
  have u : w 3=w 6+(w 5-w 8) := by linear_combination a
  have v : w 4=w 7+(w 5-w 8) := by linear_combination b
  simp [jet,L,sectionVec,u,v,U67.jet2] at q l m
  dsimp
  constructor
  · linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char!) q
  · linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char!) m-q-l
set_option maxHeartbeats 900000 in
private theorem produce {P : Submodule k (Fin 9 → k)} (w : Fin 9 → k) (hw : w∈P)
    (g : k) (a : w 3-w 6=w 5-w 8) (b : w 4-w 7=w 5-w 8)
    (nc : ¬constantBlock w)
    (h : let A:=w 6+w 7-2*w 8
         let B:=w 8-w 5
         A*B=0 ∧ w 7-w 8= -p g*B-g*A) :
    ∃ r i j l t,Y r g i j l t∈P := by
  let A:=w 6+w 7-2*w 8
  let B:=w 8-w 5
  have t : ¬(A=0 ∧ B=0) := by
    rintro ⟨u,v⟩
    have e:=h.2
    change w 7-w 8= -p g*B-g*A at e
    rw [u,v] at e
    unfold A at u
    unfold B at v
    exact nc ⟨by linear_combination a-v+u-e,by linear_combination b-v+e,by linear_combination -v,
      by linear_combination u-e,by linear_combination e⟩
  have repr : ∃ (r : Bool) (s f : k),s≠0 ∧
      ∀ n : Fin 6,w (![3,4,5,6,7,8] n) = s*base r g (![3,4,5,6,7,8] n)+f := by
    have e:=h.2
    change w 7-w 8= -p g*B-g*A at e
    rcases mul_eq_zero.mp h.1 with u|v
    · change A=0 at u
      refine ⟨true,B,w 8+B,fun v => t ⟨u,v⟩,?_⟩
      rw [u] at e
      unfold A at u
      unfold B at e ⊢
      intro n; fin_cases n <;> simp [base] <;> grobner
    · change B=0 at v
      refine ⟨false,A,w 8+g*A,fun u => t ⟨u,v⟩,?_⟩
      rw [v] at e
      unfold B at v
      unfold A at e ⊢
      intro n; fin_cases n <;> simp [base] <;> grobner
  obtain ⟨r,s,f,ns,lo⟩ := repr
  let v := s⁻¹ • w
  have low (n : Fin 6) : v (![3,4,5,6,7,8] n)=base r g (![3,4,5,6,7,8] n)+s⁻¹*f := by
    simp only [v,Pi.smul_apply,smul_eq_mul,lo]
    field_simp
  let m := fun i => v i-base r g i
  refine ⟨r,m 0,m 1,m 2,s⁻¹*f,?_⟩
  have eq : Y r g (m 0) (m 1) (m 2) (s⁻¹*f)=v := by
    funext n
    fin_cases n
    · simp [Y,lift,m]
    · simp [Y,lift,m]
    · simp [Y,lift,m]
    all_goals simp only [Y,lift,one_mul]
    all_goals first | exact (low 0).symm | exact (low 1).symm | exact (low 2).symm |
      exact (low 3).symm | exact (low 4).symm | exact (low 5).symm
  rw [eq]
  exact P.smul_mem _ hw
theorem force {W : Frame k} (data : ResidualData W) (nc : ∀ x,x≠0 → ¬constantBlock (mix W x))
    (g z : k) (hz : U102.det (L g z)=0) (hx : L g z∈(imageMap W).range) : d g=0 := by
  obtain ⟨x,nx,a,b⟩ := pick W
  have law : U80.Laws (imageMap W).range := by
    constructor
    rintro _ ⟨v,rfl⟩
    exact data.equations v
  have mem : mix W x∈(imageMap W).range := ⟨_,rfl⟩
  have s := solve _ g z a b (data.equations x 0) (law.vanish _ hx 0)
    (law.vanish _ ((imageMap W).range.add_mem mem hx) 0)
  obtain ⟨r,i,j,l,t,hy⟩ := produce _ mem g a b (nc x nx) s
  exact (U101.cases_of_det data r g z i j l t hz hx hy).1
end U57
namespace U52
open Matrix U184 U83
open U187 (head block zero_row)
open U191 (signs)
open U103 (L p d a)
open U100 (sectionVec)
open U102 (infinity)
open U57 (constantBlock)
variable {k : Type*} [Field k] [CharP k 3]
def raw (t x y u v : k) : Fin 9 → k :=
  ![x+y-u,x+y-u-v,x+y-u+v,-t-u,-(t+x)-(u+v),-(t+y)-(u-v),u-t,u+v-(t+x),u-v-(t+y)]
def row (t u v r : k) := raw t (r*(u-v)) (-(r*(u+v))) u v
set_option maxHeartbeats 1300000 in
theorem read (w : Fin 9 → k) (h : ∀ j,phys w 0 j=0) :
    ∃ t x y u v,w=raw t x y u v := by
  obtain ⟨a,q⟩ := zero_row w 0 h
  have l:=congrFun a 0; have m:=congrFun a 1; have n:=congrFun a 2
  simp [block,head,signs,mulVec,dotProduct,Fin.sum_univ_three] at q l m n
  refine ⟨w 3+w 6,w 4+w 7-(w 3+w 6),w 5+w 8-(w 3+w 6),w 3-w 6,w 4-w 7-(w 3-w 6),?_⟩
  funext j
  fin_cases j <;> simp [raw,l,m,n] <;> grobner
set_option maxHeartbeats 1300000 in
theorem quad (t x y u v : k) : jet 0 (raw t x y u v)=u*(x+y)+v*(x-y) := by
  simp [jet,U67.jet2,raw]
  grobner
set_option maxHeartbeats 1300000 in
theorem cubic (t u v r : k) :
    jet 1 (row t u v r)=(1+r^2)*(u^3-u*v^2-r*v^3) := by
  simp [jet,U67.jet3,row,raw]
  grobner
set_option maxHeartbeats 1300000 in
theorem nullC (t x y : k) : jet 1 (raw t x y 0 0)= -(x+y)^3 := by
  simp [jet,U67.jet3,raw]
  grobner
set_option maxHeartbeats 1300000 in
theorem parametrise (x y u v : k) (h : u*(x+y)+v*(x-y)=0) (nz : u≠0 ∨ v≠0) :
    ∃ r,x=r*(u-v) ∧ y= -(r*(u+v)) := by
  rcases nz with n|n
  · refine ⟨(y-x)/u,?_,?_⟩ <;> field_simp
    all_goals linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char!) -h
  · refine ⟨(x+y)/v,?_,?_⟩ <;> field_simp
    · linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char!) -h
    · linear_combination (norm := ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char!) h
set_option maxHeartbeats 1300000 in
theorem atInfinity (t x y : k) (h : jet 1 (raw t x y 0 0)=0) (n : ¬constantBlock (raw t x y 0 0)) :
    ∃ c : k,U102.det (c • raw t x y 0 0)≠0 := by
  rw [nullC] at h
  have e := (pow_eq_zero_iff (n:=3) (by decide)).mp (neg_eq_zero.mp h)
  have f : y= -x := by linear_combination e
  subst y
  have nx : x≠0 := by intro z; apply n; simp [constantBlock,raw,z]
  have g : (-x⁻¹) • raw t x (-x) 0 0=infinity (t/x) := by
    funext j; fin_cases j <;> simp [raw,infinity,smul_eq_mul] <;> field_simp <;> ring
  exact ⟨-x⁻¹,by rw [g,U102.infinite]; simp⟩
set_option maxHeartbeats 1300000 in
theorem scaled (t u v r : k) (nv : v≠0) (e : u^3-u*v^2-r*v^3=0) :
    r=p (u/v) ∧ (-v⁻¹) • row t u v r=L (u/v) (t/v-(u/v)^3) := by
  have f : r=p (u/v) := by
    unfold p
    field_simp
    linear_combination -e
  refine ⟨f,?_⟩
  rw [f]
  funext j; fin_cases j <;> apply sub_eq_zero.mp <;>
    simp [row,raw,L,p,sectionVec,smul_eq_mul] <;> field_simp <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 1300000 in
theorem fixed {W : Frame k} (data : ResidualData W) (nc : ∀ x,x≠0 → ¬constantBlock (mix W x))
    (x : Fin 3 → k) (nx : x≠0) (h : ∀ j,phys (mix W x) 0 j=0)
    (sing : ∀ c : k,U102.det (c • mix W x)=0) :
    ∃ t u v r : k,r^2= -1 ∧ mix W x=row t u v r := by
  obtain ⟨t,i,j,u,v,eq⟩ := read _ h
  have q := data.equations x 0
  have b := data.equations x 1
  rw [eq,quad] at q
  rw [eq] at b
  have nz : u≠0 ∨ v≠0 := by
    by_contra! z
    obtain ⟨rfl,rfl⟩ := z
    obtain ⟨c,n⟩ := atInfinity t i j b (eq ▸ nc x nx)
    exact n (eq ▸ sing c)
  obtain ⟨r,rfl,rfl⟩ := parametrise i j u v q nz
  change jet 1 (row t u v r)=0 at b
  change mix W x=row t u v r at eq
  rw [cubic] at b
  refine ⟨t,u,v,r,?_,eq⟩
  by_contra bad
  have ne : 1+r^2≠0 := fun z => bad (by linear_combination z)
  have e := (mul_eq_zero.mp b).resolve_left ne
  have nv : v≠0 := by
    intro z
    simp [z] at e
    exact nz.elim (fun n => n e) (fun n => n z)
  obtain ⟨p0,m⟩ := scaled t u v r nv e
  have a0 : L (u/v) (t/v-(u/v)^3)∈(imageMap W).range := by
    rw [← m,← eq]
    exact (imageMap W).range.smul_mem _ ⟨x,rfl⟩
  have s := U57.force data nc _ _ (by rw [← m,← eq]; exact sing _) a0
  exact ne (by rw [p0]; exact s)
end U52
namespace U62
open U78 (atRow cofactor B symmetric_phys)
open U83 (imageMap)
open U57 (constantBlock)
open U183 (mark)
open U115 (flag)
open Matrix U184 U107
open U191 (permutation)
open U68.IntegralReduction (combine)
open U67 (entries_eq symmetric)
variable {k : Type*} [Field k] [CharP k 3]
private theorem first (n : Fin 4) : permutation n 0=n := by fin_cases n <;> rfl
private theorem read (W : Frame k) (n : Fin 4) (x : Fin 3 → k) :
    B W n *ᵥ x=diff (atRow n (mix W x)) := by
  funext i
  simp [B,atRow,diff,phys_mix,combine,mulVec,dotProduct,Fin.sum_univ_three]
  ring
private theorem small {W : Frame k} (d : ResidualData W) (n : Fin 4) (x : Fin 3 → k)
    (zx : rowFrame W n *ᵥ x=0) (nz : (cofactor n (mix W x)).det≠0) :
    2 ≤ Module.finrank k (B W n).mulVecLin.ker := by
  apply U76.small _ _ (sym _) nz
  intro y
  rw [read]
  apply U107.zero (atRow n (mix W x)) _ (fun _ _ => symmetric_phys _ _ _)
    (fun _ _ => symmetric_phys _ _ _)
  · intro i
    simp only [atRow,Matrix.submatrix_apply,first]
    exact U187.witness n zx _
  · intro s
    let π := permutation n
    let c := -(atRow n (mix W y)) 0 0
    let A := Matrix.of fun i j => c+phys (mix W (y+s • x)) i j
    have h : A.permanent=0 := homogeneous d _ _
    have e : (Matrix.of fun i j => c+(atRow n (mix W y) i j+s*atRow n (mix W x) i j)) =
        (A.submatrix π id).submatrix id π := by
      ext i j
      simp [A,π,atRow,phys_mix,combine,smul_eq_mul,Fin.sum_univ_three]
      ring
    exact (congrArg Matrix.permanent e).trans (by
      rw [Matrix.permanent_permute_rows,Matrix.permanent_permute_cols,h])
private theorem constant (W : Frame k) (n : Fin 4) (z : Fin 3 → k) (h : B W n *ᵥ z=0) (i : Fin 4) :
    phys (mix W z) n i=phys (mix W z) n n := by
  rw [read] at h
  obtain ⟨j,rfl⟩ := (permutation n).surjective i
  refine Fin.cases (by rw [first]) (fun p => ?_) j
  have e := congrFun h p
  simpa only [diff,atRow,Matrix.submatrix_apply,first,Pi.zero_apply,sub_eq_zero] using e
theorem inverse (w : Fin 9 → k) : coordinates (phys w)=w := by
  let H := (U67.hadamard : Matrix (Fin 4) (Fin 4) k)
  have ht : Hᵀ=H := U184.Ht
  have hh : H*H=1 := by
    have four : (4:k)=1 := by linear_combination CharP.cast_eq_zero k 3
    exact (U184.HH (R:=k)).trans (by rw [four,one_smul])
  let D := U67.block (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
  have h : transform (phys w)=D := by
    change H*(H*D*Hᵀ)*H=D
    rw [ht,← Matrix.mul_assoc H (H*D),← Matrix.mul_assoc H H,hh,one_mul,Matrix.mul_assoc,hh,mul_one]
  simp only [coordinates,h]
  funext i; fin_cases i <;> rfl
def node (j : Fin 3) (a b f : k) : Fin 9 → k :=
  let p:=f+a+2*b; let q:=f-a; let d:=f+a-2*b
  ![![p,q,q,p,d,d,d,q,q],![q,p,q,d,p,d,q,d,q],![q,q,p,d,d,p,q,q,d]] j
def unit (j : Fin 3) (b : k) := node j 1 b (-b^2)
def edge (j : Fin 3) (a b f c : k) :=
  ![symmetric (c+f) (c+b) c c (c+a) c c c c c,
    symmetric (c+f) c (c+b) c c c c (c+a) c c,
    symmetric (c+f) c c (c+b) c c c c c (c+a)] j
set_option maxHeartbeats 1600000 in
private theorem read_edge (j : Fin 3) (a b f c : k) :
    coordinates (edge j a b f c)=node j a b f := by
  fin_cases j <;> apply funext <;>
    simp [everyNine,coordinates,transform,U67.hadamard,symmetric,edge,node,
      Matrix.mul_apply,Fin.sum_univ_four] <;> and_intros <;> grobner
set_option maxHeartbeats 1600000 in
private theorem extract (w : Fin 9 → k) (j : Fin 3) (c : k)
    (h : ∀ n : Fin 3,n≠j → ∀ i,phys w n.succ i=c) : ∃ a b f,w=node j a b f := by
  let M:=phys w
  let a:=M j.succ j.succ-c
  let b:=M 0 j.succ-c
  let f:=M 0 0-c
  have sy (i n) : M n i=M i n := symmetric_phys _ _ _
  have p (i : Fin 3) (ne : i≠j) (l : Fin 4) : M i.succ l=c := h _ ne l
  have q (i : Fin 3) (ne : i≠j) (l : Fin 4) : M l i.succ=c := (sy _ _).trans (p _ ne _)
  have e : M=edge j a b f c := by
    refine Matrix.ext ?_
    fin_cases j
    · have x:=p 1 (by decide); have y:=p 2 (by decide)
      have t:=q 1 (by decide); have u:=q 2 (by decide)
      change ∀ l,M 2 l=c at x
      change ∀ l,M 3 l=c at y
      change ∀ l,M l 2=c at t
      change ∀ l,M l 3=c at u
      simp [everyFour,a,b,f,edge,symmetric,x,y,t,u,sy 0 1]
    · have x:=p 0 (by decide); have y:=p 2 (by decide)
      have t:=q 0 (by decide); have u:=q 2 (by decide)
      change ∀ l,M 1 l=c at x
      change ∀ l,M 3 l=c at y
      change ∀ l,M l 1=c at t
      change ∀ l,M l 3=c at u
      simp [everyFour,a,b,f,edge,symmetric,x,y,t,u,sy 0 2]
    · have x:=p 0 (by decide); have y:=p 1 (by decide)
      have t:=q 0 (by decide); have u:=q 1 (by decide)
      change ∀ l,M 1 l=c at x
      change ∀ l,M 2 l=c at y
      change ∀ l,M l 1=c at t
      change ∀ l,M l 2=c at u
      simp [everyFour,a,b,f,edge,symmetric,x,y,t,u,sy 0 3]
  exact ⟨a,b,f,(inverse w).symm.trans ((congrArg coordinates e).trans (read_edge j a b f c))⟩
set_option maxHeartbeats 1600000 in
private theorem normal {S : Submodule k (Fin 9 → k)} (j : Fin 3) (a b f : k)
    (h : node j a b f∈S) (q : jet 0 (node j a b f)=0) (n : ¬constantBlock (node j a b f)) :
    ∃ t,unit j t∈S := by
  have e : a*f+b^2=0 := by
    fin_cases j <;> simp [jet,U67.jet2,node] at q <;>
      linear_combination (norm := ring_nf <;> reduce_mod_char!) -q
  have na : a≠0 := by
    intro z
    subst a
    have u : b=0 := by simpa using e
    apply n
    fin_cases j <;> simp [constantBlock,node,u]
  have ff : f= -b^2/a := (eq_div_iff na).mpr (by linear_combination e)
  refine ⟨b/a,?_⟩
  have eq : unit j (b/a)=a⁻¹ • node j a b f := by
    rw [ff]
    funext i; fin_cases j <;> fin_cases i <;> simp [unit,node,smul_eq_mul] <;> field_simp <;> ring
  rw [eq]
  exact S.smul_mem _ h
set_option maxHeartbeats 1600000 in
private theorem choose {W : Frame k} (d : ResidualData W) (nc : ∀ x,x≠0 → ¬constantBlock (mix W x))
    (s : ∀ n : Fin 3,2 ≤ Module.finrank k (B W n.succ).mulVecLin.ker)
    (j : Fin 3) : ∃ t,unit j t∈(imageMap W).range := by
  obtain ⟨l,m,r⟩ := (by decide : ∀ j : Fin 3,∃ l m,∀ n,n≠j → n=l ∨ n=m) j
  obtain ⟨x,nx,u,v⟩ := U76.common _ _ (s l) (s m)
  have p:=constant W _ x u
  have q:=constant W _ x v
  have e : phys (mix W x) m.succ m.succ=phys (mix W x) l.succ l.succ := by
    rw [← q l.succ,symmetric_phys _ m.succ l.succ,p]
  obtain ⟨a,b,f,h⟩ := extract (mix W x) j (phys (mix W x) l.succ l.succ) (by
    intro n ne i
    rcases r n ne with rfl|rfl
    · exact p _
    · exact (q _).trans e)
  exact normal j a b f ⟨x,h⟩ (h ▸ d.equations x 0) (h ▸ nc x nx)
def pair (x y : k) := 1-x-y-x^2-x*y-y^2
set_option maxHeartbeats 1600000 in
private theorem quad (i j : Fin 3) (ne : i≠j) (x y : k) :
    jet 0 (unit i x+unit j y)= -pair x y := by
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
    (apply sub_eq_zero.mp
     simp [unit,node,jet,U67.jet2,pair]
     ring_nf
     reduce_mod_char!)
set_option maxHeartbeats 1600000 in
private theorem cubic (x y z : k) :
    jet 1 (unit 0 x+unit 1 y+unit 2 z)=
      1-x-y-z-x^2-y^2-z^2-x*y-x*z-y*z-
      (3-x-y-z-x^2-y^2-z^2)*(pair x y+pair y z+pair x z) := by
  apply sub_eq_zero.mp
  simp [unit,node,jet,U67.jet3,pair]
  ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char! <;> ring
set_option maxHeartbeats 1600000 in
private theorem centre (x y z : k) :
    mark ![unit 0 x,unit 1 y,unit 2 z] 0= -x*y-x*z-y*z := by
  apply sub_eq_zero.mp
  simp [mark,flag,rowFrame,rowOrder,Matrix.det_fin_three,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four,
    phys,entries_eq,symmetric,unit,node]
  ring_nf <;> reduce_mod_char! <;> ring_nf <;> reduce_mod_char! <;> ring
set_option maxHeartbeats 1600000 in
theorem singular [Infinite k] {W : Frame k} (d : ResidualData W)
    (nc : ∀ x,x≠0 → ¬constantBlock (mix W x))
    (rows : ∀ j : Fin 3,∃ x≠0,rowFrame W j.succ *ᵥ x=0) :
    ∃ (j : Fin 3) (x : Fin 3 → k),x≠0 ∧ rowFrame W j.succ *ᵥ x=0 ∧
      ∀ c : k,(cofactor j.succ (c • mix W x)).det=0 := by
  by_contra bad
  have s (j : Fin 3) : 2 ≤ Module.finrank k (B W j.succ).mulVecLin.ker := by
    obtain ⟨x,nx,h⟩ := rows j
    have n : ¬∀ c : k,(cofactor j.succ (c • mix W x)).det=0 := fun e => bad ⟨j,x,nx,h,e⟩
    push_neg at n
    obtain ⟨c,nc⟩ := n
    refine small d j.succ (c • x) (by rw [Matrix.mulVec_smul,h,smul_zero]) ?_
    rw [show mix W (c • x)=c • mix W x from map_smul (imageMap W) c x]
    exact nc
  obtain ⟨x,hx⟩ := choose d nc s 0
  obtain ⟨y,hy⟩ := choose d nc s 1
  obtain ⟨z,hz⟩ := choose d nc s 2
  let S := (imageMap W).range
  have van (w) (h : w∈S) (i) : jet i w=0 := by obtain ⟨t,rfl⟩ := h; exact d.equations t i
  have f := van _ (S.add_mem hx hy) 0
  have g := van _ (S.add_mem hy hz) 0
  have h := van _ (S.add_mem hx hz) 0
  have p := van _ (S.add_mem (S.add_mem hx hy) hz) 1
  have q := U82.marks d _ _ _ hx hy hz 0
  rw [quad 0 1 (by decide),neg_eq_zero] at f
  rw [quad 1 2 (by decide),neg_eq_zero] at g
  rw [quad 0 2 (by decide),neg_eq_zero] at h
  rw [cubic,f,g,h,add_zero,add_zero,mul_zero,sub_zero] at p
  rw [centre] at q
  unfold pair at f g h
  exact one_ne_zero (by linear_combination (norm := ring_nf <;> reduce_mod_char!) p+f+g+h+q : (1:k)=0)
end U62
namespace U99
open Matrix U184
open U191
open U188 (occurs)
variable {k : Type*} [Field k] [CharP k 3]
def labels (s : Fin 3) : Equiv.Perm (Fin 4) :=
  ![1,Equiv.swap 1 2 * Equiv.swap 2 3,Equiv.swap 2 3 * Equiv.swap 1 2] s
def order (s : Fin 3) : Fin 9 → Fin 9 :=
  ![![0,1,2,3,4,5,6,7,8],![1,2,0,4,5,3,7,8,6],![2,0,1,5,3,4,8,6,7]] s
def rot (s : Fin 3) (w : Fin 9 → k) : Fin 9 → k := w ∘ order s
def reverse (s : Fin 3) : Fin 3 := ![0,2,1] s
private theorem undo (s : Fin 3) (w : Fin 9 → k) : rot (reverse s) (rot s w)=w := by
  funext j; fin_cases s <;> fin_cases j <;> rfl
def move (m : Fin 4) (s : Fin 3) (w : Fin 9 → k) := rot s (act m w)
def moved (m : Fin 4) (s : Fin 3) (W : Frame k) : Frame k := fun r => move m s (W r)
def rel (m : Fin 4) (s : Fin 3) := (labels s).trans (permutation m)
theorem order_pair (m n : Fin 4) (ne : m≠n) : ∃ s : Fin 3,rel m s 0=m ∧ rel m s 1=n := by
  exact (by decide : ∀ i j : Fin 4,i≠j → ∃ s : Fin 3,rel i s 0=i ∧ rel i s 1=j) m n ne
set_option maxHeartbeats 1600000 in
private theorem rotate_physical (s : Fin 3) (w : Fin 9 → k) :
    phys (rot s w)=(phys w).submatrix (labels s) (labels s) := by
  fin_cases s <;> refine Matrix.ext ?_ <;>
    simp [everyFour,rot,order,labels,phys,U67.entries_eq,U67.symmetric,
      Equiv.swap_apply_def] <;> and_intros <;> grobner
theorem matrices (m : Fin 4) (s : Fin 3) (w : Fin 9 → k) :
    phys (move m s w)=(phys w).submatrix (rel m s) (rel m s) := by
  rw [move,rotate_physical,← U191.physical]; rfl
theorem mixing (m : Fin 4) (s : Fin 3) (W : Frame k) (x : Fin 3 → k) :
    mix (moved m s W) x=move m s (mix W x) := by
  change rot s (mix (fun r => act m (W r)) x)=rot s (act m (mix W x))
  rw [mix_act]
theorem occurs_move (m : Fin 4) (s : Fin 3) (W : Frame k) : occurs W (moved m s W) := by
  exact ⟨rel m s,fun i => ⟨Pi.single i 1,by rw [identity_mem]; exact (matrices m s _).symm⟩⟩
theorem data [Infinite k] (m : Fin 4) (s : Fin 3) (W : Frame k) (d : ResidualData W) :
    ResidualData (moved m s W) := by
  have core := U189.tests d (occurs_move m s W)
  refine ⟨?_,core.equations,fun i => (U115.det_test _ _).mpr (core.marks i)⟩
  intro x y eq
  rw [mixing,mixing] at eq
  have q := congrArg (rot (reverse s)) eq
  simp only [move,undo] at q
  exact d.independent (by simpa only [square] using congrArg (act m) q)
theorem zero_row (m : Fin 4) (s : Fin 3) (W : Frame k) (n : Fin 4) (x : Fin 3 → k)
    (z : rowFrame W (rel m s n) *ᵥ x=0) : rowFrame (moved m s W) n *ᵥ x=0 := by
  have orig := U187.witness _ z
  funext j
  have read : (rowFrame (moved m s W) n *ᵥ x) j=phys (mix (moved m s W) x) n (rowOrder n j) := by
    simp [rowFrame,phys_mix,U68.IntegralReduction.combine,mulVec,dotProduct,mul_comm]
  rw [read,mixing,matrices]
  exact orig _
end U99
namespace U58
open Matrix U184 U99
open U107 (tail K)
open U78 (cofactor atRow symmetric_phys)
open U188 (occurs)
open U57 (constantBlock)
variable {k : Type*} [Field k] [CharP k 3] [Infinite k]
def witness (W : Frame k) (i : Fin 4) := ∃ x≠0,rowFrame W i *ᵥ x=0
def three (W : Frame k) := ∃ m,∀ i,i≠m → witness W i
def flat (W : Frame k) := ∃ x≠0,constantBlock (mix W x)
def fixed (W : Frame k) := witness W 1 ∧ ∃ (x : Fin 3 → k) (t u v r : k),
  x≠0 ∧ rowFrame W 0 *ᵥ x=0 ∧ r^2= -1 ∧ mix W x=U52.row t u v r ∧
    U102.det (mix W x)=0
private theorem move_w (W : Frame k) (m : Fin 4) (s : Fin 3) (n : Fin 4)
    (h : witness W (rel m s n)) : witness (moved m s W) n := by
  obtain ⟨x,nx,p⟩ := h
  exact ⟨x,nx,zero_row m s W n x p⟩
private theorem move_three (W : Frame k) (m : Fin 4) (s : Fin 3) (h : three W) : three (moved m s W) := by
  obtain ⟨n,r⟩ := h
  exact ⟨(rel m s).symm n,fun i e => move_w W m s i (r _ (fun f => e ((rel m s).eq_symm_apply.mpr f)))⟩
private theorem rotation (A : Matrix (Fin 4) (Fin 4) k) (sy : ∀ i j,A i j=A j i) (s : Fin 3) :
    (K (tail (A.submatrix (labels s) (labels s)))).det=(K (tail A)).det := by
  fin_cases s <;> simp [K,tail,labels,Equiv.swap_apply_def,Matrix.det_fin_three,sy 2 1,sy 3 2,sy 3 1] <;> ring
set_option maxHeartbeats 850000 in
private theorem det_move (W : Frame k) (m : Fin 4) (s : Fin 3) (x : Fin 3 → k) (c : k) :
    U102.det (c • mix (moved m s W) x)=(cofactor m (c • mix W x)).det := by
  have e : c • mix (moved m s W) x=move m s (c • mix W x) := by
    rw [mixing]
    funext i
    simp [move,rot,U191.act,smul_eq_mul]
    generalize order s i=j
    fin_cases j <;> simp [smul_eq_mul] <;> ring
  rw [e,U102.det,matrices]
  exact rotation (atRow m (c • mix W x)) (fun i j => symmetric_phys (c • mix W x)
    (U191.permutation m i) (U191.permutation m j)) s
theorem reduce {W : Frame k} (d : ResidualData W) (h : three W) :
    ∃ T,occurs W T ∧ ResidualData T ∧ three T ∧ (flat T ∨ fixed T) := by
  classical
  obtain ⟨m,r⟩ := h
  let U:=moved m 0 W
  have du : ResidualData U := data m 0 W d
  have t : three U := move_three W m 0 ⟨m,r⟩
  have o : occurs W U := occurs_move m 0 W
  by_cases f : flat U
  · exact ⟨U,o,du,t,Or.inl f⟩
  have rows (j : Fin 3) : witness U j.succ := by
    apply move_w
    apply r
    exact (by decide : ∀ m : Fin 4,∀ j : Fin 3,rel m 0 j.succ≠m) m j
  obtain ⟨j,x,nx,z,sing⟩ := U62.singular du (fun v nv b => f ⟨v,nv,b⟩) rows
  obtain ⟨l,ne⟩ := (by decide : ∀ j : Fin 3,∃ l : Fin 3,j.succ≠l.succ) j
  obtain ⟨s,e,g⟩ := order_pair _ _ ne
  let T:=moved j.succ s U
  have dt : ResidualData T := data j.succ s U du
  refine ⟨T,U191.trans o (occurs_move _ _ _),dt,move_three U _ _ t,?_⟩
  by_cases b : flat T
  · exact Or.inl b
  have zx : rowFrame T 0 *ᵥ x=0 := zero_row _ _ U 0 x (by rwa [e])
  have w : witness T 1 := move_w U j.succ s 1 (by rw [g]; exact rows l)
  have k0 (c : k) : U102.det (c • mix T x)=0 := (det_move U _ _ x c).trans (sing c)
  obtain ⟨a,u,v,i,h,q⟩ := U52.fixed dt (fun y ny p => b ⟨y,ny,p⟩) x nx
    (U187.witness 0 zx) k0
  exact Or.inr ⟨w,x,a,u,v,i,nx,zx,h,q,by simpa only [one_smul] using k0 1⟩
end U58
namespace U90
open Matrix IsLocalRing U68.IntegralReduction
open U140 (inFrame span_mix)
variable {R : Type*} [CommRing R]
def edge (M : FourMatrix R) : Fin 3 → R := ![M 2 3,M 3 1,M 1 2]
def read (j : Fin 3) (M : FourMatrix R) (i : Fin 3) := edge M i-M 0 j.succ
variable {O : Type*} [CommRing O] [IsLocalRing O]
private theorem inverse (P : Matrix (Fin 3) (Fin 3) O) (r : P.map (residue O)=1) :
    ∃ U : Matrix (Fin 3) (Fin 3) O,U*P=1 ∧ U.map (residue O)=1 := by
  let g := residue O
  have image : g P.det=1 := (RingHom.map_det g _).trans (show (P.map g).det=1 by rw [show P.map g=1 from r,det_one])
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp (show g P.det≠0 by rw [image]; exact one_ne_zero)
  let U := (↑(u⁻¹):O) • P.adjugate
  have h : U*P=1 := by
    dsimp only [U]
    rw [Matrix.smul_mul,adjugate_mul,smul_smul,←hu]
    simp
  refine ⟨U,h,?_⟩
  have e := congrArg (fun B : Matrix (Fin 3) (Fin 3) O => B.map (residue O)) h
  change (U*P).map (residue O)=(1 : Matrix (Fin 3) (Fin 3) O).map (residue O) at e
  rw [Matrix.map_mul,r,mul_one] at e
  simpa using e
theorem normalize (A : Fin 3 → FourMatrix O) (E : Fin 3 → FourMatrix (ResidueField O))
    (inside : ∀ i,inFrame (mapped (residue O) A) (E i))
    (standard : ∀ i j l,read j (E i) l=if i=l then 1 else 0) :
    ∃ M : Fin 3 → FourMatrix O,∀ j,inFrame A (M j) ∧ (M j).map (residue O)=E j ∧
      ∀ l,read j (M j) l=if j=l then 1 else 0 := by
  classical
  let g := residue O
  choose z hz using inside
  choose w hw using fun i j => IsLocalRing.residue_surjective (z i j)
  let B i := combine A (w i)
  have red (i) : (B i).map g=E i := by
    rw [hz i]
    ext l q
    simp [B,combine,mapped,g,hw]
  have build (j : Fin 3) : ∃ M,inFrame A M ∧ M.map (residue O)=E j ∧
      ∀ l,read j M l=if j=l then 1 else 0 := by
    let P : Matrix (Fin 3) (Fin 3) O := fun i l => read j (B i) l
    have rp : P.map g=1 := by
      ext i l
      rw [Matrix.map_apply,Matrix.one_apply,← standard i j l,← red]
      fin_cases l <;> simp [P,read,edge]
    obtain ⟨U,inv,ru⟩ := inverse P rp
    refine ⟨combine B (U j),span_mix A B _ (fun i => ⟨w i,rfl⟩),?_,?_⟩
    · rw [← red]
      have u (i) : g (U j i)=if j=i then 1 else 0 := by
        change (U.map (residue O)) j i=_
        rw [ru,Matrix.one_apply]
      ext l q
      change g (combine B (U j) l q)=g (B j l q)
      simp [combine,u]
    · intro l
      rw [← show (1 : Matrix (Fin 3) (Fin 3) O) j l=(if j=l then 1 else 0) from Matrix.one_apply,← inv,Matrix.mul_apply]
      fin_cases l <;> simp [P,read,edge,combine,Fin.sum_univ_three] <;> ring
  choose M h using build
  exact ⟨M,h⟩
end U90
namespace U94
open Matrix IsLocalRing U143
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
variable {ι : Type*} [Fintype ι]
theorem scale (s : O) (ns : s≠0) (v : ι → O) :
    ∃ (h t : O) (w : ι → O),h≠0 ∧ s=h*t ∧ (∀ i,v i=h*w i) ∧
      (t=1 ∨ ∃ i,w i=1) ∧ (h=s ∨ ∃ i,h=v i) := by
  let f : Option ι → O := fun j => j.elim s v
  obtain ⟨j,z,one,h⟩ := U145.choose_scale f
  have nz : f j≠0 := by
    intro e
    apply ns
    exact (h none).trans (by rw [e,zero_mul])
  refine ⟨f j,z none,fun i => z (some i),nz,h none,fun i => h (some i),?_,?_⟩
  · cases j with
    | none => exact Or.inl one
    | some i => exact Or.inr ⟨i,one⟩
  · cases j with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i,rfl⟩
theorem block_dvd (h n : O) (b : Fin 3 → O) (T : Tail O) (dv : ∀ i,h ∣ T i) :
    h^2 ∣ (block n b T).permanent := by
  choose a ha using dv
  rw [permanent_block]
  refine ⟨n*h*permTail a+cofForm a b,?_⟩
  simp only [permTail,cofForm,ha]
  ring
theorem gap [CharP (ResidueField O) 3] (h c : O) (unit : residue O c=1)
    (dv : h^2 ∣ 24*c^4) : h^2 ∣ (3:O) := by
  have nz : residue O (8*c^4)≠0 := by
    rw [map_mul,map_pow,unit,map_ofNat]
    rw [one_pow,mul_one,show (8:ResidueField O)= -1 by apply sub_eq_zero.mp; reduce_mod_char!]
    exact neg_ne_zero.mpr one_ne_zero
  have u := (residue_ne_zero_iff_isUnit _).mp nz
  obtain ⟨v,hv⟩ := u
  rw [show (24:O)*c^4=3*(8*c^4) by ring,← hv] at dv
  have t := dvd_mul_of_dvd_left dv (↑(v⁻¹):O)
  simpa only [mul_assoc,Units.mul_inv, mul_one] using t
theorem primitive [CharP (ResidueField O) 3] {h t : O} (nh : h≠0) (tiny : residue O h=0)
    (e : (3:O)=h*t) (gap : h^2 ∣ (3:O)) : t≠1 := by
  obtain ⟨w,hw⟩ := gap
  have eq := mul_left_cancel₀ nh (show h*t=h*(h*w) by rw [←e,hw]; ring)
  intro z
  have q := congrArg (residue O) eq
  simp [z,tiny] at q
end U94
namespace U95
open Matrix U143
variable {R : Type*} [CommRing R]
theorem path (A B : Tail R) (h : R) :
    permTail (A+h • B)=permTail A+h*derivative A B+
      h^2*derivative B A+h^3*permTail B := by
  simp [permTail,derivative,smul_eq_mul]
  ring
theorem scale (A : Tail R) (v : Fin 3 → R) (h : R) :
    cofForm A (h • v)=h^2*cofForm A v := by
  simp [cofForm,smul_eq_mul]
  ring
end U95
namespace U84
theorem eliminate {O : Type*} [CommRing O] [IsDomain O] {k : Type*} [Field k]
    (π : O →+* k) {h t s a b c x y z : O} (nh : h≠0)
    (l : t*a+h*x=0) (m : s*b+h*y=0) (n : (t+s)*c+h*z=0) :
    π z*π a*π b=π c*(π x*π b+π y*π a) := by
  have e : z*a*b=c*(x*b+y*a) := by
    apply mul_left_cancel₀ nh
    linear_combination a*b*n-c*b*l-c*a*m
  simpa using congrArg π e
variable {k : Type*} [Field k] [CharP k 3]
theorem pair {u A B : k} (sq : u^2= -1)
    (e : let f:=u*(B-A); let g:=A+B;
         -(A*B)*f*g=(-f-g)*(-(A*B)*g+ -(A*B)*f)) : A*B=0 := by
  dsimp only at e
  apply (pow_eq_zero_iff (n:=2) (by decide)).mp
  linear_combination (norm := ring_nf <;> reduce_mod_char!) -e-A*B*(B-A)^2*sq
theorem finish (a : Fin 3 → k) (u : k) (sq : u^2= -1)
    (pairwise : ∀ i,a i*a (i+1)=0)
    (sum : ∀ i,-(a i+a (i+1)+a (i+2))^2*(-u*(a i+a (i+1)))*(u*(a i+a (i+2)))=0) :
    ∀ i,a i=0 := by
  have nu : u≠0 := by intro h; simp [h] at sq
  intro i
  by_contra h
  have p := (mul_eq_zero.mp (pairwise i)).resolve_left h
  have e : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
  have q := pairwise (i+2)
  rw [e] at q
  have r := (mul_eq_zero.mp q).resolve_right h
  have t := sum i
  simp [p,r,nu,h] at t
end U84
namespace U81
open Matrix U184 U83
open U79
open U99
open U67 (symmetric entries_eq)
variable {k : Type*} [Field k] [CharP k 3]
def leaf (u : k) : Fin 3 → Matrix (Fin 4) (Fin 4) k := ![
  symmetric 0 0 0 0 0 0 0 (-1-u) 1 (-1+u),
  symmetric 0 0 0 0 (-1+u) 0 1 0 0 (-1-u),
  symmetric 0 0 0 0 (-1-u) 1 0 (-1+u) 0 0]
def hasLeaves (W : Frame k) : Prop :=
  ∃ (π : Equiv.Perm (Fin 4)) (u : k),u^2= -1 ∧ ∀ j,∃ x,
    (phys (mix W x)).submatrix π π=leaf u j
end U81
namespace U89
open Matrix U68.IntegralReduction
open U140 (inFrame span_mix)
def shift {k : Type*} [CommRing k] (M : FourMatrix k) (c s : k) : FourMatrix k :=
  Matrix.of fun i j => c+s*M i j
private theorem fourth_diff {k : Type*} [CommRing k] (M : FourMatrix k) :
    (shift M 1 2).permanent - 4*(shift M 1 1).permanent + 6*(shift M 1 0).permanent -
    4*(shift M 1 (-1)).permanent + (shift M 1 (-2)).permanent = 24*M.permanent := by
  classical
  simp only [Matrix.permanent, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp [Fin.prod_univ_four,shift]
  ring
private theorem homogeneous_level {k : Type*} [Field k] [CharZero k] (A : Fin 3 → FourMatrix k)
    (level : ∀ z, (shift (combine A z) 1 1).permanent=24) (z : Fin 3 → k) (t : k) :
    (shift (combine A z) t 1).permanent = 24*t^4 := by
  have line (s : k) : (shift (combine A z) 1 s).permanent = 24 := by
    convert level (fun r => s*z r) using 2
    ext i j
    simp [shift,combine,Finset.mul_sum,mul_assoc]
  by_cases ht : t=0
  · subst t
    have h := fourth_diff (combine A z)
    rw [line,line,line,line,line] at h
    have nz : (24 : k) ≠ 0 := by norm_num
    have hzero : (combine A z).permanent=0 := by
      apply (mul_eq_zero.mp _).resolve_left nz
      linear_combination -h
    have eq : shift (combine A z) 0 1 = combine A z := by ext i j; simp [shift]
    rw [eq,hzero]
    norm_num
  · have eq : shift (combine A z) t 1=t • shift (combine A z) 1 t⁻¹ := by
      ext i j
      simp [shift,mul_add,ht]
    rw [eq]
    calc
      _ = t^4*(shift (combine A z) 1 t⁻¹).permanent := by
        simp [Matrix.permanent,Finset.prod_mul_distrib,Finset.mul_sum]
      _ = _ := by rw [line]; ring
variable {O F : Type*} [CommRing O] [Field F] [CharZero F]
theorem integral (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (law : ∀ z,translated (combine (mapped f A) z) 1=24) (M : FourMatrix O) (inside : inFrame A M)
    (c : O) : (Matrix.of fun i j => c+M i j).permanent=24*c^4 := by
  obtain ⟨z,rfl⟩ := inside
  apply inj
  have e := homogeneous_level (mapped f A) law (fun i => f (z i)) (f c)
  simpa [permanent,shift,combine,mapped,map_ofNat] using e
def subtract (M : FourMatrix O) (s : O) := Matrix.of fun i j => M i j-s
theorem shifted (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (law : ∀ z,translated (combine (mapped f A) z) 1=24)
    (M : Fin 3 → FourMatrix O) (inside : ∀ i,inFrame A (M i)) (s z : Fin 3 → O) (c : O) :
    (Matrix.of fun i j => c+combine (fun q => subtract (M q) (s q)) z i j).permanent=
      24*(c-z ⬝ᵥ s)^4 := by
  refine Eq.trans ?_ (integral f inj A law _ (span_mix A M z inside) (c-z ⬝ᵥ s))
  congr 1
  ext i j
  simp [combine,subtract,dotProduct,Fin.sum_univ_three]
  ring
end U89
namespace U88
open U68.DirectModel (inclusion)
open Matrix IsLocalRing U68.IntegralReduction
open U184 U144 U81
open U90 (edge normalize)
open U89 (subtract shifted)
variable {O : Type*} [CommRing O] [IsLocalRing O]
structure Input (u : O) (N : Fin 3 → FourMatrix O) (s : Fin 3 → O) : Prop where
  root : u^2= -1
  tiny : ∀ j,residue O (s j)=0
  sy : ∀ j a b,N j a b=N j b a
  red : ∀ j,(N j).map (residue O)=leaf (residue O u) j
  spoke : ∀ j,N j 0 j.succ=0
  edges : ∀ j i,edge (N j) i=if j=i then 1 else 0
  level : ∀ z c,(Matrix.of fun i j => c+combine N z i j).permanent=24*(c-z ⬝ᵥ s)^4
private theorem standard {k : Type*} [Field k] (u : k) (i j l : Fin 3) :
    U90.read j (leaf u i) l=if i=l then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    simp [U90.read,edge,leaf,U67.symmetric]
set_option maxHeartbeats 1400000 in
theorem extract {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
    (A : Fin 3 → FourMatrix v.valuationSubring) (W : Frame (ResidueField v.valuationSubring))
    (sy : ∀ q i j,A q i j=A q j i)
    (lv : ∀ z,translated (combine (mapped (inclusion v) A) z) 1=24)
    (actual : ∀ q,phys (W q)=mapped (residue v.valuationSubring) A q) (has : hasLeaves W) :
    ∃ u N s,Input (O:=v.valuationSubring) u N s := by
  let O := v.valuationSubring
  let g := residue O
  obtain ⟨π,r,sq,found⟩ := has
  obtain ⟨u,hu,gu⟩ := U66.lift_root v r (by rw [sq,neg_add_cancel])
  have inside (j) : U140.inFrame (mapped g (rows A π)) (leaf r j) := by
    obtain ⟨x,e⟩ := found j
    rw [phys_mix,funext actual] at e
    exact ⟨x,e.symm⟩
  obtain ⟨M,hM⟩ := normalize (rows A π) (leaf r) inside (standard r)
  let s := fun j : Fin 3 => M j 0 j.succ
  have entry (j a b) : g (M j a b)=leaf r j a b :=
    congrArg (fun B => B a b) (hM j).2.1
  have tiny (j) : g (s j)=0 := by
    unfold s
    rw [entry]
    fin_cases j <;> rfl
  refine ⟨u,fun j => subtract (M j) (s j),s,eq_neg_of_add_eq_zero_left hu,tiny,?_,?_,?_,?_,
    shifted (inclusion v) (fun _ _ e => Subtype.ext e) _ (rows_level _ _ lv π) M
      (fun j => (hM j).1) s⟩
  · intro j a b
    obtain ⟨z,hz⟩ := (hM j).1
    simp only [subtract,Matrix.of_apply,hz,combine,rows,Matrix.submatrix_apply]
    simp only [sy _ (π a) (π b)]
  · intro j
    rw [gu]
    ext a b
    change g (M j a b-s j)=_
    rw [map_sub,tiny,sub_zero,entry]
  · intro j
    exact sub_self _
  · intro j i
    have h := (hM j).2.2 i
    fin_cases i <;> exact h
end U88
namespace U96
open Matrix IsLocalRing U68.IntegralReduction
open U88 U143
open U81 (leaf)
variable {O : Type*} [CommRing O]
def D (u : O) : Fin 3 → Fin 3 → O :=
  ![![0,-1-u,-1+u],![-1+u,0,-1-u],![-1-u,-1+u,0]]
def tail (d e : Fin 3 → O) : Tail O := ![d 0,d 1,d 2,e 2,e 1,e 0]
def diag (M : FourMatrix O) := fun i : Fin 3 => M i.succ i.succ
def spoke (M : FourMatrix O) := fun i : Fin 3 => M 0 i.succ
def edge (M : FourMatrix O) := ![M 2 3,M 1 3,M 1 2]
theorem split (M : FourMatrix O) (sy : ∀ i j,M i j=M j i) :
    M=block (M 0 0) (spoke M) (tail (diag M) (edge M)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact sy _ _
variable [IsLocalRing O] {u : O} {N : Fin 3 → FourMatrix O} {s : Fin 3 → O}
theorem edge_eq (a : Input u N s) (j i : Fin 3) :
    edge (N j) i=if j=i then 1 else 0 := by
  rw [← a.edges]
  fin_cases i
  · rfl
  · exact a.sy j 1 3
  · rfl
variable [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
theorem gap (a : Input u N s) (h : O) (three : h ∣ (3:O))
    (di : ∀ j i,h ∣ diag (N j) i-D u j i) : h^2 ∣ (3:O) := by
  let z := fun _ : Fin 3 => (-1:O)
  let M := Matrix.of fun i j => 1+combine N z i j
  have sy (i j) : M i j=M j i := by
    simp only [M,Matrix.of_apply,combine,a.sy _ i j]
  have d (i) : h ∣ diag M i := by
    have eq : diag M i=3-((diag (N 0) i-D u 0 i)+(diag (N 1) i-D u 1 i)+(diag (N 2) i-D u 2 i)) := by
      fin_cases i <;> simp [M,diag,combine,z,D,Fin.sum_univ_three] <;> ring
    rw [eq]
    exact dvd_sub three (dvd_add (dvd_add (di _ _) (di _ _)) (di _ _))
  have e (i) : edge M i=0 := by
    have t : edge M i=1-(edge (N 0) i+edge (N 1) i+edge (N 2) i) := by
      fin_cases i <;> simp [edge,M,combine,z,Fin.sum_univ_three] <;> ring
    simp only [t,edge_eq a]
    fin_cases i <;> simp
  have dv : h^2 ∣ M.permanent := by
    rw [split M sy]
    apply U94.block_dvd
    intro i
    fin_cases i <;> first | exact d 0 | exact d 1 | exact d 2 | simp [tail,e]
  refine U94.gap h (1-z ⬝ᵥ s) ?_ ?_
  · simp [dotProduct,Fin.sum_univ_three,a.tiny]
  · rw [← a.level]
    exact dv
theorem shape (a : Input u N s) (nz : (3:O)≠0) :
    ∃ (h : O) (B V : Fin 3 → Fin 3 → O),h≠0 ∧ residue O h=0 ∧ h^2 ∣ (3:O) ∧
      (∀ j i,diag (N j) i=D u j i+h*B j i) ∧ (∀ j i,spoke (N j) i=h*V j i) ∧
      (∀ j,V j j=0) ∧ (∃ j i,residue O (B j i)≠0 ∨ residue O (V j i)≠0) := by
  let f := fun q : Bool × Fin 3 × Fin 3 =>
    if q.1 then diag (N q.2.1) q.2.2-D u q.2.1 q.2.2 else spoke (N q.2.1) q.2.2
  have tiny (q) : residue O (f q)=0 := by
    have red (j i l) : residue O (N j i l)=leaf (residue O u) j i l :=
      congrArg (fun M => M i l) (a.red j)
    obtain ⟨b,j,i⟩ := q
    cases b <;> simp only [f,diag,spoke,Bool.false_eq_true,↓reduceIte,map_sub,red]
    all_goals fin_cases j <;> fin_cases i <;> simp [D,leaf,U67.symmetric]
  obtain ⟨h,t,w,nh,et,ew,prim,src⟩ := U94.scale 3 nz f
  have gh : residue O h=0 := by
    rcases src with rfl|⟨q,rfl⟩
    · rw [map_ofNat]; reduce_mod_char!
    · exact tiny q
  have d (j i) : diag (N j) i-D u j i=h*w (true,j,i) := ew (true,j,i)
  have v (j i) : spoke (N j) i=h*w (false,j,i) := ew (false,j,i)
  have g := gap a h ⟨t,et⟩ (fun j i => ⟨_,d j i⟩)
  refine ⟨h,fun j i => w (true,j,i),fun j i => w (false,j,i),nh,gh,g,?_,v,?_,?_⟩
  · intro j i; linear_combination d j i
  · intro j
    apply (mul_eq_zero.mp _).resolve_left nh
    rw [← v]
    exact a.spoke j
  · obtain ⟨⟨b,j,i⟩,one⟩ := prim.resolve_left (U94.primitive nh gh et g)
    refine ⟨j,i,?_⟩
    cases b
    · exact Or.inr (by simp [one])
    · exact Or.inl (by simp [one])
end U96
namespace U85
open U75 U143
variable {O : Type*} [CommRing O]
def mixed (A B : Tail O) := sumK (A+B)-sumK A-sumK B
private theorem scaleR (A B : Tail O) (h : O) :
    sumK (A+h • B)=sumK A+h*mixed A B+h^2*sumK B := by
  simp [mixed,sumK,derivative,smul_eq_mul]
  ring
private theorem scaleS (A B : Tail O) (h : O) :
    total (A+h • B)=total A+h*total B := by
  simp [total,smul_eq_mul]
  ring
private theorem q (h t r s : O) (v : Fin 3 → O) (T : Tail O)
    (e : total T=h*s) (f : sumK T=h*r) :
    Q t (h • v) T=h*(t*s+r+h*(lin v^2+2*s*lin v)-2*dot T v) := by
  rw [Q,e,f]
  simp [lin,dot,smul_eq_mul]
  ring
private theorem c (h t r s p : O) (v : Fin 3 → O) (T : Tail O)
    (e : total T=h*s) (f : sumK T=h*r) (g : permTail T=h*p) :
    C t (h • v) T=h*(p+t*r+h*(quad T v-2*lin v*dot T v+h*s*lin v^2)+2*dot (K T) v) := by
  rw [C,e,f,g]
  simp [lin,dot,quad,smul_eq_mul]
  ring
variable [IsDomain O] {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 1100000 in
theorem divide (π : O →+* k) (h t s b : O) (A B : Tail O) (v : Fin 3 → O)
    (nh : h≠0) (gh : π h=0) (gt : π t=0) (gs : π s=0) (three : (3:O)=h^2*b)
    (sa : total A=0) (ra : (3:O) ∣ sumK A) (pa : (3:O) ∣ permTail A)
    (hq : Q t (h • v) (A+h • B)=72*s^2)
    (hc : C t (h • v) (A+h • B)= -96*s^3)
    (hf : F t (h • v) (A+h • B)=24*s^4) :
    π (mixed A B)+π (dot A v)=0 ∧ π (derivative A B)=π (dot (K A) v) ∧
      ∃ f g,t*f+h*g=0 ∧ π f=π (dot (K A) v) ∧ π g=π (cofForm A v) := by
  obtain ⟨r,hr⟩ := ra
  obtain ⟨p,hp⟩ := pa
  let T := A+h • B
  let R := h*b*r+mixed A B+h*sumK B
  let f := h*b*p+derivative A B+h*derivative B A+h^2*permTail B
  have es : total T=h*total B := by unfold T; rw [scaleS,sa,zero_add]
  have er : sumK T=h*R := by unfold T; rw [scaleR,hr,three]; dsimp only [R]; ring
  have ep : permTail T=h*f := by unfold T; rw [U95.path,hp,three]; dsimp only [f]; ring
  have two : (2:k)= -1 := by apply sub_eq_zero.mp; reduce_mod_char!
  have q' : t*total B+R+h*(lin v^2+2*total B*lin v)-2*dot T v=24*h*b*s^2 := by
    apply mul_left_cancel₀ nh
    rw [← q h t R (total B) v T es er,hq,show (72:O)=24*3 by norm_num,three]
    ring
  have c' : f+t*R+h*(quad T v-2*lin v*dot T v+h*total B*lin v^2)+2*dot (K T) v= -32*h*b*s^3 := by
    apply mul_left_cancel₀ nh
    rw [← c h t R (total B) f v T es er ep,hc,show (96:O)=32*3 by norm_num,three]
    ring
  have pf : π f=π (derivative A B) := by simp [f,gh]
  have rel : π (derivative A B)=π (dot (K A) v) := by
    apply sub_eq_zero.mp
    simpa [pf,gt,gh,T,dot,K,smul_eq_mul,map_ofNat,two,sub_eq_add_neg] using congrArg π c'
  refine ⟨?_,rel,f,cofForm T v-8*b*s^4,?_,pf.trans rel,?_⟩
  · have e := congrArg π q'
    simp [R,gt,gh,T,dot,smul_eq_mul,map_ofNat,two] at e
    simp [dot]
    linear_combination e
  · apply mul_left_cancel₀ nh
    change t*permTail T+cofForm T (h • v)=_ at hf
    rw [ep,U95.scale,show (24:O)=8*3 by norm_num,three] at hf
    linear_combination hf
  · simp [T,cofForm,smul_eq_mul,gs,gh]
end U85
namespace U91
open Matrix U75 U143
open U85 (mixed)
structure Data (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  f : R
variable {R : Type*} [CommRing R]
def A (u x y : R) : Tail R :=
  ![(u-1)*y,(-1-u)*x,(u-1)*x-(1+u)*y,0,y,x]
def B (m n : Data R) (x y : R) : Tail R :=
  ![x*m.a+y*n.f,x*m.d+y*n.a,x*m.f+y*n.d,0,0,0]
def V (m n : Data R) (x y : R) :=
  ![y*n.c,x*m.b,x*m.c+y*n.b]
def allA : Tail R := ![-2,-2,-2,1,1,1]
theorem ints (u x y : R) (sq : u^2= -1) :
    total (A u x y)=0 ∧ (3:R) ∣ sumK (A u x y) ∧ (3:R) ∣ permTail (A u x y) := by
  refine ⟨?_,⟨x^2+y^2,?_⟩,⟨x*y*((u-1)*x-(u+1)*y),?_⟩⟩
  · simp [total,A]; ring
  · simp [sumK,derivative,A]
    linear_combination -(x^2-x*y+y^2)*sq
  · simp [permTail,A]
    linear_combination -x*y*(u*x-u*y-x-y)*sq
theorem allInts : total (allA : Tail R)=0 ∧ (3:R) ∣ sumK allA ∧ (3:R) ∣ permTail allA := by
  refine ⟨?_,⟨3,?_⟩,⟨-4,?_⟩⟩ <;> norm_num [total,sumK,derivative,permTail,allA] <;> ring
variable {k : Type*} [Field k] [CharP k 3]
def G (u : k) (m : Data k) := m.f-u*m.d
def left (u : k) (m : Data k) := u*(m.b-m.a)-G u m
def right (u : k) (m : Data k) := -u*(m.c-m.a+G u m)
def good (u : k) (m : Data k) : Prop := m.b=m.a ∧ m.c=m.a ∧ m.f=u*m.d
set_option maxHeartbeats 1400000 in
theorem cubic (u x y : k) (m n : Data k) (sq : u^2= -1) :
    derivative (A u x y) (B m n x y)-dot (K (A u x y)) (V m n x y)=
      x*y*(x*left u m+y*right u n) := by
  apply sub_eq_zero.mp
  simp [A,B,V,dot,K,derivative,left,right,G]
  ring_nf
  simp only [sq]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 1400000 in
theorem single (u : k) (m n : Data k) (sq : u^2= -1) :
    mixed (A u 1 0) (B m n 1 0)+dot (A u 1 0) (V m n 1 0)=
      u*(m.c-m.b)-(1+u)*G u m := by
  apply sub_eq_zero.mp
  simp [mixed,sumK,derivative,A,B,V,dot,G]
  ring_nf
  reduce_mod_char!
  rw [sq]
  ring
set_option maxHeartbeats 1400000 in
theorem solve (u : k) (m : Data k) (hu : u≠0) (hp : 1+u≠0)
    (l : left u m=0) (r : right u m=0) (q : u*(m.c-m.b)-(1+u)*G u m=0) :
    good u m := by
  unfold left at l
  unfold right at r
  have e : G u m=0 := by
    apply (mul_eq_zero.mp _).resolve_left hp
    linear_combination (norm := ring_nf <;> reduce_mod_char!) q+l+r
  rw [e,sub_zero] at l
  rw [e,add_zero] at r
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left hu),
    sub_eq_zero.mp ((mul_eq_zero.mp r).resolve_left (neg_ne_zero.mpr hu)),sub_eq_zero.mp e⟩
set_option maxHeartbeats 1400000 in
theorem values (u x y : k) (m n : Data k) (sq : u^2= -1) (h : good u m) (i : good u n) :
    dot (K (A u x y)) (V m n x y)=u*x*y*(y*n.a-x*m.a) ∧
    cofForm (A u x y) (V m n x y)= -x^2*y^2*m.a*n.a ∧
    mixed (A u 1 1) (B m n 1 1)+dot (A u 1 1) (V m n 1 1)=
      -(1+u)*(m.d+n.d-u*m.a+n.a) := by
  refine ⟨?_,?_,?_⟩ <;> apply sub_eq_zero.mp <;>
    simp [mixed,sumK,derivative,A,B,V,dot,K,cofForm,h.1,h.2.1,h.2.2,i.1,i.2.1,i.2.2] <;>
    ring_nf <;> simp only [sq] <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 1400000 in
theorem allValues (a b c : k) :
    dot (K allA) ![b+c,a+c,a+b]=0 ∧
    cofForm allA ![b+c,a+c,a+b]= -(a+b+c)^2 := by
  constructor <;> apply sub_eq_zero.mp <;> simp [dot,K,allA,cofForm] <;> ring_nf <;> reduce_mod_char!
end U91
namespace U98
open U91
variable {O k : Type*} [CommRing O] [IsDomain O] [Field k] [CharP k 3]
def ticket (π : O →+* k) (h t : O) (a b : k) :=
  ∃ f g : O,t*f+h*g=0 ∧ π f=a ∧ π g=b
private theorem add {π : O →+* k} {h t s : O} {a b c x y z : k} (nh : h≠0)
    (l : ticket π h t a x) (m : ticket π h s b y) (n : ticket π h (t+s) c z) :
    z*a*b=c*(x*b+y*a) := by
  obtain ⟨_,_,p,rfl,rfl⟩ := l
  obtain ⟨_,_,q,rfl,rfl⟩ := m
  obtain ⟨_,_,r,rfl,rfl⟩ := n
  exact U84.eliminate π nh p q r
def pairTicket (π : O →+* k) (h t s : O) (u a b : k) :=
  ∀ x y : O,ticket π h (x*t+y*s) (u*π x*π y*(π y*b-π x*a)) (-(π x)^2*(π y)^2*a*b)
theorem vanish {π : O →+* k} {h t s w : O} {a b : k}
    (nh : h≠0) (sq : π w^2= -1) (p : pairTicket π h t s (π w) a b) : a*b=0 := by
  let u := π w
  let f := u*(b-a)
  let g := a+b
  have l : ticket π h (t+s) f (-(a*b)) := by simpa [f,u] using p 1 1
  have m : ticket π h (w*t+(-w)*s) g (-(a*b)) := by
    convert p w (-w) using 1
    · simp only [map_neg,g]
      linear_combination -(π w^2-1)*(a+b)*sq
    · simp only [map_neg]
      linear_combination (π w^2-1)*a*b*sq
  have n : ticket π h (t+s+(w*t+(-w)*s)) (-f-g) (-(a*b)) := by
    convert p (1+w) (1-w) using 1
    · ring
    · apply sub_eq_zero.mp
      simp only [map_add,map_sub,map_one,f,g,u]
      ring_nf
      have p3 : π w^3= -π w := by linear_combination π w*sq
      have p4 : π w^4=1 := by linear_combination (π w^2-1)*sq
      simp only [sq,p3,p4]
      ring_nf
      reduce_mod_char!
    · simp only [map_add,map_sub,map_one]
      linear_combination (norm := ring_nf <;> reduce_mod_char!) (π w^2)*a*b*sq
  exact U84.pair sq (add nh l m n)
theorem finish {π : O →+* k} {h w : O} (t : Fin 3 → O) (a : Fin 3 → k)
    (nh : h≠0) (sq : π w^2= -1)
    (p : ∀ i,pairTicket π h (t i) (t (i+1)) (π w) (a i) (a (i+1)))
    (s : ticket π h (t 0+t 1+t 2) 0 (-(a 0+a 1+a 2)^2)) : ∀ i,a i=0 := by
  refine U84.finish a (π w) sq (fun i => vanish nh sq (p i)) ?_
  intro i
  have r : i+2+1=i := (by decide : ∀ j : Fin 3,j+2+1=j) i
  have m := p (i+2) 1 2
  rw [r] at m
  have et : (-1)*t i+1*t (i+1)+(1*t (i+2)+2*t i)=t 0+t 1+t 2 := by
    fin_cases i <;> norm_num <;> ring
  have ea : a i+a (i+1)+a (i+2)=a 0+a 1+a 2 := by fin_cases i <;> norm_num <;> ring
  rw [← et,← ea] at s
  have z := add nh (p i (-1) 1) m s
  have two : (2:k)= -1 := by apply sub_eq_zero.mp; reduce_mod_char!
  simp only [map_neg,map_one,map_ofNat,two,zero_mul] at z
  linear_combination z
end U98
namespace U86
open U91 U98
open U75 U143
open U85 (mixed)
variable {O k : Type*} [CommRing O] [IsDomain O] [Field k] [CharP k 3]
def pair (π : O →+* k) (h t s : O) (u : k) (m n : Data k) :=
  ∀ x y : O,
    let a:=A u (π x) (π y); let b:=B m n (π x) (π y); let v:=V m n (π x) (π y)
    mixed a b+dot a v=0 ∧ derivative a b=dot (K a) v ∧
      ticket π h (x*t+y*s) (dot (K a) v) (cofForm a v)
private theorem nonzero (u : k) (sq : u^2= -1) : u≠0 ∧ 1+u≠0 := by
  refine ⟨by intro e; simp [e] at sq,?_⟩
  intro e
  have t : (1:k)=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (u-1)*e-sq
  exact one_ne_zero t
private theorem halves {π : O →+* k} {h t s : O} {u : k} {m n : Data k}
    (sq : u^2= -1) (p : pair π h t s u m n) : left u m=0 ∧ right u n=0 := by
  have e (x y) := (cubic u (π x) (π y) m n sq).symm.trans (sub_eq_zero.mpr (p x y).2.1)
  have a := e 1 1
  have b := e 1 (-1)
  simp only [map_one,map_neg] at a b
  constructor
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) b-a
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) -a-b
theorem finish {π : O →+* k} {h w : O} (t : Fin 3 → O) (m : Fin 3 → Data k)
    (nh : h≠0) (sq : π w^2= -1)
    (p : ∀ i,pair π h (t i) (t (i+1)) (π w) (m i) (m (i+1)))
    (s : (∀ i,good (π w) (m i)) →
      ticket π h (t 0+t 1+t 2) 0 (-((m 0).a+(m 1).a+(m 2).a)^2)) :
    ∀ i,(m i).a=0 ∧ (m i).b=0 ∧ (m i).c=0 ∧ (m i).d=0 ∧ (m i).f=0 := by
  obtain ⟨nu,np⟩ := nonzero _ sq
  have cycle : ∀ i : Fin 3,i+2+1=i := by decide
  have g (i) : good (π w) (m i) := by
    have r := (halves sq (p (i+2))).2
    rw [cycle] at r
    apply solve _ _ nu np (halves sq (p i)).1 r
    have q := (p i 1 0).1
    rw [map_one,map_zero,single _ _ _ sq] at q
    exact q
  have a : ∀ i,(m i).a=0 := by
    refine U98.finish t (fun i => (m i).a) nh sq (fun i x y => ?_) (s g)
    have z := (p i x y).2.2
    obtain ⟨e,f,_⟩ := values _ (π x) (π y) _ _ sq (g i) (g (i+1))
    rw [e,f] at z
    exact z
  have d (i) : (m i).d+(m (i+1)).d=0 := by
    have q := (p i 1 1).1
    rw [map_one,(values _ 1 1 _ _ sq (g i) (g (i+1))).2.2,a,a,mul_zero,sub_zero,add_zero] at q
    exact (mul_eq_zero.mp q).resolve_left (neg_ne_zero.mpr np)
  intro i
  have z : (m i).d=0 := by
    have b := d (i+1)
    have c := d (i+2)
    rw [cycle] at c
    rw [add_assoc,show (1:Fin 3)+1=2 from rfl] at b
    linear_combination (norm := ring_nf <;> reduce_mod_char!) b-d i-c
  exact ⟨a i,(g i).1.trans (a i),(g i).2.1.trans (a i),z,by rw [(g i).2.2,z,mul_zero]⟩
end U86
namespace U92
open Matrix IsLocalRing U68.IntegralReduction
open U88 U91
open U75 U143
open U98 (ticket)
open U85 (mixed divide)
variable {R S : Type*} [CommRing R] [Field S]
def mappedData (π : R →+* S) (m : Data R) : Data S :=
  ⟨π m.a,π m.b,π m.c,π m.d,π m.f⟩
def works (π : R →+* S) (h t : R) (a b : Tail S) (v : Fin 3 → S) :=
  mixed a b+dot a v=0 ∧ derivative a b=dot (K a) v ∧
    ticket π h t (dot (K a) v) (cofForm a v)
theorem read {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsLocalRing O]
    [CharP (ResidueField O) 3] {u h : O} {N : Fin 3 → FourMatrix O} {s : Fin 3 → O}
    (i : Input u N s) (nh : h≠0) (gh : residue O h=0) (three : h^2 ∣ (3:O))
    (z : Fin 3 → O) (ρ : Equiv.Perm (Fin 4)) (t : O) (a b : Tail O) (v : Fin 3 → O)
    (gt : residue O t=0) (ints : total a=0 ∧ (3:O) ∣ sumK a ∧ (3:O) ∣ permTail a)
    (e : (combine N z).submatrix ρ ρ=block t (h • v) (a+h • b)) :
    works (residue O) h t (residue O ∘ a) (residue O ∘ b) (residue O ∘ v) := by
  have level (c : O) : (Matrix.of fun l j => c+block t (h • v) (a+h • b) l j).permanent=24*(c-z ⬝ᵥ s)^4 := by
    rw [← e]
    let M := Matrix.of fun l j => c+combine N z l j
    change ((M.submatrix ρ id).submatrix id ρ).permanent=_
    rw [Matrix.permanent_permute_rows,Matrix.permanent_permute_cols]
    exact i.level z c
  obtain ⟨_,q,c,f⟩ := equations _ _ _ _ level
  obtain ⟨d,hd⟩ := three
  have gs : residue O (z ⬝ᵥ s)=0 := by simp [dotProduct,i.tiny]
  have w := divide (residue O) h t _ d a b v nh gh gt gs hd ints.1 ints.2.1 ints.2.2 q c f
  simpa [works,ticket,mixed,sumK,derivative,dot,K,cofForm,map_ofNat] using w
theorem pair_map (π : R →+* S) (h t u x y : R) (m n : Data R)
    (p : works π h t (π ∘ A u x y) (π ∘ B m n x y) (π ∘ V m n x y)) :
    works π h t (A (π u) (π x) (π y)) (B (mappedData π m) (mappedData π n) (π x) (π y))
      (V (mappedData π m) (mappedData π n) (π x) (π y)) := by
  have a : π ∘ A u x y=A (π u) (π x) (π y) := by funext j; fin_cases j <;> simp [A]
  have b : π ∘ B m n x y=B (mappedData π m) (mappedData π n) (π x) (π y) := by
    funext j; fin_cases j <;> simp [B,mappedData]
  have v : π ∘ V m n x y=V (mappedData π m) (mappedData π n) (π x) (π y) := by
    funext j; fin_cases j <;> simp [V,mappedData]
  rwa [a,b,v] at p
end U92
namespace U93
open U68.IntegralReduction
open Matrix (submatrix)
open U88 U91 U143
open U96 (diag spoke edge tail D edge_eq)
open U99 (labels)
variable {R : Type*} [CommRing R]
def cyc (j : Fin 3) (v : Fin 3 → R) := ![v j,v (j+1),v (j+2)]
def coord (d v : Fin 3 → Fin 3 → R) (j : Fin 3) : Data R :=
  ⟨d j j,v j (j+1),v j (j+2),d j (j+1),d j (j+2)⟩
def coeff (j : Fin 3) (x y : R) :=
  fun l => (if j=l then x else 0)+(if j+1=l then y else 0)
theorem asBlock (M : FourMatrix R) (sy : ∀ i l,M i l=M l i) (j : Fin 3) :
    M.submatrix (labels j) (labels j)=
      block (M 0 0) (cyc j (spoke M)) (tail (cyc j (diag M)) (cyc j (edge M))) := by
  ext i l
  fin_cases j <;> fin_cases i <;> fin_cases l <;> first | rfl | exact sy _ _
private theorem mix2 (M : Fin 3 → FourMatrix R) (j : Fin 3) (x y : R) (a b : Fin 4) :
    combine M (coeff j x y) a b=x*M j a b+y*M (j+1) a b := by
  simp [combine,coeff,add_mul,Finset.sum_add_distrib]
private theorem edges (M : Fin 3 → FourMatrix R) (j : Fin 3) (x y : R) (l : Fin 3) :
    edge (combine M (coeff j x y)) l=x*edge (M j) l+y*edge (M (j+1)) l := by
  fin_cases l <;> simp [edge,mix2]
private theorem cycle (j : Fin 3) : j+1+1=j+2 ∧ j+1+2=j ∧ j+2+1=j := by
  exact (by decide : ∀ j : Fin 3,j+1+1=j+2 ∧ j+1+2=j ∧ j+2+1=j) j
private theorem ds (u : R) (j : Fin 3) :
    D u j j=0 ∧ D u j (j+1)= -1-u ∧ D u j (j+2)= -1+u := by
  fin_cases j <;> exact ⟨rfl,rfl,rfl⟩
variable [IsLocalRing R] {u h : R} {N : Fin 3 → FourMatrix R} {s : Fin 3 → R}
set_option maxHeartbeats 1300000 in
theorem rotate (a : Input u N s) (d v : Fin 3 → Fin 3 → R)
    (di : ∀ j l,diag (N j) l=D u j l+h*d j l)
    (sp : ∀ j l,spoke (N j) l=h*v j l) (z : ∀ j,v j j=0)
    (j : Fin 3) (x y : R) :
    (combine N (coeff j x y)).submatrix (labels j) (labels j)=
      block (x*N j 0 0+y*N (j+1) 0 0)
        (h • V (coord d v j) (coord d v (j+1)) x y)
        (A u x y+h • B (coord d v j) (coord d v (j+1)) x y) := by
  have sy (i l) : combine N (coeff j x y) i l=combine N (coeff j x y) l i := by
    rw [mix2,mix2,a.sy _ i l,a.sy _ i l]
  have dd (l : Fin 3) : diag (combine N (coeff j x y)) l=
      x*(D u j l+h*d j l)+y*(D u (j+1) l+h*d (j+1) l) := by
    rw [← di,← di]; exact mix2 _ _ _ _ _ _
  have vv (l : Fin 3) : spoke (combine N (coeff j x y)) l=x*(h*v j l)+y*(h*v (j+1) l) := by
    rw [← sp,← sp]; exact mix2 _ _ _ _ _ _
  obtain ⟨e,f,_⟩ := cycle j
  obtain ⟨p,q,r⟩ := ds u j
  obtain ⟨k,l,m⟩ := ds u (j+1)
  rw [e] at l
  rw [f] at m
  have ne : j≠j+1 ∧ j≠j+2 ∧ j+1≠j+2 :=
    (by decide : ∀ i : Fin 3,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) j
  rw [asBlock _ sy,mix2]
  congr 1
  · funext i; fin_cases i <;> simp [cyc,vv,V,coord,e,f,z,smul_eq_mul] <;> ring
  · funext i; fin_cases i <;>
      simp [tail,cyc,dd,edges,edge_eq a,ne.1,ne.1.symm,ne.2.1,ne.2.2,A,B,coord,
        e,f,p,q,r,k,l,m,smul_eq_mul] <;> ring
end U93
namespace U97
open IsLocalRing U68.IntegralReduction
open Matrix (submatrix)
open U88 U91 U143
open U96 (diag spoke edge tail D edge_eq)
open U93 (coord)
open U92 (mappedData)
variable {O : Type*} [CommRing O] [IsLocalRing O] {u h : O} {N : Fin 3 → FourMatrix O} {s : Fin 3 → O}
def totalD (d : Fin 3 → Fin 3 → O) :=
  tail (fun j => d 0 j+d 1 j+d 2 j) (fun _ => 0)
def totalV (v : Fin 3 → Fin 3 → O) := fun j => v 0 j+v 1 j+v 2 j
private theorem matrix (a : Input u N s) (d v : Fin 3 → Fin 3 → O)
    (di : ∀ j l,diag (N j) l=D u j l+h*d j l)
    (sp : ∀ j l,spoke (N j) l=h*v j l) :
    (combine N (fun _ => 1)).submatrix (1 : Equiv.Perm (Fin 4)) (1 : Equiv.Perm (Fin 4))=
      block (N 0 0 0+N 1 0 0+N 2 0 0) (h • totalV v) (allA+h • totalD d) := by
  let M := combine N (fun _ => 1)
  have sy (i j) : M i j=M j i := by simp only [M,combine,Matrix.of_apply,a.sy _ i j]
  have ed (j) : edge M j=1 := by
    have e : edge M j=edge (N 0) j+edge (N 1) j+edge (N 2) j := by
      fin_cases j <;> simp [M,edge,combine,Fin.sum_univ_three]
    simp only [e,edge_eq a]
    fin_cases j <;> simp
  have dg (j) : diag M j= -2+h*(d 0 j+d 1 j+d 2 j) := by
    have e : diag M j=diag (N 0) j+diag (N 1) j+diag (N 2) j := by
      simp [M,diag,combine,Fin.sum_univ_three]
    rw [e,di,di,di]
    fin_cases j <;> simp [D] <;> ring
  change M=_
  rw [U96.split M sy]
  congr 1
  · simp [M,combine,Fin.sum_univ_three]
  · funext j
    have e : spoke M j=spoke (N 0) j+spoke (N 1) j+spoke (N 2) j := by
      simp [M,spoke,combine,Fin.sum_univ_three]
    rw [e,sp,sp,sp]
    simp [totalV,smul_eq_mul,mul_add]
  · funext i; fin_cases i <;> simp [tail,ed,dg,allA,totalD,smul_eq_mul]
variable [IsDomain O] [CharZero O] [CharP (ResidueField O) 3]
theorem sum (a : Input u N s) (nh : h≠0) (gh : residue O h=0) (three : h^2 ∣ (3:O))
    (d v : Fin 3 → Fin 3 → O) (di : ∀ j l,diag (N j) l=D u j l+h*d j l)
    (sp : ∀ j l,spoke (N j) l=h*v j l) (z : ∀ j,v j j=0)
    (tiny : ∀ j,residue O (N j 0 0)=0)
    (g : ∀ j,good (residue O u) (mappedData (residue O) (coord d v j))) :
    U98.ticket (residue O) h (N 0 0 0+N 1 0 0+N 2 0 0) 0
      (-(residue O (d 0 0)+residue O (d 1 1)+residue O (d 2 2))^2) := by
  let π := residue O
  have r := (U92.read a nh gh three (fun _ => 1) 1 (N 0 0 0+N 1 0 0+N 2 0 0) allA (totalD d) (totalV v)
    (by simp [tiny]) allInts (matrix a d v di sp)).2.2
  have aa : residue O ∘ allA=allA := by funext i; fin_cases i <;> simp [allA,map_ofNat]
  have vv : residue O ∘ totalV v=![π (d 1 1)+π (d 2 2),π (d 0 0)+π (d 2 2),π (d 0 0)+π (d 1 1)] := by
    have b (j) : π (v j (j+1))=π (d j j) := (g j).1
    have c (j) : π (v j (j+2))=π (d j j) := (g j).2.1
    have e : π (v 1 0)=π (d 1 1) := c 1
    have f : π (v 2 0)=π (d 2 2) := b 2
    have l : π (v 2 1)=π (d 2 2) := c 2
    have m : π (v 0 1)=π (d 0 0) := b 0
    have n : π (v 0 2)=π (d 0 0) := c 0
    have p : π (v 1 2)=π (d 1 1) := b 1
    change π ∘ totalV v=_
    funext i; fin_cases i <;> simp [totalV,z,e,f,l,m,n,p]
  obtain ⟨l,m⟩ := allValues (π (d 0 0)) (π (d 1 1)) (π (d 2 2))
  rw [aa,vv,l,m] at r
  exact r
end U97
namespace U87
open Matrix IsLocalRing U68.IntegralReduction
open U88 U91
open U93 (coord coeff)
open U92 (mappedData)
open U99 (labels)
variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharZero O]
    [CharP (ResidueField O) 3]
theorem impossible {u : O} {N : Fin 3 → FourMatrix O} {s : Fin 3 → O} (a : Input u N s) : False := by
  obtain ⟨h,d,v,nh,gh,three,di,sp,z,⟨j,l,nz⟩⟩ := U96.shape a (by norm_num)
  let π := residue O
  let t := fun j => N j 0 0
  let m := fun j => mappedData π (coord d v j)
  have sq : π u^2= -1 := by rw [← map_pow,a.root,map_neg,map_one]
  have tiny (j) : π (t j)=0 := by
    have e := congrArg (fun M => M 0 0) (a.red j)
    change π (t j)=U81.leaf (π u) j 0 0 at e
    rw [e]
    fin_cases j <;> rfl
  have p (j) : U86.pair π h (t j) (t (j+1)) (π u) (m j) (m (j+1)) := by
    intro x y
    apply U92.pair_map π h _ u x y (coord d v j) (coord d v (j+1))
    exact U92.read a nh gh three (coeff j x y) (labels j) (x*t j+y*t (j+1)) _ _ _
      (by change π _=0; simp [tiny]) (ints u x y a.root) (U93.rotate a d v di sp z j x y)
  have endp := U86.finish t m nh sq p (U97.sum a nh gh three d v di sp z tiny)
  obtain ⟨aa,b,c,dd,f⟩ := endp j
  rcases (by decide : ∀ j l : Fin 3,l=j ∨ l=j+1 ∨ l=j+2) j l with rfl|rfl|rfl
  · exact nz.elim (fun e => e aa) (fun e => e (by rw [z,map_zero]))
  · exact nz.elim (fun e => e dd) (fun e => e b)
  · exact nz.elim (fun e => e f) (fun e => e c)
end U87
namespace U177
open IsLocalRing
variable {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
theorem root (v : Valuation F Γ) (x : v.valuationSubring) (n : ℕ) (p : n≠0) :
    ∃ a : v.valuationSubring,a^n=x := by
  obtain ⟨y,e⟩:=IsAlgClosed.exists_pow_nat_eq (x:F) (n:=n) (Nat.pos_of_ne_zero p)
  have u : v y≤1 := by
    by_contra! b
    have a:=one_lt_pow₀ b p
    rw [← v.map_pow,e] at a
    exact (not_lt_of_ge ((v.mem_valuationSubring_iff _).mp x.property)) a
  exact ⟨⟨y,(v.mem_valuationSubring_iff _).mpr u⟩,Subtype.ext e⟩
variable {ι : Type*} [Fintype ι]
theorem weighted (v : Valuation F Γ) [CharZero F] [CharP (ResidueField v.valuationSubring) 3]
    (x : ι → v.valuationSubring) (w : ι → ℕ) (pos : ∀ i,w i≠0)
    (tiny : ∀ i,residue _ (x i)=0) :
    ∃ (q t : v.valuationSubring) (y : ι → v.valuationSubring),q≠0 ∧ residue _ q=0 ∧
      3=q*t ∧ (∀ i,x i=q^(w i)*y i) ∧ (t=1 ∨ ∃ i,y i=1) := by
  choose z e using fun i => root v (x i) (w i) (pos i)
  obtain ⟨q,t,a,n,b,f,p,d⟩:=U94.scale 3 (by norm_num) z
  refine ⟨q,t,fun i => (a i)^(w i),n,?_,b,fun i => ?_,?_⟩
  · rcases d with rfl|⟨i,rfl⟩
    · rw [map_ofNat]; reduce_mod_char!
    · apply (pow_eq_zero_iff (pos i)).mp
      rw [← map_pow,e,tiny]
  · rw [← e,f,mul_pow]
  · rcases p with p|⟨i,p⟩
    · exact Or.inl p
    · exact Or.inr ⟨i,by simp [p]⟩
end U177
namespace U149
open IsLocalRing
variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O] [IsLocalRing O]
theorem unit_part (q a x b : O) (z : residue O q=0) (n : residue O a≠0) :
    a^2+q*x*b≠0 := by
  intro e
  have p:=congrArg (residue O) e
  simp [z,n] at p
theorem diagonal (q k l L d r n a b : O) (nq : q≠0) (z : residue O q=0)
    (e : 3=q^12*k) (u : L=q^5*l) (nl : residue O l≠0)
    (h0 : d*a=24*r^4) (h1 : a+d*b= -96*r^3) (h2 : d*L=96*n*r^3)
    : d=0 ∧ r=0 := by
  have g : L^2+384*n*(L+n*b)*r^2≠0 := by
    have v : L^2+384*n*(L+n*b)*r^2=q^10*(l^2+q*q*(128*k*n*(L+n*b)*r^2)) := by
      rw [u]
      linear_combination 128*n*(q^5*l+n*b)*r^2*e
    rw [v]
    exact mul_ne_zero (pow_ne_zero _ nq) (unit_part _ _ _ _ z nl)
  have m : 24*r^4*(L^2+384*n*(L+n*b)*r^2)=0 := by
    linear_combination a*L*h2+96*n*r^3*(L*h1-b*h2)-L^2*h0
  have wr : r=0 := by
    have p:=(mul_eq_zero.mp m).resolve_right g
    exact (pow_eq_zero_iff (by decide : 4≠0)).mp ((mul_eq_zero.mp p).resolve_left (by norm_num))
  subst r
  have ny : L≠0 := by
    rw [u]
    exact mul_ne_zero (pow_ne_zero _ nq) (fun p => nl (by rw [p,map_zero]))
  exact ⟨(mul_eq_zero.mp (show d*L=0 by simpa using h2)).resolve_right ny,rfl⟩
theorem final_value (q k v r : O) (nq : q≠0) (z : residue O q=0)
    (e : 3=q^12*k) (nv : residue O v≠0) : q^9*v≠6*(q*r)^3 := by
  intro p
  have t : v=q^6*(2*k*r^3) := by
    apply mul_left_cancel₀ (pow_ne_zero 9 nq)
    linear_combination p+2*(q*r)^3*e
  exact nv (by rw [t,map_mul,map_pow,z]; simp)
end U149
namespace U176
open U143 U75
variable {O : Type*} [CommRing O] [IsDomain O]
def qform (q a : O) (b : Fin 3 → O) (T : Tail O) :=
  a*total T+(lin b)^2+2*q^2*(lin b*total T-dot T b)+q^4*sumK T
def cform (q a : O) (b : Fin 3 → O) (T : Tail O) :=
  q^4*permTail T+a*sumK T+quad T b-2*lin b*dot T b+total T*(lin b)^2+2*q^2*dot (K T) b
set_option maxHeartbeats 2400000 in
theorem rescale (q k a s : O) (b : Fin 3 → O) (T : Tail O)
    (nq : q≠0) (e : 3=q^12*k)
    (u : Q a (q^2 • b) (q^4 • T)=72*s^2)
    (v : C a (q^2 • b) (q^4 • T)= -96*s^3)
    (w : F a (q^2 • b) (q^4 • T)=24*s^4) :
    qform q a b T=24*q^8*k*s^2 ∧ cform q a b T= -32*k*q^4*s^3 ∧ F a b T=8*k*s^4 := by
  have p : Q a (q^2 • b) (q^4 • T)=q^4*qform q a b T := by
    simp [Q,qform,total,lin,dot,sumK,derivative,smul_eq_mul]; ring
  have r : C a (q^2 • b) (q^4 • T)=q^8*cform q a b T := by
    simp [C,cform,permTail,total,lin,dot,sumK,derivative,quad,K,smul_eq_mul]; ring
  have t : F a (q^2 • b) (q^4 • T)=q^12*F a b T := by
    simp [F,permTail,cofForm,smul_eq_mul]; ring
  rw [p] at u
  rw [r] at v
  rw [t] at w
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero 4 nq)
    linear_combination u+24*s^2*e
  · apply mul_left_cancel₀ (pow_ne_zero 8 nq)
    linear_combination v-32*s^3*e
  · apply mul_left_cancel₀ (pow_ne_zero 12 nq)
    linear_combination w+8*s^4*e
end U176
namespace U175
open Matrix IsLocalRing U68.IntegralReduction
open U140 (inFrame span_mix)
variable {R : Type*} [CommRing R]
abbrev Index := Fin 3 → Fin 4 × Fin 4
def read (α β : Index) (j : Fin 3) (M : FourMatrix R) (i : Fin 3) :=
  M (α i).1 (α i).2-M (β j).1 (β j).2
variable {O : Type*} [CommRing O] [IsLocalRing O]
private theorem inverse (P : Matrix (Fin 3) (Fin 3) O) (r : P.map (residue O)=1) :
    ∃ U : Matrix (Fin 3) (Fin 3) O,U*P=1 ∧ U.map (residue O)=1 := by
  let g := residue O
  have image : g P.det=1 := (RingHom.map_det g _).trans (show (P.map g).det=1 by rw [show P.map g=1 from r,det_one])
  obtain ⟨u,hu⟩ := (residue_ne_zero_iff_isUnit _).mp (show g P.det≠0 by rw [image]; exact one_ne_zero)
  let U := (↑(u⁻¹):O) • P.adjugate
  have h : U*P=1 := by
    dsimp only [U]
    rw [Matrix.smul_mul,adjugate_mul,smul_smul,←hu]
    simp
  refine ⟨U,h,?_⟩
  have e := congrArg (fun B : Matrix (Fin 3) (Fin 3) O => B.map (residue O)) h
  change (U*P).map (residue O)=(1 : Matrix (Fin 3) (Fin 3) O).map (residue O) at e
  rw [Matrix.map_mul,r,mul_one] at e
  simpa using e
theorem normalize (α β : Index) (A : Fin 3 → FourMatrix O) (E : Fin 3 → FourMatrix (ResidueField O))
    (inside : ∀ i,inFrame (mapped (residue O) A) (E i))
    (standard : ∀ i j l,read α β j (E i) l=if i=l then 1 else 0) :
    ∃ M : Fin 3 → FourMatrix O,∀ j,inFrame A (M j) ∧ (M j).map (residue O)=E j ∧
      ∀ l,read α β j (M j) l=if j=l then 1 else 0 := by
  classical
  let g := residue O
  choose z hz using inside
  choose w hw using fun i j => IsLocalRing.residue_surjective (z i j)
  let B i := combine A (w i)
  have red (i) : (B i).map g=E i := by
    rw [hz i]
    ext l q
    simp [B,combine,mapped,g,hw]
  have build (j : Fin 3) : ∃ M,inFrame A M ∧ M.map (residue O)=E j ∧
      ∀ l,read α β j M l=if j=l then 1 else 0 := by
    let P : Matrix (Fin 3) (Fin 3) O := fun i l => read α β j (B i) l
    have rp : P.map g=1 := by
      ext i l
      rw [Matrix.map_apply,Matrix.one_apply,← standard i j l,← red]
      simp [P,read]
    obtain ⟨U,inv,ru⟩ := inverse P rp
    refine ⟨combine B (U j),span_mix A B _ (fun i => ⟨w i,rfl⟩),?_,?_⟩
    · rw [← red]
      have u (i) : g (U j i)=if j=i then 1 else 0 := by
        change (U.map (residue O)) j i=_
        rw [ru,Matrix.one_apply]
      ext l q
      change g (combine B (U j) l q)=g (B j l q)
      simp [combine,u]
    · intro l
      rw [← show (1 : Matrix (Fin 3) (Fin 3) O) j l=(if j=l then 1 else 0) from Matrix.one_apply,← inv,Matrix.mul_apply]
      simp [P,read,combine,Fin.sum_univ_three] <;> ring
  choose M h using build
  exact ⟨M,h⟩
end U175
namespace U168
open Matrix IsLocalRing U68.IntegralReduction
open U140 (inFrame span_mix)
open U184 (phys)
open U188 (center)
open U67 (entries_eq symmetric)
open U143 (block Tail)
def α : U175.Index := ![(0,0),(0,2),(0,3)]
def β : U175.Index := fun _ => (1,1)
def E {R : Type*} [CommRing R] (j : Fin 3) : FourMatrix R :=
  let t:R:=if j=0 then -1 else 0
  block 0 ![-1,t+(if j=1 then 1 else 0),t+(if j=2 then 1 else 0)] (fun _ => t)
set_option maxHeartbeats 2400000 in
theorem basis {k : Type*} [Field k] [CharP k 3] (j : Fin 3) :
    E j=combine (fun i => phys (center (k:=k) i))
      (![![1,1,1],![1,-1,-1],![1,0,-1]] j) := by
  fin_cases j <;> refine Matrix.ext ?_ <;>
    simp [everyFour,E,block,combine,Fin.sum_univ_three,center,phys,entries_eq,symmetric] <;> and_intros <;> grobner
variable {O : Type*} [CommRing O] [IsLocalRing O]
set_option maxHeartbeats 2400000 in
theorem normalized [CharP (ResidueField O) 3] (A : Fin 3 → FourMatrix O)
    (inside : ∀ j,inFrame (mapped (residue O) A) (phys (center j))) :
    ∃ M : Fin 3 → FourMatrix O,∀ j,inFrame A (M j) ∧ (M j).map (residue O)=E j ∧
      ∀ l,U175.read α β j (M j) l=if j=l then 1 else 0 := by
  apply U175.normalize
  · intro j
    rw [basis]
    exact span_mix _ _ _ inside
  · intro i j l
    fin_cases i <;> fin_cases l <;> simp [U175.read,α,β,E,block]
def coeff {R : Type*} [CommRing R] (s : Fin 3 → R) (a x y : R) :=
  a*s 0+x*s 1+y*s 2
def tail {R : Type*} [CommRing R] (T : Fin 3 → Tail R) (a x y : R) : Tail R :=
  fun i => a*T 0 i+x*T 1 i+y*T 2 i
def spokes {R : Type*} [CommRing R] (z : Fin 3 → R) (a x y : R) :=
  ![x+coeff z a x y,x+y,x-y]
structure Data (s z : Fin 3 → O) (T : Fin 3 → Tail O) : Prop where
  red : ∀ j,residue O (s j)=(if j=0 then -1 else 0) ∧ residue O (z j)=0 ∧
    T j 0=0 ∧ ∀ i,residue O (T j i)=0
  law : ∀ a x y t : O,(Matrix.of fun i j => t+block a (spokes z a x y) (tail T a x y) i j).permanent=
    24*(t-coeff s a x y)^4
end U168
namespace U169
open Matrix IsLocalRing U68.IntegralReduction
open U168
open U89 (subtract shifted)
open U140 (inFrame)
open U143 (block Tail)
open U184 (phys)
open U188 (center)
def turn {R : Type*} [AddGroup R] (s : Fin 3 → R) := ![s 0,s 1+s 2,s 1-s 2]
def bottom {R : Type*} [CommRing R] (M : FourMatrix R) :=
  U96.tail (U96.diag M) (U96.edge M)
variable {O : Type*} [CommRing O] [IsLocalRing O]
set_option maxHeartbeats 2500000 in
private theorem combine_eq (N : Fin 3 → FourMatrix O) (sy : ∀ l i j,N l i j=N l j i)
    (head : ∀ j l,N j 0 (α l).2=if j=l then 1 else 0)
    (a x y : O) :
    combine N ![a,x+y,x-y]=block a
      (spokes (turn (fun j => N j 0 1)-![0,1,0]) a x y)
      (tail (turn (fun j => bottom (N j))) a x y) := by
  have h (j) : N j 0 0=(if j=0 then 1 else 0) := head j 0
  have b (j) : N j 0 2=(if j=1 then 1 else 0) := head j 1
  have c (j) : N j 0 3=(if j=2 then 1 else 0) := head j 2
  let D:=combine N ![a,x+y,x-y]
  have s (i j) : D i j=D j i := by simp only [D,combine,Matrix.of_apply,sy _ i j]
  refine (U96.split D s).trans ?_
  congr 1
  · simp [D,combine,Fin.sum_univ_three,h]
  · funext i; fin_cases i <;>
      simp [D,combine,Fin.sum_univ_three,U96.spoke,spokes,coeff,turn,b,c] <;> ring
  · funext i; fin_cases i <;>
      simp [D,combine,Fin.sum_univ_three,bottom,U96.tail,U96.diag,
        U96.edge,tail,turn] <;> ring
set_option maxHeartbeats 2500000 in
theorem extract {F : Type*} [Field F] [CharZero F] [CharP (ResidueField O) 3]
    (f : O →+* F) (inj : Function.Injective f) (A : Fin 3 → FourMatrix O)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (inside : ∀ i,inFrame (mapped (residue O) A) (phys (center i))) :
    ∃ s z T,Data (O:=O) s z T := by
  obtain ⟨M,m⟩:=normalized A inside
  let u:=fun j => M j 1 1
  let N:=fun j => subtract (M j) (u j)
  have r (j i l) : residue O (M j i l)=E j i l :=
    congrArg (fun B => B i l) (m j).2.1
  have n (l i j) : N l i j=N l j i := by
    obtain ⟨x,h⟩:=(m l).1
    simp only [N,subtract,of_apply,h,combine,sy _ i j]
  have p (j l) : N j 0 (α l).2=if j=l then 1 else 0 := by
    have e:=(m j).2.2 l
    fin_cases l <;> exact e
  refine ⟨turn u,turn (fun j => N j 0 1)-![0,1,0],turn (fun j => bottom (N j)),?_,?_⟩
  · intro j
    have a (l) : residue O (N l 0 1)= -1-(if l=0 then 1 else 0)*(-1:ResidueField O) := by
      fin_cases l <;> simp [N,subtract,u,r,E,block]
    have b (l i) : residue O (bottom (N l) i)=0 := by
      fin_cases i <;> simp [bottom,U96.tail,U96.diag,U96.edge,
        N,subtract,u,r,E,block]
    have c (l) : bottom (N l) 0=0 := by
      simp [bottom,U96.tail,U96.diag,N,subtract,u]
    fin_cases j <;> simp [turn,a,b,c,u,r,E,block] <;> reduce_mod_char!
  · intro a x y t
    have h:=shifted f inj A lv M (fun j => (m j).1) u ![a,x+y,x-y] t
    rw [combine_eq N n p] at h
    rw [show coeff (turn u) a x y= ![a,x+y,x-y] ⬝ᵥ u by
      simp [coeff,turn,dotProduct,Fin.sum_univ_three]; ring]
    exact h
end U169
namespace U174
open IsLocalRing U168 U176
open U143 (Tail permTail cofForm)
open U75 (Q C F)
variable {O : Type*} [CommRing O] [IsLocalRing O]
structure Scaled (s z : Fin 3 → O) (T : Fin 3 → Tail O)
    (q k : O) (u : Fin 3 → O) (V : Fin 3 → Tail O) : Prop where
  data : Data s z T
  nq : q≠0
  tiny : residue O q=0
  three : 3=q^12*k
  zu : ∀ j,z j=q^(if j=0 then 2 else 1 : ℕ)*u j
  tv : ∀ j i,T j i=q^(if j=0 then 4 else 2 : ℕ)*V j i
  nontrivial : (∃ j,u j=1) ∨ ∃ j i,V j i=1
variable [IsDomain O] [CharZero O] [ValuationRing O] [CharP (ResidueField O) 3]
private theorem gap {s z : Fin 3 → O} {T : Fin 3 → Tail O} (h : Data s z T)
    (q r : O) (V : Tail O) (zu : z 0=q^2*r) (tv : ∀ i,T 0 i=q^4*V i) :
    q^12 ∣ (3:O) := by
  rw [show q^12=(q^6)^2 by ring]
  apply U94.gap _ (-s 0) (by simp [(h.red 0).1])
  have p:=(U75.equations _ _ _ _ (h.law 1 0 0)).2.2.2
  refine ⟨F 1 ![r,0,0] V,?_⟩
  simp [coeff,spokes,tail] at p
  rw [show 24*(-s 0)^4=24*(s 0)^4 by ring,← p]
  simp [F,permTail,cofForm,tail,zu,tv]
  ring
variable {K Γ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ]
theorem choose (v : Valuation K Γ) [CharP (ResidueField v.valuationSubring) 3]
    {s z : Fin 3 → v.valuationSubring} {T : Fin 3 → Tail v.valuationSubring} (h : Data s z T) :
    ∃ q k u V,Scaled s z T q k u V := by
  let d : Fin 3 × Option (Fin 6) → v.valuationSubring := fun p => p.2.elim (z p.1) (T p.1)
  let w : Fin 3 × Option (Fin 6) → ℕ := fun p =>
    p.2.elim (if p.1=0 then 2 else 1) (fun _ => if p.1=0 then 4 else 2)
  have a (p) : w p≠0 := by
    obtain ⟨j,o⟩:=p
    cases o <;> fin_cases j <;> simp [w]
  have b (p) : residue _ (d p)=0 := by
    obtain ⟨j,o⟩:=p
    cases o with
    | none => exact (h.red j).2.1
    | some i => exact (h.red j).2.2.2 i
  obtain ⟨q,t,y,nq,tiny,e,g,m⟩:=U177.weighted v d w a b
  let u:=fun j => y (j,none)
  let V:=fun j i => y (j,some i)
  obtain ⟨k,r⟩:=gap h q (u 0) (V 0) (g (0,none)) (fun i => g (0,some i))
  have nq2 : q^2 ∣ (3:v.valuationSubring) := ⟨q^10*k,by rw [r]; ring⟩
  refine ⟨q,k,u,V,h,nq,tiny,r,fun j => g (j,none),fun j i => g (j,some i),?_⟩
  obtain ⟨⟨j,o⟩,p⟩:=m.resolve_left (U94.primitive nq tiny e nq2)
  cases o with
  | none => exact Or.inl ⟨j,p⟩
  | some i => exact Or.inr ⟨j,i,p⟩
def vec (q : O) (u : Fin 3 → O) (a x y : O) :=
  ![x+a*u 0+q*(x*u 1+y*u 2),x+y,x-y]
theorem equations {s z u : Fin 3 → O} {T V : Fin 3 → Tail O} {q k : O}
    (h : Scaled s z T q k u V) (a x y : O) :
    let b:=vec q u a x y
    let H:=tail V a x y
    let r:=coeff s a (q^2*x) (q^2*y)
    qform q a b H=24*q^8*k*r^2 ∧ cform q a b H= -32*k*q^4*r^3 ∧ F a b H=8*k*r^4 := by
  have e:=U75.equations _ _ _ _ (h.data.law a (q^2*x) (q^2*y))
  have p : spokes z a (q^2*x) (q^2*y)=q^2 • vec q u a x y := by
    funext j; fin_cases j <;> simp [spokes,coeff,vec,h.zu,smul_eq_mul] <;> ring
  have r : tail T a (q^2*x) (q^2*y)=q^4 • tail V a x y := by
    funext j; simp [tail,h.tv,smul_eq_mul]; ring
  rw [p,r] at e
  exact rescale _ _ _ _ _ _ h.nq h.three e.2.1 e.2.2.1 e.2.2.2
end U174
namespace U173
open IsLocalRing U168 U174 U176
open U143 (Tail derivative permTail cofForm)
open U75 (total sumK dot quad lin F)
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsDomain O] [CharZero O] [ValuationRing O]
  [CharP (ResidueField O) 3]
variable {s z u : Fin 3 → O} {T V : Fin 3 → Tail O} {q k : O}
def err (q k r : O) (b : Fin 3 → O) (A : Tail O) :=
  24*q^6*k*r^2-2*(lin b*total A-dot A b)-q^2*sumK A
theorem divide (h : Scaled s z T q k u V) (a x y : O) :
    a*total (tail V a x y)+(lin (vec q u a x y))^2=
      q^2*err q k (coeff s a (q^2*x) (q^2*y)) (vec q u a x y) (tail V a x y) := by
  have p:=(equations h a x y).1
  unfold qform at p
  unfold err
  linear_combination p
theorem carry (h : Scaled s z T q k u V) : q^2 ∣ total (V 2)+2*q*u 0*u 2 := by
  let E:=fun a y => err q k (coeff s a (q^2*0) (q^2*y)) (vec q u a 0 y) (tail V a 0 y)
  have f (a y) : a*total (tail V a 0 y)+(lin (vec q u a 0 y))^2=q^2*E a y :=
    divide h a 0 y
  have p:=f 1 1; have r:=f 1 0; have t:=f 0 1
  refine ⟨E 1 1-E 1 0-E 0 1,?_⟩
  simp [total,tail,lin,vec] at p r t ⊢
  linear_combination p-r-t
variable {K : Type*} [Field K]
structure Reduced (k : K) (u : Fin 3 → K) (V : Fin 3 → Tail K) : Prop where
  zero : ∀ j,V j 0=0
  unit : (∃ j,u j=1) ∨ ∃ j i,V j i=1
  first : ∀ x y,(x*u 1+y*u 2)^2+dot (tail V 0 x y) ![x,x+y,x-y]=0
  values : ∀ a x y,let A:=tail V a x y; let b:=vec 0 u a x y
                   a*total A+(lin b)^2=0 ∧
                   a*sumK A+quad A b-2*lin b*dot A b+total A*lin b^2=0 ∧
                   F a b A=8*k*a^4
set_option maxHeartbeats 2500000 in
theorem reduce (h : Scaled s z T q k u V) :
    Reduced (residue O k) (residue O ∘ u) (fun i j => residue O (V i j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    have d:=h.tv j 0
    rw [(h.data.red j).2.2.1] at d
    rw [(mul_eq_zero.mp d.symm).resolve_left (pow_ne_zero _ h.nq),map_zero]
  · rcases h.nontrivial with ⟨j,e⟩|⟨j,i,e⟩
    · exact Or.inl ⟨j,by simp [e]⟩
    · exact Or.inr ⟨j,i,by simp [e]⟩
  · intro x y
    obtain ⟨a,rfl⟩:=residue_surjective x
    obtain ⟨b,rfl⟩:=residue_surjective y
    have l : lin (vec q u 0 a b)=q*(q^11*k*a+a*u 1+b*u 2) := by
      simp [lin,vec]
      linear_combination a*h.three
    have p:=divide h 0 a b
    rw [l,zero_mul,zero_add,mul_pow] at p
    have r:=congrArg (residue O) (mul_left_cancel₀ (pow_ne_zero 2 h.nq) p)
    simp [err,lin,total,vec,dot,tail,map_ofNat,h.tiny] at r
    simp [dot,tail]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) r
  · intro a x y
    obtain ⟨a,rfl⟩:=residue_surjective a
    obtain ⟨x,rfl⟩:=residue_surjective x
    obtain ⟨y,rfl⟩:=residue_surjective y
    obtain ⟨p,r,t⟩:=equations h a x y
    have b (i j : O) (e : i=j) := congrArg (residue O) e
    have g:=b _ _ p; have l:=b _ _ r; have w:=b _ _ t
    simp [qform,cform,F,permTail,cofForm,U75.K,total,sumK,derivative,lin,quad,
      dot,vec,tail,coeff,map_ofNat,h.tiny,(h.data.red 0).1] at g l w ⊢
    rw [show (-(residue O a))^4=(residue O a)^4 by ring] at w
    exact ⟨g,l,w⟩
end U173
namespace U167
open Matrix IsLocalRing U168 U174
open U143
open U75 (total sumK lin dot quad L Q C F)
variable {O : Type*} [CommRing O] [IsDomain O] [CharZero O]
set_option maxHeartbeats 2200000 in
private theorem first (d r n : O) (D T : Tail O) (v : Fin 3 → O)
    (h : ∀ t : O,(block d (t • v) (D+t • T)).permanent=24*(r+t*n)^4) :
    d*derivative D T=96*n*r^3 := by
  let u:=cofForm (D+T) v-cofForm D v-cofForm T v
  have e (t : O) :
      d*(permTail D+t*derivative D T+t^2*derivative T D+t^3*permTail T)+
        t^2*(cofForm D v+t*u+t^2*cofForm T v)=24*(r+t*n)^4 := by
    rw [← h,permanent_block,U95.path]
    congr 1
    simp [u,cofForm,smul_eq_mul]; ring
  apply mul_left_cancel₀ (show (12:O)≠0 by norm_num)
  linear_combination 8*(e 1-e (-1))-e 2+e (-2)
variable [IsLocalRing O]
set_option maxHeartbeats 2200000 in
theorem end_block (q k d r n x l w : O) (D T : Tail O) (v : Fin 3 → O)
    (nq : q≠0) (z : residue O q=0) (e : 3=q^12*k)
    (u : derivative D T=q^5*l) (nl : residue O l≠0) (nw : residue O w≠0)
    (p : permTail (D+(q*x) • (fun _ => 1))=q^9*w)
    (m : ∀ t,(Matrix.of fun i j => t+block d 0 D i j).permanent=24*(t-r)^4)
    (h : ∀ t : O,(block d (t • v) (D+t • T)).permanent=24*(r+t*n)^4) : False := by
  obtain ⟨a,b,c,f⟩:=U75.equations _ _ _ _ m
  have h0 : d*permTail D=24*r^4 := by simpa [F,cofForm] using f
  have h1 : permTail D+d*sumK D= -96*r^3 := by simpa [C,quad,lin,dot] using c
  obtain ⟨rfl,rfl⟩:=U149.diagonal q k l _ d r n _ _ nq z e u nl h0 h1 (first _ _ _ _ _ _ h)
  have y : total D=0 := by simpa [L,lin] using a
  have t : sumK D=0 := by simpa [Q,lin,dot] using b
  have g : permTail D=0 := by simpa using h1
  have u1 : derivative (fun _ => 1) D=0 := by
    unfold total at y
    unfold derivative
    linear_combination 2*y
  apply U149.final_value q k w x nq z e nw
  rw [← p,U95.path,g,show derivative D (fun _ => 1)=0 from t,u1]
  simp [permTail]; ring
def shift (A : Tail O) (x : O) : Tail O := fun i => A i-x
set_option maxHeartbeats 2200000 in
theorem finish {s z u : Fin 3 → O} {T V : Fin 3 → Tail O} {q k : O}
    (h : Scaled s z T q k u V)
    (p : ∃ w,residue O w≠0 ∧ permTail (tail T (-u 1) (q*u 0) 0)=q^9*w)
    (l : ∃ b,residue O b≠0 ∧ derivative (shift (tail T (-u 1) (q*u 0) 0) (q*u 0)) (T 2)=q^5*b) : False := by
  obtain ⟨w,nw,p⟩:=p
  obtain ⟨b,nb,l⟩:=l
  let x:=q*u 0
  let a:= -u 1
  let D:=shift (tail T a x 0) x
  let r:=x+coeff s a x 0
  have sp (y : O) : spokes z a x y= ![x+y*(q*u 2),x+y,x-y] := by
    funext j; fin_cases j <;> simp [spokes,coeff,h.zu,x,a] <;> ring
  refine end_block q k (a-x) r (s 2) (u 0) b w D (T 2) ![q*u 2,1,-1]
    h.nq h.tiny h.three l nb nw ?_ ?_ ?_
  · rw [show D+(q*u 0) • (fun _ => 1)=tail T a x 0 by
      funext i; simp [D,shift,x,smul_eq_mul]]
    exact p
  · intro t
    rw [show t-r=t-x-coeff s a x 0 by unfold r; ring,← h.data.law,sp]
    congr 1
    refine Matrix.ext ?_; simp [everyFour,block,D,shift] <;> and_intros <;> ring
  · intro t
    rw [show (r+t*s 2)^4=(-x-coeff s a x t)^4 by unfold r coeff; ring,← h.data.law,sp]
    congr 1
    refine Matrix.ext ?_; simp [everyFour,block,D,shift,tail,smul_eq_mul] <;> and_intros <;> ring
end U167
namespace U170
open IsLocalRing U168 U174
open U143 (Tail permTail derivative)
open U75 (total)
open U167 (shift)
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [ValuationRing O]
  [CharZero O] [CharP (ResidueField O) 3]
set_option maxHeartbeats 2400000 in
private theorem lead (q r u c : O) (H Y : Tail O) (p : total Y+2*q*r*u=q^2*c) :
    let J : Tail O:=fun _ => -r
    derivative (shift (q^3 • H) (q*r)) (q^2 • Y)=
      q^5*(q^3*derivative H Y+q*(derivative (H+J) Y-derivative H Y-derivative J Y)+
        2*r^2*(q*c-2*r*u)) := by
  dsimp only
  unfold total at p
  simp [derivative,shift,smul_eq_mul]
  linear_combination 2*q^4*r^2*p
set_option maxHeartbeats 2400000 in
theorem finish {s z u : Fin 3 → O} {T V : Fin 3 → Tail O} {q k : O}
    (h : Scaled s z T q k u V) (r : residue O (u 0)≠0) (e : residue O (u 2)≠0)
    (v : permTail (residue O ∘ V 1)≠0) : False := by
  let H : Tail O:=fun i => -q*u 1*V 0 i+u 0*V 1 i
  have a : tail T (-u 1) (q*u 0) 0=q^3 • H := by
    funext i
    simp [tail,H,h.tv,smul_eq_mul]; ring
  have b : T 2=q^2 • V 2 := by funext i; simp [h.tv,smul_eq_mul]
  apply U167.finish h
  · refine ⟨permTail H,?_,?_⟩
    · have w : residue O (permTail H)=residue O (u 0)^3*permTail (residue O ∘ V 1) := by
        simp [permTail,H,h.tiny,map_ofNat]; ring
      rw [w]
      exact mul_ne_zero (pow_ne_zero _ r) v
    · rw [a]
      simp [permTail,smul_eq_mul]; ring
  · obtain ⟨c,p⟩:=U173.carry h
    rw [a,b]
    let J : Tail O:=fun _ => -u 0
    refine ⟨q^3*derivative H (V 2)+q*(derivative (H+J) (V 2)-derivative H (V 2)-derivative J (V 2))+
      2*(u 0)^2*(q*c-2*u 0*u 2),?_,lead q _ _ c H _ p⟩
    have n : (2:ResidueField O)≠0 := by
      rw [show (2:ResidueField O)= -1 by linear_combination CharP.cast_eq_zero (ResidueField O) 3]
      simp
    simp [h.tiny,n,r,e,map_ofNat]
end U170
namespace U172
open U173 U168 U174
open U143 (Tail permTail derivative cofForm)
open U75 (total dot sumK quad lin F)
variable {k : Type*} [Field k] [CharP k 3]
def n (A : Tail k) := A 1-A 2+A 3-A 4
def m (A : Tail k) := A 1+A 2+A 5
def u (A : Tail k) := A 3+A 4
def v (A : Tail k) := A 3-A 4
def W (s n m u v : k) : Tail k :=
  ![0,s+m-n+u+v,s+m+n+u-v,-u-v,-u+v,s-m+u]
private theorem read {A : Tail k} (h : A 0=0) : A=W (total A) (n A) (m A) (u A) (v A) := by
  funext i
  fin_cases i <;> simp [W,total,n,m,u,v,h] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
def mix (R D Y : Tail k) (a x y : k) := fun i => a*R i+x*D i+y*Y i
def C (r : k) (R D Y : Tail k) (a x y : k) :=
  a*sumK (mix R D Y a x y)+quad (mix R D Y a x y) ![x,x+y-a*r,x-y-a*r]
def B (r : k) (R D Y : Tail k) (a x y : k) :=
  F a ![x+a*r,x+y,x-y] (mix R D Y a x y)
def laws (r K : k) (R D Y : Tail k) :=
  ∀ a x y,C r R D Y a x y=0 ∧ B r R D Y a x y=8*K*a^4
set_option maxHeartbeats 3000000 in
private theorem translate (b : Fin 3 → k) (A : Tail k) :
    quad A b-2*lin b*dot A b+total A*(lin b)^2=quad A (fun i => b i-lin b) := by
  simp [quad,lin,dot,total]; ring
set_option maxHeartbeats 3000000 in
theorem actual {K : k} {z : Fin 3 → k} {V : Fin 3 → Tail k} (h : Reduced K z V) :
    laws (z 0) K (V 0) (V 1) (V 2) := by
  intro a x y
  obtain ⟨_,p,q⟩:=h.values a x y
  let b:=vec 0 z a x y
  have e : (fun i => b i-lin b)= ![x,x+y-a*z 0,x-y-a*z 0] := by
    funext i
    fin_cases i <;> simp [b,vec,lin] <;> apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
  refine ⟨?_,by unfold B; change F a _ (tail V a x y)=_; simpa [vec] using q⟩
  unfold C
  rw [← e,← translate]
  change a*sumK (tail V a x y)+(quad (tail V a x y) b-2*lin b*dot (tail V a x y) b+
    total (tail V a x y)*lin b^2)=0
  unfold b
  linear_combination p
set_option maxHeartbeats 3000000 in
theorem first_shape {K : k} {z : Fin 3 → k} {V : Fin 3 → Tail k} (h : Reduced K z V) :
    z 1=0 ∧ V 0=W (-(z 0)^2) (n (V 0)) (m (V 0)) (u (V 0)) (v (V 0)) ∧
    V 1=W 0 0 (-(z 2)^2) (u (V 1)) (v (V 1)) ∧
    V 2=W 0 (-(z 2)^2) 0 (u (V 2)) (v (V 2)) := by
  have s (x y : k) : total (V 0)+x*total (V 1)+y*total (V 2)+(z 0)^2=0 := by
    have p:=(h.values 1 x y).1
    simp [total,tail,vec,lin] at p ⊢
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have a : total (V 0)= -(z 0)^2 := by linear_combination s 0 0
  have b : total (V 1)=0 := by linear_combination s 1 0-s 0 0
  have c : total (V 2)=0 := by linear_combination s 0 1-s 0 0
  have f (x y : k) : (x*z 1+y*z 2)^2+y*(x*n (V 1)+y*n (V 2))=0 := by
    have p:=h.first x y
    unfold total at b c
    simp [tail,dot,n] at p ⊢
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p-x^2*b-x*y*c
  have j : z 1=0 := by simpa using f 1 0
  have d : n (V 2)= -(z 2)^2 := by linear_combination f 0 1
  have g : n (V 1)=0 := by
    have p:=f 1 1
    rw [j] at p
    linear_combination p-f 0 1
  have t (x : k) : x*m (V 1)+m (V 2)+x*(z 2)^2=0 := by
    have p:=(actual h 0 x 1).1
    unfold total at b c
    unfold n at d g
    simp [C,mix,quad,m] at p ⊢
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p-x^3*b-x^2*c+x^2*g+x*d
  have l : m (V 2)=0 := by simpa using t 0
  have w : m (V 1)= -(z 2)^2 := by linear_combination t 1-l
  refine ⟨j,?_,?_,?_⟩
  · simpa only [a] using read (h.zero 0)
  · simpa only [b,g,w] using read (h.zero 1)
  · simpa only [c,d,l] using read (h.zero 2)
end U172
namespace U171
open U172
open U143 (Tail permTail derivative cofForm)
open U75 (total sumK quad F)
variable {k : Type*} [Field k] [CharP k 3]
def D (l n : k) := W 0 0 (-l) l (-n)
def Y (l n : k) := W 0 (-l) 0 n 0
def R (r l n u v : k) := W (-(r^2)) 0 (l^2+l*r-n^2) u v
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
theorem axes {r K l b m n v : k} {A : Tail k}
    (h : laws r K A (W 0 0 (-l) b m) (W 0 (-l) 0 n v)) : v=0 ∧ b=l ∧ m= -n := by
  have f (x y : k) := (h 0 x y).2
  have a : b^2=l^2 := by
    have p:=f 1 0
    simp [B,F,mix,W,cofForm] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have z : v^2=0 := by
    have p:=f 0 1
    simp [B,F,mix,W,cofForm] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have zv : v=0 := by simpa using z
  subst v
  have p:=f 1 1; have q:=f 1 (-1); have t:=f 1 0
  simp [B,F,mix,W,cofForm] at p q t
  have e : -(l-b)*(m+n)=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p-q
  have w : (m+n)^2+l*b-l^2=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -p-q-t
  have bl : b=l := by
    by_contra u
    have g:=(mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm u)))
    rw [g] at w
    have j : l*(b-l)=0 := by linear_combination w
    have y:=(mul_eq_zero.mp j).resolve_right (sub_ne_zero.mpr u)
    subst l
    exact u (by simpa using a)
  subst b
  have z : (m+n)^2=0 := by linear_combination w
  have t0 : m+n=0 := by simpa using z
  exact ⟨rfl,rfl,by linear_combination t0⟩
def c1 (r : k) (A B E : Tail k) (x y : k) :=
  C r A B E (-1) x y-C r A B E 1 x y-C r A B E 1 0 0
def c2 (r : k) (A B E : Tail k) (x y : k) :=
  -C r A B E (-1) x y-C r A B E 1 x y-C r A B E 0 x y
def odd (r : k) (A D Y : Tail k) (x y : k) :=
  B r A D Y (-1) x y-B r A D Y 1 x y
def evenF (r : k) (A D Y : Tail k) (x y : k) :=
  -B r A D Y (-1) x y-B r A D Y 1 x y-B r A D Y 0 x y-B r A D Y 1 0 0
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
theorem zeros {r K : k} {A D Y : Tail k} (h : laws r K A D Y) (x y : k) :
    c1 r A D Y x y=0 ∧ c2 r A D Y x y=0 ∧ odd r A D Y x y=0 ∧ evenF r A D Y x y=0 := by
  have c (a x y : k):= (h a x y).1
  have b (a x y : k):= (h a x y).2
  simp [c1,c2,odd,evenF,c,b] <;> ring_nf <;> reduce_mod_char! <;> simp
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
theorem middle {r K l n a b u v : k}
    (h : laws r K (W (-(r^2)) a b u v) (D l n) (Y l n)) :
    r*(r+l)=0 ∧ a=0 ∧ b=l^2+l*r-n^2 := by
  have p:=(zeros h 1 0).1
  have q:=(zeros h 0 1).1
  have t:=(zeros h 1 1).1
  simp [c1,C,sumK,derivative,quad,mix,D,Y,W] at p q t
  exact ⟨by linear_combination (norm := ring_nf <;> reduce_mod_char!) -p,
    by linear_combination (norm := ring_nf <;> reduce_mod_char!) -t+p+q,
    by linear_combination (norm := ring_nf <;> reduce_mod_char!) q⟩
end U171
namespace U165
open U172 U171 U173
open U143 (Tail permTail derivative cofForm)
open U75 (sumK quad F)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
private theorem zero_case {K l n u v : k} (h : laws 0 K (R 0 l n u v) (D l n) (Y l n)) :
    v=0 ∧ n=0 ∧ l=0 ∧ u=0 := by
  have a : -l^3+l*n^2-l*u=0 := by
    have p:=(zeros h 1 0).2.1
    simp [-neg_eq_zero,c2,C,sumK,derivative,quad,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have b : -n*u-l*v=0 := by
    have p:=(zeros h 0 1).2.1
    simp [-neg_eq_zero,c2,C,sumK,derivative,quad,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have e : v*(v-l*n)=0 := by
    have p:=(zeros h 0 1).2.2.2
    simp [-neg_eq_zero,evenF,B,F,permTail,cofForm,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have zv : v=0 := by
    by_contra t
    have f:=sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left t)
    have q:=mul_ne_zero_iff.mp (show l*n≠0 by rw [← f]; exact t)
    rw [f] at b
    have w : u= -l^2 := by
      apply mul_left_cancel₀ q.2
      linear_combination -b
    exact mul_ne_zero q.1 (pow_ne_zero 2 q.2) (by linear_combination a+l*w)
  subst v
  have zn : n^3=0 := by
    have p:=(zeros h 0 1).2.2.1
    simp [-neg_eq_zero,odd,B,F,permTail,cofForm,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have y : n=0 := by simpa using zn
  subst n
  have f : -l*u=0 := by
    have p:=(zeros h 1 0).2.2.1
    simp [-neg_eq_zero,odd,B,F,permTail,cofForm,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have g : l^3=0 := by linear_combination f-a
  have j : l=0 := by simpa using g
  subst l
  have t : u^2=0 := by
    have p:=(h 1 0 0).1
    simp [-neg_eq_zero,C,sumK,derivative,quad,mix,D,Y,R,W] at p
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  exact ⟨rfl,rfl,rfl,by simpa using t⟩
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
private theorem nonzero_case {K l n u v : k} (nl : l≠0)
    (h : laws (-l) K (R (-l) l n u v) (D l n) (Y l n)) : n=0 := by
  have p:=(zeros h 1 0).2.1
  simp [-neg_eq_zero,c2,C,sumK,derivative,quad,mix,D,Y,R,W] at p
  have z : l*n^2=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  simpa using (mul_eq_zero.mp z).resolve_left nl
set_option maxHeartbeats 3400000 in
set_option maxRecDepth 12000 in
theorem result {K : k} {z : Fin 3 → k} {V : Fin 3 → Tail k} (h : Reduced K z V) :
    z 0≠0 ∧ z 2≠0 ∧ permTail (V 1)≠0 := by
  obtain ⟨a,b,c,d⟩:=first_shape h
  have f:=actual h
  rw [b,c,d] at f
  let n0:=u (V 2)
  let l:=(z 2)^2
  obtain ⟨w,x,y⟩:=axes f
  rw [w,x,y] at f
  have e : V 1=D l n0 := c.trans (by rw [x,y]; rfl)
  have g : V 2=Y l n0 := d.trans (by rw [w]; rfl)
  obtain ⟨t,i,j⟩:=middle f
  rw [i,j] at f
  have m : V 0=R (z 0) l n0 (u (V 0)) (v (V 0)) := b.trans (by rw [i,j]; rfl)
  change laws (z 0) K (R (z 0) l n0 (u (V 0)) (v (V 0))) (D l n0) (Y l n0) at f
  have nz : z 0≠0 := by
    intro r
    rw [r] at f m
    obtain ⟨vv,nn,ll,uu⟩:=zero_case f
    have zz : z 2=0 := by simpa [l] using ll
    rw [vv,nn,ll,uu] at m
    rw [nn,ll] at e g
    rcases h.unit with ⟨p,hp⟩|⟨p,q,hp⟩
    · fin_cases p <;> simp [r,a,zz] at hp
    · fin_cases p <;> fin_cases q <;> simp [m,e,g,R,D,Y,W] at hp
  have r : z 0= -l := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp t).resolve_left nz)
  have nl : l≠0 := by intro p; exact nz (by rw [r,p,neg_zero])
  rw [r] at f
  have nn:=nonzero_case nl f
  refine ⟨nz,fun p => nl (by simp [l,p]),?_⟩
  rw [e,nn]
  have q : permTail (D l 0)=l^3 := by
    apply sub_eq_zero.mp
    simp [permTail,D,W]
    ring_nf
    reduce_mod_char!
  rw [q]
  exact pow_ne_zero _ nl
end U165
namespace U166
open Matrix IsLocalRing U68.IntegralReduction
open U184 U186
open U188 (occurs center)
open U144 (rows rows_level)
open U140 (inFrame)
variable {K Γ : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LinearOrderedCommGroupWithZero Γ]
theorem impossible (v : Valuation K Γ) [CharP (ResidueField v.valuationSubring) 3]
    (f : v.valuationSubring →+* K) (inj : Function.Injective f)
    (A : Fin 3 → FourMatrix v.valuationSubring)
    (sy : ∀ q i j,A q i j=A q j i) (lv : ∀ z,translated (combine (mapped f A) z) 1=24) :
    ¬occurs (frame A) center := by
  rintro ⟨e,cover⟩
  let O:=v.valuationSubring
  let B:=rows A e
  have inside (i) : inFrame (mapped (residue O) B) (phys (center i)) := by
    obtain ⟨x,h⟩:=cover i
    refine ⟨x,?_⟩
    rw [← h,phys_mix,funext (physical f inj A sy lv)]
    rfl
  obtain ⟨s,z,T,h⟩:=U169.extract f inj B (fun q i j => sy q _ _) (rows_level f A lv e) inside
  obtain ⟨q,k,u,V,p⟩:=U174.choose v h
  obtain ⟨r,a,b⟩:=U165.result (U173.reduce p)
  exact U170.finish p r a b
end U166
namespace U160
variable {k : Type*} [Field k] [CharP k 3]
theorem classify {x y t : k} (g : x*y-y^2-t*(t+1)=0)
    (w : (t-1)*x+(t+1)*y=0) (c : x^3+t*y=0) :
    (x=0 ∧ y=0 ∧ (t=0 ∨ t= -1)) ∨ (t^2= -1 ∧ y^2=1 ∧ x=t*y) := by
  have cube (u : k) (z : u^3=0) : u=0 := by
    by_contra h
    exact pow_ne_zero 3 h z
  by_cases z : t=0
  · subst t
    have h:=cube x (by simpa using c)
    exact Or.inl ⟨h,by linear_combination w+h,Or.inl rfl⟩
  have a : y^2=t^2-1 := sub_eq_zero.mp ((mul_eq_zero.mp (show t*(y^2-(t^2-1))=0 by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (t-1)*g-y*w)).resolve_left z)
  have b : x*y+(t+1)^2=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) g+a
  have d : ((t+1)*(t^2+1))^2=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!)
      (x*y+(t+1)^2)^2*b-y^3*c+t*(y^2+t^2-1)*a
  rcases mul_eq_zero.mp (sq_eq_zero_iff.mp d) with h|h
  · have v : y=0 := sq_eq_zero_iff.mp (by linear_combination a+(t-1)*h)
    exact Or.inl ⟨cube x (by simpa [v] using c),v,Or.inr (by linear_combination h)⟩
  · have v : y^2=1 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) a+h
    refine Or.inr ⟨by linear_combination h,v,?_⟩
    linear_combination (norm := ring_nf <;> reduce_mod_char!) y*(b-h)-x*v
end U160
namespace U161
open U143 U65
variable {O : Type*} [CommRing O] [IsDomain O]
def rows (T D : Tail O) (r : O) : Prop :=
  T 0*D 0+T 3*D 3+T 4*D 4=r ∧
  T 1*D 1+T 3*D 3+T 5*D 5=r ∧
  T 2*D 2+T 4*D 4+T 5*D 5=r
def squares (T D : Tail O) (m : O) : Prop :=
  (T 2*D 4-T 4*D 0-T 5*D 3)^2=2*(T 5)^2*(D 0*D 1+(D 3)^2-T 2*m) ∧
  (T 2*D 5-T 5*D 1-T 4*D 3)^2=2*(T 4)^2*(D 0*D 1+(D 3)^2-T 2*m)
theorem support {T D : Tail O} {δ m : O} (nz : δ≠0) (p : permTail T=δ^2*m)
    (h : ∀ j,cofs T j=δ*D j) : rows T D (δ*m) ∧ squares T D m := by
  have r : rows T (cofs T) (permTail T) := by
    simp [rows,cofs,permTail] <;> ring_nf <;> simp
  have s : squares T (cofs T) (permTail T) := by
    simp [squares,cofs,permTail] <;> ring_nf <;> simp
  unfold rows at r
  unfold squares at s
  simp only [h,p] at r s
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · apply mul_left_cancel₀ nz
    linear_combination r.1
  · apply mul_left_cancel₀ nz
    linear_combination r.2.1
  · apply mul_left_cancel₀ nz
    linear_combination r.2.2
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination s.1
  · apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    linear_combination s.2
theorem single {D : Tail O} {m : O} (r : rows ![0,0,-1,0,0,0] D 0)
    (s : squares ![0,0,-1,0,0,0] D m) : D 2=0 ∧ D 4=0 ∧ D 5=0 := by
  simpa [rows,squares,and_assoc] using And.intro r s
theorem push {k : Type*} [Field k] (g : O →+* k) {T D : Tail O} {δ m : O}
    (nz : δ≠0) (p : permTail T=δ^2*m) (h : ∀ j,cofs T j=δ*D j) (z : g δ=0) :
    cofs (g ∘ T)=0 ∧ rows (g ∘ T) (g ∘ D) 0 ∧ squares (g ∘ T) (g ∘ D) (g m) := by
  obtain ⟨⟨a,b,c⟩,d,e⟩:=support nz p h
  refine ⟨?_,?_,?_⟩
  · funext j
    have u:=congrArg g (h j)
    fin_cases j <;> simpa [cofs,z] using u
  · simpa [rows,z] using And.intro (congrArg g a) (And.intro (congrArg g b) (congrArg g c))
  · simpa [squares,map_ofNat] using And.intro (congrArg g d) (congrArg g e)
end U161
namespace U151
open U143 U65
variable {k : Type*} [Field k] [CharP k 3]
def shape (x y t : k) :=
  (x=0 ∧ y=0 ∧ (t=0 ∨ t= -1)) ∨ (t^2= -1 ∧ y^2=1 ∧ x=t*y)
def leaf (x y t s : k) : Tail k :=
  ![s+x-1,s+x-y-t+1,s+x-y+t,s,s+1,s+y-1]
set_option maxHeartbeats 900000 in
theorem roots {a b c v h l z : k} (sum : a+b+c+2*(1+v)=0)
    (per : a*b*c+a*v^2+b=0)
    (co : b*c+v^2+a*c+1+a*b+2*(v+b+v*a)=0)
    (hi : (1-b)*(1-c)+(1-v)^2=(1-a)^2+h)
    (lo : b*c+v^2=a^2+l)
    (unit : h+2*z+l=1) (row : h*b+2*z*v+l*c=a) :
    ∃ x y t,shape x y t ∧ a=x-1 ∧ b=x-y-t+1 ∧ c=x-y+t ∧ v=y-1 := by
  let x:=a+1
  let y:=v+1
  let t:=b-c-1
  have bb : b=x-y-t+1 := by
    dsimp [x,y,t]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -sum
  have cc : c=x-y+t := by
    dsimp [x,y,t]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -sum
  have aa : a=x-1 := by unfold x; ring
  have vv : v=y-1 := by unfold y; ring
  refine ⟨x,y,t,?_,aa,bb,cc,vv⟩
  clear_value x y t
  rw [aa,bb,cc,vv] at co hi lo row per
  have g : x*y-y^2-t*(t+1)=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) co
  have f : h= -t := by linear_combination (norm := ring_nf <;> reduce_mod_char!) g-hi
  have j : l= -t := by linear_combination (norm := ring_nf <;> reduce_mod_char!) g-lo
  rw [f,j] at row unit
  have w : (t-1)*x+(t+1)*y=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) row-(y-1)*unit
  apply U160.classify g w
  linear_combination (norm := ring_nf <;> reduce_mod_char!) per-(x-1)*g+w
end U151
namespace U155
open U143 U65 U151
variable {k : Type*} [Field k] [CharP k 3]
def det (D : Tail k) := D 0*D 1*D 2+2*D 3*D 4*D 5-D 0*(D 5)^2-D 1*(D 4)^2-D 2*(D 3)^2
private theorem kill {b c f p q v w : k} (d : 2*p*q*f-c*p^2-b*q^2≠0)
    (a : p*v+q*w=0) (u : b*v^2+2*f*v*w+c*w^2=0) : v=0 := by
  apply sq_eq_zero_iff.mp
  apply mul_left_cancel₀ d
  linear_combination (2*q*f*v+c*(q*w-p*v))*a-q^2*u
theorem gram (D : Tail k) (m n v w : k) (d : det D≠0)
    (zero : ∀ u,quadratic D ![u,u*m+v,u*n+w]=0) : v=0 ∧ w=0 := by
  let p:=D 3+D 1*m+D 5*n
  let q:=D 4+D 5*m+D 2*n
  have a:=zero 0; have b:=zero 1; have c:=zero (-1)
  simp [quadratic] at a b c
  have r : p*v+q*w=0 := by
    dsimp [p,q]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) b-c
  have u : D 1*v^2+2*D 5*v*w+D 2*w^2=0 := by linear_combination a
  have h : 2*p*q*D 5-D 2*p^2-D 1*q^2=det D := by
    dsimp [p,q,det]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (D 1*D 2-(D 5)^2)*(b+c+a)
  have z : 2*p*q*D 5-D 2*p^2-D 1*q^2≠0 := by rw [h]; exact d
  exact ⟨kill z r u,kill (b:=D 2) (c:=D 1) (f:=D 5) (p:=q) (q:=p) (w:=v)
    (by convert z using 1; ring) (by linear_combination r) (by linear_combination u)⟩
set_option maxHeartbeats 1800000 in
theorem samples {x y t : k} (h : shape x y t) :
    det (cofs (leaf x y t (-y-1)))≠0 ∧ det (cofs (leaf x y t (-y)))≠0 := by
  have nz : (-1:k)≠0:=neg_ne_zero.mpr one_ne_zero
  rcases h with ⟨rfl,rfl,rfl|rfl⟩|⟨u,b,rfl⟩
  · suffices det (cofs (leaf (0:k) 0 0 (-0-1)))= -1 ∧ det (cofs (leaf (0:k) 0 0 (-0)))= -1 from
      ⟨this.1.symm ▸ nz,this.2.symm ▸ nz⟩
    constructor <;> apply sub_eq_zero.mp <;> simp [det,cofs,leaf] <;> ring_nf <;> reduce_mod_char!
  · suffices det (cofs (leaf (0:k) 0 (-1) (-0-1)))=1 ∧ det (cofs (leaf (0:k) 0 (-1) (-0)))=1 from
      ⟨this.1.symm ▸ one_ne_zero,this.2.symm ▸ one_ne_zero⟩
    constructor <;> apply sub_eq_zero.mp <;> simp [det,cofs,leaf] <;> ring_nf <;> reduce_mod_char!
  · suffices det (cofs (leaf (t*y) y t (-y-1)))= -1 ∧ det (cofs (leaf (t*y) y t (-y)))= -1 from
      ⟨this.1.symm ▸ nz,this.2.symm ▸ nz⟩
    rcases mul_eq_zero.mp (show (y-1)*(y+1)=0 by linear_combination b) with e|e
    · rw [show y=1 by linear_combination e]
      constructor <;> simp [det,cofs,leaf]
      · linear_combination (norm := ring_nf <;> reduce_mod_char!) t^2*u
      · linear_combination (norm := ring_nf <;> reduce_mod_char!) (t^2-1)*u
    · rw [show y= -1 by linear_combination e]
      constructor <;> simp [det,cofs,leaf]
      · linear_combination (norm := ring_nf <;> reduce_mod_char!) (t^2-1)*u
      · linear_combination (norm := ring_nf <;> reduce_mod_char!) t^2*u
theorem vanish {x y t m n b c d e : k} (h : shape x y t)
    (zero : ∀ s u,quadratic (cofs (leaf x y t s))
      ![u,u*m+(s*b+(s+1)*c),u*n+(s*d+(s+1)*e)]=0) :
    b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  obtain ⟨a,f⟩:=samples h
  obtain ⟨p,q⟩:=gram _ _ _ _ _ a (zero _)
  obtain ⟨r,v⟩:=gram _ _ _ _ _ f (zero _)
  exact ⟨by linear_combination (y-1)*p-y*r,by linear_combination -y*p+(1+y)*r,
    by linear_combination (y-1)*q-y*v,by linear_combination -y*q+(1+y)*v⟩
end U155
namespace U156
open U151 U155
open U143 U65
variable {k : Type*} [Field k] [CharP k 3]
abbrev Form (k : Type*) := Fin 3 → k
def ev (a : Form k) (s p u : k) := s*a 0+p*a 1+u*a 2
def row (a : k) : Form k := ![1-a,a,0]
def spoke : Form k := ![0,0,1]
def conditions (h l z s p a b c v : k) : Prop :=
  a+b+c+2*(s+p+v)=0 ∧
  b*c+v^2+a*c+p^2+a*b+s^2+2*(s*c+p*v+p*b+s*v+v*a+s*p)=0 ∧
  a*(b*c+v^2)+b*p^2+c*s^2+2*s*p*v=0 ∧
  h*b+2*z*v+l*c=a ∧ b*c+v^2=a^2+h*s^2+2*z*s*p+l*p^2
def laws (h l z : k) (a b c v m n : Form k) :=
  ∀ s p u,conditions h l z s p (ev a s p u) (ev b s p u) (ev c s p u) (ev v s p u) ∧
    quadratic (cofs ![ev a s p u,ev b s p u,ev c s p u,s,p,ev v s p u])
      ![u,ev m s p u,ev n s p u]=0
variable {h l z : k} {a b c v m n : Form k}
private theorem flat (r : laws h l z a b c v m n) :
    a 2=0 ∧ b 2=0 ∧ c 2=0 ∧ v 2=0 := by
  have e (s p u : k) : (ev a s p u)^3+ev a s p u*(h*s^2+2*z*s*p+l*p^2)+
      ev b s p u*p^2+ev c s p u*s^2+2*s*p*ev v s p u=0 := by
    obtain ⟨_,_,g,_,f⟩:=(r s p u).1
    linear_combination g-ev a s p u*f
  have t : a 2=0 := by simpa [ev] using e 0 0 1
  have d (s p : k) : b 2*p^2+c 2*s^2+2*s*p*v 2=0 := by
    have i:=e s p 1; have j:=e s p 0
    simp [ev,t] at i j
    linear_combination i-j
  have f : b 2=0 := by simpa using d 0 1
  have g : c 2=0 := by simpa using d 1 0
  exact ⟨t,f,g,by linear_combination (norm := ring_nf <;> reduce_mod_char!) f+g-d 1 1⟩
private theorem eqrow {a : Form k} (e : ev a 1 1 1=1) (f : a 2=0) : a=row (a 1) := by
  simp [ev,f] at e
  funext j
  fin_cases j <;> simp [row,f]
  linear_combination e
set_option maxHeartbeats 1500000 in
theorem classify (r : laws h l z a b c v m n)
    (ra : ev a 1 1 1=1) (rb : ev b 1 1 1=1) (rc : ev c 1 1 1=1)
    (rv : ev v 1 1 1=1) (rm : ev m 1 1 1=1) (rn : ev n 1 1 1=1) :
    ∃ x y t,shape x y t ∧ a=row (x-1) ∧ b=row (x-y-t+1) ∧ c=row (x-y+t) ∧
      v=row (y-1) ∧ m=spoke ∧ n=spoke := by
  obtain ⟨i,j,f,g⟩:=flat r
  have ea:=eqrow ra i; have eb:=eqrow rb j
  have ec:=eqrow rc f; have evv:=eqrow rv g
  have w:=(r 1 1 1).1.2.2.2.1
  rw [ra,rb,rc,rv] at w
  simp only [mul_one] at w
  obtain ⟨s,q,p,d,o⟩:=(r 0 1 0).1
  have u:=(r 1 0 0).1.2.2.2.2
  rw [ea,eb,ec,evv] at u
  simp [ev,row] at s q p d o u
  obtain ⟨x,y,t,H,A,B,C,V⟩:=roots (h:=h) (l:=l) (z:=z) (a:=a 1) (b:=b 1) (c:=c 1) (v:=v 1)
    (by linear_combination s) (by linear_combination p) (by linear_combination q)
    (by linear_combination u) (by linear_combination o) w (by linear_combination d)
  rw [A] at ea
  rw [B] at eb
  rw [C] at ec
  rw [V] at evv
  refine ⟨x,y,t,H,ea,eb,ec,evv,?_⟩
  obtain ⟨i,j,f,g⟩:=vanish (m:=m 2) (n:=n 2) (b:=m 0) (c:=m 1) (d:=n 0) (e:=n 1) H (by
    intro s u
    have b:=(r s (s+1) u).2
    rw [ea,eb,ec,evv] at b
    have w (a : k) : ev (row a) s (s+1) u=s+a := by simp [ev,row]; ring
    rw [w,w,w,w] at b
    have m1 : ev m s (s+1) u=u*m 2+(s*m 0+(s+1)*m 1) := by unfold ev; ring
    have n1 : ev n s (s+1) u=u*n 2+(s*n 0+(s+1)*n 1) := by unfold ev; ring
    rw [m1,n1] at b
    simpa only [leaf,← add_sub_assoc,← add_assoc] using b)
  simp [ev,i,j,f,g] at rm rn
  constructor <;> funext l <;> fin_cases l <;> simp [spoke,i,j,f,g,rm,rn]
end U156
namespace U162
open U143 U65
open U156
variable {k : Type*} [Field k] [CharP k 3]
def P (a s p u : k) (V : Tail k) :=
  a*permTail V+cofForm V ![s,p,u]
def tests (T H : Tail k) (a s p u : k) (V : Tail k) :=
  contraction H V=a ∧ quadratic H ![s,p,u]= -a^2-derivative V T ∧
  ∀ t,P (a+t) (s+t) (p+t) (u+t) (fun i => V i+t)=0 ∧
    P (a+t) (s+t) (p+t) (u+t) (fun i => V i+t+T i)=0
private theorem shift (a s p u b c d v m n t : k) :
    let V : Tail k:=![b,c,d,v,m,n]
    let T : Tail k:=![0,0,-1,0,0,0]
    P (a+t) (s+t) (p+t) (u+t) (fun i => V i+t)-
    P (a+t) (s+t) (p+t) (u+t) (fun i => V i+t+T i)=
    permTail ![a+t,b+t,c+t,s+t,p+t,v+t] := by
  simp [P,permTail,cofForm]; ring
set_option maxHeartbeats 1200000 in
theorem one {a s p u b c d v m n h l z : k}
    (r : tests ![0,0,-1,0,0,0] ![h,l,0,z,0,0] a s p u ![b,c,d,v,m,n]) :
    conditions h l z s p a b c v ∧
    quadratic (cofs ![a,b,c,s,p,v]) ![u,m,n]=0 := by
  obtain ⟨i,j,r⟩:=r
  have f (t : k) : permTail ![a+t,b+t,c+t,s+t,p+t,v+t]=0 := by
    rw [← shift a s p u b c d v m n t,(r t).1,(r t).2,sub_self]
  have x:=f 0; have y:=f 1; have w:=f (-1); have e:=(r 0).1
  simp [contraction,quadratic,derivative,permTail,P,cofForm] at i j x y w e
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) y+w+x
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) w-y
  · linear_combination x
  · linear_combination i
  · linear_combination -j
  · simp [quadratic,cofs]
    linear_combination e-d*x
end U162
namespace U159
open U143 U65
open U161 U156 U162
variable {k : Type*} [Field k] [CharP k 3]
def A (b c y p u : k) := c*p^2+2*y*p*u+b*u^2
variable {b c y : k} {H : Tail k}
private theorem cubic {a d B C x z r p u : k} (ny : y≠0) (bc : b*c+y^2=0)
    (row : rows ![0,b,c,0,0,y] H 0)
    (t : tests ![0,b,c,0,0,y] H a 0 p u ![d,B,C,x,z,r]) :
    (y*d-H 5*a)*A b c y p u=y*a^3 := by
  obtain ⟨_,i,j⟩:=row
  simp at i j
  have f : y*H 1=c*H 5 := by
    apply mul_left_cancel₀ ny
    linear_combination H 1*bc-c*i
  have g : y*H 2=b*H 5 := by
    apply mul_left_cancel₀ ny
    linear_combination H 2*bc-b*j
  obtain ⟨l,q⟩:=t.2.2 0
  have w:=t.2.1
  simp [quadratic,derivative,P,permTail,cofForm] at l q w
  unfold A
  linear_combination y*(q-l)-y*a*w-y*a*d*bc+a*p^2*f+a*u^2*g
private theorem force {g h m n : k} (ny : y≠0) (bc : b*c+y^2=0)
    (f : ∀ p u,(p*g+u*h)*A b c y p u=y*(p*m+u*n)^3) : g=0 ∧ h=0 := by
  have a:=f 1 1; have d:=f 1 (-1); have e:=f 1 0; have w:=f 0 1
  unfold A at a d e w
  have i : 2*y*g+c*h=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) d-a-w
  have j : b*g+2*y*h=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) -a-d-e
  constructor <;> apply mul_left_cancel₀ (pow_ne_zero 2 ny)
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) c*j-2*y*i-g*bc
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) b*i-2*y*j-h*bc
set_option maxHeartbeats 1200000 in
private theorem last {B C x z r p u : k}
    (t : tests ![0,b,c,0,0,y] H 0 0 p u ![0,B,C,x,z,r]) :
    p*z+u*x=0 ∧ A b c y (p+x) (u+z)=0 := by
  have w:=(t.2.2 0).1
  have i:=sub_eq_zero.mpr (((t.2.2 1).2).trans ((t.2.2 1).1).symm)
  have j:=sub_eq_zero.mpr (((t.2.2 (-1)).2).trans ((t.2.2 (-1)).1).symm)
  simp [P,permTail,cofForm] at w i j
  unfold A
  exact ⟨sq_eq_zero_iff.mp (by linear_combination w),
    by linear_combination (norm := ring_nf <;> reduce_mod_char!) j-i⟩
theorem impossible (ny : y≠0) (bc : b*c+y^2=0) (row : rows ![0,b,c,0,0,y] H 0)
    (a d x z : Form k)
    (t : ∀ p u,∃ B C r,tests ![0,b,c,0,0,y] H (ev a 0 p u) 0 p u
      ![ev d 0 p u,B,C,ev x 0 p u,ev z 0 p u,r]) : False := by
  have n : b*c≠0 := by
    intro e
    exact pow_ne_zero 2 ny (by linear_combination bc-e)
  obtain ⟨nb,nc⟩:=mul_ne_zero_iff.mp n
  obtain ⟨i,j⟩:=force (g:=y*d 1-H 5*a 1) (h:=y*d 2-H 5*a 2) (m:=a 1) (n:=a 2) ny bc (by
    intro p u
    obtain ⟨_,_,_,v⟩:=t p u
    have e:=cubic ny bc row v
    unfold ev at e
    linear_combination e)
  have f (p u : k) : p*ev z 0 p u+u*ev x 0 p u=0 ∧ A b c y (p+ev x 0 p u) (u+ev z 0 p u)=0 := by
    obtain ⟨_,_,_,v⟩:=t p u
    have e : y*ev d 0 p u-H 5*ev a 0 p u=0 := by unfold ev; linear_combination p*i+u*j
    have w:=cubic ny bc row v
    rw [e,zero_mul] at w
    have l : ev a 0 p u=0 := by simpa using (mul_eq_zero.mp w.symm).resolve_left ny
    have q : ev d 0 p u=0 := (mul_eq_zero.mp (show y*ev d 0 p u=0 by rw [l] at e; simpa using e)).resolve_left ny
    rw [l,q] at v
    exact last v
  obtain ⟨p,u⟩:=f 1 0
  obtain ⟨q,v⟩:=f 0 1
  have e:=(f 1 1).1
  simp [ev,A] at p u q v e
  simp [p,q,nc,nb] at u v
  exact one_ne_zero (show (1:k)=0 by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) e-p-q-u-v)
end U159
namespace U152
open Matrix IsLocalRing U68.IntegralReduction
open U143 U65
open U161 U162
abbrev Frame (R : Type*) := Fin 3 → FourMatrix R
variable {k : Type*} [Field k] [CharP k 3]
def T (A : Frame k) : Tail k := fun i => tailOf (combine A 1) i-1
structure Data (A : Frame k) (H : Tail k) : Prop where
  head : combine A 1 0 0=1
  sum : T A 0+T A 1+T A 2+2*(T A 3+T A 4+T A 5)= -1
  zero : cofs (T A)=0
  line : rows (T A) H 0
  sq : squares (T A) H (-1)
  law : ∀ z,tests (T A) H (combine A z 0 0) (z 0) (z 1) (z 2) (tailOf (combine A z))
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F]
structure Normal (f : O →+* F) (A : Frame O) : Prop where
  sy : ∀ q i j,A q i j=A q j i
  law : ∀ z,translated (combine (mapped f A) z) 1=24
  piv : ∀ i j : Fin 3,A i 0 j.succ=if i=j then 1 else 0
private theorem shifted (A : Frame k) (h : combine A 1 0 0=1)
    (level : ∀ z t,P (combine A z 0 0+t) (z 0+t) (z 1+t) (z 2+t)
      (fun i => tailOf (combine A z) i+t)=0) (z : Fin 3 → k) (t : k) :
    P (combine A z 0 0+t) (z 0+t) (z 1+t) (z 2+t)
      (fun i => tailOf (combine A z) i+t+T A i)=0 := by
  have e (i j) : combine A (z+1) i j=combine A z i j+combine A 1 i j := by
    simp [combine,add_mul,Finset.sum_add_distrib]
  have w:=level (z+1) (t-1)
  rw [e,h] at w
  convert w using 2
  · ring
  · simp
  · simp
  · simp
  · funext i; fin_cases i <;> simp [T,tailOf,e] <;> ring
set_option maxHeartbeats 1600000 in
theorem read {f : O →+* F} (inj : Function.Injective f) {A : Frame O} (h : Normal f A)
    (one : combine (mapped (residue O) A) 1 0 0=1) :
    ∃ H,Data (mapped (residue O) A) H := by
  let g:=residue O
  let B:=mapped g A
  have lift (z : Fin 3 → ResidueField O) : ∃ v,g ∘ v=z := by
    choose v e using fun i => residue_surjective (z i)
    exact ⟨v,funext e⟩
  have m (z : Fin 3 → O) (i j) : combine B (g ∘ z) i j=g (combine A z i j) := by
    simp [B,g,mapped,combine]
  have tail (z : Fin 3 → O) : tailOf (combine B (g ∘ z))=g ∘ tailOf (combine A z) := by
    funext i; fin_cases i <;> simp [tailOf,m]
  have u : g ∘ (1 : Fin 3 → O)=1 := by funext i; exact map_one g
  have v (i j) : combine B 1 i j=g (combine A 1 i j) := by simpa only [u] using m 1 i j
  have a : g (combine A 1 0 0)=1 := (v 0 0).symm.trans one
  have std (z : Fin 3 → O) (j : Fin 3) : combine A z 0 j.succ=z j := by
    simp [combine,h.piv]
  have s (z : Fin 3 → ResidueField O) (j : Fin 3) : combine B z 0 j.succ=z j := by
    obtain ⟨w,rfl⟩:=lift z
    rw [m,std]; rfl
  have tag:=U16.tag_of_pivot f inj A h.sy h.law h.piv
  obtain ⟨κ,D,nz,red,per,co,eq⟩:=U182.from_frame f inj A h.sy h.law std
    (by simpa [combine] using tag) a
  have tt : T B=g ∘ (fun j => tailOf (combine A 1) j-1) := by
    funext j; fin_cases j <;> simp [T,tailOf,v]
  obtain ⟨zero,line,sq⟩:=push g nz per co (by change g (combine A 1 0 0-1)=0; rw [map_sub,a,map_one,sub_self])
  change T B=g ∘ (fun j => tailOf (combine A (fun _ => 1)) j-1) at tt
  rw [← tt,show g κ= -1 from red] at sq
  rw [← tt] at zero line
  have level (z : Fin 3 → ResidueField O) (t) :
      P (combine B z 0 0+t) (z 0+t) (z 1+t) (z 2+t) (fun i => tailOf (combine B z) i+t)=0 := by
    have sy (i j) : combine B z i j=combine B z j i := by
      simp only [B,combine,mapped,Matrix.of_apply,Matrix.map_apply,fun q => h.sy q i j]
    unfold P
    rw [← permanent_block]
    refine Eq.trans (congrArg Matrix.permanent ?_) (U146.reduced_level f inj A h.law t z)
    change _=Matrix.of (fun i j => t+combine B z i j)
    refine Matrix.ext ?_; simp [everyFour,block,tailOf,sy 1 0,sy 2 0,sy 3 0,sy 2 1,sy 3 1,sy 3 2,
        show combine B z 0 1=z 0 from s z 0,show combine B z 0 2=z 1 from s z 1,
        show combine B z 0 3=z 2 from s z 2,add_comm]
  refine ⟨g ∘ D,one,?_,zero,line,sq,?_⟩
  · have w:=congrArg g (U141.integral_trace f inj A h.sy h.law 1)
    change T B 0+T B 1+T B 2+2*(T B 3+T B 4+T B 5)= -1
    simp only [map_add,map_mul,map_zero,map_ofNat,← v,show combine B 1 0 0=1 from one,
      show combine B 1 0 1=1 from s 1 0,show combine B 1 0 2=1 from s 1 1,
      show combine B 1 0 3=1 from s 1 2] at w
    simp [T,tailOf]
    linear_combination (norm := ring_nf <;> reduce_mod_char!) w
  · intro z
    refine ⟨?_,?_,fun t => ⟨level z t,shifted B one level z t⟩⟩
    all_goals
      obtain ⟨w,rfl⟩:=lift z
    · have p:=congrArg g (eq w).2
      rw [show mapped (residue O) A=B from rfl,tail,m]
      simpa [contraction,map_ofNat,show g κ= -1 from red] using p
    · have p:=congrArg g (eq w).1
      rw [show mapped (residue O) A=B from rfl,tail,m,tt]
      simpa [quadratic,derivative,map_ofNat,show g κ= -1 from red] using p
end U152
namespace U157
open U68.IntegralReduction
open U143 U65
open U152 U156 U151
variable {k : Type*} [Field k] [CharP k 3]
def col (A : Frame k) (i j : Fin 4) : Form k := fun l => A l i j
def model (A : Frame k) (x y t : k) :=
  col A 0 0=row (x-1) ∧ col A 1 1=row (x-y-t+1) ∧ col A 2 2=row (x-y+t) ∧
  col A 1 2=row (y-1) ∧ col A 1 3=spoke ∧ col A 2 3=spoke
variable {A : Frame k} {H : Tail k}
theorem at_point (d : Data A H) (s p u : k) :
    U162.tests (T A) H (ev (col A 0 0) s p u) s p u
      ![ev (col A 1 1) s p u,ev (col A 2 2) s p u,ev (col A 3 3) s p u,
        ev (col A 1 2) s p u,ev (col A 1 3) s p u,ev (col A 2 3) s p u] := by
  simpa [col,ev,tailOf,combine,Fin.sum_univ_three] using d.law ![s,p,u]
theorem center (d : Data A H) (a : T A 0=0) (c : T A 2≠0) :
    T A=![0,0,-1,0,0,0] := by
  have e (j) : cofs (T A) j=0 := congrFun d.zero j
  have x : T A 3=0 := by simpa [cofs,a] using e 2
  have z : T A 4=0 := by simpa [cofs,a] using e 1
  have p : T A 1*T A 2+(T A 5)^2=0 := e 0
  have f : T A=![0,T A 1,T A 2,0,0,T A 5] := by
    funext i; fin_cases i <;> simp [a,x,z]
  have y : T A 5=0 := by
    by_contra n
    have r:=d.line
    rw [f] at r
    apply U159.impossible n p r (col A 0 0) (col A 1 1) (col A 1 2) (col A 1 3)
    intro v w
    have h:=at_point d 0 v w
    rw [f] at h
    exact ⟨_,_,_,h⟩
  have b : T A 1=0 := (mul_eq_zero.mp (show T A 1*T A 2=0 by simpa [y] using p)).resolve_right c
  have g:=d.sum
  simp [a,b,x,z,y] at g
  simpa only [b,g,y] using f
theorem classify (d : Data A H) (a : T A 0=0) (c : T A 2≠0) :
    ∃ x y t,shape x y t ∧ model A x y t := by
  have f:=center d a c
  have r:=d.line; have w:=d.sq
  rw [f] at r w
  obtain ⟨i,j,l⟩:=U161.single r w
  have z : H=![H 0,H 1,0,H 3,0,0] := by
    funext q; fin_cases q <;> simp [i,j,l]
  have law : laws (H 0) (H 1) (H 3) (col A 0 0) (col A 1 1) (col A 2 2)
      (col A 1 2) (col A 1 3) (col A 2 3) := by
    intro s p u
    have v:=at_point d s p u
    rw [f,z] at v
    exact U162.one v
  have at1 (i j) : ev (col A i j) 1 1 1=combine A 1 i j := by
    simp [col,ev,combine,Fin.sum_univ_three]
  unfold model
  apply U156.classify law
  · rw [at1,d.head]
  · rw [at1]; exact sub_eq_zero.mp (congrFun f 0)
  · rw [at1]; exact sub_eq_zero.mp (congrFun f 1)
  · rw [at1]; exact sub_eq_zero.mp (congrFun f 3)
  · rw [at1]; exact sub_eq_zero.mp (congrFun f 4)
  · rw [at1]; exact sub_eq_zero.mp (congrFun f 5)
end U157
namespace U150
open Matrix IsLocalRing U68.IntegralReduction
open U112 U144
open U111 (spokes)
open U152
variable {R : Type*} [CommRing R]
def front (A : Frame R) (z : Fin 3 → R) := fun j : Fin 3 => combine A z 0 j.succ
def back (A N : Frame R) :=
  (∀ z,combine N (front A z)=combine A z) ∧ ∀ z,front A z=0 → z=0
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [CharZero F]
variable {f : O →+* F} {A : Frame O}
private theorem calcBack (g : O →+* R) (D : Matrix (Fin 3) (Fin 3) O)
    (ds : D*spokes A 0=1) :
    let N:=fun i => combine A (fun q => D q i)
    (∀ z,combine (mapped g N) z=combine (mapped g A) (D.map g *ᵥ z)) ∧
      back (mapped g A) (mapped g N) := by
  intro N
  have e (z) : combine (mapped g N) z=combine (mapped g A) (D.map g *ᵥ z) := by
    ext i j
    simp [N,combine,mapped,Matrix.mulVec,dotProduct,Fin.sum_univ_three]; ring
  have t (z) : D.map g *ᵥ front (mapped g A) z=z := by
    have u : front (mapped g A) z=(spokes A 0).map g *ᵥ z := by
      funext j
      simp [front,combine,mapped,spokes,rowBlock,mulVec,dotProduct,mul_comm]
    rw [u,mulVec_mulVec,← Matrix.map_mul,ds]
    simp
  refine ⟨e,fun z => by rw [e,t],fun z h => ?_⟩
  simpa [h] using (t z).symm
theorem normalize (sy : ∀ q i j,A q i j=A q j i)
    (lv : ∀ z,translated (combine (mapped f A) z) 1=24)
    (nz : residue O (spokes A 0).det≠0) :
    ∃ N,Normal f N ∧ back (mapped (residue O) A) (mapped (residue O) N) ∧
      back (mapped f A) (mapped f N) := by
  classical
  let S:=spokes A 0
  have h : IsUnit S.det := (residue_ne_zero_iff_isUnit _).mp nz
  let D:=S⁻¹
  have sd : S*D=1 := mul_nonsing_inv _ h
  have ds : D*spokes A 0=1 := nonsing_inv_mul _ h
  let N:=fun i => combine A (fun q => D q i)
  refine ⟨N,⟨?_,?_,?_⟩,(calcBack (residue O) D ds).2,(calcBack f D ds).2⟩
  · intro q i j
    simp only [N,combine,Matrix.of_apply,fun r => sy r i j]
  · intro z
    rw [(calcBack f D ds).1]
    exact lv _
  · intro i j
    have e:=congrFun (congrFun sd j) i
    simpa [N,S,spokes,rowBlock,Matrix.mul_apply,combine,Matrix.one_apply,eq_comm,mul_comm] using e
theorem marked (inj : Function.Injective f) {N : Frame O} (h : back (mapped f A) (mapped f N))
    {η : O} (tag : ProjectiveMark (mapped f A) 0 (f η)) (red : residue O η=1) :
    combine (mapped (residue O) N) 1 0 0=1 := by
  obtain ⟨z,n,i,j,d⟩:=tag
  let M:=combine (mapped f A) z
  have e (l : Fin 4) : (rowBlock (mapped f A) 0 *ᵥ z) l=M 0 l := by
    simp [M,rowBlock,mulVec,dotProduct,combine,mul_comm]
  rw [e,e] at i j d
  have t : front (mapped f A) z=fun _ => M 0 1 := by
    funext l; fin_cases l
    · rfl
    · exact i.symm
    · exact j.symm
  have nz : M 0 1≠0 := fun v => n (h.2 z (t.trans (by rw [v]; rfl)))
  have p:=congrFun (congrFun (h.1 z) 0) 0
  rw [t,show combine (mapped f A) z 0 0=M 0 0 from rfl,d] at p
  have u : combine N 1 0 0=η := by
    apply inj
    apply mul_left_cancel₀ nz
    simpa [combine,mapped,Finset.mul_sum,mul_comm] using p
  simpa [combine,mapped] using (congrArg (residue O) u).trans red
end U150
namespace U163
open Matrix IsLocalRing U68.IntegralReduction
open U112 U144
open U111 (spokes)
open U152 U150
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [CharZero F]
variable {f : O →+* F} {A : Frame O}
abbrev Perm := Equiv.Perm (Fin 4)
theorem std (h : Normal f A) (z : Fin 3 → ResidueField O) (j : Fin 3) :
    combine (mapped (residue O) A) z 0 j.succ=z j := by
  simp [combine,mapped,h.piv,apply_ite]
theorem turn (h : Normal f A) (e : Perm)
    (sur : Function.Surjective (front (rows (mapped (residue O) A) e))) :
    ∃ N,Normal f N ∧ ∀ z,combine (mapped (residue O) N) (front (rows (mapped (residue O) A) e) z)=
      (combine (mapped (residue O) A) z).submatrix e e := by
  let g:=residue O
  let S:=spokes (rows A e) 0
  choose v hv using fun i : Fin 3 => sur (fun j => if j=i then 1 else 0)
  let C : Matrix (Fin 3) (Fin 3) (ResidueField O):=fun j i => v i j
  have eq : S.map g*C=1 := by
    ext j i
    rw [Matrix.mul_apply,Matrix.one_apply]
    have p:=congrFun (hv i) j
    simpa [Matrix.mul_apply,S,g,C,spokes,rowBlock,front,combine,rows,mapped,one_apply,mul_comm] using p
  have nz : g S.det≠0 := by
    rw [RingHom.map_det]
    intro zero
    change (S.map g).det=0 at zero
    have t:=congrArg Matrix.det eq
    rw [det_mul,zero,zero_mul,det_one] at t
    exact zero_ne_one t
  obtain ⟨N,p,q,_⟩:=normalize (A:=rows A e) (fun l i j => h.sy l _ _) (rows_level f A h.law e) nz
  exact ⟨N,p,q.1⟩
private def extend {k : Type*} [Field k] (z : Fin 3 → k) : Fin 4 → k := Fin.cons 0 z
theorem fixed (h : Normal f A) (e : Perm) (e0 : e 0=0) :
    ∃ N,Normal f N ∧ (∀ z,combine (mapped (residue O) N) (front (rows (mapped (residue O) A) e) z)=
      (combine (mapped (residue O) A) z).submatrix e e) ∧
      combine (mapped (residue O) N) 1=(combine (mapped (residue O) A) 1).submatrix e e := by
  let B:=mapped (residue O) A
  have s (z : Fin 3 → ResidueField O) (i : Fin 4) (n : i≠0) :
      combine B z 0 i=extend z i := by
    cases i using Fin.cases with
    | zero => exact (n rfl).elim
    | succ j => simpa [extend] using std h z j
  have u (z) (j : Fin 3) : front (rows B e) z j=extend z (e j.succ) := by
    change combine B z (e 0) (e j.succ)=_
    rw [e0,s]
    exact fun p => Fin.succ_ne_zero j (e.injective (p.trans e0.symm))
  have sur : Function.Surjective (front (rows B e)) := by
    intro z
    let w:=extend z ∘ e.symm
    have v : extend (fun j => w j.succ)=w := by
      funext i; cases i using Fin.cases with
      | zero => simp [extend,w,show e.symm 0=0 from e.symm_apply_eq.mpr e0.symm]
      | succ j => simp [extend]
    refine ⟨fun j => w j.succ,?_⟩
    funext j
    rw [u,v]
    simp [w,extend]
  obtain ⟨N,p,q⟩:=turn h e sur
  refine ⟨N,p,q,?_⟩
  have v : front (rows B e) 1=1 := by
    funext j
    rw [u]
    have n : e j.succ≠0 := fun p => Fin.succ_ne_zero j (e.injective (p.trans e0.symm))
    generalize e j.succ=i at n ⊢
    cases i using Fin.cases with
    | zero => exact (n rfl).elim
    | succ l => rfl
  have t:=q 1
  rw [show front (rows (mapped (residue O) A) e) 1=1 from v] at t
  exact t
end U163
namespace U158
open IsLocalRing U68.IntegralReduction
open U65 U143
open U152 U163 U151
variable {k : Type*} [Field k] [CharP k 3]
theorem pick {A : Frame k} {H : Tail k} (d : Data A H) :
    ∃ i j : Fin 3,combine A 1 i.succ i.succ-1=0 ∧ combine A 1 j.succ j.succ-1≠0 := by
  let V:=T A
  have e (j) : cofs V j=0 := congrFun d.zero j
  have p:=e 0; have q:=e 1; have r:=e 2; have s:=e 3
  simp [cofs] at p q r s
  have u : V 0=0 ∨ V 1=0 ∨ V 2=0 := by
    have h : V 0*V 1*(V 2)^2=0 := by
      linear_combination (norm := ring_nf <;> reduce_mod_char!)
        (V 2*V 3-V 4*V 5)*s-(V 2)^2*r+(V 4)^2*p-V 1*V 2*q
    simpa [mul_eq_zero,or_assoc] using h
  have v : V 0≠0 ∨ V 1≠0 ∨ V 2≠0 := by
    by_contra h
    push_neg at h
    simp [h.1,h.2.1,h.2.2] at p q r
    have g : V 0+V 1+V 2+2*(V 3+V 4+V 5)= -1:=d.sum
    simp [h.1,h.2.1,h.2.2,p,q,r] at g
  have a : ∃ i : Fin 3,combine A 1 i.succ i.succ-1=0 := by
    rcases u with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  obtain ⟨i,h⟩:=a
  rcases v with w|w|w
  · exact ⟨i,0,h,w⟩
  · exact ⟨i,1,h,w⟩
  · exact ⟨i,2,h,w⟩
private theorem order (i j : Fin 3) (n : i≠j) :
    ∃ e : Perm,e 0=0 ∧ e 1=i.succ ∧ e 3=j.succ := by
  let p:=Equiv.swap 1 i.succ
  refine ⟨(Equiv.swap 3 (p j.succ)).trans p,?_⟩
  dsimp only [p]
  fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | decide
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F]
theorem orient {f : O →+* F} (inj : Function.Injective f) {A : Frame O} (h : Normal f A)
    (one : combine (mapped (residue O) A) 1 0 0=1) :
    ∃ N,Normal f N ∧ ∃ x y t,shape x y t ∧ U157.model (mapped (residue O) N) x y t := by
  obtain ⟨_,d⟩:=U152.read inj h one
  obtain ⟨i,j,a,b⟩:=pick d
  obtain ⟨e,g,u,v⟩:=order i j (fun z => b (z ▸ a))
  obtain ⟨N,r,_,w⟩:=fixed h e g
  have p:=congrFun (congrFun w 0) 0
  simp only [Matrix.submatrix_apply,g,one] at p
  obtain ⟨_,s⟩:=U152.read inj r p
  refine ⟨N,r,U157.classify s ?_ ?_⟩
  · change combine (mapped (residue O) N) 1 1 1-1=0
    simpa only [w,Matrix.submatrix_apply,u] using a
  · change combine (mapped (residue O) N) 1 3 3-1≠0
    simpa only [w,Matrix.submatrix_apply,v] using b
end U158
namespace U164
open IsLocalRing U68.IntegralReduction
open U152 U163 U150
open U157 U156
open U144 (rows)
variable {k : Type*} [Field k] [CharP k 3]
def line (a s p : k) := s*(1-a)+p*a
def picture (x y t s p u d : k) : FourMatrix k :=
  !![line (x-1) s p,s,p,u;
    s,line (x-y-t+1) s p,line (y-1) s p,u;
    p,line (y-1) s p,line (x-y+t) s p,u;
    u,u,u,d]
def view (A : Frame k) (x y t : k) := ∀ z,∃ d,combine A z=picture x y t (z 0) (z 1) (z 2) d
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F] {f : O →+* F} {A : Frame O} {x y t : ResidueField O}
theorem see (h : Normal f A) (r : model (mapped (residue O) A) x y t) :
    view (mapped (residue O) A) x y t := by
  let B:=mapped (residue O) A
  obtain ⟨a,b,c,v,m,n⟩:=r
  intro z
  have sy (i j) : combine B z i j=combine B z j i := by
    simp only [B,combine,mapped,Matrix.of_apply,Matrix.map_apply,fun q => h.sy q i j]
  have p (i j) : combine B z i j=ev (col B i j) (z 0) (z 1) (z 2) := by
    simp [ev,col,combine,Fin.sum_univ_three]
  change ∃ d,combine B z=_
  refine ⟨combine B z 3 3,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [picture,sy 1 0,sy 2 0,sy 3 0,sy 2 1,sy 3 1,sy 3 2,
    show combine B z 0 1=z 0 from std h z 0,show combine B z 0 2=z 1 from std h z 1,
    show combine B z 0 3=z 2 from std h z 2] <;>
    rw [p] <;> simp [B,a,b,c,v,m,n,ev,row,spoke,line]
theorem swap (h : Normal f A) (r : view (mapped (residue O) A) x y t) :
    ∃ N,Normal f N ∧ view (mapped (residue O) N) (-x) (-y) t := by
  let e:=Equiv.swap 1 (2:Fin 4)
  obtain ⟨N,p,q,_⟩:=fixed h e (by rfl)
  refine ⟨N,p,?_⟩
  intro z
  let w:=![z 1,z 0,z 2]
  obtain ⟨d,m⟩:=r w
  have b : front (rows (mapped (residue O) A) e) w=z := by
    change (fun j : Fin 3 => combine (mapped (residue O) A) w (e 0) (e j.succ))=z
    rw [m]
    funext j
    fin_cases j <;> simp [picture,w,e,Equiv.swap_apply_def]
  have v:=q w
  rw [b,m] at v
  refine ⟨d,v.trans ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [picture,w,e,Equiv.swap_apply_def,line] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
end U164
namespace U154
open IsLocalRing U68.IntegralReduction
open U152 U163 U150
open U164 U157
open U144 (rows)
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F] {f : O →+* F} {A : Frame O}
theorem extra (inj : Function.Injective f) (h : Normal f A)
    (r : view (mapped (residue O) A) 0 0 (-1)) : False := by
  let B:=mapped (residue O) A
  let e:=Equiv.swap 0 (1:Fin 4)
  let w:=fun z : Fin 3 → ResidueField O => ![z 0,-z 0-z 1,z 2]
  have u (z) : front (rows B e) z=w z := by
    obtain ⟨d,p⟩:=r z
    change (fun j : Fin 3 => combine (mapped (residue O) A) z (e 0) (e j.succ))=_
    rw [p]
    funext j
    fin_cases j <;> simp [picture,e,w,Equiv.swap_apply_def,line] <;>
      apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
  have sur : Function.Surjective (front (rows B e)) := by
    intro z
    refine ⟨w z,?_⟩
    rw [u]
    funext j; fin_cases j <;> simp [w] <;> ring
  obtain ⟨N,p,q⟩:=turn h e sur
  let D:=mapped (residue O) N
  have v (z) : ∃ d,combine D (w z)=(picture 0 0 (-1) (z 0) (z 1) (z 2) d).submatrix e e := by
    obtain ⟨d,m⟩:=r z
    exact ⟨d,by rw [← u]; exact (q z).trans (by rw [m])⟩
  obtain ⟨d,a⟩:=v 1
  rw [show w 1=1 by
    funext j; fin_cases j <;> simp [w] <;> apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!] at a
  have one : combine D 1 0 0=1 := by rw [a]; simp [picture,e,line,Equiv.swap_apply_def] <;> ring
  have i : combine D 1 1 1-1=0 := by rw [a]; simp [picture,e,line,Equiv.swap_apply_def] <;> ring
  have j : combine D 1 2 2-1=0 := by rw [a]; simp [picture,e,line,Equiv.swap_apply_def] <;> ring
  obtain ⟨_,g⟩:=U152.read inj p one
  obtain ⟨_,l,_,n⟩:=U158.pick g
  have m : combine D 1 3 3-1≠0 := by
    fin_cases l
    · exact (n i).elim
    · exact (n j).elim
    · exact n
  obtain ⟨x,y,t,s,b⟩:=U157.classify g i m
  obtain ⟨_,k⟩:=see p b ![0,1,0]
  obtain ⟨_,c⟩:=v ![0,-1,0]
  rw [show w ![0,-1,0]=![0,1,0] by funext j; fin_cases j <;> simp [w]] at c
  have z:=congrFun (congrFun (k.symm.trans c) 0) 0
  simp [picture,line,e,Equiv.swap_apply_def] at z
  have bad : (1:ResidueField O)=0 := by
    rcases s with ⟨rfl,_⟩|⟨g,yy,rfl⟩
    · linear_combination (norm := ring_nf <;> reduce_mod_char!) z
    · have a : t*y= -1 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) z
      have w : (t*y)^2= -1 := by rw [mul_pow,g,yy,mul_one]
      rw [a] at w
      linear_combination (norm := ring_nf <;> reduce_mod_char!) -w
  exact one_ne_zero bad
end U154
namespace U153
open IsLocalRing U68.IntegralReduction U68.DirectModel
open U25 U152 U164
variable {O F : Type*} [CommRing O] [IsDomain O] [ValuationRing O] [CharP (ResidueField O) 3]
    [Field F] [CharZero F]
def basis (k : Type*) [Field k] (i j : Fin 3) : k := if i=j then 1 else 0
private theorem arrive {f : O →+* F} (inj : Function.Injective f) {A : Frame O} (h : Normal f A)
    {x y t : ResidueField O} (r : view (mapped (residue O) A) x y t)
    (W : Fin 3 → Fin 9 → O) (c : O) (origin : (∑ i,W i 6)-1=3*c)
    (test : ∀ i j d,let z:=basis (ResidueField O) i
      pack (picture x y t (z 0) (z 1) (z 2) d) j=residue O (W i j)) :
    U148.localModel f W := by
  have near (i j) : residue O (pack (A i) j)=residue O (W i j) := by
    obtain ⟨d,m⟩:=r (basis _ i)
    have e : combine (mapped (residue O) A) (basis _ i)=(A i).map (residue O) := by
      ext; simp [basis,combine,mapped]
    rw [e] at m
    have s:=test i j d
    dsimp only at s
    rw [← m] at s
    fin_cases j <;> exact s
  exact ⟨A,h.sy,h.law,h.piv,near,U16.from_level f inj A h.sy h.law h.piv W c origin near⟩
variable [IsAlgClosed F] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
private theorem diagonal (v : Valuation F Γ) [CharP (ResidueField v.valuationSubring) 3]
    {A : Frame v.valuationSubring} (h : Normal (inclusion v) A) {t : ResidueField v.valuationSubring}
    (u : t^2= -1) (r : view (mapped (residue _) A) (-t) (-1) t) : False := by
  obtain ⟨i,root,e⟩:=U66.lift_root v (-t) (by linear_combination u)
  apply U31.impossible (inclusion v) Subtype.val_injective i root
  apply arrive Subtype.val_injective h r (cross i) (1+i)
  · simp [cross,Fin.sum_univ_three]; ring
  · intro l j d
    fin_cases l <;> fin_cases j <;> simp [basis,pack,picture,line,cross,map_ofNat,e] <;>
      apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
theorem impossible (v : Valuation F Γ) [CharP (ResidueField v.valuationSubring) 3]
    {A : Frame v.valuationSubring} (h : Normal (inclusion v) A)
    (one : combine (mapped (residue _) A) 1 0 0=1) : False := by
  obtain ⟨N,p,x,y,t,s,m⟩:=U158.orient Subtype.val_injective h one
  have r:=see p m
  rcases s with ⟨rfl,rfl,rfl|rfl⟩|⟨u,b,rfl⟩
  · apply U132.impossible (inclusion v) Subtype.val_injective
    apply arrive Subtype.val_injective p r n0 0
    · simp [n0,Fin.sum_univ_three] <;> ring
    · intro l j d
      fin_cases l <;> fin_cases j <;> simp [basis,pack,picture,line,n0,map_ofNat] <;>
        apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
  · exact U154.extra Subtype.val_injective p r
  · rcases mul_eq_zero.mp (show (y-1)*(y+1)=0 by linear_combination b) with e|e
    · obtain ⟨M,g,q⟩:=U164.swap p r
      rw [show y=1 by linear_combination e,mul_one] at q
      exact diagonal v g u q
    · rw [show y= -1 by linear_combination e,mul_neg_one] at r
      exact diagonal v p u r
end U153
namespace U73
open Matrix IsLocalRing U68
open IntegralReduction DirectModel
open U72 U112
open U110 (zeroMark)
open U192 U148 U25
theorem of_complex (space : HasThreeSpace) :
    ∃ V : ValuationSubring ℂ, let O := V.valuation.valuationSubring
      let k := ResidueField O
      let g := residue O
      CharP k 3 ∧ IsAlgClosed k ∧ ∃ (η : Fin 4 → O) (A : Fin 3 → FourMatrix O),
        (∀ q i j,A q i j=A q j i) ∧
        (∀ z,translated (combine (mapped (inclusion V.valuation) A) z) 1=24) ∧
        (∃ p : Fin 3 → Fin 4 × Fin 4,∀ i j,A i (p j).1 (p j).2=if i=j then 1 else 0) ∧
        (∀ i,Tag (η i) ∧ ProjectiveMark (mapped (inclusion V.valuation) A) i (η i : ℂ)) ∧
        (∀ i,g (η i)=0 ∨ g (η i)=1) ∧ (∀ i j,g (η i)=0 → g (η j)=0 → i=j) ∧
        (∀ s z,(Matrix.of fun i j => s+combine (mapped g A) z i j).permanent=0) ∧
        ((∀ i,g (zeroMark A i)=0) ∧ ∃ j : Fin 4,∀ i≠j,zeroDirection A i) := by
  classical
  obtain ⟨V,cp,η,A,sy,lv,pivot,marks,kind,uniq⟩ := U27.of_complex space
  letI : CharP (ResidueField V.valuation.valuationSubring) 3 := cp
  letI closed := U147.residue_closed V.valuation.valuationSubring
  let f := inclusion V.valuation
  let g := residue V.valuation.valuationSubring
  refine ⟨V,cp,closed,η,A,sy,lv,pivot,marks,kind,uniq,U146.reduced_level f Subtype.val_injective A lv,?_⟩
  apply from_marks f Subtype.val_injective A sy lv η (fun i => (marks i).2) kind uniq
  intro i red
  by_contra nz
  let e:=Equiv.swap 0 i
  let B:=U144.rows A e
  have det : U111.spokes B 0=U111.spokes A i := by
    ext j q
    simp [B,e,U144.rows,U111.spokes,rowBlock]
  obtain ⟨N,h,_,b⟩:=U150.normalize (A:=B) (fun q j l => sy q _ _)
    (U144.rows_level f A lv e) (by rw [det]; exact nz)
  have tag : ProjectiveMark (mapped f B) 0 (f (η i)) :=
    U144.rows_mark (mapped f A) e _ (by
      rw [show e 0=i by simp [e]]
      change ProjectiveMark (mapped (inclusion V.valuation) A) i (η i : ℂ)
      exact (marks i).2)
  exact U153.impossible V.valuation h (U150.marked Subtype.val_injective b tag red)
end U73
namespace U47
open Matrix IsLocalRing U68
open DirectModel U184 U186
open U188 (occurs center)
open U81 (hasLeaves)
open U58 (three flat fixed)
theorem back {k : Type*} [Field k] {W T : Frame k} (o : occurs W T) (h : hasLeaves T) :
    hasLeaves W := by
  obtain ⟨e,i⟩ := o
  obtain ⟨π,r,s,f⟩ := h
  refine ⟨π.trans e,r,s,fun j => ?_⟩
  obtain ⟨x,a⟩ := f j
  obtain ⟨y,b⟩ := U189.mix_in e i x
  rw [← b] at a
  exact ⟨y,a⟩
def remaining {k : Type*} [Field k] (T : Frame k) :=
  ResidualData T ∧ three T ∧ ¬occurs T center ∧ ¬hasLeaves T ∧ (flat T ∨ fixed T)
set_option maxHeartbeats 1300000 in
theorem of_complex (space : HasThreeSpace) :
    ∃ V : ValuationSubring ℂ,let k:=ResidueField V.valuation.valuationSubring
      CharP k 3 ∧ IsAlgClosed k ∧ ∃ T : Frame k,remaining T := by
  obtain ⟨V,cp,ac,_,A,sy,lv,⟨p,piv⟩,_,_,_,red,marks,m,rows⟩ := U73.of_complex space
  let O:=V.valuation.valuationSubring
  letI : CharP (ResidueField O) 3 := cp
  letI : IsAlgClosed (ResidueField O) := ac
  let f:=inclusion V.valuation
  have inj : Function.Injective f := Subtype.val_injective
  have d := from_marks f inj A sy lv p piv red marks
  have z : three (frame A) := ⟨m,fun i e => sparse f inj A sy lv i (rows i e)⟩
  obtain ⟨T,o,a,b,h⟩ := U58.reduce d z
  refine ⟨V,cp,ac,T,a,b,?_,?_,h⟩
  · exact fun t => U166.impossible V.valuation f inj A sy lv (U191.trans o t)
  · intro t
    obtain ⟨u,N,s,i⟩ := U88.extract V.valuation A _ sy lv
      (physical f inj A sy lv) (back o t)
    exact U87.impossible i
end U47
namespace U48
open Matrix U184
open U67 (h2 h3 h4 symmetric entries_eq primitive2 primitive3 primitive4)
open U68.IntegralReduction (combine)
open U107 (K tail diff)
variable {k : Type*} [Field k] [CharP k 3]
abbrev M (k : Type*) := Matrix (Fin 4) (Fin 4) k
def read (f : k → k → k → k → k → k → k → k → k → k → k) (B : M k) :=
  f (B 0 0) (B 0 1) (B 0 2) (B 0 3) (B 1 1) (B 1 2) (B 1 3) (B 2 2) (B 2 3) (B 3 3)
def Q (B : M k) := -read h2 B
def C (B : M k) := read h3 B
def F (B : M k) := read h4 B
def S (B : M k) := read (fun a b c d e f g h i j => a+e+h+j-b-c-d-f-g-i) B
def q (B D : M k) := Q (B+D)-Q B-Q D
def c (B D : M k) := -C (D+B)-C (D-B)-C D
def f (B D : M k) := -F (B+D)-F (B-D)-F B-F D
def mem (W : Frame k) (B : M k) := ∃ x,phys (mix W x)=B
variable {W : Frame k} {B D : M k}
theorem mem.add (b : mem W B) (d : mem W D) : mem W (B+D) := by
  obtain ⟨x,rfl⟩:=b; obtain ⟨y,rfl⟩:=d
  refine ⟨x+y,?_⟩
  ext i j
  simp [phys_mix,combine,add_mul,Finset.sum_add_distrib]
theorem mem.smul (b : mem W B) (t : k) : mem W (t • B) := by
  obtain ⟨x,rfl⟩:=b
  refine ⟨t • x,?_⟩
  ext i j
  simp [phys_mix,combine,smul_eq_mul,mul_assoc,Finset.mul_sum]
theorem mem.sub (b : mem W B) (d : mem W D) : mem W (B-D) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using b.add (d.smul (-1))
theorem mem.sy (b : mem W B) (i j) : B i j=B j i := by
  obtain ⟨x,rfl⟩:=b
  exact U78.symmetric_phys _ _ _
theorem mem.sum (b : mem W B) : S B=0 := by
  obtain ⟨x,rfl⟩:=b
  simp [S,read,phys,entries_eq,symmetric]
  ring_nf
  reduce_mod_char!
theorem mem.values (b : mem W B) (d : ResidualData W) : Q B=0 ∧ C B=0 ∧ F B=0 := by
  obtain ⟨x,rfl⟩:=b
  let v:=mix W x
  have eq (j) : jet j v=0 := d.equations x j
  change Q (phys v)=0 ∧ C (phys v)=0 ∧ F (phys v)=0
  rw [Q,C,F,phys,entries_eq]
  refine ⟨?_,?_,?_⟩
  · exact neg_eq_zero.mpr ((primitive2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).trans
      (show 16*jet 0 v=0 by rw [eq,mul_zero]))
  · exact (primitive3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).trans
      (show 64*jet 1 v=0 by rw [eq,mul_zero])
  · exact (primitive4 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)).trans
      (show 8*jet 2 v=0 by rw [eq,mul_zero])
theorem mem.pair (b : mem W B) (e : mem W D) (d : ResidualData W) :
    q B D=0 ∧ c B D=0 ∧ c D B=0 ∧ f B D=0 := by
  have p:=b.values d; have r:=e.values d
  have s:=(b.add e).values d; have t:=(b.sub e).values d
  have u:=(e.add b).values d; have v:=(e.sub b).values d
  simp only [q,c,f,p.1,p.2.1,p.2.2,r.1,r.2.1,r.2.2,s.1,s.2.1,s.2.2,t.2.1,t.2.2,
    u.2.1,v.2.1,neg_zero,sub_self,and_self]
theorem mem.polar (b : mem W B) (e : mem W D) (d : ResidualData W) (z : ∀ i,B 0 i=0) :
    diff D ⬝ᵥ (K (tail B) *ᵥ diff D)=0 := by
  apply U107.zero _ _ b.sy e.sy z
  intro s
  obtain ⟨x,h⟩ := e.add (b.smul s)
  have g:=U107.homogeneous d x (-D 0 0)
  rw [h] at g
  exact g
end U48
namespace U51
open Matrix U184 U48
open U188 (occurs center)
open U62 (inverse)
open U81 (hasLeaves)
open U58 (three witness)
open U68.IntegralReduction (combine)
variable {k : Type*} [Field k] [CharP k 3]
abbrev Perm := Equiv.Perm (Fin 4)
def move (π : Perm) (W : Frame k) : Frame k := fun i => coordinates ((phys (W i)).submatrix π π)
private theorem read (π : Perm) (w : Fin 9 → k) :
    phys (coordinates ((phys w).submatrix π π))=(phys w).submatrix π π := by
  rw [recover ((phys w).submatrix π π) (fun i j => U78.symmetric_phys w (π i) (π j)) ?_,show (16:k)=1 by reduce_mod_char!,one_smul]
  change (∑ j,∑ i,phys w (π i) (π j))=0
  calc
    _ = ∑ j,∑ i,phys w i (π j) := Finset.sum_congr rfl (fun j _ => Equiv.sum_comp π (fun i => phys w i (π j)))
    _ = ∑ j,∑ i,phys w i j := Equiv.sum_comp π (fun j => ∑ i,phys w i j)
    _ = 0 := by
      simp [phys,U67.entries_eq,U67.symmetric,Fin.sum_univ_four]
      ring
theorem mixing (π : Perm) (W : Frame k) (x : Fin 3 → k) :
    phys (mix (move π W) x)=(phys (mix W x)).submatrix π π := by
  ext i j
  simp [phys_mix,combine,move,read]
theorem inside (π : Perm) (W : Frame k) : occurs W (move π W) := by
  refine ⟨π,fun i => ⟨Pi.single i 1,?_⟩⟩
  rw [U191.identity_mem,move,read]
theorem moved {W : Frame k} {B : M k} (π : Perm) (b : mem W B) : mem (move π W) (B.submatrix π π) := by
  obtain ⟨x,rfl⟩ := b
  exact ⟨x,mixing π W x⟩
theorem inj {W : Frame k} (d : ResidualData W) : Function.Injective (fun x => phys (mix W x)) := by
  intro x y e
  apply d.independent
  exact (inverse _).symm.trans ((congrArg coordinates e).trans (inverse _))
theorem nz {W : Frame k} (d : ResidualData W) {x : Fin 3 → k} (n : x≠0) : phys (mix W x)≠0 := by
  intro e
  apply n
  apply inj d
  change phys (mix W x)=phys (mix W 0)
  rw [e,phys_mix]
  ext i j; simp [combine]
theorem data [Infinite k] {W : Frame k} (d : ResidualData W) (π : Perm) : ResidualData (move π W) := by
  have h:=U189.tests d (inside π W)
  refine ⟨?_,h.equations,fun i => (U115.det_test _ _).mpr (h.marks i)⟩
  intro x y e
  have a := congrArg phys e
  rw [mixing,mixing] at a
  apply inj d
  ext i j
  simpa using congrArg (fun N => N (π.symm i) (π.symm j)) a
theorem witness_move {W : Frame k} (π : Perm) (i : Fin 4) (h : witness W (π i)) :
    witness (move π W) i := by
  obtain ⟨x,nx,z⟩ := h
  refine ⟨x,nx,?_⟩
  funext j
  have e : (rowFrame (move π W) i *ᵥ x) j=phys (mix (move π W) x) i (rowOrder i j) := by
    simp [rowFrame,phys_mix,combine,mulVec,dotProduct,mul_comm]
  rw [e,mixing]
  exact U187.witness _ z _
theorem three_move {W : Frame k} (π : Perm) (h : three W) : three (move π W) := by
  obtain ⟨m,r⟩:=h
  exact ⟨π.symm m,fun i n => witness_move π i (r _ (fun e => n (π.eq_symm_apply.mpr e)))⟩
structure Good (W : Frame k) : Prop where
  d : ResidualData W
  rows : three W
  n : ¬occurs W center
  l : ¬hasLeaves W
theorem Good.turn [Infinite k] {W : Frame k} (g : Good W) (π : Perm) : Good (move π W) :=
  ⟨data g.d π,three_move π g.rows,fun h => g.n (U191.trans (inside π W) h),
    fun h => g.l (U47.back (inside π W) h)⟩
theorem row {W : Frame k} (d : ResidualData W) (i : Fin 4) (h : witness W i) :
    ∃ B : M k,mem W B ∧ B≠0 ∧ ∀ j,B i j=0 := by
  obtain ⟨x,n,z⟩:=h
  exact ⟨_,⟨x,rfl⟩,nz d n,U187.witness i z⟩
theorem sub_ne {B : M k} (π : Perm) (n : B≠0) : B.submatrix π π≠0 := by
  intro e
  apply n
  ext i j
  simpa using congrArg (fun N => N (π.symm i) (π.symm j)) e
theorem order (i j m : Fin 4) (ne : i≠j) : ∃ π : Perm,π 0=i ∧ π 1=j ∧ π 2≠m := by
  let p:=Equiv.swap 0 i
  let q:=(Equiv.swap 1 (p.symm j)).trans p
  have a : p 0=i := Equiv.swap_apply_left _ _
  have b : p.symm j≠0 := by
    intro e
    exact ne (a.symm.trans (by rw [← e,p.apply_symm_apply]))
  have u : q 0=i := by simp [q,Equiv.swap_apply_def,b.symm,a]
  have v : q 1=j := by simp [q]
  by_cases t : q 2=m
  · refine ⟨(Equiv.swap 2 3).trans q,u,v,?_⟩
    change q 3≠m
    rw [← t]
    exact q.injective.ne (by decide)
  · exact ⟨q,u,v,t⟩
end U51
namespace U54
open Matrix U184 U48
open U67 (symmetric h2 h3)
open U68.IntegralReduction (combine)
variable {k : Type*} [Field k] [CharP k 3]
def d (i : k) := -1-i
def e (i : k) := -1+i
def X (i : k) := symmetric 0 0 0 0 0 0 0 (d i) 1 (e i)
def disjoint (i : k) := symmetric (d i) 1 0 0 (e i) 0 0 0 0 0
def adjacent (i : k) := symmetric (e i) 0 0 1 0 0 0 0 0 (d i)
def arms : M k := symmetric 0 0 0 1 0 0 (-1) 0 0 0
def lastEdge (i : k) := symmetric (d i) 0 1 0 0 0 0 (e i) 0 0
def Z (i a b l t u v g : k) :=
  let r:=i*(u+v)
  symmetric (a-l+r+g) (a+l+r) (a+b-g+u+t) (a+b-g-u-t)
    (a-l+r-g) (a-b+g+u-t) (a-b+g-u+t) (r+v) 0 (r-v)
def cut (s : Bool) (N : M k) :=
  if s then N 0 2-N 0 3-N 1 2+N 1 3 else -N 0 0-N 1 1-N 0 1
theorem pick {W : Frame k} (h : ResidualData W) (s : Bool) :
    ∃ N : M k,mem W N ∧ N≠0 ∧ N 2 3=0 ∧ cut s N=0 := by
  let A : Matrix (Fin 3) (Fin 3) k := fun i j => ![phys (W j) 2 3,cut s (phys (W j)),0] i
  obtain ⟨x,nx,m⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (show A.det=0 by rw [Matrix.det_fin_three]; simp [A])
  have p:=congrFun m 0
  have r:=congrFun m 1
  simp [A,mulVec,dotProduct,Fin.sum_univ_three] at p r
  refine ⟨_,⟨x,rfl⟩,U51.nz h nx,?_,?_⟩
  · simp [phys_mix,combine,Fin.sum_univ_three]; linear_combination p
  · cases s <;> simp [cut,phys_mix,combine,Fin.sum_univ_three] at r ⊢ <;> linear_combination r
set_option maxHeartbeats 1800000 in
theorem chart {W : Frame k} (h : ResidualData W) {i : k} (m : mem W (X i))
    {N : M k} (n : mem W N) (z : N 2 3=0) : ∃ a b l t u v g,N=Z i a b l t u v g := by
  let a:=N 0 2; let b:=N 0 3; let r:=N 1 2; let s:=N 1 3
  let g:=N 1 1-N 0 0
  have p:=n.sum
  have q0:=(m.pair n h).1
  simp [S,U48.read,q,Q,h2,X,d,e,symmetric,z] at p q0
  refine ⟨a+b+r+s,a+b-r-s+g,-N 0 0-N 1 1-N 0 1,a-b-r+s,a-b+r-s,N 3 3-N 2 2,g,?_⟩
  refine Matrix.ext ?_
  simp [everyFour,Z,a,b,r,s,g,symmetric,n.sy 1 0,n.sy 2 0,n.sy 2 1,n.sy 3 0,n.sy 3 1,n.sy 3 2,z]
  grobner
set_option maxHeartbeats 1800000 in
theorem cut_read (s : Bool) (i a b l t u v g : k) :
    cut s (Z i a b l t u v g)=if s then t else l := by
  cases s <;> apply sub_eq_zero.mp <;> simp [cut,Z,symmetric] <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 1800000 in
theorem scaling (i a b l t u v g r : k) :
    r • Z i a b l t u v g=Z i (r*a) (r*b) (r*l) (r*t) (r*u) (r*v) (r*g) := by
  refine Matrix.ext ?_; simp [everyFour,Z,symmetric,smul_eq_mul] <;> and_intros <;> grobner
set_option maxHeartbeats 1800000 in
theorem powers (i : k) (sq : i^2= -1) : i^3= -i ∧ i^4=1 ∧ i^5=i ∧ i^6= -1 ∧ i≠0 := by
  refine ⟨by linear_combination i*sq,by linear_combination (i^2-1)*sq,
    by linear_combination i*(i^2-1)*sq,by linear_combination (i^4-i^2+1)*sq,?_⟩
  intro z; simp [z] at sq
set_option maxHeartbeats 1800000 in
theorem quad (i a b l t u v g : k) (sq : i^2= -1) :
    Q (Z i a b l t u v g)=t^2-a^2-b^2-l^2 := by
  simp [Q,U48.read,h2,Z,symmetric]
  grobner
set_option maxHeartbeats 3200000 in
theorem polar (i a b l t u v g : k) (sq : i^2= -1) :
    c (Z i a b l t u v g) (X i)=u*v+i*t*g := by
  simp [c,C,U48.read,h3,Z,X,d,e,symmetric]
  grobner
end U54
namespace U44
open Matrix U184 U48 U54
open U67 (symmetric)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 2000000 in
theorem mixed {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) {a b l t u v g A B L T U V G : k}
    (n : mem W (Z i a b l t u v g)) (y : mem W (Z i A B L T U V G)) :
    a*A+b*B+l*L-t*T=0 ∧ u*V+v*U+i*(t*G+g*T)=0 := by
  have s:=n.add y
  rw [show Z i a b l t u v g + Z i A B L T U V G =
      Z i (a+A) (b+B) (l+L) (t+T) (u+U) (v+V) (g+G) by
    refine Matrix.ext ?_; simp [everyFour,Z,symmetric] <;> grobner] at s
  have p (a b l t u v g : k) (n : mem W (Z i a b l t u v g)) :
      t^2-a^2-b^2-l^2=0 ∧ u*v+i*t*g=0 := by
    rw [← quad _ _ _ _ _ _ _ _ sq,← polar _ _ _ _ _ _ _ _ sq]
    exact ⟨(n.values h).1,(n.pair m h).2.1⟩
  obtain ⟨f,r⟩:=p _ _ _ _ _ _ _ n
  obtain ⟨j,k⟩:=p _ _ _ _ _ _ _ y
  obtain ⟨w,z⟩:=p _ _ _ _ _ _ _ s
  exact ⟨by linear_combination (norm := ring_nf <;> reduce_mod_char!) w-f-j,by linear_combination z-r-k⟩
set_option maxHeartbeats 2000000 in
theorem pickZ {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (s : Bool) :
    ∃ a b l t u v g : k,mem W (Z i a b l t u v g) ∧ Z i a b l t u v g≠0 ∧
      (if s then t else l)=0 ∧ t^2-a^2-b^2-l^2=0 ∧ u*v+i*t*g=0 := by
  obtain ⟨N,n,nz,z,p⟩:=pick h s
  obtain ⟨a,b,l,t,u,v,g,rfl⟩:=chart h m n z
  rw [cut_read] at p
  refine ⟨_,_,_,_,_,_,_,n,nz,p,?_,?_⟩
  · rw [← quad _ _ _ _ _ _ _ _ sq]; exact (n.values h).1
  · rw [← polar _ _ _ _ _ _ _ _ sq]; exact (n.pair m h).2.1
set_option maxHeartbeats 2000000 in
theorem disj_eq (i : k) : disjoint i=Z i 0 (-i) 1 0 0 0 (-i) := by
  refine Matrix.ext ?_; simp [everyFour,disjoint,Z,symmetric,d,e] <;> grobner
set_option maxHeartbeats 2000000 in
theorem arms_eq (i : k) : arms=Z i 0 (-1) 0 1 0 0 0 := by
  refine Matrix.ext ?_; simp [everyFour,arms,Z,symmetric] <;> and_intros <;> grobner
set_option maxHeartbeats 2000000 in
theorem adj_eq (i : k) (sq : i^2= -1) : adjacent i=Z i 1 (d i) (-e i) (-1) (-1) (d i) (-e i) := by
  refine Matrix.ext ?_; simp [everyFour,adjacent,Z,symmetric,d,e] <;> grobner
end U44
namespace U36
open Matrix U184 U48 U54
open U44
open U67 (symmetric h3)
open U51 (Good)
variable {k : Type*} [Field k] [CharP k 3]
def N (i b l u v : k) := Z i (-d i*b+e i*l) b l 0 u v (i*(v-d i*u))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem marked [Infinite k] {W : Frame k} (h : ResidualData W)
    {i b l u v : k} (sq : i^2= -1) (m : mem W (X i)) (y : mem W (adjacent i))
    (n : mem W (N i b l u v)) : v=i*b-(b+l)+d i*u := by
  obtain ⟨x,hx⟩:=m
  obtain ⟨w,hw⟩:=y
  obtain ⟨z,hz⟩:=n
  have r:=U82.marks h (mix W x) (mix W w) (mix W z)
    ⟨x,rfl⟩ ⟨w,rfl⟩ ⟨z,rfl⟩ 3
  simp [U183.mark,U115.flag,rowFrame,rowOrder,
    Matrix.det_fin_three,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four,hx,hw,hz] at r
  apply mul_left_cancel₀ (powers i sq).2.2.2.2
  apply sub_eq_zero.mp
  refine Eq.trans ?_ r
  obtain ⟨p,f,s,t,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [X,adjacent,N,Z,symmetric,d,e]
  ring_nf
  simp only [sq,p,f,s,t]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem cubic (i b l u v : k) (sq : i^2= -1) :
    c (N i b l u v) (adjacent i)=(u-(b+l))*(u+(b+l)-v) := by
  obtain ⟨p,f,s,t,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [c,C,U48.read,h3,N,Z,adjacent,d,e,symmetric]
  ring_nf
  simp only [sq,p,f,s,t]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem scalar {i b l u v : k} (sq : i^2= -1) (hv : v=i*b-(b+l)+d i*u)
    (q : (0:k)^2-(-d i*b+e i*l)^2-b^2-l^2=0)
    (h : u*v=0) (p : (u-(b+l))*(u+(b+l)-v)=0) : l= -b ∧ u=0 := by
  subst v
  unfold d e at *
  have t : (u-(-1-i)*(b+l))^2=0 := by
    linear_combination (norm := ring_nf <;> simp only [sq] <;> ring_nf <;> reduce_mod_char!) q+h+p
  have hu : u=(-1-i)*(b+l) := sub_eq_zero.mp (by simpa using t)
  rw [hu] at p h
  have f : -i*(b+l)^2=0 := by
    obtain ⟨w,x,y,z,_⟩:=powers i sq
    linear_combination (norm := ring_nf <;> simp only [sq,w,x,y,z] <;> ring_nf <;> reduce_mod_char!) (-1-i)*(p+h)-h
  have z : b+l=0 := by simpa [(powers i sq).2.2.2.2] using f
  exact ⟨by linear_combination z,by rw [hu,z,mul_zero]⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem edge (i b : k) (sq : i^2= -1) :
    N i b (-b) 0 (i*b)=b • (adjacent i+lastEdge i) := by
  ext j k; fin_cases j <;> fin_cases k <;>
    simp [N,Z,adjacent,lastEdge,d,e,symmetric,smul_eq_mul] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> (try simp only [sq]) <;> (try ring_nf) <;> reduce_mod_char!
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem impossible [Infinite k] {W : Frame k} (h : Good W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (y : mem W (adjacent i)) : False := by
  obtain ⟨a,b,l,t,u,v,g,n,nz,z,p,r⟩:=pickZ h.d sq m true
  change t=0 at z
  subst t
  obtain ⟨j,k'⟩:=mixed h.d sq m n ((adj_eq i sq) ▸ y : mem W (Z i 1 (d i) (-e i) (-1) (-1) (d i) (-e i)))
  have ha : a= -d i*b+e i*l := by linear_combination j
  have hg : g=i*(v-d i*u) := by linear_combination i*k'+g*sq
  subst a; subst g
  change mem W (N i b l u v) at n
  change N i b l u v≠0 at nz
  have hv:=marked h.d sq m y n
  have s:=(n.pair y h.d).2.1
  rw [cubic _ _ _ _ _ sq] at s
  obtain ⟨hl,hu⟩:=scalar sq hv p (by simpa using r) s
  subst l; subst u
  simp at hv
  subst v
  rw [edge _ _ sq] at n nz
  have nb : b≠0 := by intro z; simp [z] at nz
  have last : mem W (lastEdge i) := by
    simpa [inv_smul_smul₀ nb] using (n.smul b⁻¹).sub y
  refine h.l ⟨Equiv.swap 0 1,i,sq,fun j => ?_⟩
  let P : Fin 3 → M k := ![X i,adjacent i,lastEdge i]
  have f : mem W (P j) := by fin_cases j; exact m; exact y; exact last
  obtain ⟨x,hx⟩:=f
  refine ⟨x,?_⟩
  rw [hx]
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> rfl
end U36
namespace U38
variable {R : Type*} [Add R] [Sub R] [Neg R] [Mul R] [Pow R ℕ] [OfNat R 1]
def A (s : R) := -s*(s-1)^2
def X (s : R) := (A s+1)^2+s^2
def U (s : R) := A s*(A s+1)
def V (s : R) := -(A s)*s
def m1 (s : R) := ![1+s^2-s^3+s^4+s^5-s^6,1+s^3+s^5-s^6,-1+s+s^3,1-s+s^2+s^4]
def m2 (s : R) := ![1+s-s^2-s^3,1-s^2-s^3,1,1-s]
def restrict (side : Bool) (s : R) (m : Fin 4 → R) :=
  if side then ![m 1+(-1-s-s^2)*m 0,m 2+(1-s)*m 0,m 3] else ![m 0,m 1+s*m 2,m 3]
def extend (side : Bool) (s : R) (z : Fin 3 → R) :=
  if side then ![(-1-s-s^2)*z 0+(1-s)*z 1,z 0,z 1,z 2] else ![z 0,z 1,s*z 1,z 2]
def cross (a b : Fin 3 → R) :=
  ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]
def minor (side : Bool) (s : R) :=
  extend side s (cross (restrict side s (m1 s)) (restrict side s (m2 s)))
def tests (x u v : R) (z : Fin 4 → R) (w : R) :=
  let a:=z 0; let b:=z 1; let c:=z 2
  let l:=a+b-w; let m:=z 3-w
  let D:=l*l+m*m+w*w; let r:=b*(l+w)+c*m; let p:=c*(l-w)-b*m
  let K:=a*l+b*b-c*c; let H:= -a*m+b*c; let N:=a*w+b*b+c*c
  let q:=D-K+r-N
  ![q,(u+v)*q+(x+u-v)*K+(-x+u+v)*H-x*N+u*(r+K+N)+v*(p+H),a*D-b*r+c*p]
def weights (side : Bool) (s : R) :=
  if side then ![s-s^4+s^5+s^9+s^11-s^13-s^15-s^18-s^19-s^20-s^23+s^24-s^25+s^26+s^27-s^30-s^31,
    -1-s+s^2-s^4+s^6+s^8+s^10-s^11+s^13-s^14-s^16+s^17+s^19-s^20-s^22-s^23-s^26,
    -s^3-s^5+s^6-s^8+s^9-s^10+s^11+s^15+s^17+s^19-s^22-s^23]
  else ![-s+s^2-s^4-s^6+s^8-s^9+s^10+s^11+s^12-s^13+s^15-s^17,
    -s+s^2-s^3-s^5-s^7+s^8,
    1+s^3+s^5-s^6-s^7-s^9]
def target (_ : Bool) (s : R) := (A s)^4*(X s)^3
def total (side : Bool) (s w : R) :=
  let p:=weights side s
  let f:=tests (X s) (U s) (V s) (minor side s) w
  p 0*f 0+p 1*f 1+p 2*f 2
end U38
namespace U39
open U38
variable {k : Type*} [Field k] [CharP k 3]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
theorem value (b : Bool) (s w : k) : total b s w=target b s := by
  cases b <;> simp [total,weights,tests,minor,extend,cross,restrict,m1,m2,target,X,U,V,A] <;>
    grind only
theorem nonzero (b : Bool) (s : k) (a : A s≠0) (x : X s≠0) : target b s≠0 := by
  exact mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ x)
theorem impossible (b : Bool) (s w : k) (a : A s≠0) (x : X s≠0)
    (z : tests (X s) (U s) (V s) (minor b s) w=0) : False := by
  apply nonzero b s a x
  rw [← value b s w]
  simp [total,z]
end U39
namespace U37
open Matrix U38
variable {k : Type*} [Field k] [CharP k 3]
private theorem proportional (a b z : Fin 3 → k) (nz : z≠0)
    (u : a ⬝ᵥ z=0) (v : b ⬝ᵥ z=0) : ∃ c : k,c • z=cross a b := by
  simp only [dotProduct,Fin.sum_univ_three] at u v
  have e (j l : Fin 3) : cross a b j*z l=cross a b l*z j := by
    fin_cases j <;> fin_cases l <;> simp [cross] <;> solve
      | linear_combination a 0*v-b 0*u
      | linear_combination b 0*u-a 0*v
      | linear_combination a 1*v-b 1*u
      | linear_combination b 1*u-a 1*v
      | linear_combination a 2*v-b 2*u
      | linear_combination b 2*u-a 2*v
  obtain ⟨j,n⟩ : ∃ j,z j≠0 := by
    by_contra! bad
    exact nz (funext bad)
  refine ⟨cross a b j/z j,?_⟩
  funext l
  simp only [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div]
  exact (div_eq_iff n).mpr (e j l)
private theorem project (b : Bool) (s : k) (z : Fin 3 → k) (m : Fin 4 → k) :
    restrict b s m ⬝ᵥ z=m ⬝ᵥ extend b s z := by
  cases b <;> simp [restrict,extend,dotProduct,Fin.sum_univ_three,Fin.sum_univ_four] <;> ring
theorem finish (s : k) (a : A s≠0) (x : X s≠0) (y : Fin 4 → k) (w : k)
    (p : m1 s ⬝ᵥ y=0) (q : m2 s ⬝ᵥ y=0)
    (r : (y 2-s*y 1)*(-y 0-(1+s+s^2)*y 1+(1-s)*y 2)=0)
    (f : ∀ c : k,tests (X s) (U s) (V s) (c • y) (c*w)=0) : y=0 := by
  obtain ⟨b,z,e⟩ : ∃ (b : Bool) (z : Fin 3 → k),y=extend b s z := by
    rcases mul_eq_zero.mp r with h|h
    · refine ⟨false,![y 0,y 1,y 3],?_⟩
      funext j; fin_cases j <;> simp [extend,sub_eq_zero.mp h]
    · refine ⟨true,![y 1,y 2,y 3],?_⟩
      funext j; fin_cases j <;> simp [extend]
      linear_combination -h
  subst y
  by_cases nz : z=0
  · subst z; funext j; cases b <;> fin_cases j <;> simp [extend]
  obtain ⟨c,h⟩ := proportional (restrict b s (m1 s)) (restrict b s (m2 s)) z nz
    (by rw [project,p]) (by rw [project,q])
  have e : minor b s=c • extend b s z := by
    rw [minor,← h]
    funext j; cases b <;> fin_cases j <;> simp [extend,smul_eq_mul] <;> ring
  exact (U39.impossible b s (c*w) a x (by rw [e]; exact f c)).elim
end U37
namespace U50
variable {k : Type*} [Field k] [CharP k 3]
def tau (t : k) := t^3-t
def test0 (t n l x y b j v : k) :=
  x^2-y^2-n*b=0 ∧
  j+(-y*x-v*(y+x)+j*(y-x)+b*(t*(y+x)+n-b))=0 ∧
  -j-tau t*b+(v^2+j*(v-x)+b*t^2*(n-b-t*l))=0
def test (t h r a n l : k) :=
  test0 t n l (l-t*n) (r-t*n) (h+t*(l-r)) (a+t*h+t^2*(r-l)+t^3*n) (a-l-t*(n+h))
private theorem small {t n l x y b j v : k} (nt : tau t≠0)
    (p : test0 t n l x y b j v) (q : test0 t (-n) (-l) (-x) (-y) (-b) (-j) (-v)) :
    x=0 ∧ y=0 ∧ b=0 ∧ j=0 ∧ v=0 := by
  obtain ⟨p,r,s⟩:=p
  obtain ⟨_,a,c⟩:=q
  have z : j=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) a-r
  subst j
  have u : tau t*b=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) s-c
  have zb:=(mul_eq_zero.mp u).resolve_left nt
  subst b
  have zv : v=0 := by simpa using s
  subst v
  have e : x^2=y^2 := sub_eq_zero.mp (by simpa using p)
  have f : y*x=0 := by simpa [neg_mul] using r
  rcases mul_eq_zero.mp f with z|z
  · subst y
    have a : x=0 := by simpa using e
    exact ⟨a,rfl,rfl,rfl,rfl⟩
  · subst x
    have a : y=0 := by simpa using e.symm
    exact ⟨rfl,a,rfl,rfl,rfl⟩
theorem vanish {t h r a n l : k} (nt : tau t≠0) (p : test t h r a n l)
    (q : test t (-h) (-r) (-a) (-n) (-l)) : h=0 ∧ r=0 ∧ a=0 ∧ n=0 ∧ l=0 := by
  unfold test at p
  obtain ⟨x,y,b,j,v⟩:=small nt p (by unfold test at q; convert q using 1 <;> ring)
  have u : tau t*n=0 := by
    unfold tau
    linear_combination (norm := ring_nf <;> reduce_mod_char!) j-v-x+t*b
  have zn:=(mul_eq_zero.mp u).resolve_left nt
  subst n
  simp at x y
  subst l; subst r
  simp at b
  subst h
  simp at v
  exact ⟨rfl,rfl,v,rfl,rfl⟩
end U50
namespace U49
open Matrix U184 U48 U50
open U67 (symmetric h2 h3 h4)
variable {k : Type*} [Field k] [CharP k 3]
def addM (w : Fin 4 → k) : M k := fun i j => w i+w j
def P (t : k) := addM ![1,t^2,(t+1)^2,(t-1)^2]
def B (p q z a d : k) := symmetric 0 0 0 0 (p+q+z-a-d) p q a z d
def H (a d : k) := a-d
def R (a d z : k) := a+d+z
def J (a d z : k) := a+d-z
def N (p q a d : k) := p-q+H a d
def L (p q z a d : k) := p+q+J a d z
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
private theorem eqs (t p q z a d : k) :
    let h:=H a d
    let r:=R a d z
    let j:=J a d z
    let n:=N p q a d
    let l:=L p q z a d
    let x:=l-t*n
    let y:=r-t*n
    let b:=h+t*(l-r)
    let u:=j+t*h+t^2*(r-l)+t^3*n
    let v:=j-l-t*(n+h)
    let D:=B p q z a d
    Q D=x^2-y^2-n*b ∧
    C (P t+D)-C D-Q D=u+(-y*x-v*(y+x)+u*(y-x)+b*(t*(y+x)+n-b)) ∧
    F (P t+D)+C D-Q D= -u-tau t*b+(v^2+u*(v-x)+b*t^2*(n-b-t*l)) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    simp [Q,C,F,U48.read,h2,h3,h4,B,P,addM,symmetric,H,R,J,N,L,tau]
    ring_nf
    reduce_mod_char!
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
private theorem tests {W : Frame k} (h : ResidualData W) {t : k} (m : mem W (P t))
    {p q z a d : k} (n : mem W (B p q z a d)) :
    test t (H a d) (R a d z) (J a d z) (N p q a d) (L p q z a d) := by
  obtain ⟨x,y,w⟩:=eqs t p q z a d
  have b:=n.values h
  have c:=(m.add n).values h
  unfold test test0
  rw [← x,← y,← w,b.1,b.2.1,c.2.1,c.2.2]
  simp
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
private theorem cancel {p q z a d : k}
    (e : H a d=0 ∧ R a d z=0 ∧ J a d z=0 ∧ N p q a d=0 ∧ L p q z a d=0) :
    B p q z a d=0 := by
  obtain ⟨h,r,j,n,l⟩:=e
  unfold L J at l
  unfold N H at n
  unfold H at h
  unfold R at r
  unfold J at j
  have zz : z=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) j-r
  have za : a=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) -h+r+j
  have zd : d=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) h+r+j
  have zp : p=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) j-l-n+h
  have zq : q=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) j-l+n-h
  ext i u; fin_cases i <;> fin_cases u <;> simp [B,symmetric,zz,za,zd,zp,zq]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 3200000 in
theorem kill {W : Frame k} (h : ResidualData W) {t : k} (m : mem W (P t)) (nt : tau t≠0)
    {D : M k} (n : mem W D) (z : ∀ j,D 0 j=0) : D=0 := by
  have r:=n.sum
  simp [S,U48.read,z] at r
  let p:=D 1 2; let q:=D 1 3; let w:=D 2 3; let a:=D 2 2; let d:=D 3 3
  have e : D=B p q w a d := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,symmetric,p,q,w,a,d,n.sy 1 0,n.sy 2 0,n.sy 3 0,n.sy 2 1,n.sy 3 1,n.sy 3 2,z]
    linear_combination r
  have b : mem W (B p q w a d) := by rw [← e]; exact n
  have f : mem W (B (-p) (-q) (-w) (-a) (-d)) := by
    convert b.smul (-1) using 1
    refine Matrix.ext ?_; simp [everyFour,B,symmetric,smul_eq_mul] <;> grobner
  refine e.trans (cancel (vanish nt (tests h m b) ?_))
  convert tests h m f using 1 <;> simp [H,R,J,N,L] <;> ring
end U49
namespace U60
open Matrix U184 U48
open U67 (symmetric h2 h3 h4)
variable {k : Type*} [Field k] [CharP k 3]
def L (b t : k) := symmetric 0 b b b t t t t t t
def sums (B : M k) := B 1 1+B 2 2+B 3 3-B 1 2-B 1 3-B 2 3
def cof (B : M k) :=
  let a:=B 1 1; let b:=B 2 2; let c:=B 3 3
  let d:=B 1 2; let e:=B 1 3; let f:=B 2 3
  b*c+f^2+a*c+e^2+a*b+d^2-d*c-e*f-e*b-d*f-f*a-d*e
def star (W : Frame k) := ∃ b t : k,mem W (L b t) ∧ L b t≠0
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
private theorem identities (b t : k) (B : M k) :
    q (L b t) B=(b+t)*sums B ∧
    c (L b t) B+t*q (L b t) B=b^2*sums B ∧
    f (L b t) B-t*c B (L b t)-t^2*Q B=(b-t)^2*cof B ∧
    c B (L t t)=t*(Q B-cof B) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    simp [q,c,f,Q,C,F,U48.read,h2,h3,h4,L,symmetric,sums,cof]
    ring_nf
    reduce_mod_char!
set_option maxHeartbeats 3600000 in
set_option maxRecDepth 12000 in
theorem constraints {W : Frame k} (h : ResidualData W) (s : star W) {B : M k} (n : mem W B) :
    sums B=0 ∧ cof B=0 := by
  obtain ⟨b,t,m,nz⟩:=s
  obtain ⟨j,r,p,v⟩:=m.pair n h
  obtain ⟨x,y,z,w⟩:=identities b t B
  rw [j] at x
  rw [j,r] at y
  rw [v,p,(n.values h).1] at z
  have nt : b=0 → t≠0 := by
    rintro rfl rfl
    exact nz (by ext a b; fin_cases a <;> fin_cases b <;> rfl)
  constructor
  · by_cases u : b=0
    · simpa [u,nt u] using x.symm
    · simpa [u] using y.symm
  · by_cases u : b=t
    · subst b
      have a : t≠0 := fun e => nt e e
      rw [p,(n.values h).1] at w
      simpa [a] using w.symm
    · simpa [sub_ne_zero.mpr u] using z.symm
end U60
namespace U43
open Matrix U184 U48 U51
open U60 (L star)
open U49 (addM P)
open U50 (tau)
open U67 (symmetric entries_eq h3 h4)
variable {k : Type*} [Field k] [CharP k 3]
def E (w : Fin 4 → k) (t : k) := addM w+L 0 t
set_option maxHeartbeats 2500000 in
theorem from_flat {W : Frame k} (h : Good W) (p : U58.flat W) :
    ∃ (w : Fin 4 → k) (t : k),(∑ j,w j)=0 ∧ mem W (E w t) ∧ E w t≠0 := by
  obtain ⟨x,n,b⟩:=p
  let v:=mix W x
  let a:=v 0; let c:=v 1; let d:=v 2
  let w:=![a+c+d,a-c-d,-a+c-d,-a-c+d]
  change U57.constantBlock v at b
  obtain ⟨r,s,f,g,l⟩:=b
  have e : phys v=E w (v 8) := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply sub_eq_zero.mp <;>
      simp [phys,entries_eq,E,addM,L,symmetric,w,a,c,d,r,s,f,g,l] <;> ring_nf <;> reduce_mod_char!
  refine ⟨w,v 8,by simp [w,Fin.sum_univ_four]; ring,⟨x,e⟩,?_⟩
  rw [← e]
  exact nz h.d n
set_option maxHeartbeats 2500000 in
theorem flat_c (w : Fin 4 → k) (t : k) (s : (∑ j,w j)=0) :
    C (E w t)=t*(w 0)^2 := by
  rw [Fin.sum_univ_four] at s
  have z : w 3= -w 0-w 1-w 2 := by linear_combination s
  apply sub_eq_zero.mp
  simp [C,U48.read,h3,E,addM,L,symmetric,z]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 2500000 in
theorem zero_head {W : Frame k} (h : Good W) {w : Fin 4 → k} {t : k}
    (s : (∑ j,w j)=0) (m : mem W (E w t)) (n : E w t≠0) (a : w 0=0) : star W := by
  rw [Fin.sum_univ_four,a] at s
  have z : w 3= -w 1-w 2 := by linear_combination s
  have p : F (E w t)=(w 1-w 2)^4 := by
    apply sub_eq_zero.mp
    simp [F,U48.read,h4,E,addM,L,symmetric,a,z]
    ring_nf
    reduce_mod_char!
  rw [(m.values h.d).2.2] at p
  have b : w 1=w 2 := sub_eq_zero.mp (by simpa using p.symm)
  have u : E w t=L (w 2) (t-w 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E,addM,L,symmetric,z,a,b] <;> apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
  exact ⟨_,_,u ▸ m,u ▸ n⟩
set_option maxHeartbeats 2500000 in
theorem one_head {W : Frame k} (h : Good W) {w : Fin 4 → k}
    (s : (∑ j,w j)=0) (m : mem W (addM w)) (n : ∀ i,w i≠0) (a : w 0=1) :
    ∃ t : k,tau t≠0 ∧ mem W (P t) := by
  rw [Fin.sum_univ_four,a] at s
  have z : w 3= -1-w 1-w 2 := by linear_combination s
  let t:=w 2-w 3
  have p : F (addM w)=(w 1-t^2)^2 := by
    apply sub_eq_zero.mp
    simp [F,U48.read,h4,addM,t,a,z]
    ring_nf
    reduce_mod_char!
  rw [(m.values h.d).2.2] at p
  have b : w 1=t^2 := sub_eq_zero.mp (by simpa using p.symm)
  have c : w 2=(t+1)^2 := by
    rw [show (t+1)^2=t^2+2*t+1 by ring,← b]
    unfold t
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -s
  have d : w 3=(t-1)^2 := by
    rw [show (t-1)^2=t^2-2*t+1 by ring,← b]
    unfold t
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -s
  have u : w= ![1,t^2,(t+1)^2,(t-1)^2] := by funext i; fin_cases i <;> simp [a,b,c,d]
  refine ⟨t,?_,?_⟩
  swap
  · unfold P; rw [← u]; exact m
  have v : (tau t)^2≠0 := by
    rw [show (tau t)^2=w 1*w 2*w 3 by rw [b,c,d,tau]; ring]
    exact mul_ne_zero (mul_ne_zero (n 1) (n 2)) (n 3)
  exact fun e => v (by rw [e]; simp)
end U43
namespace U59
open Matrix U184 U48 U51
open U60
open U67 (symmetric h2 h3 h4 entries_eq)
open U188 (center)
open U68.IntegralReduction (combine)
variable {k : Type*} [Field k] [CharP k 3]
def spoke : M k := symmetric 0 0 1 (-1) 0 0 0 0 0 0
def coord (B : M k) := ![B 1 1,B 0 1,B 0 2]
def model (x : Fin 3 → k) := symmetric 0 (x 1) (x 2) (-x 1-x 2) (x 0) (x 0) (x 0) (x 0) (x 0) (x 0)
set_option maxHeartbeats 2400000 in
private theorem tests (B : M k) :
    q spoke B=B 1 2+B 2 2-B 1 3-B 3 3 ∧
    c spoke B=B 2 2+B 3 3+B 2 3 ∧
    f spoke B=B 1 1*B 3 3+B 1 3^2+B 1 1*B 2 2+B 1 2^2+B 1 1*B 2 3+B 1 2*B 1 3 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply sub_eq_zero.mp
    simp [q,c,f,Q,C,F,U48.read,h2,h3,h4,spoke,symmetric]
    ring_nf
    reduce_mod_char!
set_option maxHeartbeats 2400000 in
private theorem same {W : Frame k} (h : ResidualData W) (s : star W) (m : mem W spoke)
    {B : M k} (n : mem W B) :
    B 1 2=B 1 1 ∧ B 1 3=B 1 1 ∧ B 2 2=B 1 1 ∧ B 2 3=B 1 1 ∧ B 3 3=B 1 1 := by
  obtain ⟨a,b⟩:=constraints h s n
  obtain ⟨p,r,_,t⟩:=m.pair n h
  rw [(tests B).1] at p
  rw [(tests B).2.1] at r
  rw [(tests B).2.2] at t
  unfold sums at a
  unfold cof at b
  dsimp at b
  have j : B 2 2= -B 1 1-B 1 2 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) a-p+r
  have l : B 3 3= -B 1 1-B 1 3 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) a+p+r
  have x : B 2 3=B 1 2+B 1 3-B 1 1 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) a-r
  rw [j,l,x] at b t
  have v : (B 1 2+B 1 3+B 1 1)^2=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) b
  have w : (B 1 2-B 1 3)^2=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) t
  have y : B 1 2=B 1 3 := sub_eq_zero.mp (by simpa using w)
  have z : B 1 2+B 1 3+B 1 1=0 := by simpa using v
  have u : B 1 3=B 1 1 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) y-z
  rw [j,l,x,y,u]
  simp only [true_and]
  repeat' apply And.intro
  all_goals apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
set_option maxHeartbeats 2400000 in
private theorem inside {W : Frame k} (h : ResidualData W) (s : star W) (m : mem W spoke)
    {B : M k} (n : mem W B) : B=model (coord B) := by
  obtain ⟨a,b,j,l,w⟩:=same h s m n
  have u:=n.sum
  have v:=(n.values h).1
  simp [-neg_eq_zero,S,Q,U48.read,h2,a,b,j,l,w] at u v
  have z : (B 0 0)^2=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) v+(B 0 0+B 0 1+B 0 2+B 0 3)*u
  have t : B 0 0=0 := by simpa using z
  have r : B 0 3= -B 0 1-B 0 2 := by linear_combination -u+t
  ext i j'
  fin_cases i <;> fin_cases j' <;>
    simp [model,coord,symmetric,n.sy 1 0,n.sy 2 0,n.sy 3 0,n.sy 2 1,n.sy 3 1,n.sy 3 2,a,b,j,l,w,t,r]
set_option maxHeartbeats 2400000 in
theorem impossible {W : Frame k} (h : Good W) (s : star W) (m : mem W spoke) : False := by
  let A : (Fin 3 → k) →ₗ[k] (Fin 3 → k) :=
    { toFun:=fun x => coord (phys (mix W x))
      map_add':=by
        intro x y; funext j; fin_cases j <;>
          simp [coord,phys_mix,combine,add_mul,Finset.sum_add_distrib]
      map_smul':=by
        intro r x; funext j; fin_cases j <;>
          simp [coord,phys_mix,combine,smul_eq_mul,mul_assoc,Finset.mul_sum] }
  have e (x) : phys (mix W x)=model (A x) := inside h.d s m ⟨x,rfl⟩
  have i : Function.Injective A := by
    intro x y a
    apply inj h.d
    exact (e x).trans ((congrArg model a).trans (e y).symm)
  have u:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A) rfl).mp i
  apply h.n
  refine ⟨1,fun j => ?_⟩
  obtain ⟨x,b⟩:=u (coord (phys (center j)))
  refine ⟨x,?_⟩
  rw [e,b]
  ext r t
  fin_cases j <;> fin_cases r <;> fin_cases t <;>
    simp [model,coord,center,phys,entries_eq,symmetric] <;> reduce_mod_char!
end U59
namespace U61
open Matrix U184 U48 U51
open U60
open U67 (symmetric h2 h3)
variable {k : Type*} [Field k] [CharP k 3]
def B (x y a b t : k) := symmetric (x+y) 0 x y 0 0 0 a b t
def Y (i : k) := B (1+i) (1-i) (-1-i) 1 (-1+i)
def apart (W : Frame k) := ∀ N : M k,mem W N → N≠0 → (∀ j,N 1 j=0) → (∀ j,N 0 j=0) → False
set_option maxHeartbeats 2200000 in
private theorem shape {W : Frame k} (h : Good W) (s : star W) {N : M k}
    (n : mem W N) (z : ∀ j,N 1 j=0) :
    N=B (N 0 2) (N 0 3) (N 2 2) (N 2 3) (N 3 3) ∧
      N 2 2+N 3 3=N 2 3 ∧ N 2 2*N 3 3+(N 2 3)^2=0 := by
  obtain ⟨p,r⟩:=constraints h.d s n
  have u:=n.sum
  simp [sums,cof,S,U48.read,n.sy 0 1,z] at p r u
  have a : N 0 0=N 0 2+N 0 3 := by linear_combination u-p
  refine ⟨?_,by linear_combination p,by linear_combination r⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [B,symmetric,n.sy 0 1,n.sy 2 0,n.sy 3 0,n.sy 2 1,n.sy 3 1,n.sy 3 2,z,a]
set_option maxHeartbeats 2200000 in
private theorem zero {W : Frame k} (h : Good W) (s : star W) {x y : k}
    (m : mem W (B x y 0 0 0)) (nz : B x y 0 0 0≠0) : False := by
  have p:=(m.values h.d).1
  simp [-neg_eq_zero,Q,U48.read,h2,B,symmetric] at p
  have a : (x+y)^2=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) p
  have v : x+y=0 := by simpa using a
  have b : y= -x := by linear_combination v
  subst y
  have nx : x≠0 := by
    intro e
    exact nz (by ext j l; fin_cases j <;> fin_cases l <;> simp [B,symmetric,e])
  apply U59.impossible h s
  have t : B x (-x) 0 0 0=x • U59.spoke := by
    ext j l; fin_cases j <;> fin_cases l <;> simp [B,symmetric,U59.spoke,smul_eq_mul]
  rw [t] at m
  simpa [inv_smul_smul₀ nx] using m.smul x⁻¹
set_option maxHeartbeats 2200000 in
private theorem scalar {i x y : k} (sq : i^2= -1)
    (p : Q (B x y (-1-i) 1 (-1+i))=0) (r : C (B x y (-1-i) 1 (-1+i))=0) :
    (x=0 ∧ y=0) ∨ (x=1+i ∧ y=1-i) := by
  simp [-neg_eq_zero,Q,C,U48.read,h2,h3,B,symmetric] at p r
  have a : (x+y)^2+i*(y-x)=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p+sq
  have b : -(y-x)^2-i*(x+y)*(y-x)=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) r+(x+y)*sq
  have v : (x+y)^3*(x+y+1)=0 := by
    linear_combination b+((x+y)+(x+y)^2-i*(y-x))*a+(y-x)^2*sq
  have ni : i≠0 := by intro z; simp [z] at sq
  rcases mul_eq_zero.mp v with z|z
  · have u : x+y=0 := by simpa using z
    rw [u] at a
    have t : y=x := by simpa [ni,sub_eq_zero] using a
    subst y
    have e : x=0 := by linear_combination (norm := ring_nf <;> reduce_mod_char!) -u
    exact Or.inl ⟨e,e⟩
  · have u : x+y= -1 := by linear_combination z
    rw [u] at a
    have t : y-x=i := by linear_combination -i*a+(y-x)*sq
    exact Or.inr ⟨by linear_combination (norm := ring_nf <;> reduce_mod_char!) t-z,
      by linear_combination (norm := ring_nf <;> reduce_mod_char!) -t-z⟩
set_option maxHeartbeats 2200000 in
theorem leaf {W : Frame k} (h : Good W) (s : star W) (u : apart W)
    (w : U58.witness W 1) : ∃ i : k,i^2= -1 ∧ mem W (Y i) := by
  obtain ⟨N,m,nz,z⟩:=row h.d 1 w
  have l : N 2 3≠0 := by
    intro v
    obtain ⟨e,p,r⟩:=shape h s m z
    rw [v] at p r
    have a : (N 2 2)^2=0 := by linear_combination (N 2 2)*p-r
    have b : N 2 2=0 := by simpa using a
    have t : N 3 3=0 := by linear_combination p-b
    rw [b,t,v] at e
    exact zero h s (show mem W (B (N 0 2) (N 0 3) 0 0 0) by rw [← e]; exact m) (by rw [← e]; exact nz)
  let A:=(N 2 3)⁻¹ • N
  have n : mem W A:=m.smul _
  have na : A≠0:=smul_ne_zero (inv_ne_zero l) nz
  have az : ∀ j,A 1 j=0 := by intro j; simp [A,z]
  obtain ⟨e,p,r⟩:=shape h s n az
  have v : A 2 3=1 := by simp [A,l]
  rw [v] at p r e
  let i:= -1-A 2 2
  have sq : i^2= -1 := by
    unfold i
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (A 2 2)*p-r
  have t : A=B (A 0 2) (A 0 3) (-1-i) 1 (-1+i) := by
    rw [show -1-i=A 2 2 by unfold i; ring,
      show -1+i=A 3 3 by unfold i; linear_combination (norm := ring_nf <;> reduce_mod_char!) -p]
    exact e
  have f:=n.values h.d
  rw [t] at f
  rcases scalar sq f.1 f.2.1 with ⟨a,b⟩|⟨a,b⟩
  · exact (u A n na az (by intro j; rw [t,a,b]; fin_cases j <;> simp [B,symmetric])).elim
  · rw [a,b] at t
    exact ⟨i,sq,by unfold Y; rw [← t]; exact n⟩
end U61
namespace U56
open Matrix U184 U48 U54
open U67 (symmetric h3)
open U51 (Perm)
variable {k : Type*} [Field k] [CharP k 3]
def swap : Perm := Equiv.swap 0 1
def face (i a l t g : k) := Z i a (g-t) l t (-a) (d i*a) g
def found (W : Frame k) (i : k) :=
  mem W (disjoint i) ∨ mem W arms ∨ mem W (adjacent i)
def either (W : Frame k) (i : k) := found W i ∨ found (U51.move swap W) i
set_option maxHeartbeats 2000000 in
theorem shape {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) {N : M k} (n : mem W N) (z : ∀ j,N 2 j=0) :
    ∃ a l t g,N=face i a l t g := by
  obtain ⟨a,b,l,t,u,v,g,rfl⟩:=chart h m n (z 3)
  have x:=z 0; have y:=z 1; have p:=z 2
  simp [Z,symmetric] at x y p
  have r : u= -a := by linear_combination (norm := ring_nf <;> reduce_mod_char!) -x-y
  have s : b=g-t := by linear_combination (norm := ring_nf <;> reduce_mod_char!) -x+y
  have f : v=d i*a := by
    rw [r] at p
    unfold d
    linear_combination (norm := ring_nf <;> reduce_mod_char!) (i-1)*p-(v-a)*sq
  exact ⟨a,l,t,g,by rw [r,s,f,face]⟩
set_option maxHeartbeats 2000000 in
theorem normalize {W : Frame k} {i : k} {a l t g : k}
    (n : mem W (face i a l t g)) (nz : face i a l t g≠0) :
    ∃ a l t g,mem W (face i a l t g) ∧ face i a l t g≠0 ∧
      ((t=0 ∧ (l=0 ∨ l=1)) ∨ t= -1) := by
  have f (s : k) : s • face i a l t g=face i (s*a) (s*l) (s*t) (s*g) := by
    rw [face,scaling,face,mul_sub,mul_neg,mul_left_comm s (d i)]
  have p : ∃ s : k,s≠0 ∧ ((s*t=0 ∧ (s*l=0 ∨ s*l=1)) ∨ s*t= -1) := by
    by_cases z : t=0
    · by_cases u : l=0
      · exact ⟨1,one_ne_zero,by simp [z,u]⟩
      · exact ⟨l⁻¹,inv_ne_zero u,by simp [z,u]⟩
    · exact ⟨-t⁻¹,neg_ne_zero.mpr (inv_ne_zero z),by simp [z]⟩
  obtain ⟨s,ns,w⟩:=p
  exact ⟨_,_,_,_,f s ▸ n.smul s,by rw [← f]; exact smul_ne_zero ns nz,w⟩
set_option maxHeartbeats 2000000 in
private theorem cubic (i a l t g : k) (sq : i^2= -1) :
    C (face i a l t g)+(1+i)*a*(t^2-a^2-(g-t)^2-l^2)+
      a*((-a)*(d i*a)+i*t*g)= -e i*a^3-l*t^2 := by
  obtain ⟨p,r,s,h,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [C,U48.read,h3,face,Z,d,e,symmetric]
  ring_nf
  simp only [sq,p,r,s,h]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 2000000 in
theorem equations {W : Frame k} (h : ResidualData W) {i a l t g : k} (sq : i^2= -1)
    (m : mem W (X i)) (n : mem W (face i a l t g)) :
    t*g=e i*a^2 ∧ g^2+l^2+i*a^2=0 ∧ e i*a^3+l*t^2=0 := by
  have p := (n.values h).1
  have r := (n.pair m h).2.1
  unfold face at p r
  rw [quad _ _ _ _ _ _ _ _ sq] at p
  rw [polar _ _ _ _ _ _ _ _ sq] at r
  have f := cubic i a l t g sq
  rw [(n.values h).2.1,p,r] at f
  have b : t*g=e i*a^2 := by
    unfold d at r
    unfold e
    linear_combination -i*r+(t*g+a^2)*sq
  refine ⟨b,?_,by linear_combination f⟩
  unfold e at b
  linear_combination (norm := ring_nf <;> reduce_mod_char!) -p-b
end U56
namespace U55
open Matrix U184 U48 U54
open U56 U51
open U67 (symmetric)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 1800000 in
theorem squared {i : k} (sq : i^2= -1) : (e i)^2=i := by
  unfold e
  linear_combination (norm := ring_nf <;> reduce_mod_char!) sq
set_option maxHeartbeats 1800000 in
private theorem zero_t {W : Frame k} {i a l g : k} (sq : i^2= -1)
    (n : mem W (face i a l 0 g)) (nz : face i a l 0 g≠0) (u : l=0 ∨ l=1)
    (p : g^2+l^2+i*a^2=0) (r : e i*a^3+l*(0:k)^2=0) : either W i := by
  have ni:=(powers i sq).2.2.2.2
  have ne : e i≠0 := fun z => ni (by rw [← squared sq,z]; simp)
  simp [ne] at r
  subst a
  rcases u with rfl|rfl
  · simp at p
    subst g
    exact (nz (by ext j h; fin_cases j <;> fin_cases h <;> simp [face,Z,symmetric])).elim
  · have y : g^2=i^2 := by linear_combination p-sq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with rfl|rfl
    · right; left
      have b:=moved U56.swap n
      convert b using 1
      refine Matrix.ext ?_; simp [everyFour,U56.swap,Equiv.swap_apply_def,face,Z,symmetric,disjoint,d,e] <;> grobner
    · left; left
      convert n using 1
      refine Matrix.ext ?_; simp [everyFour,face,Z,symmetric,disjoint,d,e] <;> grobner
set_option maxHeartbeats 1800000 in
private theorem neg_t {W : Frame k} {i a l g : k} (sq : i^2= -1)
    (n : mem W (face i a l (-1) g))
    (b : -1*g=e i*a^2) (p : g^2+l^2+i*a^2=0) (r : e i*a^3+l*(-1:k)^2=0) :
    either W i := by
  have hg : g= -(e i*a^2) := by linear_combination -b
  have hl : l= -(e i*a^3) := by linear_combination r
  subst g; subst l
  have h : i*a^2*(a^2-1)^2=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) p-(a^4+a^6)*squared sq
  have w : a=0 ∨ a=1 ∨ a= -1 := by
    have ni:=(powers i sq).2.2.2.2
    simp [ni] at h
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp (show a^2=(1:k)^2 by simpa using sub_eq_zero.mp h))
  rcases w with rfl|rfl|rfl
  · left; right; left
    convert n.smul (-1) using 1
    refine Matrix.ext ?_; simp [everyFour,face,Z,symmetric,arms,smul_eq_mul] <;> grobner
  · left; right; right
    convert n using 1
    refine Matrix.ext ?_; simp [everyFour,face,Z,symmetric,adjacent,d,e] <;> grobner
  · right; right; right
    convert moved U56.swap (n.smul (-1)) using 1
    refine Matrix.ext ?_; simp [everyFour,U56.swap,Equiv.swap_apply_def,face,Z,symmetric,adjacent,d,e,smul_eq_mul] <;> grobner
set_option maxHeartbeats 1800000 in
theorem choose {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (w : U58.witness W 2) : either W i := by
  obtain ⟨N,n,nz,z⟩:=row h 2 w
  obtain ⟨a,l,t,g,rfl⟩:=shape h sq m n z
  obtain ⟨a',l',t',g',n',nz',v⟩:=U56.normalize n nz
  obtain ⟨b,p,r⟩:=equations h sq m n'
  rcases v with ⟨rfl,u⟩|rfl
  · exact zero_t sq n' nz' u p r
  · exact neg_t sq n' b p r
end U55
namespace U53
open Matrix U184 U48 U54
open U44
open U67 (symmetric h3 h4)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
private theorem final_eq (i u v g : k) (sq : i^2= -1) :
    F (Z i 0 0 0 0 u v g)=u^4+u^3*v+v^4-v^2*g^2+g^4 := by
  obtain ⟨p,r,s,h,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [F,U48.read,h4,Z,symmetric]
  ring_nf
  simp only [sq,p,r,s,h]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
private theorem finish {W : Frame k} (h : ResidualData W) {i u v g : k} (sq : i^2= -1)
    (n : mem W (Z i 0 0 0 0 u v g)) (nz : Z i 0 0 0 0 u v g≠0)
    (p : u*v=0) (r : g*(g-u-v)=0) : False := by
  have f := (n.values h).2.2
  rw [final_eq _ _ _ _ sq] at f
  have y : v^5=0 := by
    linear_combination v*f-(u^3+u^2*v+g^2*(g+v))*p-v*g*(g+v)*r
  have zv : v=0 := by simpa using y
  subst v
  have t : g^5=0 := by
    linear_combination (norm := ring_nf <;> reduce_mod_char!) -g*f-(u+g)*(u^2+g^2)*r
  have zg : g=0 := by simpa using t
  subst g
  have zu : u=0 := by simpa using f
  subst u
  exact nz (by ext j k; fin_cases j <;> fin_cases k <;> simp [Z,symmetric])
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
private theorem disj_c (i u v g : k) (sq : i^2= -1) :
    c (Z i 0 0 0 0 u v g) (disjoint i)= -g*(g-u-v) := by
  obtain ⟨p,r,s,h,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [c,C,U48.read,h3,Z,disjoint,d,e,symmetric]
  ring_nf
  simp only [sq,p,r,s,h]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem separate {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (y : mem W (disjoint i)) : False := by
  obtain ⟨a,b,l,t,u,v,g,n,nz,z,p,r⟩:=pickZ h sq m false
  change l=0 at z
  subst l
  obtain ⟨j,k'⟩:=mixed h sq m n ((disj_eq i) ▸ y : mem W (Z i 0 (-i) 1 0 0 0 (-i)))
  have ni:=(powers i sq).2.2.2.2
  have zb : b=0 := by simpa [ni] using j
  have zt : t=0 := by simpa [ni] using k'
  subst b; subst t
  have za : a=0 := by simpa using p
  subst a
  have s:=(n.pair y h).2.1
  rw [disj_c _ _ _ _ sq] at s
  exact finish h sq n nz (by simpa using r) (by linear_combination -s)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
private theorem arms_c (i a l u v : k) (sq : i^2= -1) :
    c arms (Z i a 0 l 0 u v 0)= -l := by
  obtain ⟨p,r,s,h,_⟩:=powers i sq
  apply sub_eq_zero.mp
  simp [c,C,U48.read,h3,Z,arms,symmetric]
  ring_nf
  try simp only [sq,p,r,s,h]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12000 in
theorem two_arms {W : Frame k} (h : ResidualData W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (y : mem W arms) : False := by
  obtain ⟨a,b,l,t,u,v,g,n,nz,z,p,r⟩:=pickZ h sq m true
  change t=0 at z
  subst t
  obtain ⟨j,k'⟩:=mixed h sq m n ((arms_eq i) ▸ y : mem W (Z i 0 (-1) 0 1 0 0 0))
  have ni:=(powers i sq).2.2.2.2
  have zb : b=0 := by simpa using j
  have zg : g=0 := by simpa [ni] using k'
  subst b; subst g
  have s:=(y.pair n h).2.1
  rw [arms_c _ _ _ _ _ sq] at s
  have zl : l=0 := by simpa using s
  subst l
  have za : a=0 := by simpa using p
  subst a
  exact finish h sq n nz (by simpa using r) (by simp)
end U53
namespace U41
open U38
variable {k : Type*} [Field k] [CharP k 3]
def delta (x u v : k) :=
  let a:=u^2+v^2; let n:=x*u-a; let d:= -x*v;
  -a*n^2-d*(d-n)^2
theorem normal (x u v : k) (nx : x≠0) (na : u^2+v^2≠0) (e : delta x u v=0) :
    (u=x ∧ v=0) ∨ ∃ s t : k,t≠0 ∧ A s≠0 ∧ X s≠0 ∧ t*x=X s ∧ t*u=U s ∧ t*v=V s := by
  let a:=u^2+v^2
  let n:=x*u-a
  let d:= -x*v
  change a≠0 at na
  change -a*n^2-d*(d-n)^2=0 at e
  by_cases zn : n=0
  · left
    have zd : d=0 := by
      apply (pow_eq_zero_iff (by decide : 3≠0)).mp
      rw [zn] at e
      linear_combination -e
    have zv := (mul_eq_zero.mp zd).resolve_left (neg_ne_zero.mpr nx)
    have nu : u≠0 := by intro z; simp [a,z,zv] at na
    refine ⟨?_,zv⟩
    apply mul_left_cancel₀ nu
    unfold n a at zn
    rw [zv] at zn
    linear_combination -zn
  right
  have b : A (d/n)=a/n := by
    unfold A
    field_simp
    linear_combination e
  have nt := div_ne_zero (mul_ne_zero nx na) (pow_ne_zero 2 zn)
  have hx : x*a/n^2*x=X (d/n) := by
    rw [X,b]
    field_simp
    unfold n d a
    ring
  refine ⟨d/n,x*a/n^2,nt,b.symm ▸ div_ne_zero na zn,?_,hx,?_,?_⟩
  · rw [← hx]
    exact mul_ne_zero nt nx
  · rw [U,b]
    field_simp
    unfold n
    ring
  · rw [V,b]
    field_simp
    unfold d
    ring
end U41
namespace U42
open Matrix U48 U38
open U67 (symmetric h2 h3)
open U107 (K tail diff)
variable {k : Type*} [Field k] [CharP k 3]
def B (i x u v : k) : M k :=
  let l:= -x-u+v; let m:= -x+u+v
  symmetric 0 0 0 0 (u+v) (u-i*v) (u+i*v) (l+i*m) x (l-i*m)
def Z (i : k) (y : Fin 4 → k) (w : k) : M k :=
  let l:=y 0+y 1-w; let m:=y 3-w
  symmetric (y 0) 0 (y 1+i*y 2) (y 1-i*y 2) 0 0 0 (l+i*m) w (l-i*m)
def first (x u v : k) (y : Fin 4 → k) :=
  (x+u+v)*y 0+(x+u)*y 1+(u-x)*y 2+(x-u+v)*y 3
def second (x u v : k) (y : Fin 4 → k) :=
  let n:=x*u-(u^2+v^2); let h:=x*v
  (x*u+h)*y 0+(x*u-h)*y 1+n*y 2+(n+h)*y 3
def polarForm (x u v : k) (y : Fin 4 → k) :=
  let a:=u^2+v^2; let n:=x*u-a; let h:=x*v;
  -a*y 1^2-n*y 0*y 2-h*y 0*y 1+(n+h)*y 2*(y 2-y 1)
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 12000 in
theorem determinant (i x u v : k) (sq : i^2= -1) :
    (K (tail (B i x u v))).det=U41.delta x u v := by
  simp [K,tail,B,symmetric,Matrix.det_fin_three,U41.delta]
  grobner
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 12000 in
theorem equations (i x u v : k) (y : Fin 4 → k) (w : k) (sq : i^2= -1) :
    q (B i x u v) (Z i y w)=first x u v y ∧
    c (B i x u v) (Z i y w)=second x u v y ∧
    diff (Z i y w) ⬝ᵥ (K (tail (B i x u v)) *ᵥ diff (Z i y w))=polarForm x u v y := by
  simp [q,c,Q,C,U48.read,h2,h3,K,tail,diff,dotProduct,mulVec,Fin.sum_univ_three,B,Z,symmetric,first,second,polarForm]
  grobner
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 12000 in
theorem values (i x u v : k) (y : Fin 4 → k) (w : k) (sq : i^2= -1) :
    tests x u v y w= ![Q (Z i y w),c (Z i y w) (B i x u v),C (Z i y w)] := by
  funext j; fin_cases j <;> simp [tests,c,Q,C,U48.read,h2,h3,B,Z,symmetric] <;> grobner
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 12000 in
theorem normalized (s : k) (y : Fin 4 → k) :
    first (X s) (U s) (V s) y=m1 s ⬝ᵥ y ∧
    second (X s) (U s) (V s) y=A s*X s*(m2 s ⬝ᵥ y) ∧
    polarForm (X s) (U s) (V s) y=A s*X s*((y 2-s*y 1)*(-y 0-(1+s+s^2)*y 1+(1-s)*y 2)) := by
  simp [first,second,polarForm,X,U,V,A,m1,m2,dotProduct,Fin.sum_univ_four]
  and_intros <;> grobner
set_option maxHeartbeats 2300000 in
set_option maxRecDepth 12000 in
theorem force {W : U184.Frame k} (d : U184.ResidualData W)
    (i s : k) (y : Fin 4 → k) (w : k) (sq : i^2= -1)
    (na : A s≠0) (nx : X s≠0)
    (b : mem W (B i (X s) (U s) (V s))) (z : mem W (Z i y w)) : y=0 := by
  obtain ⟨p,r,t⟩ := equations i (X s) (U s) (V s) y w sq
  obtain ⟨e,g,h⟩ := normalized s y
  rw [e] at p
  rw [g] at r
  rw [h] at t
  have a := b.pair z d
  have n := mul_ne_zero na nx
  refine U37.finish s na nx y w (p.symm.trans a.1)
    ((mul_eq_zero.mp (r.symm.trans a.2.1)).resolve_left n)
    ((mul_eq_zero.mp (t.symm.trans (b.polar z d (by intro j; fin_cases j <;> rfl)))).resolve_left n) ?_
  intro l
  have m : mem W (Z i (l • y) (l*w)) := by
    have f : Z i (l • y) (l*w)=l • Z i y w := by
      refine Matrix.ext ?_; simp [everyFour,Z,symmetric,smul_eq_mul] <;> grobner
    rw [f]
    exact z.smul l
  rw [values _ _ _ _ _ _ sq,(m.values d).1,(m.pair b d).2.1,(m.values d).2.1]
  funext j; fin_cases j <;> rfl
end U42
namespace U63
open Matrix U184 U58 U48
open U42 (B Z)
open U67 (symmetric entries_eq)
open U107 (K tail)
open U38 (X U V)
variable {k : Type*} [Field k] [CharP k 3]
def shared (W : Frame k) := ∃ (x : Fin 3 → k) (m n : Fin 4),x≠0 ∧ m≠n ∧
  (∀ j,phys (mix W x) m j=0) ∧ ∀ j,phys (mix W x) n j=0
set_option maxHeartbeats 1700000 in
private theorem left (t u v r : k) (sq : r^2= -1) :
    ∃ x a b,phys (U52.row t u v r)=B (-r) x a b := by
  let N:=phys (U52.row t u v r)
  let y:=N 1 3
  let z:=N 1 2
  have e : r^3= -r := by linear_combination r*sq
  refine ⟨N 2 3,-(y+z),-r*(y-z),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> apply sub_eq_zero.mp <;>
    simp [B,y,z,N,phys,entries_eq,symmetric,U52.row,U52.raw] <;>
    ring_nf <;> (try simp only [sq,e]) <;> (try ring_nf) <;> reduce_mod_char!
set_option maxHeartbeats 1700000 in
private theorem right {W : Frame k} {N : M k} (m : mem W N) (z : ∀ j,N 1 j=0)
    (i : k) (sq : i^2= -1) : ∃ y w,N=Z i y w := by
  let b:= -(N 0 2+N 0 3)
  let c:=i*(N 0 2-N 0 3)
  let w:=N 2 3
  let l:=w+i*(N 2 2-N 3 3)
  have e := m.sum
  have sy := m.sy
  simp [S,U48.read,sy 0 1,z] at e
  refine ⟨![N 0 0,b,c,l],w,?_⟩
  ext a j
  fin_cases a <;> fin_cases j <;>
    simp [Z,symmetric,b,c,w,l,sy 0 1,sy 2 0,sy 3 0,sy 2 1,sy 3 1,sy 3 2,z] <;>
    apply sub_eq_zero.mp <;> ring_nf <;> (try simp only [sq]) <;>
    solve
    | (ring_nf <;> reduce_mod_char!)
    | linear_combination (norm := ring_nf <;> reduce_mod_char!) e
    | linear_combination (norm := ring_nf <;> reduce_mod_char!) -e
set_option maxHeartbeats 1700000 in
private theorem zeros (i x u v : k) (sq : i^2= -1)
    (e : U41.delta x u v=0) (h : x=0 ∨ u^2+v^2=0) :
    ∃ n : Fin 4,0≠n ∧ ∀ j,B i x u v n j=0 := by
  have a : u^2+v^2=0 := by
    rcases h with rfl|h
    · apply (pow_eq_zero_iff (by decide : 3≠0)).mp
      unfold U41.delta at e
      dsimp at e
      linear_combination -e
    · exact h
  by_cases b : x=0
  · subst x
    have p : (u+i*v)*(u-i*v)=0 := by linear_combination a-v^2*sq
    rcases mul_eq_zero.mp p with p|p
    · have f : u= -i*v := by linear_combination p
      subst u
      refine ⟨3,by decide,?_⟩
      intro j; fin_cases j <;> simp [B,symmetric] <;>
        linear_combination v*sq
    · have f := sub_eq_zero.mp p
      subst u
      refine ⟨2,by decide,?_⟩
      intro j; fin_cases j <;> simp [B,symmetric] <;>
        linear_combination v*sq
  have p : x*v*(x*(v+u))^2=0 := by
    unfold U41.delta at e
    dsimp at e
    rw [a] at e
    linear_combination e
  have t : v=0 := by
    rcases mul_eq_zero.mp p with h|h
    · exact (mul_eq_zero.mp h).resolve_left b
    · have g := (mul_eq_zero.mp ((pow_eq_zero_iff (n:=2) (by decide)).mp h)).resolve_left b
      apply (pow_eq_zero_iff (by decide : 2≠0)).mp
      linear_combination (norm := ring_nf <;> reduce_mod_char!) -a+(u-v)*g
  subst v
  have f : u=0 := by simpa using a
  exact ⟨1,by decide,by intro j; fin_cases j <;> simp [B,symmetric,f]⟩
set_option maxHeartbeats 1700000 in
theorem reduce {W : Frame k} (d : ResidualData W) (h : fixed W) : flat W ∨ shared W := by
  obtain ⟨⟨y,ny,zy⟩,z,t,b,c,r,nz,zz,sq,j,det⟩ := h
  have sy := U187.witness 1 zy
  have sz := U187.witness 0 zz
  obtain ⟨x,u,v,f⟩ := left t b c r sq
  let i:= -r
  have ii : i^2= -1 := by simpa [i] using sq
  have g : phys (mix W z)=B i x u v := by rw [j]; exact f
  rw [U102.det,g,U42.determinant _ _ _ _ ii] at det
  by_cases a : x=0 ∨ u^2+v^2=0
  · obtain ⟨n,ne,w⟩ := zeros i x u v ii det a
    exact Or.inr ⟨z,0,n,nz,ne,sz,by rw [g]; exact w⟩
  push_neg at a
  rcases U41.normal x u v a.1 a.2 det with ⟨rfl,rfl⟩|⟨s,l,_,na,nx,e,p,q⟩
  · left
    refine ⟨z,nz,?_⟩
    rw [← U62.inverse (mix W z),g]
    simp [U57.constantBlock,coordinates,transform,U67.hadamard,
      B,symmetric,Matrix.mul_apply,Fin.sum_univ_four]
    repeat' apply And.intro
    all_goals apply sub_eq_zero.mp <;> ring_nf <;> reduce_mod_char!
  have m : mem W (B i (X s) (U s) (V s)) := by
    have a : mem W (B i x u v) := ⟨z,g⟩
    have eq : B i (X s) (U s) (V s)=l • B i x u v := by
      rw [← e,← p,← q]
      refine Matrix.ext ?_; simp [everyFour,B,symmetric,smul_eq_mul] <;> grobner
    rw [eq]; exact a.smul l
  obtain ⟨o,w,k0⟩ := right (W:=W) (N:=phys (mix W y)) ⟨y,rfl⟩ sy i ii
  have z0 := U42.force d i s o w ii na nx m ⟨y,k0⟩
  exact Or.inr ⟨y,0,1,ny,by decide,by intro j; rw [k0,z0]; fin_cases j <;> simp [Z,symmetric],sy⟩
end U63
namespace U64
open IsLocalRing U68 U184
open U188 (occurs center)
open U81 (hasLeaves)
open U58 (three flat)
open U63 (shared)
theorem of_complex (space : HasThreeSpace) :
    ∃ V : ValuationSubring ℂ,let k:=ResidueField V.valuation.valuationSubring
      CharP k 3 ∧ IsAlgClosed k ∧ ∃ T : Frame k,ResidualData T ∧ three T ∧
        ¬occurs T center ∧ ¬hasLeaves T ∧ (flat T ∨ shared T) := by
  obtain ⟨V,cp,ac,T,d,h,n,l,e⟩ := U47.of_complex space
  letI : CharP (ResidueField V.valuation.valuationSubring) 3 := cp
  exact ⟨V,cp,ac,T,d,h,n,l,e.elim Or.inl (U63.reduce d)⟩
end U64
namespace U45
open Matrix U184 U48 U54
open U51
open U56 (found)
open U67 (symmetric h2)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 1600000 in
private theorem tail {W : Frame k} (h : ResidualData W) {N : M k} (m : mem W N)
    (z : ∀ j,N 0 j=0) (w : ∀ j,N 1 j=0) :
    N=symmetric 0 0 0 0 0 0 0 (N 2 2) (N 2 3) (N 3 3) ∧
      N 2 2+N 3 3=N 2 3 ∧ N 2 2*N 3 3+(N 2 3)^2=0 := by
  have p:=m.sum
  have r:=(m.values h).1
  simp [-neg_eq_zero,S,Q,U48.read,h2,z,w] at p r
  refine ⟨?_,by linear_combination p,by linear_combination (norm := ring_nf <;> reduce_mod_char!) r⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symmetric,m.sy 2 0,m.sy 2 1,m.sy 3 0,m.sy 3 1,m.sy 3 2,z,w]
set_option maxHeartbeats 1600000 in
private theorem edge {W : Frame k} (h : ResidualData W) {N : M k} (m : mem W N)
    (nz : N≠0) (z : ∀ j,N 0 j=0) (w : ∀ j,N 1 j=0) :
    ∃ i : k,i^2= -1 ∧ mem W (X i) := by
  have u : N 2 3≠0 := by
    intro b
    obtain ⟨t,p,r⟩:=tail h m z w
    have a : (N 2 2)^2=0 := by rw [b] at p r; linear_combination (N 2 2)*p-r
    have f : N 2 2=0 := by simpa using a
    have g : N 3 3=0 := by linear_combination p+b-f
    apply nz
    rw [t,b,f,g]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  let B:=(N 2 3)⁻¹ • N
  have v : mem W B:=m.smul _
  obtain ⟨t,p,r⟩:=tail h v (by intro j; simp [B,z]) (by intro j; simp [B,w])
  have b : B 2 3=1 := by simp [B,u]
  rw [b] at p r t
  refine ⟨-1-B 2 2,?_,?_⟩
  · linear_combination (norm := ring_nf <;> reduce_mod_char!) (B 2 2)*p-r
  · have f : X (-1-B 2 2)=B := by
      refine Eq.trans ?_ t.symm
      unfold X d e
      rw [show -1-(-1-B 2 2)=B 2 2 by ring,
        show -1+(-1-B 2 2)=B 3 3 by linear_combination (norm := ring_nf <;> reduce_mod_char!) -p]
    rw [f]; exact v
variable [Infinite k]
set_option maxHeartbeats 1600000 in
private theorem finish {W : Frame k} (h : Good W) {i : k} (sq : i^2= -1)
    (m : mem W (X i)) (p : found W i) : False := by
  rcases p with a|a|a
  · exact U53.separate h.d sq m a
  · exact U53.two_arms h.d sq m a
  · exact U36.impossible h sq m a
set_option maxHeartbeats 1600000 in
theorem no_pair {W : Frame k} (h : Good W) {N : M k} (m : mem W N)
    (nz : N≠0) (a b : Fin 4) (ne : a≠b) (z : ∀ j,N a j=0) (w : ∀ j,N b j=0) : False := by
  obtain ⟨c,rc⟩:=h.rows
  obtain ⟨π,u,v,t⟩:=order a b c ne
  have g:=h.turn π
  obtain ⟨i,sq,n⟩:=edge g.d (moved π m) (sub_ne π nz)
    (by intro j; simp [u,z]) (by intro j; simp [v,w])
  rcases U55.choose g.d sq n (witness_move π 2 (rc _ t)) with p|p
  · exact finish g sq n p
  · have s : (X i).submatrix U56.swap U56.swap=X i := by
      ext j l; fin_cases j <;> fin_cases l <;> rfl
    exact finish (g.turn _) sq (s ▸ moved U56.swap n) p
set_option maxHeartbeats 1600000 in
theorem no_shared {W : Frame k} (h : Good W) : ¬U63.shared W := by
  rintro ⟨x,a,b,n,ne,z,w⟩
  exact no_pair h ⟨x,rfl⟩ (nz h.d n) a b ne z w
end U45
namespace U46
open Matrix U184 U48 U51
open U60 U61
open U58 (witness)
open U67 (symmetric h4)
variable {k : Type*} [Field k] [CharP k 3]
set_option maxHeartbeats 2000000 in
private theorem turn {W : Frame k} (s : star W) (π : Perm) (u : π 0=0) : star (move π W) := by
  obtain ⟨b,t,m,n⟩:=s
  have a (i j : Fin 4) : L b t i j=if i=0 then (if j=0 then 0 else b) else (if j=0 then b else t) := by
    fin_cases i <;> fin_cases j <;> rfl
  have f (i) : π i=0 ↔ i=0 := by
    constructor
    · intro a; exact π.injective (a.trans u.symm)
    · rintro rfl; exact u
  have e : (L b t).submatrix π π=L b t := by
    ext i j; simp only [submatrix_apply,a,f]
  exact ⟨b,t,e ▸ moved π m,n⟩
private def flip : Perm := Equiv.swap 1 2
set_option maxHeartbeats 2000000 in
private theorem value (i j : k) (hi : i^2= -1) (hj : j^2= -1) :
    F (Y i+(Y j).submatrix flip flip)= -(-1+i)*(-1+j) := by
  apply sub_eq_zero.mp
  simp [F,U48.read,h4,Y,B,symmetric,flip,Equiv.swap_apply_def]
  ring_nf
  simp only [hi,hj]
  ring_nf
  reduce_mod_char!
set_option maxHeartbeats 2000000 in
private theorem nonzero (i : k) (hi : i^2= -1) : -1+i≠0 := by
  intro e
  have t : i=1 := by linear_combination e
  rw [t] at hi
  rw [one_pow] at hi
  apply (one_ne_zero : (1:k)≠0)
  linear_combination (norm := ring_nf <;> reduce_mod_char!) -hi
variable [Infinite k]
set_option maxHeartbeats 2000000 in
private theorem apart_of {W : Frame k} (h : Good W) : apart W :=
  fun _ n nz w z => U45.no_pair h n nz 1 0 (by decide) w z
set_option maxHeartbeats 2000000 in
private theorem both {W : Frame k} (h : Good W) (s : star W)
    (p : witness W 1) (q : witness W 2) : False := by
  obtain ⟨i,hi,m⟩:=leaf h s (apart_of h) p
  obtain ⟨j,hj,x,r⟩:=leaf (h.turn flip) (turn s flip rfl) (apart_of (h.turn flip))
    (witness_move flip 1 q)
  rw [mixing] at r
  have n : mem W ((Y j).submatrix flip flip) := by
    refine ⟨x,?_⟩
    rw [← r]
    ext a b; simp [flip]
  have z:=((m.add n).values h.d).2.2
  rw [value _ _ hi hj] at z
  exact mul_ne_zero (neg_ne_zero.mpr (nonzero i hi)) (nonzero j hj) z
set_option maxHeartbeats 2000000 in
theorem no_star {W : Frame k} (h : Good W) (s : star W) : False := by
  obtain ⟨m,r⟩:=h.rows
  have a : ∃ π : Perm,π 0=0 ∧ π 1≠m ∧ π 2≠m := by
    fin_cases m
    · exact ⟨1,by decide⟩
    · exact ⟨Equiv.swap 1 3,by decide⟩
    · exact ⟨Equiv.swap 2 3,by decide⟩
    · exact ⟨1,by decide⟩
  obtain ⟨π,u,v,t⟩:=a
  exact both (h.turn π) (turn s π u) (witness_move π 1 (r _ v)) (witness_move π 2 (r _ t))
end U46
namespace U40
open Matrix IsLocalRing U184 U48 U51
open U43
open U49 (addM)
open U46 (no_star)
open U68
variable {k : Type*} [Field k] [CharP k 3] [Infinite k]
set_option maxHeartbeats 1400000 in
private theorem at_zero (w : Fin 4 → k) : E w 0=addM w := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [E,U60.L,U67.symmetric]
set_option maxHeartbeats 1400000 in
private theorem pure {W : Frame k} (h : Good W) {w : Fin 4 → k} (s : (∑ j,w j)=0)
    (m : mem W (addM w)) (n : addM w≠0) : False := by
  have u (i) : w i≠0 := by
    intro a
    let π : Perm:=Equiv.swap 0 i
    let v:=w ∘ π
    apply no_star (h.turn π)
    apply zero_head (h.turn π) (w:=v) (t:=0)
    · exact (Equiv.sum_comp π w).trans s
    · rw [at_zero]; exact moved π m
    · rw [at_zero]; exact sub_ne π n
    · simp [v,π,a]
  obtain ⟨r,p⟩:=h.rows
  let i : Fin 4:=if r=0 then 1 else 0
  have ne : i≠r := by
    by_cases z : r=0
    · simp [i,z]
    · simpa [i,z] using Ne.symm z
  let π : Perm:=Equiv.swap 0 i
  have g:=h.turn π
  have v : U58.witness (move π W) 0 :=
    witness_move π 0 (by simpa [π] using p i ne)
  obtain ⟨D,d,dn,z⟩:=row g.d 0 v
  let f:=fun j => (w i)⁻¹*w (π j)
  have fs : (∑ j,f j)=0 := by
    unfold f
    rw [← Finset.mul_sum,Equiv.sum_comp π w,s,mul_zero]
  have fm : mem (move π W) (addM f) := by
    convert (moved π m).smul (w i)⁻¹ using 1
    ext a b
    simp [addM,f,smul_eq_mul,mul_add]
  obtain ⟨t,nt,e⟩:=one_head g fs fm (fun j => mul_ne_zero (inv_ne_zero (u _)) (u _))
    (by simp [f,π,u i])
  exact dn (U49.kill g.d e nt d z)
set_option maxHeartbeats 1400000 in
theorem no_flat {W : Frame k} (h : Good W) (p : U58.flat W) : False := by
  obtain ⟨w,t,s,m,n⟩:=from_flat h p
  have e:=(m.values h.d).2.1
  rw [flat_c w t s] at e
  rcases mul_eq_zero.mp e with z|z
  · subst t
    rw [at_zero] at m n
    exact pure h s m n
  · exact no_star h (zero_head h s m n (by simpa using z))
set_option maxHeartbeats 1400000 in
theorem noThreeSpace : ¬HasThreeSpace := by
  intro p
  obtain ⟨V,cp,ac,W,d,r,n,l,e⟩:=U64.of_complex p
  letI : CharP (ResidueField V.valuation.valuationSubring) 3:=cp
  letI : IsAlgClosed (ResidueField V.valuation.valuationSubring):=ac
  have h : Good W:=⟨d,r,n,l⟩
  exact e.elim (no_flat h) (U45.no_shared h)
end U40
end PEqualNP.Outside.L_gct_232_aux
theorem PEqualNP.Outside.L_gct_232 :
    ¬ (∃ L : Submodule ℂ (Fin 4 × Fin 4 → ℂ), Module.finrank ℂ L = 3 ∧ (∀ t ∈ L, ∀ i j : Fin 4, t (i, j) = t (j, i)) ∧ ∀ t ∈ L, Matrix.permanent (Matrix.of fun (i j : Fin 4) => (1 : ℂ) + t (i, j)) = 24) :=
  PEqualNP.Outside.L_gct_232_aux.U40.noThreeSpace
