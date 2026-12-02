import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic
import PEqualNP.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace PEqualNP.Outside.L_lib_7364
open Matrix
variable {m : ℕ}
abbrev Index (m : ℕ) := Fin m ⊕ Fin m

def first (σ : Fin m → Bool) (i : Fin m) : Index m := if σ i then Sum.inl i else Sum.inr i
def color (σ : Fin m → Bool) (u : Index m) := Sum.elim (fun i => !σ i) σ u

def exchange (σ : Fin m → Bool) : Index m → Index m := Sum.elim (first σ) (fun i => (first σ i).swap)

theorem involution (σ : Fin m → Bool) : Function.Involutive (exchange σ) := by
  rintro (i|i) <;> cases v : σ i <;> simp [exchange,first,v]

def permute (σ : Fin m → Bool) : Equiv.Perm (Index m) := (involution σ).toPerm _

theorem orientations (σ : Fin m → Bool) (i) :
    color σ (first σ i)=false ∧ color σ (first σ i).swap=true := by
  cases h : σ i <;> simp [color,first,h]

variable {R : Type*} [CommRing R]
def balanced (A : Matrix (Index m) (Index m) R) := ∀ u v,A v.swap u.swap=A u v
def upper (σ : Fin m → Bool) (A : Matrix (Index m) (Index m) R) :=
  ∀ u v,color σ u=true → color σ v=false → A u v=0

theorem shape (A : Matrix (Index m) (Index m) R) (σ : Fin m → Bool) (symm : balanced A) (up : upper σ A) :
    ∃ B C : Matrix (Fin m) (Fin m) R,
      A.submatrix (permute σ) (permute σ)=fromBlocks B C 0 B.transpose := by
  let f := first σ
  refine ⟨(fun i j => A (f i) (f j)),(fun i j => A (f i) (f j).swap),?_⟩
  ext (i|i) (j|j)
  · rfl
  · rfl
  · exact up _ _ (orientations σ i).2 (orientations σ j).1
  · exact symm (f j) (f i)

theorem squares (A : Matrix (Index m) (Index m) R) (σ : Fin m → Bool) (symm : balanced A) (up : upper σ A) :
    (∃ p : Polynomial R,A.charpoly=p*p) ∧ ∃ r : R,A.det=r*r := by
  obtain ⟨B,C,h⟩ := shape A σ symm up
  have cp := Matrix.charpoly_reindex (permute σ).symm A
  have dt := Matrix.det_reindex_self (permute σ).symm A
  change (A.submatrix (permute σ) (permute σ)).charpoly=A.charpoly at cp
  change (A.submatrix (permute σ) (permute σ)).det=A.det at dt
  rw [h] at cp dt
  exact ⟨⟨B.charpoly,by simpa only [charpoly_fromBlocks_zero₂₁,charpoly_transpose] using cp.symm⟩,
    ⟨B.det,by simpa only [det_fromBlocks_zero₂₁,det_transpose] using dt.symm⟩⟩

theorem identity_symm : balanced (1 : Matrix (Index m) (Index m) R) := by
  intro u v;by_cases h : u=v
  · subst v;rw [Matrix.one_apply,Matrix.one_apply];simp
  · have ne : v.swap≠u.swap := fun eq => h (by simpa using (congrArg Sum.swap eq).symm)
    simp [Matrix.one_apply,h,ne]

theorem transform (σ : Fin m → Bool) (A : Matrix (Index m) (Index m) R) (sy : balanced A)
    (up : upper σ A) (t : R) : balanced (1-t • A) ∧ upper σ (1-t • A) := by
  constructor
  · intro u v
    simp only [Matrix.sub_apply,Matrix.smul_apply,sy u v,identity_symm u v]
  · intro u v ht hf
    have neq : u≠v := by rintro rfl;rw [ht] at hf;contradiction
    simp [Matrix.sub_apply,Matrix.one_apply,Matrix.smul_apply,neq,up _ _ ht hf]

end PEqualNP.Outside.L_lib_7364

namespace PEqualNP.Outside.L_lib_7364
open Submodule Module
variable {K I : Type*} [Field K] [Fintype I]
/- The orthogonal splitting step is adapted from LogicSeeker77's L-lib-793, PR 41147.
We normalize a nonzero pairing by its inverse over an arbitrary field of characteristic two. -/
theorem twice (h2 : (2:K)=0) (x : K) : x+x=0 := by rw [←two_mul,h2,zero_mul]
def radOn (M : (I → K) →ₗ[K] (I → K) →ₗ[K] K) (W : Submodule K (I → K)) : Submodule K (I → K) :=
  { carrier := {x | x ∈ W ∧ ∀ y ∈ W, M x y = 0}, add_mem' := by
      intro a b ⟨haW, ha⟩ ⟨hbW, hb⟩
      refine ⟨W.add_mem haW hbW, fun y hy => ?_⟩
      simp [ha y hy, hb y hy]
    zero_mem' := ⟨W.zero_mem, fun _ _ => by simp⟩
    smul_mem' := by
      intro c a ⟨haW, ha⟩
      refine ⟨W.smul_mem c haW, fun y hy => ?_⟩
      simp [ha y hy] }


theorem split_alternating (h2 : (2:K)=0) (M : (I → K) →ₗ[K] (I → K) →ₗ[K] K)
    (halt : ∀ x,M x x=0) (hsym : ∀ x y,M x y=M y x) :
    ∀ k (W : Submodule K (I → K)), Module.finrank K W=k →
      ∃ a, Module.finrank K W=Module.finrank K (radOn M W)+2*a := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W hWk
    by_cases hzero : ∀ x ∈ W, ∀ y ∈ W, M x y=0
    · have hrad : radOn M W=W := by
        ext x; exact ⟨fun h => h.1,fun h => ⟨h,hzero x h⟩⟩
      exact ⟨0,by rw [hrad];omega⟩
    · push Not at hzero
      obtain ⟨u,huW,v',hv'W,nonzero⟩ := hzero
      let v := (M u v')⁻¹ • v'
      have hvW : v ∈ W := W.smul_mem _ hv'W
      have huv : M u v=1 := by simp [v,nonzero]
      have hvu : M v u=1 := (hsym _ _).trans huv
      let W' : Submodule K (I → K) :=
        { carrier := {w | w ∈ W ∧ M u w = 0 ∧ M v w = 0}, add_mem' := fun ⟨haW, hau, hav⟩ ⟨hbW, hbu, hbv⟩ =>
            ⟨W.add_mem haW hbW, by simp [hau, hbu], by simp [hav, hbv]⟩
          zero_mem' := ⟨W.zero_mem, by simp, by simp⟩
          smul_mem' := fun c _ ⟨haW, hau, hav⟩ =>
            ⟨W.smul_mem c haW, by simp [hau], by simp [hav]⟩ }
      have hW'_le : W' ≤ W := fun _ hw => hw.1
      let P : Submodule K (I → K) := (K ∙ u) ⊔ (K ∙ v)
      have hP_le : P ≤ W := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 huW)
        ((Submodule.span_singleton_le_iff_mem _ _).2 hvW)
      have hmemP : ∀ z ∈ P, ∃ c₁ c₂ : K, z = c₁ • u + c₂ • v := by
        intro z hz
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 ha
        obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hb
        exact ⟨c₁, c₂, rfl⟩
      have hinf : W' ⊓ P = ⊥ := by
        rw [eq_bot_iff]
        intro z ⟨hzW', hzP⟩
        obtain ⟨c₁, c₂, rfl⟩ := hmemP z hzP
        have h1 : M u (c₁ • u + c₂ • v) = 0 := hzW'.2.1
        have h2' : M v (c₁ • u + c₂ • v) = 0 := hzW'.2.2
        simp only [map_add, map_smul, smul_eq_mul, halt, huv, hvu, mul_zero, mul_one, zero_add, add_zero] at h1 h2'
        simp [h1, h2']
      have hsup : W' ⊔ P = W := by
        apply le_antisymm (sup_le hW'_le hP_le)
        intro w hwW
        let w' : I → K := w + M v w • u + M u w • v
        have hw'W' : w' ∈ W' := by
          refine ⟨W.add_mem (W.add_mem hwW (W.smul_mem _ huW)) (W.smul_mem _ hvW), ?_, ?_⟩
          · simp only [w', map_add, map_smul, smul_eq_mul, halt, huv, mul_zero, mul_one, add_zero]
            exact twice h2 _
          · simp only [w', map_add, map_smul, smul_eq_mul, halt, hvu, mul_zero, mul_one, add_zero]
            exact twice h2 _
        have hcombP : M v w • u + M u w • v ∈ P :=
          Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)))
            (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
        have hw_eq : w = w' + (M v w • u + M u w • v) := by
          funext j
          simp only [w', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : M v w * u j + M v w * u j = 0 := twice h2 _
          have h2' : M u w * v j + M u w * v j = 0 := twice h2 _
          calc
            w j = w j + 0 + 0 := by ring
            _ = w j + (M v w * u j + M v w * u j) + (M u w * v j + M u w * v j) := by rw [h1, h2']
            _ = w j + M v w * u j + M u w * v j + (M v w * u j + M u w * v j) := by ring
        rw [hw_eq]
        exact Submodule.add_mem_sup hw'W' hcombP
      have hu_ne : u ≠ 0 := fun h => by rw [h, map_zero] at huv; exact one_ne_zero huv.symm
      have hv_ne : v ≠ 0 := fun h => by rw [h, map_zero] at hvu; exact one_ne_zero hvu.symm
      have huv_inf : (K ∙ u) ⊓ (K ∙ v) = ⊥ := by
        rw [eq_bot_iff]
        intro z ⟨hzu, hzv⟩
        obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.1 hzu
        obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.1 hzv
        have h1 : M u (c₁ • u) = M u (c₂ • v) := congrArg (M u) hc₂.symm
        simp only [map_smul, smul_eq_mul, halt, huv, mul_zero, mul_one] at h1
        rw [← hc₂, ← h1, zero_smul]
        exact Submodule.zero_mem _
      have hP_dim : Module.finrank K P = 2 := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u) (K ∙ v)
        rw [huv_inf, finrank_bot, add_zero, finrank_span_singleton hu_ne,
          finrank_span_singleton hv_ne] at h1
        exact h1
      have hW'_dim : Module.finrank K W' + 2 = k := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq W' P
        rw [hsup, hinf, finrank_bot, add_zero, hP_dim, hWk] at h1
        exact h1.symm
      have hrad_eq : radOn M W' = radOn M W := by
        ext z
        simp only [radOn, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hzW', hz0⟩
          refine ⟨hzW'.1, fun y hyW => ?_⟩
          rw [← hsup] at hyW
          obtain ⟨y', hy'W', q, hqP, rfl⟩ := Submodule.mem_sup.1 hyW
          obtain ⟨c₁, c₂, rfl⟩ := hmemP q hqP
          simp only [map_add, map_smul, smul_eq_mul, hz0 y' hy'W', zero_add]
          rw [hsym z u, hzW'.2.1, hsym z v, hzW'.2.2]
          simp
        · rintro ⟨hzW, hz0⟩
          refine ⟨⟨hzW, ?_, ?_⟩, fun y hyW' => hz0 y hyW'.1⟩
          · rw [hsym]; exact hz0 u huW
          · rw [hsym]; exact hz0 v hvW
      obtain ⟨a,ha⟩ := ih (Module.finrank K W') (by omega) W' rfl
      exact ⟨a+1,by rw [←hrad_eq];omega⟩

end PEqualNP.Outside.L_lib_7364

namespace PEqualNP.Outside.L_lib_7364
open Matrix Finset Module
variable {K I : Type*} [Field K] [Fintype I]

theorem alt_rank (h2 : (2:K)=0) (B : Matrix I I K) (sym : ∀ i j,B i j=B j i)
    (diag : ∀ i,B i i=0) : B.rank % 2=0 := by
  classical
  let M := Matrix.toBilin' B
  have sy (x y : I → K) : M x y=M y x := by
    simp only [M,Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    rw [sym j i];ring
  have al (x : I → K) : M x x=0 := by
    have vanish (S : Finset I) : ∑ i∈S,∑ j∈S,x i*B i j*x j=0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha,Finset.sum_add_distrib,diag,mul_zero,zero_mul,zero_add,ih,add_zero]
        have mirror (i : I) : x i*B i a*x a=x a*B a i*x i := by rw [sym i a];ring
        simp_rw [mirror]
        exact twice h2 _
    simpa only [M,Matrix.toBilin'_apply] using vanish univ
  obtain ⟨a,h⟩ := split_alternating h2 M al sy _ ⊤ rfl
  have same : radOn M ⊤=LinearMap.ker B.mulVecLin := by
    ext x
    constructor
    · intro hx; apply LinearMap.mem_ker.mpr
      funext i
      have zero := hx.2 (Pi.single i 1) (Submodule.mem_top)
      rw [sy] at zero
      simpa [M,Matrix.toBilin'_apply',single_dotProduct] using zero
    · intro hx
      refine ⟨Submodule.mem_top,fun y _ => ?_⟩
      rw [sy];dsimp only [M];rw [Matrix.toBilin'_apply']
      have eq : B.mulVec x=0 := LinearMap.mem_ker.mp hx
      rw [eq];simp
  rw [same,finrank_top] at h
  have ranks := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change finrank K (LinearMap.range B.mulVecLin) % 2=0
  omega

end PEqualNP.Outside.L_lib_7364

namespace PEqualNP.Outside.L_lib_7364
open Matrix
variable {K : Type*} [Field K]

def C3 : Matrix (Fin 3) (Fin 3) K := fun i j => if i=j then 0 else 1

def example6 : Matrix (Index 3) (Index 3) K := Matrix.fromBlocks 0 C3 0 0

theorem example_props (h2 : (2:K)≠0) :
    balanced (example6 (K := K)) ∧
    (∀ u,example6 u.swap u=(0:K)) ∧
    (∀ i j,example6 (Sum.inr i) (Sum.inl j)=(0:K)) ∧
    (example6 (K := K)).charpoly=Polynomial.X^3*Polynomial.X^3 ∧
    (example6 (K := K)).rank=3 := by
  classical
  refine ⟨?_,?_,fun _ _ => rfl,?_,?_⟩
  · rintro (i|i) (j|j) <;> simp [example6,Matrix.fromBlocks,C3,eq_comm]
  · rintro (i|i) <;> simp [example6,Matrix.fromBlocks,C3]
  · simp only [example6,Matrix.charpoly_fromBlocks_zero₂₁,Matrix.charpoly_zero,Fintype.card_fin]
  · have nil : (example6 (K := K))*example6=0 := by
      simp [example6,Matrix.fromBlocks_multiply]
    have high := Matrix.rank_add_rank_le_card_of_mul_eq_zero nil
    simp only [Fintype.card_sum,Fintype.card_fin] at high
    have lo := Matrix.rank_submatrix_le (example6 (K := K)) (Sum.inl : Fin 3 → Index 3) (Sum.inr : Fin 3 → Index 3)
    change (C3 (K := K)).rank≤example6.rank at lo
    have det : (C3 (K := K)).det=2 := by
      rw [Matrix.det_fin_three]
      norm_num [C3]
    have eq := Matrix.rank_of_det_ne_zero (det ▸ h2 : (C3 (K := K)).det≠0)
    simp only [Fintype.card_fin] at eq
    omega

end PEqualNP.Outside.L_lib_7364

open PEqualNP.Outside.L_lib_7364 in
theorem PEqualNP.Outside.L_lib_7364 : (∀ (R : Type) [CommRing R] (m : ℕ)
    (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R),
  (∀ u v : Fin m ⊕ Fin m, A (Sum.swap v) (Sum.swap u) = A u v) →
  ∀ (σ : Fin m → Bool),
    let isTrue (u : Fin m ⊕ Fin m) : Bool := Sum.elim (fun i : Fin m => !σ i) σ u
    (∀ u v : Fin m ⊕ Fin m, isTrue u = true → isTrue v = false → A u v = (0 : R)) →
    (∃ P : Polynomial R, Matrix.charpoly A = P * P) ∧
    (∀ t : R, ∃ p : R,
      Matrix.det ((1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) - t • A) = p * p)) ∧
(∀ (K : Type) [Field K], (2 : K) = (0 : K) →
  ∀ (m : ℕ) (A : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K),
    (∀ u v : Fin m ⊕ Fin m, A (Sum.swap v) (Sum.swap u) = A u v) →
    (∀ u : Fin m ⊕ Fin m, A (Sum.swap u) u = (0 : K)) →
    Matrix.rank A % 2 = 0) ∧
(∀ (K : Type) [Field K], (2 : K) ≠ (0 : K) →
  let A6 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) K :=
    Matrix.of (fun u v : Fin 3 ⊕ Fin 3 =>
      Sum.elim
        (fun i : Fin 3 =>
          Sum.elim (fun _ : Fin 3 => (0 : K))
            (fun j : Fin 3 => if i = j then (0 : K) else (1 : K)) v)
        (fun _ : Fin 3 => (0 : K)) u)
  (∀ u v : Fin 3 ⊕ Fin 3, A6 (Sum.swap v) (Sum.swap u) = A6 u v) ∧
  (∀ u : Fin 3 ⊕ Fin 3, A6 (Sum.swap u) u = (0 : K)) ∧
  (∀ i j : Fin 3, A6 (Sum.inr i) (Sum.inl j) = (0 : K)) ∧
  (Matrix.charpoly A6 = (Polynomial.X : Polynomial K) ^ (3 : ℕ) * (Polynomial.X : Polynomial K) ^ (3 : ℕ)) ∧
  (Matrix.rank A6 = 3)) := by
  constructor
  · intro R _ m A symmetry σ isTrue zero
    have upperA : upper σ A := zero
    refine ⟨(squares A σ symmetry upperA).1,?_⟩
    intro t
    obtain ⟨sy,up⟩ := transform σ A symmetry upperA t
    exact (squares _ σ sy up).2
  constructor
  · intro K _ h2 m A symmetry diagonal
    let τ := Equiv.sumComm (Fin m) (Fin m)
    let B := A.submatrix τ (Equiv.refl (Index m))
    have sy (i j : Index m) : B i j=B j i := by
      change A i.swap j=A j.swap i
      simpa only [Sum.swap_swap] using symmetry j.swap i
    have dg (i : Index m) : B i i=0 := diagonal i
    have alt := alt_rank h2 B sy dg
    have eq : B.rank=A.rank := Matrix.rank_submatrix A τ (Equiv.refl _)
    simpa only [eq] using alt
  · intro K _ h2 A6
    have eq : A6=example6 := by ext (i|i) (j|j) <;> rfl
    rw [eq]
    exact example_props h2
