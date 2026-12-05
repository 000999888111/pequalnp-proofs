import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PEqualNP.Defs
namespace PEqualNP.Outside.L_gct_343_aux
open Module
abbrev E := Fin 5 → ℂ
def minor (x y z : E) (i j k : Fin 5) : ℂ :=
  x i * (y j * z k - y k * z j) - x j * (y i * z k - y k * z i) + x k * (y i * z j - y j * z i)

lemma minor_zero (P : Submodule ℂ E) (h : finrank ℂ P ≤ 2)
    {x y z : E} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (i j k : Fin 5) :
    minor x y z i j k = 0 := by
  let a : Fin 3 → P := ![⟨x,hx⟩, ⟨y,hy⟩, ⟨z,hz⟩]
  let ev : P →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun s l => s.val (![i,j,k] l)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A : Matrix (Fin 3) (Fin 3) ℂ := fun m n => ev (a m) n
  have hd : A.det = 0 := by
    by_contra he
    have hlin := Matrix.linearIndependent_rows_of_det_ne_zero he
    have hi : LinearIndependent ℂ a := by
      apply LinearIndependent.of_comp ev
      exact hlin
    have hc := hi.fintype_card_le_finrank
    simp at hc
    omega
  rw [Matrix.det_fin_three] at hd
  dsimp [A, a, ev] at hd
  unfold minor
  linear_combination hd

lemma perm_two (i j : Fin 5) (h : i ≠ j) :
    ∃ π : Equiv.Perm (Fin 5), π 0 = i ∧ π 1 = j := by
  let σ := Equiv.swap 0 i
  have h0 : σ.symm j ≠ 0 := by
    intro e
    have := congrArg σ e
    exact h (by simpa [σ] using this.symm)
  refine ⟨(Equiv.swap 1 (σ.symm j)).trans σ, ?_, ?_⟩
  · change σ ((Equiv.swap 1 (σ.symm j)) 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 5) ≠ 1) h0.symm]
    simp [σ]
  · simp

lemma frame (U : Submodule ℂ E) (hd : finrank ℂ U = 2) :
    ∃ (π : Equiv.Perm (Fin 5)) (u v : E), u ∈ U ∧ v ∈ U ∧
      u (π 0) = 1 ∧ u (π 1) = 0 ∧ v (π 0) = 0 ∧ v (π 1) = 1 := by
  classical
  let B := Module.finBasisOfFinrankEq ℂ U hd
  let f : E := (B 0).val
  let g : E := (B 1).val
  have hdet : ∃ i j, f i * g j - f j * g i ≠ 0 := by
    by_contra! bad
    have hn : f ≠ 0 := by
      intro e
      exact B.linearIndependent.ne_zero 0 (Subtype.ext e)
    obtain ⟨i, hi⟩ : ∃ i, f i ≠ 0 := by
      by_contra! h
      exact hn (funext h)
    have eq : (B 1 : U) = (g i / f i) • (B 0) := by
      apply Subtype.ext
      funext j
      change g j = g i / f i * f j
      field_simp
      linear_combination bad i j
    have := congrArg (fun w : U => B.repr w 1) eq
    simp at this
  obtain ⟨i,j,hij⟩ := hdet
  obtain ⟨π,h0,h1⟩ := perm_two i j (by rintro rfl; simp at hij)
  let D := f i * g j - f j * g i
  refine ⟨π, D⁻¹ • (g j • f - f j • g), D⁻¹ • (f i • g - g i • f),
    U.smul_mem _ (U.sub_mem (U.smul_mem _ (B 0).property) (U.smul_mem _ (B 1).property)),
    U.smul_mem _ (U.sub_mem (U.smul_mem _ (B 1).property) (U.smul_mem _ (B 0).property)), ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [h0,h1,Pi.smul_apply, Pi.sub_apply,smul_eq_mul,D] <;>
    field_simp [hij] <;> ring
def FU (a b : ℂ) : E := ![1,0,a,b,-1-a-b]
def GU (c d : ℂ) : E := ![0,1,c,d,-1-c-d]
def RV (a c : ℂ) : E := ![-4*a+c-1, a-4*c-1, a+c+4, a+c-1, a+c-1]
def SV (b d : ℂ) : E := ![-4*b+d-1, b-4*d-1, b+d-1, b+d+4, b+d-1]

def prodspan (U V : Submodule ℂ E) := Submodule.span ℂ {w : E | ∃ u ∈ U, ∃ v ∈ V, w = u * v}
lemma mem_prodspan {U V : Submodule ℂ E} {u v : E} (hu : u ∈ U) (hv : v ∈ V) :
    u*v ∈ prodspan U V := Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

lemma pair_span_le (P : Submodule ℂ E) {u v : E} (hu : u ∈ P) (hv : v ∈ P) :
    Submodule.span ℂ (Set.range ![u,v]) ≤ P := by
  apply Submodule.span_le.2
  rintro _ ⟨i,rfl⟩
  fin_cases i <;> assumption

lemma same_pair (U P : Submodule ℂ E) (hU : finrank ℂ U = 2) (hP : finrank ℂ P ≤ 2)
    {u v : E} (h1 : u ∈ U) (h2 : v ∈ U) (h3 : u ∈ P) (h4 : v ∈ P)
    (hi : LinearIndependent ℂ ![u,v]) : P = U := by
  have hd : finrank ℂ (Submodule.span ℂ (Set.range ![u,v])) = 2 := by simpa using finrank_span_eq_card hi
  exact (Submodule.eq_of_le_of_finrank_le (pair_span_le P h3 h4) (by omega)).symm.trans
    (Submodule.eq_of_le_of_finrank_le (pair_span_le U h1 h2) (by omega))

lemma fu_indep (a b c d : ℂ) : LinearIndependent ℂ ![FU a b,GU c d] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  exact ⟨by simpa [FU,GU] using congrFun h 0, by simpa [FU,GU] using congrFun h 1⟩
lemma rv_indep (a b c d : ℂ) : LinearIndependent ℂ ![RV a c,SV b d] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  simp [RV,SV] at e2 e3 e4
  exact ⟨by linear_combination (e2-e4)/5, by linear_combination (e3-e4)/5⟩

lemma dual_members (V : Submodule ℂ E) (hd : finrank ℂ V = 2) (a b c d : ℂ)
    (hz : ∀ w ∈ V, ∑ i, w i = 0)
    (hf : ∀ w ∈ V, ∑ i, FU a b i * w i = 0) (hg : ∀ w ∈ V, ∑ i, GU c d i * w i = 0) :
    RV a c ∈ V ∧ SV b d ∈ V := by
  let T := Submodule.span ℂ (Set.range ![RV a c,SV b d])
  have h1 : RV a c ∈ T := Submodule.subset_span ⟨(0 : Fin 2),rfl⟩
  have h2 : SV b d ∈ T := Submodule.subset_span ⟨(1 : Fin 2),rfl⟩
  have le : V ≤ T := by
    intro w hw
    have z := hz w hw
    have f := hf w hw
    have g := hg w hw
    simp [Fin.sum_univ_five,FU,GU] at z f g
    have e : w = ((w 2-w 4)/5) • RV a c + ((w 3-w 4)/5) • SV b d := by
      funext i
      fin_cases i <;> simp [RV,SV] <;> grobner
    rw [e]
    exact T.add_mem (T.smul_mem _ h1) (T.smul_mem _ h2)
  have ht : finrank ℂ T = 2 := by simpa [T] using finrank_span_eq_card (rv_indep a b c d)
  have e := Submodule.eq_of_le_of_finrank_le le (show finrank ℂ T ≤ finrank ℂ V by omega)
  rw [e]
  exact ⟨h1,h2⟩

lemma lin_mem (P : Submodule ℂ E) {x y w : E} (k l : ℂ) (hx : x ∈ P) (hy : y ∈ P)
    (eq : ∀ i, w i = k * x i + l * y i) : w ∈ P := by
  rw [show w = k • x + l • y from funext eq]
  exact P.add_mem (P.smul_mem k hx) (P.smul_mem l hy)
set_option maxHeartbeats 5500000 in
theorem dataCases (a b c d : ℂ)
  (h0 : 5 * a ^ 3 * d - 5 * a ^ 3 - 5 * a ^ 2 * b * c - 15 * a ^ 2 * b - 20 * a ^ 2 * c * d + 20 * a ^ 2 * c + 20 * a * b * c ^ 2 + 65 * a * b * c + 15 * a * b - 20 * a * c * d + 20 * a * c - 5 * a * d + 5 * a = 0)
  (h1 : 5 * a ^ 2 * b * d + 15 * a ^ 2 * b - 5 * a * b ^ 2 * c + 5 * a * b ^ 2 - 20 * a * b * c * d - 65 * a * b * c - 5 * a * b * d - 10 * a * b + 20 * b ^ 2 * c ^ 2 - 15 * b ^ 2 * c - 5 * b ^ 2 + 20 * b * c ^ 2 - 15 * b * c - 5 * b = 0)
  (h2 : -5 * a ^ 3 * d ^ 2 + 5 * a ^ 3 * d + 10 * a ^ 2 * b * c * d + 15 * a ^ 2 * b * c + 15 * a ^ 2 * b * d - 5 * a ^ 2 * c * d ^ 2 + 5 * a ^ 2 * c * d - 5 * a * b ^ 2 * c ^ 2 + 5 * a * b ^ 2 * c + 10 * a * b * c ^ 2 * d + 10 * a * b * c ^ 2 + 30 * a * b * c * d + 65 * a * b * c - 15 * a * b * d - 5 * a * c * d ^ 2 + 5 * a * c * d + 5 * a * d ^ 2 - 5 * a * d - 5 * b ^ 2 * c ^ 3 - 15 * b ^ 2 * c ^ 2 + 20 * b ^ 2 * c - 5 * b * c ^ 3 - 15 * b * c ^ 2 + 20 * b * c = 0)
  (h3 : 5 * a ^ 3 * b + 5 * a ^ 2 * b ^ 2 - 15 * a ^ 2 * b * c + 5 * a ^ 2 * b * d + 10 * a ^ 2 * b - 20 * a * b ^ 2 * c - 5 * a * b ^ 2 - 20 * a * b * c ^ 2 - 20 * a * b * c * d - 65 * a * b * c - 5 * a * b * d - 15 * a * b = 0)
  (h4 : 5 * a ^ 2 * b * d - 5 * a ^ 2 * b - 20 * a ^ 2 * d ^ 2 + 15 * a ^ 2 * d + 5 * a ^ 2 - 5 * a * b ^ 2 * c - 15 * a * b ^ 2 + 20 * a * b * c * d + 5 * a * b * c + 65 * a * b * d + 10 * a * b - 20 * a * d ^ 2 + 15 * a * d + 5 * a = 0)
  (h5 : 5 * a * b ^ 2 * d + 15 * a * b ^ 2 - 20 * a * b * d ^ 2 - 65 * a * b * d - 15 * a * b - 5 * b ^ 3 * c + 5 * b ^ 3 + 20 * b ^ 2 * c * d - 20 * b ^ 2 * d + 20 * b * c * d + 5 * b * c - 20 * b * d - 5 * b = 0)
  (h6 : -5 * a ^ 2 * b * d ^ 2 + 5 * a ^ 2 * b * d - 5 * a ^ 2 * d ^ 3 - 15 * a ^ 2 * d ^ 2 + 20 * a ^ 2 * d + 10 * a * b ^ 2 * c * d + 15 * a * b ^ 2 * c + 15 * a * b ^ 2 * d + 10 * a * b * c * d ^ 2 + 30 * a * b * c * d - 15 * a * b * c + 10 * a * b * d ^ 2 + 65 * a * b * d - 5 * a * d ^ 3 - 15 * a * d ^ 2 + 20 * a * d - 5 * b ^ 3 * c ^ 2 + 5 * b ^ 3 * c - 5 * b ^ 2 * c ^ 2 * d + 5 * b ^ 2 * c * d - 5 * b * c ^ 2 * d + 5 * b * c ^ 2 + 5 * b * c * d - 5 * b * c = 0)
  (h7 : 5 * a ^ 2 * b ^ 2 - 20 * a ^ 2 * b * d - 5 * a ^ 2 * b + 5 * a * b ^ 3 + 5 * a * b ^ 2 * c - 15 * a * b ^ 2 * d + 10 * a * b ^ 2 - 20 * a * b * c * d - 5 * a * b * c - 20 * a * b * d ^ 2 - 65 * a * b * d - 15 * a * b = 0)
  (h8 : -20 * a ^ 2 * c * d + 20 * a * b * c ^ 2 + 20 * a * b * c + 5 * a * c ^ 2 * d - 20 * a * c ^ 2 - 65 * a * c * d - 20 * a * c - 5 * b * c ^ 3 + 5 * b * c + 5 * c ^ 3 + 15 * c ^ 2 * d - 15 * c * d - 5 * c = 0)
  (h9 : -20 * a ^ 2 * d ^ 2 - 20 * a ^ 2 * d + 20 * a * b * c * d + 5 * a * c * d ^ 2 + 65 * a * c * d + 15 * a * d ^ 2 + 15 * a * d - 5 * b * c ^ 2 * d + 5 * b * c * d - 15 * c ^ 2 * d - 5 * c * d ^ 2 + 10 * c * d + 5 * d ^ 2 + 5 * d = 0)
  (h10 : -20 * a ^ 2 * c * d - 20 * a * b * c * d - 15 * a * c ^ 2 * d - 20 * a * c * d ^ 2 - 65 * a * c * d + 5 * b * c ^ 2 * d - 5 * b * c * d + 5 * c ^ 3 * d + 5 * c ^ 2 * d ^ 2 + 10 * c ^ 2 * d - 5 * c * d ^ 2 - 15 * c * d = 0)
  (h11 : -5 * a ^ 3 * d ^ 2 - 5 * a ^ 3 * d + 10 * a ^ 2 * b * c * d - 5 * a ^ 2 * c * d ^ 2 + 10 * a ^ 2 * c * d - 15 * a ^ 2 * d ^ 2 - 15 * a ^ 2 * d - 5 * a * b ^ 2 * c ^ 2 - 5 * a * b ^ 2 * c + 10 * a * b * c ^ 2 * d + 5 * a * b * c ^ 2 + 30 * a * b * c * d + 5 * a * b * c + 15 * a * c ^ 2 * d + 5 * a * c * d ^ 2 + 65 * a * c * d + 20 * a * d ^ 2 + 20 * a * d - 5 * b ^ 2 * c ^ 3 + 5 * b ^ 2 * c + 5 * b * c ^ 3 + 15 * b * c ^ 2 * d - 15 * b * c * d - 5 * b * c = 0)
  (h12 : -20 * a * b * c * d + 5 * a * c * d ^ 2 - 5 * a * c * d + 20 * b ^ 2 * c ^ 2 + 20 * b ^ 2 * c - 5 * b * c ^ 2 * d - 15 * b * c ^ 2 - 65 * b * c * d - 15 * b * c + 5 * c ^ 2 * d - 5 * c ^ 2 + 15 * c * d ^ 2 - 10 * c * d - 5 * c = 0)
  (h13 : -20 * a * b * d ^ 2 - 20 * a * b * d + 5 * a * d ^ 3 - 5 * a * d + 20 * b ^ 2 * c * d - 5 * b * c * d ^ 2 + 65 * b * c * d + 20 * b * d ^ 2 + 20 * b * d - 15 * c * d ^ 2 + 15 * c * d - 5 * d ^ 3 + 5 * d = 0)
  (h14 : -20 * a * b * c * d + 5 * a * c * d ^ 2 - 5 * a * c * d - 20 * b ^ 2 * c * d - 20 * b * c ^ 2 * d - 15 * b * c * d ^ 2 - 65 * b * c * d + 5 * c ^ 2 * d ^ 2 - 5 * c ^ 2 * d + 5 * c * d ^ 3 + 10 * c * d ^ 2 - 15 * c * d = 0)
  (h15 : -5 * a ^ 2 * b * d ^ 2 - 5 * a ^ 2 * b * d - 5 * a ^ 2 * d ^ 3 + 5 * a ^ 2 * d + 10 * a * b ^ 2 * c * d + 10 * a * b * c * d ^ 2 + 30 * a * b * c * d + 5 * a * b * d ^ 2 + 5 * a * b * d + 15 * a * c * d ^ 2 - 15 * a * c * d + 5 * a * d ^ 3 - 5 * a * d - 5 * b ^ 3 * c ^ 2 - 5 * b ^ 3 * c - 5 * b ^ 2 * c ^ 2 * d - 15 * b ^ 2 * c ^ 2 + 10 * b ^ 2 * c * d - 15 * b ^ 2 * c + 5 * b * c ^ 2 * d + 20 * b * c ^ 2 + 15 * b * c * d ^ 2 + 65 * b * c * d + 20 * b * c = 0) :
    (a = (-3 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-2 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-2 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-2 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-2 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (-1 / 2 : ℂ) ∧ d = (-1 / 2 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-3 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-1 / 2 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 / 2 : ℂ) ∧ b = (-1 / 2 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (-1 / 2 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-1 / 3 : ℂ) ∧ b = (-1 / 3 : ℂ) ∧ c = (-1 / 3 : ℂ) ∧ d = (-1 / 3 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-2 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-2 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-3 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 / 2 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (1 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (1 : ℂ) ∧ c = (1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-3 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-2 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-2 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 / 2 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) := by
  have hfac : (a) * (b) * (a - 4 * c - 1) * (a + b + c + d + 3) = (0 : ℂ) := by linear_combination (1 / 5) * h3
  have hsplit : (a = 0) ∨ (b = 0) ∨ (a - 4 * c - 1 = 0) ∨ (a + b + c + d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
  rcases hsplit with he | he | he | he
  ·
    have elim : a = 0 := by linear_combination (1) * he
    clear hfac
    subst a
    have hfac : (c - 1) * (4 * c + 1) * (b) * (b + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h1
    have hsplit : (c - 1 = 0) ∨ (4 * c + 1 = 0) ∨ (b = 0) ∨ (b + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
    rcases hsplit with he | he | he | he
    ·
      have elim : c = 1 := by linear_combination (1) * he
      clear hfac
      subst c
      have hfac : (2 * b - 3 * d - 2) * (4 * b - d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h12
      have hsplit : (2 * b - 3 * d - 2 = 0) ∨ (4 * b - d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : b = 3 * d / 2 + 1 := by linear_combination (1 / 2) * he
        clear hfac
        subst b
        have hfac : (d) * (d + 1) * (d + 2) = (0 : ℂ) := by linear_combination (2 / 125) * h13
        have hsplit : (d = 0) ∨ (d + 1 = 0) ∨ (d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : b = d / 4 - 1 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst b
        have hfac : (d - 1) * (d + 1) * (d + 3) = (0 : ℂ) := by linear_combination (32 / 125) * h15
        have hsplit : (d - 1 = 0) ∨ (d + 1 = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
    ·
      have elim : c = -1 / 4 := by linear_combination (1 / 4) * he
      clear hfac
      subst c
      have hfac : (b - 4 * d - 1) = (0 : ℂ) := by linear_combination (-64 / 75) * h8
      have elim : b = 4 * d + 1 := by linear_combination (1) * hfac
      subst b
      have hfac : (d) * (4 * d + 3) = (0 : ℂ) := by linear_combination (64 / 125) * h10
      have hsplit : (d = 0) ∨ (4 * d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : d = 0 := by linear_combination (1) * he
        clear hfac
        subst d
        exfalso
        have hh : (1 : ℂ) = 0 := by linear_combination (-32 / 375) * h2
        norm_num at hh
      ·
        have elim : d = -3 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst d
        exfalso
        have hh : (1 : ℂ) = 0 := by linear_combination (-32 / 375) * h2
        norm_num at hh
    ·
      have elim : b = 0 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (c) * (c - 1) * (c + 3 * d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h8
      have hsplit : (c = 0) ∨ (c - 1 = 0) ∨ (c + 3 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h9
        have hsplit : (d = 0) ∨ (d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (3 * d + 2) = (0 : ℂ) := by linear_combination (1 / 5) * h12
        have hsplit : (d - 1 = 0) ∨ (3 * d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -2 / 3 := by linear_combination (1 / 3) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-27 / 500) * h13
          norm_num at hh
      ·
        have elim : c = -3 * d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (d) * (4 * d + 1) = (0 : ℂ) := by linear_combination (1 / 10) * h13
        have hsplit : (d - 1 = 0) ∨ (d = 0) ∨ (4 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-1 / 250) * h9
          norm_num at hh
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-128 / 125) * h10
          norm_num at hh
    ·
      have elim : b = -1 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (d) * (c - 1) * (2 * c + d + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h9
      have hsplit : (d = 0) ∨ (c - 1 = 0) ∨ (2 * c + d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : d = 0 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (c) * (c + 1) = (0 : ℂ) := by linear_combination (1 / 30) * h12
        have hsplit : (c = 0) ∨ (c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
      ·
        have elim : c = 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 3) * (d + 3) = (0 : ℂ) := by linear_combination (-1 / 5) * h13
        have hsplit : (d = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 60) * h12
          norm_num at hh
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : d = -2 * c - 1 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (c - 1) * (c) * (4 * c + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h8
        have hsplit : (c - 1 = 0) ∨ (c = 0) ∨ (4 * c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : c = 1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst c
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-128 / 125) * h10
          norm_num at hh
  ·
    have elim : b = 0 := by linear_combination (1) * he
    clear hfac
    subst b
    have hfac : (d - 1) * (4 * d + 1) * (a) * (a + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h4
    have hsplit : (d - 1 = 0) ∨ (4 * d + 1 = 0) ∨ (a = 0) ∨ (a + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
    rcases hsplit with he | he | he | he
    ·
      have elim : d = 1 := by linear_combination (1) * he
      clear hfac
      subst d
      have hfac : (2 * a - 3 * c - 2) * (4 * a - c + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h9
      have hsplit : (2 * a - 3 * c - 2 = 0) ∨ (4 * a - c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : a = 3 * c / 2 + 1 := by linear_combination (1 / 2) * he
        clear hfac
        subst a
        have hfac : (c) * (c + 1) * (c + 2) = (0 : ℂ) := by linear_combination (-2 / 125) * h8
        have hsplit : (c = 0) ∨ (c + 1 = 0) ∨ (c + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -2 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
      ·
        have elim : a = c / 4 - 1 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst a
        have hfac : (c - 1) * (c + 1) * (c + 3) = (0 : ℂ) := by linear_combination (32 / 125) * h11
        have hsplit : (c - 1 = 0) ∨ (c + 1 = 0) ∨ (c + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : c = 1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -3 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
    ·
      have elim : d = -1 / 4 := by linear_combination (1 / 4) * he
      clear hfac
      subst d
      have hfac : (a - 4 * c - 1) = (0 : ℂ) := by linear_combination (64 / 75) * h13
      have elim : a = 4 * c + 1 := by linear_combination (1) * hfac
      subst a
      have hfac : (c) * (4 * c + 3) = (0 : ℂ) := by linear_combination (64 / 125) * h14
      have hsplit : (c = 0) ∨ (4 * c + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        exfalso
        have hh : (1 : ℂ) = 0 := by linear_combination (-32 / 375) * h6
        norm_num at hh
      ·
        have elim : c = -3 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst c
        exfalso
        have hh : (1 : ℂ) = 0 := by linear_combination (32 / 375) * h2
        norm_num at hh
    ·
      have elim : a = 0 := by linear_combination (1) * he
      clear hfac
      subst a
      have hfac : (c) * (c - 1) * (c + 3 * d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h8
      have hsplit : (c = 0) ∨ (c - 1 = 0) ∨ (c + 3 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h9
        have hsplit : (d = 0) ∨ (d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (3 * d + 2) = (0 : ℂ) := by linear_combination (1 / 5) * h12
        have hsplit : (d - 1 = 0) ∨ (3 * d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -2 / 3 := by linear_combination (1 / 3) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-27 / 500) * h13
          norm_num at hh
      ·
        have elim : c = -3 * d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (d) * (4 * d + 1) = (0 : ℂ) := by linear_combination (1 / 10) * h13
        have hsplit : (d - 1 = 0) ∨ (d = 0) ∨ (4 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-1 / 250) * h9
          norm_num at hh
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-128 / 125) * h10
          norm_num at hh
    ·
      have elim : a = -1 := by linear_combination (1) * he
      clear hfac
      subst a
      have hfac : (c) * (c + 2 * d + 1) * (c + 3) = (0 : ℂ) := by linear_combination (1 / 5) * h8
      have hsplit : (c = 0) ∨ (c + 2 * d + 1 = 0) ∨ (c + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) = (0 : ℂ) := by linear_combination (-1 / 30) * h9
        have hsplit : (d = 0) ∨ (d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = -2 * d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (d) * (4 * d + 1) = (0 : ℂ) := by linear_combination (-1 / 10) * h9
        have hsplit : (d - 1 = 0) ∨ (d = 0) ∨ (4 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (64 / 125) * h10
          norm_num at hh
      ·
        have elim : c = -3 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (d - 1) = (0 : ℂ) := by linear_combination (-1 / 30) * h12
        have he : d - 1 = 0 := by simpa only [mul_eq_zero, or_self] using hfac
        have elim : d = 1 := by linear_combination (1) * he
        clear hfac
        subst d
        norm_num
  ·
    have elim : a = 4 * c + 1 := by linear_combination (1) * he
    clear hfac
    subst a
    have hfac : (3 * c + 1) * (c) * (d) * (b - 4 * d - 1) = (0 : ℂ) := by linear_combination (1 / 25) * h9
    have hsplit : (3 * c + 1 = 0) ∨ (c = 0) ∨ (d = 0) ∨ (b - 4 * d - 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
    rcases hsplit with he | he | he | he
    ·
      have elim : c = -1 / 3 := by linear_combination (1 / 3) * he
      clear hfac
      subst c
      have hfac : (b - d) * (4 * b - d + 1) = (0 : ℂ) := by linear_combination (-27 / 50) * h2
      have hsplit : (b - d = 0) ∨ (4 * b - d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : b = d := by linear_combination (1) * he
        clear hfac
        subst b
        have hfac : (3 * d + 1) * (3 * d + 1) = (0 : ℂ) := by linear_combination (-9 / 10) * h4
        have he : 3 * d + 1 = 0 := by simpa only [mul_eq_zero, or_self] using hfac
        have elim : d = -1 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst d
        norm_num
      ·
        have elim : b = d / 4 - 1 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst b
        have hfac : (3 * d + 1) * (3 * d + 1) = (0 : ℂ) := by linear_combination (-216 / 125) * h11
        have he : 3 * d + 1 = 0 := by simpa only [mul_eq_zero, or_self] using hfac
        have elim : d = -1 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst d
        norm_num
    ·
      have elim : c = 0 := by linear_combination (1) * he
      clear hfac
      subst c
      have hfac : (b - 4 * d - 1) * (3 * b - 2 * d + 2) = (0 : ℂ) := by linear_combination (-1 / 5) * h4
      have hsplit : (b - 4 * d - 1 = 0) ∨ (3 * b - 2 * d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he
      ·
        have elim : b = 4 * d + 1 := by linear_combination (1) * he
        clear hfac
        subst b
        have hfac : (d) * (d + 1) * (2 * d + 1) = (0 : ℂ) := by linear_combination (1 / 125) * h6
        have hsplit : (d = 0) ∨ (d + 1 = 0) ∨ (2 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : b = 2 * d / 3 - 2 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst b
        have hfac : (d - 1) * (d + 2) * (2 * d + 1) = (0 : ℂ) := by linear_combination (-27 / 250) * h5
        have hsplit : (d - 1 = 0) ∨ (d + 2 = 0) ∨ (2 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst d
          norm_num
    ·
      have elim : d = 0 := by linear_combination (1) * he
      clear hfac
      subst d
      have hfac : (c + 1) * (b) * (c) * (c) * (b - 1) = (0 : ℂ) := by linear_combination (-1 / 25) * h11
      have hsplit : (c + 1 = 0) ∨ (b = 0) ∨ (c = 0) ∨ (b - 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he | he
      ·
        have elim : c = -1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (b - 1) * (b - 1) = (0 : ℂ) := by linear_combination (1 / 30) * h4
        have he : b - 1 = 0 := by simpa only [mul_eq_zero, or_self] using hfac
        have elim : b = 1 := by linear_combination (1) * he
        clear hfac
        subst b
        norm_num
      ·
        have elim : b = 0 := by linear_combination (1) * he
        clear hfac
        subst b
        have hfac : (c) * (c + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h12
        have hsplit : (c = 0) ∨ (c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 10) * h4
          norm_num at hh
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 30) * h4
          norm_num at hh
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (b - 1) * (3 * b + 2) = (0 : ℂ) := by linear_combination (-1 / 5) * h4
        have hsplit : (b - 1 = 0) ∨ (3 * b + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : b = 1 := by linear_combination (1) * he
          clear hfac
          subst b
          norm_num
        ·
          have elim : b = -2 / 3 := by linear_combination (1 / 3) * he
          clear hfac
          subst b
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (27 / 500) * h5
          norm_num at hh
      ·
        have elim : b = 1 := by linear_combination (1) * he
        clear hfac
        subst b
        have hfac : (c) * (c + 1) * (2 * c + 1) = (0 : ℂ) := by linear_combination (1 / 125) * h2
        have hsplit : (c = 0) ∨ (c + 1 = 0) ∨ (2 * c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst c
          norm_num
    ·
      have elim : b = 4 * d + 1 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (c) * (d) * (c + d + 1) * (3 * c + 1) = (0 : ℂ) := by linear_combination (-1 / 125) * h10
      have hsplit : (c = 0) ∨ (d = 0) ∨ (c + d + 1 = 0) ∨ (3 * c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) * (2 * d + 1) = (0 : ℂ) := by linear_combination (1 / 125) * h6
        have hsplit : (d = 0) ∨ (d + 1 = 0) ∨ (2 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : d = 0 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (c) * (c + 1) * (2 * c + 1) = (0 : ℂ) := by linear_combination (1 / 125) * h2
        have hsplit : (c = 0) ∨ (c + 1 = 0) ∨ (2 * c + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : c = 0 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst c
          norm_num
      ·
        have elim : c = -d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) * (2 * d + 1) = (0 : ℂ) := by linear_combination (-1 / 125) * h2
        have hsplit : (d = 0) ∨ (d + 1 = 0) ∨ (2 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = -1 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst c
        have hfac : (3 * d + 1) * (3 * d + 1) = (0 : ℂ) := by linear_combination (-27 / 250) * h2
        have he : 3 * d + 1 = 0 := by simpa only [mul_eq_zero, or_self] using hfac
        have elim : d = -1 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst d
        norm_num
  ·
    have elim : a = -b - c - d - 3 := by linear_combination (1) * he
    clear hfac
    subst a
    have hfac : (c + d + 2) * (b) * (b - 4 * d - 1) * (b + d + 4) = (0 : ℂ) := by linear_combination (-1 / 5) * h5
    have hsplit : (c + d + 2 = 0) ∨ (b = 0) ∨ (b - 4 * d - 1 = 0) ∨ (b + d + 4 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
    rcases hsplit with he | he | he | he
    ·
      have elim : c = -d - 2 := by linear_combination (1) * he
      clear hfac
      subst c
      have hfac : (d) * (b + d + 4) * (4 * b - d + 1) = (0 : ℂ) := by linear_combination (1 / 5) * h9
      have hsplit : (d = 0) ∨ (b + d + 4 = 0) ∨ (4 * b - d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : d = 0 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (b - 1) * (4 * b + 1) = (0 : ℂ) := by linear_combination (-1 / 10) * h8
        have hsplit : (b - 1 = 0) ∨ (4 * b + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : b = 1 := by linear_combination (1) * he
          clear hfac
          subst b
          norm_num
        ·
          have elim : b = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst b
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (32 / 375) * h11
          norm_num at hh
      ·
        have elim : b = -d - 4 := by linear_combination (1) * he
        clear hfac
        subst b
        have hfac : (d + 2) * (d + 3) = (0 : ℂ) := by linear_combination (-1 / 125) * h8
        have hsplit : (d + 2 = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : b = d / 4 - 1 / 4 := by linear_combination (1 / 4) * he
        clear hfac
        subst b
        have hfac : (d - 1) * (d + 1) * (d + 3) = (0 : ℂ) := by linear_combination (-32 / 125) * h11
        have hsplit : (d - 1 = 0) ∨ (d + 1 = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
    ·
      have elim : b = 0 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (d - 1) * (d - 1) * (c) * (c + d + 1) = (0 : ℂ) := by linear_combination (-1 / 5) * h12
      have hsplit : (d - 1 = 0) ∨ (c = 0) ∨ (c + d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : d = 1 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (c + 2) * (c + 3) = (0 : ℂ) := by linear_combination (-1 / 125) * h9
        have hsplit : (c + 2 = 0) ∨ (c + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : c = -2 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -3 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (d) * (d + 1) * (d + 4) = (0 : ℂ) := by linear_combination (-1 / 5) * h13
        have hsplit : (d - 1 = 0) ∨ (d = 0) ∨ (d + 1 = 0) ∨ (d + 4 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-1 / 750) * h9
          norm_num at hh
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 120) * h0
          norm_num at hh
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 60) * h0
          norm_num at hh
        ·
          have elim : d = -4 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (-1 / 750) * h4
          norm_num at hh
      ·
        have elim : c = -d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d - 1) * (4 * d + 1) = (0 : ℂ) := by linear_combination (1 / 10) * h0
        have hsplit : (d - 1 = 0) ∨ (4 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = 1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (32 / 375) * h2
          norm_num at hh
    ·
      have elim : b = 4 * d + 1 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (3 * d + 1) * (c) * (d) * (c + d + 1) = (0 : ℂ) := by linear_combination (1 / 125) * h12
      have hsplit : (3 * d + 1 = 0) ∨ (c = 0) ∨ (d = 0) ∨ (c + d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he | he
      ·
        have elim : d = -1 / 3 := by linear_combination (1 / 3) * he
        clear hfac
        subst d
        have hfac : (3 * c + 2) * (3 * c + 5) = (0 : ℂ) := by linear_combination (-81 / 250) * h1
        have hsplit : (3 * c + 2 = 0) ∨ (3 * c + 5 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : c = -2 / 3 := by linear_combination (1 / 3) * he
          clear hfac
          subst c
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (27 / 250) * h2
          norm_num at hh
        ·
          have elim : c = -5 / 3 := by linear_combination (1 / 3) * he
          clear hfac
          subst c
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (27 / 250) * h11
          norm_num at hh
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (4 * d + 3) * (d + 1) * (d + 1) = (0 : ℂ) := by linear_combination (-1 / 125) * h9
        have hsplit : (d = 0) ∨ (4 * d + 3 = 0) ∨ (d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (1 / 250) * h1
          norm_num at hh
        ·
          have elim : d = -3 / 4 := by linear_combination (1 / 4) * he
          clear hfac
          subst d
          exfalso
          have hh : (1 : ℂ) = 0 := by linear_combination (256 / 1875) * h0
          norm_num at hh
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : d = 0 := by linear_combination (1) * he
        clear hfac
        subst d
        have hfac : (c + 1) * (c + 2) = (0 : ℂ) := by linear_combination (1 / 125) * h1
        have hsplit : (c + 1 = 0) ∨ (c + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : c = -1 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
        ·
          have elim : c = -2 := by linear_combination (1) * he
          clear hfac
          subst c
          norm_num
      ·
        have elim : c = -d - 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d) * (d + 1) * (2 * d + 1) = (0 : ℂ) := by linear_combination (-1 / 125) * h2
        have hsplit : (d = 0) ∨ (d + 1 = 0) ∨ (2 * d + 1 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he | he
        ·
          have elim : d = 0 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -1 / 2 := by linear_combination (1 / 2) * he
          clear hfac
          subst d
          norm_num
    ·
      have elim : b = -d - 4 := by linear_combination (1) * he
      clear hfac
      subst b
      have hfac : (c) * (c - 1) * (c + d + 2) = (0 : ℂ) := by linear_combination (1 / 125) * h0
      have hsplit : (c = 0) ∨ (c - 1 = 0) ∨ (c + d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
      rcases hsplit with he | he | he
      ·
        have elim : c = 0 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d + 1) * (d + 2) = (0 : ℂ) := by linear_combination (-1 / 125) * h4
        have hsplit : (d + 1 = 0) ∨ (d + 2 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = -1 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = 1 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d + 2) * (d + 3) = (0 : ℂ) := by linear_combination (1 / 125) * h12
        have hsplit : (d + 2 = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
      ·
        have elim : c = -d - 2 := by linear_combination (1) * he
        clear hfac
        subst c
        have hfac : (d + 2) * (d + 3) = (0 : ℂ) := by linear_combination (-1 / 125) * h8
        have hsplit : (d + 2 = 0) ∨ (d + 3 = 0) := by simpa only [mul_eq_zero, or_self, or_assoc, or_self_left] using hfac
        rcases hsplit with he | he
        ·
          have elim : d = -2 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
        ·
          have elim : d = -3 := by linear_combination (1) * he
          clear hfac
          subst d
          norm_num
set_option maxHeartbeats 2200000 in
lemma membersOfCases (a b c d : ℂ) (P : Submodule ℂ E)
    (w0 : FU a b * RV a c ∈ P)
    (w1 : FU a b * SV b d ∈ P)
    (w2 : GU c d * RV a c ∈ P)
    (w3 : GU c d * SV b d ∈ P)
    (hc : (a = (-3 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-2 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-2 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-2 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-2 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (-1 / 2 : ℂ) ∧ d = (-1 / 2 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-3 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 : ℂ) ∧ b = (1 : ℂ) ∧ c = (-1 / 2 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (-1 / 2 : ℂ) ∧ b = (-1 / 2 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (-1 / 2 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (-1 / 3 : ℂ) ∧ b = (-1 / 3 : ℂ) ∧ c = (-1 / 3 : ℂ) ∧ d = (-1 / 3 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-2 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-2 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-3 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (-1 / 2 : ℂ) ∧ c = (1 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (-1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (0 : ℂ) ∧ c = (1 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (0 : ℂ) ∧ b = (1 : ℂ) ∧ c = (1 : ℂ) ∧ d = (0 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-3 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-2 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-2 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (-1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (-1 / 2 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (0 : ℂ) ∧ c = (0 : ℂ) ∧ d = (1 : ℂ)) ∨
    (a = (1 : ℂ) ∧ b = (1 : ℂ) ∧ c = (0 : ℂ) ∧ d = (0 : ℂ))) :
    (FU a b ∈ P ∧ GU c d ∈ P) ∨ (RV a c ∈ P ∧ SV b d ∈ P) := by
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (-1 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (1 / 2 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 / 2 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (1 / 3 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 / 2 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (1 / 3 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 / 2 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (-1 : ℂ) (-1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (-4 : ℂ) (1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (-4 : ℂ) (1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (4 : ℂ) (-2 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (-3 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-3 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (1 : ℂ) (-1 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 / 2 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 / 3 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (-2 : ℂ) (-1 / 2 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 / 2 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 / 3 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    left
    constructor
    · apply lin_mem P (-1 : ℂ) (0 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (-1 : ℂ) w0 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w2 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w1 w2
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (-1 : ℂ) (1 : ℂ) w0 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (-1 : ℂ) (-1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w3
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
  · rcases h with ⟨rfl,rfl,rfl,rfl⟩
    right
    constructor
    · apply lin_mem P (1 : ℂ) (0 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]
    · apply lin_mem P (0 : ℂ) (1 : ℂ) w0 w1
      intro i
      fin_cases i <;> norm_num [FU,GU,RV,SV]

set_option maxHeartbeats 500000 in
lemma normalized (U V : Submodule ℂ E) (hU : finrank ℂ U = 2) (hV : finrank ℂ V = 2)
    (a b c d : ℂ) (hf : FU a b ∈ U) (hg : GU c d ∈ U) (hz : ∀ w ∈ V, ∑ i, w i = 0)
    (ho : ∀ u ∈ U, ∀ v ∈ V, ∑ i, u i * v i = 0) (hP : finrank ℂ (prodspan U V) ≤ 2) :
    prodspan U V = U ∨ prodspan U V = V := by
  obtain ⟨hr,hs⟩ := dual_members V hV a b c d hz (ho _ hf) (ho _ hg)
  have w0 := mem_prodspan hf hr
  have w1 := mem_prodspan hf hs
  have w2 := mem_prodspan hg hr
  have w3 := mem_prodspan hg hs
  have m0 := minor_zero _ hP w0 w1 w2 0 1 2
  have m1 := minor_zero _ hP w0 w1 w2 0 1 3
  have m2 := minor_zero _ hP w0 w1 w2 0 2 3
  have m3 := minor_zero _ hP w0 w1 w2 1 2 3
  have m4 := minor_zero _ hP w0 w1 w3 0 1 2
  have m5 := minor_zero _ hP w0 w1 w3 0 1 3
  have m6 := minor_zero _ hP w0 w1 w3 0 2 3
  have m7 := minor_zero _ hP w0 w1 w3 1 2 3
  have m8 := minor_zero _ hP w0 w2 w3 0 1 2
  have m9 := minor_zero _ hP w0 w2 w3 0 1 3
  have m10 := minor_zero _ hP w0 w2 w3 0 2 3
  have m11 := minor_zero _ hP w0 w2 w3 1 2 3
  have m12 := minor_zero _ hP w1 w2 w3 0 1 2
  have m13 := minor_zero _ hP w1 w2 w3 0 1 3
  have m14 := minor_zero _ hP w1 w2 w3 0 2 3
  have m15 := minor_zero _ hP w1 w2 w3 1 2 3
  simp [minor,FU,GU,RV,SV, -mul_eq_zero] at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15
  have cases0 := dataCases a b c d
    (by linear_combination m0)
    (by linear_combination m1)
    (by linear_combination m2)
    (by linear_combination m3)
    (by linear_combination m4)
    (by linear_combination m5)
    (by linear_combination m6)
    (by linear_combination m7)
    (by linear_combination m8)
    (by linear_combination m9)
    (by linear_combination m10)
    (by linear_combination m11)
    (by linear_combination m12)
    (by linear_combination m13)
    (by linear_combination m14)
    (by linear_combination m15)
  rcases membersOfCases a b c d _ w0 w1 w2 w3 cases0 with ⟨f,g⟩ | ⟨f,g⟩
  · exact Or.inl (same_pair U _ hU hP hf hg f g (fu_indep a b c d))
  · exact Or.inr (same_pair V _ hV hP hr hs f g (rv_indep a b c d))

def permute (π : Equiv.Perm (Fin 5)) : E ≃ₗ[ℂ] E where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma change_prod (π : Equiv.Perm (Fin 5)) (U V : Submodule ℂ E) :
    (prodspan U V).map (permute π).toLinearMap =
      prodspan (U.map (permute π).toLinearMap) (V.map (permute π).toLinearMap) := by
  unfold prodspan
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨u*v,⟨u,hu,v,hv,rfl⟩,rfl⟩

lemma solve (U V : Submodule ℂ E) (hU : finrank ℂ U = 2) (hV : finrank ℂ V = 2)
    (zU : ∀ u ∈ U, ∑ i, u i = 0) (zV : ∀ v ∈ V, ∑ i, v i = 0)
    (orth : ∀ u ∈ U, ∀ v ∈ V, ∑ i, u i * v i = 0) (hP : finrank ℂ (prodspan U V) ≤ 2) :
    prodspan U V = U ∨ prodspan U V = V := by
  classical
  obtain ⟨π,u,v,hu,hv,u0,u1,v0,v1⟩ := frame U hU
  let e := permute π
  let A := U.map e.toLinearMap
  let B := V.map e.toLinearMap
  have hs (w : E) : ∑ i, e w i = ∑ i, w i := Equiv.sum_comp π w
  have fsum : ∑ i, e u i = 0 := (hs u).trans (zU u hu)
  have gsum : ∑ i, e v i = 0 := (hs v).trans (zU v hv)
  have hf : e u = FU (u (π 2)) (u (π 3)) := by
    change (∑ i, u (π i)) = 0 at fsum
    rw [Fin.sum_univ_five, u0,u1] at fsum
    funext i
    fin_cases i <;> simp [e,permute,FU,u0,u1]; linear_combination fsum
  have hg : e v = GU (v (π 2)) (v (π 3)) := by
    change (∑ i, v (π i)) = 0 at gsum
    rw [Fin.sum_univ_five, v0,v1] at gsum
    funext i
    fin_cases i <;> simp [e,permute,GU,v0,v1]; linear_combination gsum
  have hfm : FU (u (π 2)) (u (π 3)) ∈ A := hf ▸ (show e u ∈ A from ⟨u,hu,rfl⟩)
  have hgm : GU (v (π 2)) (v (π 3)) ∈ A := hg ▸ (show e v ∈ A from ⟨v,hv,rfl⟩)
  have ho : ∀ x ∈ A, ∀ y ∈ B, ∑ i, x i * y i = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (hs (x*y)).trans (orth x hx y hy)
  have hz : ∀ x ∈ B, ∑ i, x i = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hs x).trans (zV x hx)
  have hm : (prodspan U V).map e.toLinearMap = prodspan A B := change_prod π U V
  have hp' : finrank ℂ (prodspan A B) ≤ 2 := by rw [← hm,e.finrank_map_eq]; exact hP
  have hh := normalized A B (e.finrank_map_eq U |>.trans hU) (e.finrank_map_eq V |>.trans hV)
    _ _ _ _ hfm hgm hz ho hp'
  rw [← hm] at hh
  rcases hh with h | h
  · exact Or.inl (Submodule.map_injective_of_injective e.injective h)
  · exact Or.inr (Submodule.map_injective_of_injective e.injective h)

end PEqualNP.Outside.L_gct_343_aux

theorem PEqualNP.Outside.L_gct_343 : (∀ U V : Submodule ℂ (Fin 5 → ℂ), Module.finrank ℂ U = 2 → Module.finrank ℂ V = 2 → (∀ u ∈ U, ∑ i, u i = 0) → (∀ v ∈ V, ∑ i, v i = 0) → (∀ u ∈ U, ∀ v ∈ V, ∑ i, u i * v i = 0) → Module.finrank ℂ (Submodule.span ℂ {w : Fin 5 → ℂ | ∃ u ∈ U, ∃ v ∈ V, w = u * v}) ≤ 2 → (Submodule.span ℂ {w : Fin 5 → ℂ | ∃ u ∈ U, ∃ v ∈ V, w = u * v} = U ∨ Submodule.span ℂ {w : Fin 5 → ℂ | ∃ u ∈ U, ∃ v ∈ V, w = u * v} = V)) := by
  exact PEqualNP.Outside.L_gct_343_aux.solve
