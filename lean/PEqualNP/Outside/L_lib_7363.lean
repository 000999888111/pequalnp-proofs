import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7363_aux

open Matrix

theorem step {K X Y : Type} [Field K] [Fintype X] [Fintype Y] (N M : Matrix X Y K)
    (f φ : X → K) (g ψ : Y → K) (hM : ∀ x y, M x y = N x y + f x * g y)
    (h1 : φ ⬝ᵥ f = 1) (h2 : ∀ y, ∑ x, φ x * N x y = 0)
    (h3 : g ⬝ᵥ ψ = 1) (h4 : ∀ x, ∑ y, N x y * ψ y = 0) : M.rank = N.rank + 1 := by
  have hmv : ∀ z : Y → K, M *ᵥ z = N *ᵥ z + (g ⬝ᵥ z) • f := by
    intro z; funext x
    simp only [mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have hψ : M *ᵥ ψ = f := by
    rw [hmv, h3, one_smul]
    have : N *ᵥ ψ = 0 := funext fun x => h4 x
    rw [this, zero_add]
  have hrange : LinearMap.range M.mulVecLin = LinearMap.range N.mulVecLin ⊔ Submodule.span K {f} := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      rw [mulVecLin_apply, hmv]
      exact Submodule.add_mem_sup ⟨z, rfl⟩ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f))
    · apply sup_le
      · rintro _ ⟨z, rfl⟩
        refine ⟨z - (g ⬝ᵥ z) • ψ, ?_⟩
        rw [mulVecLin_apply, mulVecLin_apply, mulVec_sub, mulVec_smul, hψ, hmv]
        abel
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨ψ, hψ⟩
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  have hdis : LinearMap.range N.mulVecLin ⊓ Submodule.span K {f} = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨⟨z, hz⟩, hw⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have e1 : φ ⬝ᵥ (c • f) = c := by rw [dotProduct_smul, h1, smul_eq_mul, mul_one]
    have e2 : φ ⬝ᵥ (c • f) = 0 := by
      rw [← hz, mulVecLin_apply, dotProduct_mulVec]
      have : φ ᵥ* N = 0 := funext fun y => h2 y
      rw [this, zero_dotProduct]
    have : c = 0 := e1.symm.trans e2
    simp [this]
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range N.mulVecLin) (Submodule.span K {f})
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton hf0] at this
  rw [Matrix.rank, hrange, this, Matrix.rank]

section
variable {K : Type} [Field K]

def col (c : Fin 3) : K := if c = 0 then 0 else if c = 1 then 1 else 2

def eqI (a b : K) : K := 1 - (a - b) * (a - b)

def pt {p : ℕ} (u : Fin p) (c : Fin 3) : Fin p → Fin 3 := fun i => if i = u then c else 0

theorem sum3 (h3 : (3 : K) = 0) {p : ℕ} (u i : Fin p) :
    (col (pt u 1 i) : K) + col (pt u 2 i) + col (0 : Fin 3) = 0 := by
  by_cases h : i = u
  · simp [pt, col, h]; linear_combination h3
  · simp [pt, col, h]

theorem sq3 {p : ℕ} (u i : Fin p) :
    (col (pt u 1 i) : K) * col (pt u 1 i) + col (pt u 2 i) * col (pt u 2 i) + col (0 : Fin 3) * col (0 : Fin 3)
      = if i = u then 5 else 0 := by
  by_cases h : i = u
  · simp [pt, col, h]; norm_num
  · simp [pt, col, h]

def mu {p : ℕ} (u : Fin p) (r : K) : (Fin p → Fin 3) → K := fun x =>
  ((if x = pt u 1 then 1 else 0) + (if x = pt u 2 then 1 else 0) + (if x = fun _ => 0 then 1 else 0)) / r

theorem sum_mu {p : ℕ} (u : Fin p) (r : K) (F : (Fin p → Fin 3) → K) :
    ∑ x, mu u r x * F x = (F (pt u 1) + F (pt u 2) + F fun _ => 0) / r := by
  simp only [mu, div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp

def ev0 {p : ℕ} : (Fin p → Fin 3) → K := fun x => if x = fun _ => 0 then 1 else 0

theorem sum_ev0 {p : ℕ} (F : (Fin p → Fin 3) → K) : ∑ x, ev0 x * F x = F fun _ => 0 := by
  simp [ev0]

variable {p q : ℕ} (A : Matrix (Fin p) (Fin q) K)

def N0 : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
  Matrix.of fun x y => ∑ u, ∑ v, A u v * (2 * col (x u) * col (y v))

def f1 (x : Fin p → Fin 3) : K := ∑ u, (∑ v, A u v) * (1 - col (x u) * col (x u))

def f2 (y : Fin q → Fin 3) : K := -∑ v, (∑ u, A u v) * (col (y v) * col (y v))

def MM : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
  Matrix.of fun x y => ∑ u, ∑ v, A u v * eqI (col (x u)) (col (y v))

theorem MM_eq (x : Fin p → Fin 3) (y : Fin q → Fin 3) : MM A x y = N0 A x y + f1 A x * 1 + 1 * f2 A y := by
  have e1 : f1 A x = ∑ u, ∑ v, A u v * (1 - col (x u) * col (x u)) := by
    unfold f1
    exact Finset.sum_congr rfl fun u _ => by rw [Finset.sum_mul]
  have e2 : f2 A y = ∑ u, ∑ v, A u v * (-(col (y v) * col (y v))) := by
    unfold f2
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_mul]; ring
  rw [e1, e2, mul_one, one_mul]
  simp only [MM, N0, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  unfold eqI; ring

theorem N0_left (h3 : (3 : K) = 0) (u : Fin p) (y : Fin q → Fin 3) :
    N0 A (pt u 1) y + N0 A (pt u 2) y + N0 A (fun _ => 0) y = 0 := by
  simp only [N0, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => ?_
  linear_combination (2 * A i v * col (y v)) * sum3 h3 u i

theorem N0_right (h3 : (3 : K) = 0) (v : Fin q) (x : Fin p → Fin 3) :
    N0 A x (pt v 1) + N0 A x (pt v 2) + N0 A x (fun _ => 0) = 0 := by
  simp only [N0, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun i _ => ?_
  linear_combination (2 * A u i * col (x u)) * sum3 h3 v i

theorem N0_zl (y : Fin q → Fin 3) : N0 A (fun _ => 0) y = 0 := by simp [N0, col]
theorem N0_zr (x : Fin p → Fin 3) : N0 A x (fun _ => 0) = 0 := by simp [N0, col]

theorem f1_mu (h3 : (3 : K) = 0) (u : Fin p) :
    f1 A (pt u 1) + f1 A (pt u 2) + f1 A (fun _ => 0) = ∑ v, A u v := by
  simp only [f1, ← Finset.sum_add_distrib]
  have : ∀ i : Fin p, (∑ v, A i v) * (1 - col (pt u 1 i) * col (pt u 1 i))
      + (∑ v, A i v) * (1 - col (pt u 2 i) * col (pt u 2 i)) + (∑ v, A i v) * (1 - col (0 : Fin 3) * col (0 : Fin 3))
      = if i = u then ∑ v, A i v else 0 := by
    intro i
    have h := sq3 (K := K) u i
    by_cases hi : i = u
    · rw [ite_eq_left hi] at h ⊢
      linear_combination (-(∑ v, A i v)) * h - (∑ v, A i v) * h3
    · rw [ite_eq_right hi] at h ⊢
      linear_combination (-(∑ v, A i v)) * h + (∑ v, A i v) * h3
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp

theorem f2_mu (h3 : (3 : K) = 0) (v : Fin q) :
    f2 A (pt v 1) + f2 A (pt v 2) + f2 A (fun _ => 0) = ∑ u, A u v := by
  simp only [f2, ← neg_add, ← Finset.sum_add_distrib]
  have : ∀ i : Fin q, (∑ u, A u i) * (col (pt v 1 i) * col (pt v 1 i))
      + (∑ u, A u i) * (col (pt v 2 i) * col (pt v 2 i)) + (∑ u, A u i) * (col (0 : Fin 3) * col (0 : Fin 3))
      = if i = v then -(∑ u, A u i) else 0 := by
    intro i
    have h := sq3 (K := K) v i
    by_cases hi : i = v
    · rw [ite_eq_left hi] at h ⊢
      linear_combination (∑ u, A u i) * h + 2 * (∑ u, A u i) * h3
    · rw [ite_eq_right hi] at h ⊢
      linear_combination (∑ u, A u i) * h
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp

theorem rank_N0 (h3 : (3 : K) = 0) : (N0 A).rank = A.rank := by
  apply le_antisymm
  · have : N0 A = (Matrix.of fun (x : Fin p → Fin 3) (u : Fin p) => (2 * col (x u) : K)) * A *
        (Matrix.of fun (v : Fin q) (y : Fin q → Fin 3) => (col (y v) : K)) := by
      ext x y
      simp only [N0, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => by ring
    rw [this]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have : A = (N0 A).submatrix (fun u => pt u 2) (fun v => pt v 1) := by
      ext u v
      simp only [Matrix.submatrix_apply, N0, Matrix.of_apply]
      rw [Finset.sum_eq_single u, Finset.sum_eq_single v]
      · simp [pt, col]; linear_combination (-(A u v)) * h3
      · intro b _ hb; simp [pt, col, hb]
      · simp
      · intro b _ hb; simp [pt, col, hb]
      · simp
    calc A.rank = ((N0 A).submatrix (fun u => pt u 2) (fun v => pt v 1)).rank := by rw [← this]
      _ ≤ _ := Matrix.rank_submatrix_le _ _ _

theorem f1_zero (hr : ∀ u, ∑ v, A u v = 0) (x : Fin p → Fin 3) : f1 A x = 0 := by simp [f1, hr]
theorem f2_zero (hc : ∀ v, ∑ u, A u v = 0) (y : Fin q → Fin 3) : f2 A y = 0 := by simp [f2, hc]
theorem f2_z0 : f2 A (fun _ => 0) = 0 := by simp [f2, col]

theorem case00 (h3 : (3 : K) = 0) (hr : ∀ u, ∑ v, A u v = 0) (hc : ∀ v, ∑ u, A u v = 0) :
    (MM A).rank = A.rank := by
  have : MM A = N0 A := by ext x y; rw [MM_eq, f1_zero A hr, f2_zero A hc]; ring
  rw [this, rank_N0 A h3]

def N1 : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K := Matrix.of fun x y => N0 A x y + f1 A x * 1

theorem rank_N1 (h3 : (3 : K) = 0) (u : Fin p) (hu : ∑ v, A u v ≠ 0) : (N1 A).rank = A.rank + 1 := by
  rw [← rank_N0 A h3]
  refine step (N0 A) (N1 A) (f1 A) (mu u (∑ v, A u v)) (fun _ => 1) ev0 (fun x y => rfl) ?_ ?_ ?_ ?_
  · rw [dotProduct, sum_mu, f1_mu A h3, div_self hu]
  · intro y; rw [sum_mu _ _ (fun x => N0 A x y), N0_left A h3, zero_div]
  · simp [dotProduct, ev0]
  · intro x
    simp only [mul_comm (N0 A x _)]
    rw [sum_ev0 (fun y => N0 A x y), N0_zr]

theorem case10 (h3 : (3 : K) = 0) (hr : ∃ u, ∑ v, A u v ≠ 0) (hc : ∀ v, ∑ u, A u v = 0) :
    (MM A).rank = A.rank + 1 := by
  obtain ⟨u, hu⟩ := hr
  have : MM A = N1 A := by ext x y; rw [MM_eq, f2_zero A hc, N1, Matrix.of_apply]; ring
  rw [this, rank_N1 A h3 u hu]

theorem case01 (h3 : (3 : K) = 0) (hr : ∀ u, ∑ v, A u v = 0) (hc : ∃ v, ∑ u, A u v ≠ 0) :
    (MM A).rank = A.rank + 1 := by
  obtain ⟨v, hv⟩ := hc
  rw [← rank_N0 A h3]
  refine step (N0 A) (MM A) (fun _ => 1) ev0 (f2 A) (mu v (∑ u, A u v)) ?_ ?_ ?_ ?_ ?_
  · intro x y; rw [MM_eq, f1_zero A hr]; ring
  · simp [dotProduct, ev0]
  · intro y; rw [sum_ev0 (fun x => N0 A x y), N0_zl]
  · rw [dotProduct_comm, dotProduct, sum_mu, f2_mu A h3, div_self hv]
  · intro x
    simp only [mul_comm (N0 A x _)]
    rw [sum_mu _ _ (fun y => N0 A x y), N0_right A h3, zero_div]

theorem case11 (h3 : (3 : K) = 0) (hr : ∃ u, ∑ v, A u v ≠ 0) (hc : ∃ v, ∑ u, A u v ≠ 0) :
    (MM A).rank = A.rank + 2 := by
  obtain ⟨u, hu⟩ := hr
  obtain ⟨v, hv⟩ := hc
  have e : A.rank + 2 = (N1 A).rank + 1 := by rw [rank_N1 A h3 u hu]
  rw [e]
  have hone : (∑ x : Fin p → Fin 3, mu u (∑ v, A u v) x * 1) = 0 := by
    rw [sum_mu _ _ (fun _ => (1 : K))]
    have : (1 : K) + 1 + 1 = 0 := by linear_combination h3
    rw [this, zero_div]
  have hone' : (∑ y : Fin q → Fin 3, mu v (∑ u, A u v) y * 1) = 0 := by
    rw [sum_mu _ _ (fun _ => (1 : K))]
    have : (1 : K) + 1 + 1 = 0 := by linear_combination h3
    rw [this, zero_div]
  have hf1 : (∑ x : Fin p → Fin 3, mu u (∑ v, A u v) x * f1 A x) = 1 := by
    rw [sum_mu, f1_mu A h3, div_self hu]
  have hn : ∀ y, (∑ x : Fin p → Fin 3, mu u (∑ v, A u v) x * N0 A x y) = 0 := by
    intro y; rw [sum_mu _ _ (fun x => N0 A x y), N0_left A h3, zero_div]
  refine step (N1 A) (MM A) (fun _ => 1)
    (fun x => ev0 x - f1 A (fun _ => 0) * mu u (∑ v, A u v) x) (f2 A) (mu v (∑ u, A u v)) ?_ ?_ ?_ ?_ ?_
  · intro x y; rw [MM_eq, N1, Matrix.of_apply]
  · simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hone, sum_ev0 (fun _ => (1 : K)), mul_zero, sub_zero]
  · intro y
    simp only [N1, Matrix.of_apply, mul_one, mul_add, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hn, hf1, sum_ev0 (fun x => N0 A x y), sum_ev0 (f1 A), N0_zl]
    ring
  · rw [dotProduct_comm, dotProduct, sum_mu, f2_mu A h3, div_self hv]
  · intro x
    have hr0 : (∑ y : Fin q → Fin 3, N0 A x y * mu v (∑ u, A u v) y) = 0 := by
      simp only [mul_comm (N0 A x _)]
      rw [sum_mu _ _ (fun y => N0 A x y), N0_right A h3, zero_div]
    have hr1 : (∑ y : Fin q → Fin 3, f1 A x * 1 * mu v (∑ u, A u v) y) = 0 := by
      rw [← Finset.mul_sum]
      simp only [mul_one] at hone'
      rw [hone', mul_zero]
    simp only [N1, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    rw [hr0, hr1, add_zero]

theorem sub_le {kL kR : ℕ} (sL : Fin kL → Fin p → Fin 3) (sR : Fin kR → Fin q → Fin 3) :
    (Matrix.of fun (i : Fin kL) (j : Fin kR) => MM A (sL i) (sR j)).rank ≤ (MM A).rank :=
  Matrix.rank_submatrix_le (MM A) sL sR

theorem part1 (h3 : (3 : K) = 0) (a b : Fin 3) :
    eqI (col a : K) (col b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [eqI, col] <;>
    first | ring1 | linear_combination (-1 : K) * h3

end

end PEqualNP.Outside.L_lib_7363_aux

theorem PEqualNP.Outside.L_lib_7363 : (∀ (K : Type) [Field K], (3 : K) = (0 : K) →
  let col3 (c : Fin 3) : K :=
    if c = (0 : Fin 3) then (0 : K) else if c = (1 : Fin 3) then (1 : K) else (2 : K)
  let eqInd (a b : K) : K :=
    (1 : K) - (a - b) * (a - b)
  (∀ a b : Fin 3, eqInd (col3 a) (col3 b) = if a = b then (1 : K) else (0 : K)) ∧
  (∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q) K),
    let rowSum (u : Fin p) : K :=
      (Finset.univ : Finset (Fin q)).sum (fun v : Fin q => A u v)
    let colSum (v : Fin q) : K :=
      (Finset.univ : Finset (Fin p)).sum (fun u : Fin p => A u v)
    let M : Matrix (Fin p → Fin 3) (Fin q → Fin 3) K :=
      Matrix.of (fun (x : Fin p → Fin 3) (y : Fin q → Fin 3) =>
        (Finset.univ : Finset (Fin p)).sum (fun u : Fin p =>
          (Finset.univ : Finset (Fin q)).sum (fun v : Fin q =>
            A u v * eqInd (col3 (x u)) (col3 (y v)))))
    ((∀ u : Fin p, rowSum u = (0 : K)) → (∀ v : Fin q, colSum v = (0 : K)) →
      Matrix.rank M = Matrix.rank A) ∧
    ((∃ u : Fin p, rowSum u ≠ (0 : K)) → (∀ v : Fin q, colSum v = (0 : K)) →
      Matrix.rank M = Matrix.rank A + 1) ∧
    ((∀ u : Fin p, rowSum u = (0 : K)) → (∃ v : Fin q, colSum v ≠ (0 : K)) →
      Matrix.rank M = Matrix.rank A + 1) ∧
    ((∃ u : Fin p, rowSum u ≠ (0 : K)) → (∃ v : Fin q, colSum v ≠ (0 : K)) →
      Matrix.rank M = Matrix.rank A + 2) ∧
    (∀ (kL kR : ℕ) (sL : Fin kL → Fin p → Fin 3) (sR : Fin kR → Fin q → Fin 3),
      let Msub : Matrix (Fin kL) (Fin kR) K :=
        Matrix.of (fun (i : Fin kL) (j : Fin kR) => M (sL i) (sR j))
      Matrix.rank Msub ≤ Matrix.rank M))) := by
  intro K _ h3
  exact ⟨fun a b => PEqualNP.Outside.L_lib_7363_aux.part1 h3 a b, fun p q A =>
    ⟨PEqualNP.Outside.L_lib_7363_aux.case00 A h3, PEqualNP.Outside.L_lib_7363_aux.case10 A h3, PEqualNP.Outside.L_lib_7363_aux.case01 A h3,
      PEqualNP.Outside.L_lib_7363_aux.case11 A h3, fun kL kR sL sR => PEqualNP.Outside.L_lib_7363_aux.sub_le A sL sR⟩⟩
