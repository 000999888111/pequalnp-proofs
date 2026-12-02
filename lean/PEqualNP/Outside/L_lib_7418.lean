import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7418_aux

open Equiv in
theorem univ_perm3 : (Finset.univ : Finset (Perm (Fin 3))) =
    {1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 0 2, swap 0 2 * swap 0 1} := by decide

theorem perm3 (M : Matrix (Fin 3) (Fin 3) ℚ) : M.permanent =
    M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2
    + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  rw [Matrix.permanent, univ_perm3]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Fin.prod_univ_three, Equiv.swap_apply_def, Equiv.Perm.mul_apply]
  ring

def pm : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

def sg : Fin 6 → ℤ := ![1, -1, -1, 1, 1, -1]

def wk (k : Fin 6) : Fin 3 × Fin 3 → ℚ := fun p => if p.2 = pm k p.1 then 1 else 0

def matq (w : Fin 3 × Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ := fun i j => w (i, j)

def sgnd (M : Finset (Fin 3 × Fin 3)) (w : Fin 3 × Fin 3 → ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i j => if (i, j) ∈ M then -(w (i, j)) else w (i, j)

theorem matq_apply (w : Fin 3 × Fin 3 → ℚ) (i j : Fin 3) : matq w i j = w (i, j) := rfl

theorem sgnd_apply (M : Finset (Fin 3 × Fin 3)) (w : Fin 3 × Fin 3 → ℚ) (i j : Fin 3) :
    sgnd M w i j = if (i, j) ∈ M then -(w (i, j)) else w (i, j) := rfl

def fl (b : Bool) : ℤ := if b then -1 else 1

def vecB (b : Fin 3 → Fin 3 → Bool) (k : Fin 6) : ℤ :=
  sg k * (fl (b 0 (pm k 0)) * fl (b 1 (pm k 1)) * fl (b 2 (pm k 2)))

def bits (M : Finset (Fin 3 × Fin 3)) : Fin 3 → Fin 3 → Bool := fun i j => decide ((i, j) ∈ M)

theorem perm_wk (k : Fin 6) : (matq (wk k)).permanent = 1 := by
  rw [perm3]
  fin_cases k <;> simp [matq, wk, pm]

theorem det_wk (M : Finset (Fin 3 × Fin 3)) (k : Fin 6) :
    (sgnd M (wk k)).det = (vecB (bits M) k : ℚ) := by
  rw [Matrix.det_fin_three]
  fin_cases k <;> simp [sgnd, wk, vecB, bits, pm, sg, fl] <;> split_ifs <;> norm_num

def dotL (t u : Fin 6 → ℤ) : ℤ :=
  t 0 * u 0 + t 1 * u 1 + t 2 * u 2 + t 3 * u 3 + t 4 * u 4 + t 5 * u 5

def sumL (t : Fin 6 → ℤ) : ℤ := t 0 + t 1 + t 2 + t 3 + t 4 + t 5

def V32 : List (Fin 6 → ℤ) :=
  [![1, -1, -1, -1, -1, -1], ![1, -1, -1, -1, 1, 1], ![1, -1, -1, 1, -1, 1],
   ![1, -1, -1, 1, 1, -1], ![1, -1, 1, -1, -1, 1], ![1, -1, 1, -1, 1, -1],
   ![1, -1, 1, 1, -1, -1], ![1, -1, 1, 1, 1, 1], ![1, 1, -1, -1, -1, 1],
   ![1, 1, -1, -1, 1, -1], ![1, 1, -1, 1, -1, -1], ![1, 1, -1, 1, 1, 1],
   ![1, 1, 1, -1, -1, -1], ![1, 1, 1, -1, 1, 1], ![1, 1, 1, 1, -1, 1],
   ![1, 1, 1, 1, 1, -1],
   ![-1, 1, 1, 1, 1, 1], ![-1, 1, 1, 1, -1, -1], ![-1, 1, 1, -1, 1, -1],
   ![-1, 1, 1, -1, -1, 1], ![-1, 1, -1, 1, 1, -1], ![-1, 1, -1, 1, -1, 1],
   ![-1, 1, -1, -1, 1, 1], ![-1, 1, -1, -1, -1, -1], ![-1, -1, 1, 1, 1, -1],
   ![-1, -1, 1, 1, -1, 1], ![-1, -1, 1, -1, 1, 1], ![-1, -1, 1, -1, -1, -1],
   ![-1, -1, -1, 1, 1, 1], ![-1, -1, -1, 1, -1, -1], ![-1, -1, -1, -1, 1, -1],
   ![-1, -1, -1, -1, -1, 1]]

def TT : List (Fin 6 → ℤ) :=
  [![-1, -1, -1, -1, -1, -1], ![-1, -1, -1, -1, 1, 1], ![-1, -1, 1, 1, -1, -1],
   ![-1, -1, 1, 1, 1, 1], ![-1, -1, -1, 1, -1, 1], ![-1, 1, -1, -1, -1, 1],
   ![-1, 1, -1, 1, -1, -1], ![-1, -1, 1, -1, 1, -1], ![-1, 1, -1, -1, 1, -1],
   ![-1, -1, -1, 1, 1, -1], ![-1, 1, 1, -1, 1, 1], ![-1, -1, 1, -1, -1, 1],
   ![-1, 1, 1, 1, -1, 1]]

theorem vecB_mem_b : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 : Bool,
    V32.any (fun v => decide (∀ k, vecB (fun i j => ![![a0, a1, a2], ![a3, a4, a5], ![a6, a7, a8]] i j) k
      = v k)) = true := by
  decide +kernel

theorem vecB_mem (b : Fin 3 → Fin 3 → Bool) : ∃ v ∈ V32, vecB b = v := by
  have hb : b = (fun i j => ![![b 0 0, b 0 1, b 0 2], ![b 1 0, b 1 1, b 1 2], ![b 2 0, b 2 1, b 2 2]] i j) := by
    funext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := vecB_mem_b (b 0 0) (b 0 1) (b 0 2) (b 1 0) (b 1 1) (b 1 2) (b 2 0) (b 2 1) (b 2 2)
  rw [← hb, List.any_eq_true] at h
  obtain ⟨v, hv, he⟩ := h
  exact ⟨v, hv, funext (of_decide_eq_true he)⟩

theorem core_b : V32.all (fun v0 => V32.all fun v1 => V32.all fun v2 => TT.any fun t =>
    dotL t v0 == 0 && dotL t v1 == 0 && dotL t v2 == 0 && sumL t != 0) = true := by
  decide +kernel

theorem core (v0 v1 v2 : Fin 6 → ℤ) (h0 : v0 ∈ V32) (h1 : v1 ∈ V32) (h2 : v2 ∈ V32) :
    ∃ t : Fin 6 → ℤ, dotL t v0 = 0 ∧ dotL t v1 = 0 ∧ dotL t v2 = 0 ∧ sumL t ≠ 0 := by
  have g1 := List.all_eq_true.mp core_b v0 h0
  have g2 := List.all_eq_true.mp g1 v1 h1
  have g3 := List.all_eq_true.mp g2 v2 h2
  obtain ⟨t, -, ht⟩ := List.any_eq_true.mp g3
  refine ⟨t, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at ht
  tauto

end PEqualNP.Outside.L_lib_7418_aux

open PEqualNP.Outside.L_lib_7418_aux in
theorem PEqualNP.Outside.L_lib_7418 : (let I := Fin 3
let E := I × I
let mat : (E → ℚ) → Matrix I I ℚ := fun w i j => w (i, j)
let signed : Finset E → (E → ℚ) → Matrix I I ℚ := fun M w i j =>
  if (i, j) ∈ M then -(w (i, j)) else w (i, j)
(∃ (mask : Fin 4 → Finset E) (minus : Fin 4 → Bool), ∀ w : E → ℚ,
  (2 : ℚ) * (mat w).permanent =
    (Finset.univ : Finset (Fin 4)).sum (fun a =>
      (if minus a then (-1 : ℚ) else 1) * (signed (mask a) w).det)) ∧
¬ (∃ (mask : Fin 3 → Finset E) (coeff : Fin 3 → ℚ), ∀ w : E → ℚ,
  (mat w).permanent =
    (Finset.univ : Finset (Fin 3)).sum (fun a => coeff a * (signed (mask a) w).det))) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · refine ⟨![{(0, 1), (1, 0)}, {(0, 0), (0, 1), (1, 0)}, {(0, 1), (1, 0), (1, 1)},
      {(0, 0), (0, 1), (1, 0), (1, 1)}], ![true, true, true, false], ?_⟩
    intro w
    change (2 : ℚ) * (matq w).permanent = ∑ a, (if ![true, true, true, false] a = true then (-1 : ℚ) else 1) *
      (sgnd (![{(0, 1), (1, 0)}, {(0, 0), (0, 1), (1, 0)}, {(0, 1), (1, 0), (1, 1)},
        {(0, 0), (0, 1), (1, 0), (1, 1)}] a) w).det
    rw [perm3, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, matq_apply, sgnd_apply]
    simp
    ring
  · rintro ⟨mask, coeff, h⟩
    have eq : ∀ k : Fin 6,
        coeff 0 * (vecB (bits (mask 0)) k : ℚ) + coeff 1 * (vecB (bits (mask 1)) k : ℚ)
          + coeff 2 * (vecB (bits (mask 2)) k : ℚ) = 1 := by
      intro k
      have hk := h (wk k)
      change (matq (wk k)).permanent =
        (Finset.univ : Finset (Fin 3)).sum (fun a => coeff a * (sgnd (mask a) (wk k)).det) at hk
      rw [perm_wk, Fin.sum_univ_three, det_wk, det_wk, det_wk] at hk
      linarith
    obtain ⟨v0, hv0, e0⟩ := vecB_mem (bits (mask 0))
    obtain ⟨v1, hv1, e1⟩ := vecB_mem (bits (mask 1))
    obtain ⟨v2, hv2, e2⟩ := vecB_mem (bits (mask 2))
    obtain ⟨t, o0, o1, o2, hs⟩ := core v0 v1 v2 hv0 hv1 hv2
    rw [← e0] at o0
    rw [← e1] at o1
    rw [← e2] at o2
    apply hs
    have q0 : ((dotL t (vecB (bits (mask 0))) : ℤ) : ℚ) = 0 := by rw [o0]; simp
    have q1 : ((dotL t (vecB (bits (mask 1))) : ℤ) : ℚ) = 0 := by rw [o1]; simp
    have q2 : ((dotL t (vecB (bits (mask 2))) : ℤ) : ℚ) = 0 := by rw [o2]; simp
    have : ((sumL t : ℤ) : ℚ) = 0 := by
      simp only [dotL, sumL, Int.cast_add, Int.cast_mul] at q0 q1 q2 ⊢
      linear_combination coeff 0 * q0 + coeff 1 * q1 + coeff 2 * q2
        - (t 0 : ℚ) * eq 0 - (t 1 : ℚ) * eq 1 - (t 2 : ℚ) * eq 2
        - (t 3 : ℚ) * eq 3 - (t 4 : ℚ) * eq 4 - (t 5 : ℚ) * eq 5
    exact_mod_cast this
