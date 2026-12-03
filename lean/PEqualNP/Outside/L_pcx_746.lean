import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_746_aux

abbrev Label := Fin 16
abbrev Site := Fin 6

def signBit (a : Label) (j : ℕ) : ℤ := if a.val.testBit j then -1 else 1

def evenSign (a : Label) : Site → ℤ :=
  ![1,signBit a 0,signBit a 1,signBit a 2,signBit a 3,
    signBit a 0 * signBit a 1 * signBit a 2 * signBit a 3]

def oddSign (a : Label) (i : Site) : ℤ := if i = 5 then -evenSign a i else evenSign a i

variable {I : Type*} [DecidableEq I]

def Formula (r : ℕ) (T : Finset I) (a : I → Fin r → Label) (c : I → ℚ) : Prop :=
  ∀ v : Fin r → Site, ∑ i ∈ T, c i * ∏ j, (oddSign (a i j) (v j) : ℚ) = 1

abbrev Pos := Fin 3
abbrev Signing := Pos → Pos → Bool
abbrev Board := Matrix Pos Pos ℚ

def patterns : Site → Equiv.Perm Pos := ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
  Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]

theorem patterns_bij : Function.Bijective patterns := by
  constructor
  · decide +kernel
  · have hi : Function.Injective patterns := by decide +kernel
    apply (Fintype.bijective_iff_injective_and_card patterns).2 (And.intro hi ?_) |>.2
    simp [Fintype.card_perm,Nat.factorial]

def parity : Site → ℤ := ![1,-1,-1,-1,1,1]

theorem pattern_sign (i : Site) : (Equiv.Perm.sign (patterns i) : ℤ) = parity i := by
  fin_cases i <;> norm_num [patterns,parity,Equiv.Perm.sign_swap]

def bitSign (b : Bool) : ℤ := if b then -1 else 1

def raw (s : Signing) (i : Site) : ℤ :=
  parity i * ∏ j, bitSign (s (patterns i j) j)

def monomial (W : Board) (i : Site) : ℚ := ∏ j, W (patterns i j) j

def signed (s : Signing) (W : Board) : Board := fun i j => bitSign (s i j) * W i j

theorem permanent_expand (W : Board) : W.permanent = ∑ i, monomial W i := by
  let eqv := Equiv.ofBijective patterns patterns_bij
  exact (eqv.sum_comp (fun p : Equiv.Perm Pos => ∏ j, W (p j) j)).symm

theorem determinant_expand (s : Signing) (W : Board) :
    (signed s W).det = ∑ i, (raw s i : ℚ) * monomial W i := by
  rw [Matrix.det_apply']
  let eqv := Equiv.ofBijective patterns patterns_bij
  rw [← eqv.sum_comp (fun p : Equiv.Perm Pos =>
    ((Equiv.Perm.sign p : ℤ) : ℚ) * ∏ j, signed s W (p j) j)]
  apply Finset.sum_congr rfl
  intro i _
  change ((Equiv.Perm.sign (patterns i) : ℤ) : ℚ) * _ = _
  simp [pattern_sign, signed, raw, monomial, Finset.prod_mul_distrib, mul_assoc,eqv]

def Recovers {I : Type*} (r : ℕ) (T : Finset I) (s : I → Fin r → Signing) (c : I → ℚ) : Prop :=
  ∀ W : Fin r → Board, ∑ i ∈ T, c i * ∏ j, (signed (s i j) (W j)).det = ∏ j, (W j).permanent

theorem lift_formula {I : Type*} {r : ℕ} {T : Finset I} {a : I → Fin r → Label} {c : I → ℚ}
    (makes : Label → Signing) (hm : ∀ b j, raw (makes b) j = oddSign b j)
    (h : Formula r T a c) : Recovers r T (fun i j => makes (a i j)) c := by
  classical
  intro W
  simp only [determinant_expand,permanent_expand,hm,Fintype.prod_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.prod_mul_distrib,← mul_assoc]
  rw [← Finset.sum_mul,h,one_mul]

def makeSigning (a : Label) (i j : Pos) : Bool :=
  let m : Label → ℕ := ![491, 489, 485, 487, 500, 502, 506, 504, 481, 483, 495, 493, 510, 508, 496, 498]
  (m a).testBit (3*i.val+j.val)

theorem makes_odd : ∀ a j, raw (makeSigning a) j = oddSign a j := by decide +kernel

def terms : Fin 46 → ℤ × (Fin 3 → Label) := ![
  (-1, ![0, 0, 14]),
  (1, ![0, 8, 8]),
  (1, ![0, 4, 4]),
  (1, ![0, 2, 2]),
  (-1, ![0, 14, 0]),
  (-1, ![0, 14, 14]),
  (1, ![0, 1, 1]),
  (1, ![0, 15, 15]),
  (1, ![8, 0, 8]),
  (1, ![8, 8, 0]),
  (1, ![8, 4, 2]),
  (1, ![8, 2, 4]),
  (1, ![4, 0, 4]),
  (1, ![4, 8, 2]),
  (1, ![4, 4, 0]),
  (1, ![4, 2, 8]),
  (1, ![2, 0, 2]),
  (1, ![2, 8, 4]),
  (1, ![2, 4, 8]),
  (1, ![2, 2, 0]),
  (-1, ![14, 0, 0]),
  (-1, ![14, 0, 14]),
  (-1, ![14, 14, 0]),
  (-1, ![14, 14, 14]),
  (-1, ![14, 1, 15]),
  (-1, ![14, 15, 1]),
  (1, ![1, 0, 1]),
  (-1, ![1, 14, 15]),
  (1, ![1, 1, 0]),
  (-1, ![1, 1, 15]),
  (-1, ![1, 15, 14]),
  (-1, ![1, 15, 1]),
  (1, ![1, 15, 15]),
  (-1, ![9, 9, 9]),
  (-1, ![5, 5, 5]),
  (1, ![13, 13, 13]),
  (-1, ![3, 3, 3]),
  (1, ![11, 11, 11]),
  (1, ![7, 7, 7]),
  (1, ![15, 0, 15]),
  (-1, ![15, 14, 1]),
  (-1, ![15, 1, 14]),
  (-1, ![15, 1, 1]),
  (1, ![15, 1, 15]),
  (1, ![15, 15, 0]),
  (1, ![15, 15, 1])]

set_option maxHeartbeats 1000000 in
theorem certificate : ∀ i j k : Site,
    ∑ t, (terms t).1 * oddSign ((terms t).2 0) i * oddSign ((terms t).2 1) j *
      oddSign ((terms t).2 2) k = 8 := by decide +kernel

theorem formula46 : Formula 3 Finset.univ (fun t => (terms t).2)
    (fun t => (terms t).1 / (8 : ℚ)) := by
  intro v
  have h : ∑ t, ((terms t).1 : ℚ) * oddSign ((terms t).2 0) (v 0) *
      oddSign ((terms t).2 1) (v 1) * oddSign ((terms t).2 2) (v 2) = 8 := by
    exact_mod_cast certificate (v 0) (v 1) (v 2)
  simp only [Fin.prod_univ_three]
  calc
    _ = (∑ t, ((terms t).1 : ℚ) * oddSign ((terms t).2 0) (v 0) *
        oddSign ((terms t).2 1) (v 1) * oddSign ((terms t).2 2) (v 2)) / 8 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = 1 := by rw [h]; norm_num

end PEqualNP.Outside.L_pcx_746_aux

open PEqualNP.Outside.L_pcx_746_aux

set_option maxHeartbeats 1500000 in
theorem PEqualNP.Outside.L_pcx_746 :
  (let I := Fin 3
  let E := I × I
  let unsigned : (E → ℚ) → Matrix I I ℚ := fun w i j => w (i, j)
  let signed : Finset E → (E → ℚ) → Matrix I I ℚ := fun m w i j =>
    if (i, j) ∈ m then -(w (i, j)) else w (i, j)
  let exactFormula := fun (k : ℕ) (mask : Fin k → Fin 3 → Finset E) (coeff : Fin k → ℚ) =>
    ∀ w : Fin 3 → E → ℚ,
      (Finset.univ : Finset (Fin 3)).prod (fun b => (unsigned (w b)).permanent) =
        (Finset.univ : Finset (Fin k)).sum (fun a => coeff a *
          (Finset.univ : Finset (Fin 3)).prod (fun b => (signed (mask a b) (w b)).det))
  ∃ (mask : Fin 46 → Fin 3 → Finset E) (coeff : Fin 46 → ℚ),
    exactFormula 46 mask coeff) := by
  classical
  dsimp only
  let masks (a : Fin 46) (b : Fin 3) : Finset (Pos × Pos) :=
    Finset.univ.filter fun e => makeSigning ((terms a).2 b) e.1 e.2
  refine ⟨masks, fun a => (terms a).1 / (8 : ℚ), ?_⟩
  intro w
  have recover := lift_formula makeSigning makes_odd formula46
  have hf := recover (fun b i j => w b (i,j))
  have masks_eq (a : Fin 46) (b : Fin 3) :
      signed (makeSigning ((terms a).2 b)) (fun i j => w b (i,j)) =
        (fun i j => if (i,j) ∈ masks a b then -(w b (i,j)) else w b (i,j)) := by
    ext i j
    cases e : makeSigning ((terms a).2 b) i j <;>
      simp [signed, bitSign, masks, e]
  simpa only [masks_eq] using hf.symm
