import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_514_aux

abbrev V := Fin 6

def zPow (n : Nat) : Int × Int :=
  match n % 6 with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 1)
  | 3 => (-1, 0)
  | 4 => (0, -1)
  | _ => (1, -1)

def addPair (p q : Int × Int) : Int × Int :=
  (p.1 + q.1, p.2 + q.2)

def addPair3 (a b c : Int × Int) : Int × Int :=
  addPair a (addPair b c)

def mulZ (ab : Int × Int) (n : Nat) : Int × Int :=
  let cd := zPow n
  (ab.1 * cd.1 - ab.2 * cd.2, ab.1 * cd.2 + ab.2 * cd.1 + ab.2 * cd.2)

def goodEis (p : Int × Int) : Bool :=
  decide (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ 1) ||
    (p == (2, 0)) || (p == (1, 1)) || (p == (2, -1))

def maskSum2 (k0 k1 mP : Nat) (b01 b10 : Bool) : Int × Int :=
  mulZ
    (addPair
      (addPair (zPow 0) (zPow (k0 + k1)))
      (addPair (if b01 then zPow k0 else (0, 0)) (if b10 then zPow k1 else (0, 0))))
    mP

def maskSum3 (b1 b2 b3 b4 b5 b6 : Bool) : Int × Int :=
  addPair
    (addPair (zPow 0) (zPow 6))
    (addPair3
      (addPair (if b1 then zPow 2 else (0, 0)) (if b2 then zPow 2 else (0, 0)))
      (addPair (if b4 then zPow 2 else (0, 0)) (if b3 then zPow 4 else (0, 0)))
      (addPair (if b5 then zPow 4 else (0, 0)) (if b6 then zPow 4 else (0, 0))))

def maskValid3 (b1 b2 b3 b4 b5 b6 : Bool) : Bool :=
  (!(b1 && b2) || b3) && (!(b1 && b4) || b5) && (!(b2 && b4) || b6) &&
  (!(b3 && b5) || b1) && (!(b3 && b6) || b2) && (!(b5 && b6) || b4)

theorem check_r0 : ∀ mP : Fin 7, goodEis (zPow mP.val) = true := by
  decide

theorem check_r1 : ∀ k0 mP : Fin 7,
    2 ≤ k0.val → mP.val + k0.val ≤ 6 →
      goodEis (mulZ (addPair (zPow 0) (zPow k0.val)) mP.val) = true := by
  decide

theorem check_r2 : ∀ k0 k1 : Fin 5, ∀ mP : Fin 3, ∀ b01 b10 : Bool,
    2 ≤ k0.val → 2 ≤ k1.val → mP.val + k0.val + k1.val ≤ 6 →
      goodEis (maskSum2 k0.val k1.val mP.val b01 b10) = true := by
  decide

theorem check_r3 : ∀ b1 b2 b3 b4 b5 b6 : Bool,
    maskValid3 b1 b2 b3 b4 b5 b6 = true →
      goodEis (maskSum3 b1 b2 b3 b4 b5 b6) = true := by
  decide

theorem finset1_cases : ∀ U : Finset (Fin 1), U = ∅ ∨ U = Finset.univ := by
  decide

theorem finset2_cases : ∀ U : Finset (Fin 2),
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = Finset.univ := by
  decide

theorem finset3_cases : ∀ U : Finset (Fin 3),
    U = ∅ ∨ U = {0} ∨ U = {1} ∨ U = {2} ∨
      U = {0, 1} ∨ U = {0, 2} ∨ U = {1, 2} ∨ U = Finset.univ := by
  decide

noncomputable def zC : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma zC_sq : zC ^ 2 = zC - 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [zC, pow_two]
    linarith
  · simp [zC, pow_two]
    ring

lemma zC_cube : zC ^ 3 = -1 := by
  calc
    zC ^ 3 = zC * zC ^ 2 := by ring
    _ = zC * (zC - 1) := by rw [zC_sq]
    _ = zC ^ 2 - zC := by ring
    _ = (zC - 1) - zC := by rw [zC_sq]
    _ = -1 := by ring

lemma zC_six : zC ^ 6 = 1 := by
  calc
    zC ^ 6 = (zC ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [zC_cube]
    _ = 1 := by ring

lemma zC_norm : ‖zC‖ = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : ‖zC‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [zC, Complex.normSq]
    linarith
  nlinarith [norm_nonneg zC]

noncomputable def evalEis (p : Int × Int) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * zC

lemma evalEis_zPow (n : Nat) : evalEis (zPow n) = zC ^ n := by
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  have hpow : zC ^ n = zC ^ (n % 6) := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, zC_six, one_pow, one_mul]
  rw [hpow]
  have hm : n % 6 < 6 := Nat.mod_lt n (by omega)
  unfold zPow evalEis
  interval_cases h : n % 6
  · simp
  · simp
  · simp [zC_sq]; ring
  · simp [zC_cube]
  · simp [show zC ^ 4 = zC * zC ^ 3 by ring, zC_cube]
  · simp [show zC ^ 5 = zC ^ 2 * zC ^ 3 by ring, zC_cube, zC_sq]; ring

lemma evalEis_addPair (p q : Int × Int) :
    evalEis (addPair p q) = evalEis p + evalEis q := by
  simp [evalEis, addPair]
  ring

lemma evalEis_addPair3 (a b c : Int × Int) :
    evalEis (addPair3 a b c) = evalEis a + evalEis b + evalEis c := by
  simp [addPair3, evalEis_addPair]
  ring

lemma evalEis_mulZ (p : Int × Int) (n : Nat) :
    evalEis (mulZ p n) = evalEis p * zC ^ n := by
  rw [← evalEis_zPow n]
  simp only [mulZ, evalEis]
  push_cast
  have h2 : zC ^ 2 = zC - 1 := zC_sq
  calc
    (p.1 : ℂ) * (zPow n).1 - (p.2 : ℂ) * (zPow n).2 +
        ((p.1 : ℂ) * (zPow n).2 + (p.2 : ℂ) * (zPow n).1 + (p.2 : ℂ) * (zPow n).2) * zC
      = (p.1 : ℂ) * (zPow n).1 + (p.1 : ℂ) * (zPow n).2 * zC +
          (p.2 : ℂ) * (zPow n).1 * zC + (p.2 : ℂ) * (zPow n).2 * (zC - 1) := by ring
    _ = ((p.1 : ℂ) + (p.2 : ℂ) * zC) * ((zPow n).1 + (zPow n).2 * zC) := by
          rw [← h2]; ring

lemma goodEis_spec (p : Int × Int) (hp : goodEis p = true) :
    ‖evalEis p‖ ≤ 1 ∨ p = (2, 0) ∨ p = (1, 1) ∨ p = (2, -1) := by
  simp only [goodEis, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  rcases hp with ((hnorm | h20) | h11) | h2m1
  · left
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hre : (evalEis p).re = (p.1 : ℝ) + (p.2 : ℝ) / 2 := by
      simp [evalEis, zC]; ring
    have him : (evalEis p).im = (p.2 : ℝ) * Real.sqrt 3 / 2 := by
      simp [evalEis, zC]; ring
    have hns : Complex.normSq (evalEis p) = ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : Int) : ℝ) := by
      rw [Complex.normSq_apply, hre, him]
      push_cast
      linear_combination (p.2 : ℝ) ^ 2 / 4 * h3
    have hle : ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : Int) : ℝ) ≤ (1 : ℝ) := by exact_mod_cast hnorm
    have hsq : ‖evalEis p‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, hns]
      exact hle
    nlinarith [norm_nonneg (evalEis p)]
  · right; left; exact h20
  · right; right; left; exact h11
  · right; right; right; exact h2m1

lemma evalEis_im_le_one (p : Int × Int) (hp : goodEis p = true) :
    (evalEis p).im ≤ 1 := by
  rcases goodEis_spec p hp with h | rfl | rfl | rfl
  · exact le_trans (le_abs_self _) (le_trans (Complex.abs_im_le_norm _) h)
  · simp [evalEis, zC]
  · simp [evalEis, zC]
    have hs : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    linarith
  · simp [evalEis, zC]
    have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    linarith

lemma cos_le_half_of_mem_Icc {x : ℝ} (h1 : Real.pi / 3 ≤ x) (h2 : x ≤ 5 * Real.pi / 3) :
    Real.cos x ≤ 1 / 2 := by
  by_cases hx : x ≤ Real.pi
  · have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hx⟩ h1
    simpa [Real.cos_pi_div_three] using hle
  · have hx' : Real.pi ≤ x := le_of_not_ge hx
    rw [← Real.cos_two_pi_sub]
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (show Real.pi / 3 ≤ 2 * Real.pi - x by linarith)
    simpa [Real.cos_pi_div_three] using hle

lemma evalEis_rot_re_le_one (p : Int × Int) (hp : goodEis p = true)
    (Φ : ℝ) (h1 : Real.pi / 2 ≤ Φ) (h2 : Φ ≤ 3 * Real.pi / 2) :
    ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * evalEis p).re ≤ 1 := by
  rcases goodEis_spec p hp with h | rfl | rfl | rfl
  · have hnorm_u : ‖(⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ)‖ = 1 := by
      have hsq : ‖(⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq]
        nlinarith [Real.cos_sq_add_sin_sq Φ]
      nlinarith [norm_nonneg (⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ)]
    have hle : ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * evalEis p).re ≤
        ‖(⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * evalEis p‖ :=
      le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
    rw [norm_mul, hnorm_u, one_mul] at hle
    exact le_trans hle h
  · have hcos : Real.cos Φ ≤ 0 := by
      by_cases hx : Φ ≤ Real.pi
      · have hle := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hx⟩ h1
        simpa [Real.cos_pi_div_two] using hle
      · have hx' : Real.pi ≤ Φ := le_of_not_ge hx
        rw [← Real.cos_two_pi_sub]
        have hle := Real.strictAntiOn_cos.antitoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (show Real.pi / 2 ≤ 2 * Real.pi - Φ by linarith)
        simpa [Real.cos_pi_div_two] using hle
    simp [evalEis]
    linarith
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hre : ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * evalEis (1, 1)).re =
        Real.sqrt 3 * Real.cos (Φ - Real.pi / 6) := by
      simp [evalEis, zC, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
      ring_nf
      rw [h3]
      ring
    rw [hre]
    have hcos := cos_le_half_of_mem_Icc (x := Φ - Real.pi / 6) (by linarith) (by linarith)
    have hs : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  · have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hre : ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * evalEis (2, -1)).re =
        Real.sqrt 3 * Real.cos (Φ + Real.pi / 6) := by
      simp [evalEis, zC, Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
      ring_nf
      rw [h3]
      ring
    rw [hre]
    have hcos := cos_le_half_of_mem_Icc (x := Φ + Real.pi / 6) (by linarith) (by linarith)
    have hs : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]

section ClassicalPart

open Classical

noncomputable def Pof (A : V → Finset V) : Finset (V × V) :=
  Finset.univ.filter (fun e : V × V => e.1 ∈ A e.2)

def legalP (X : Finset (V × V)) : Prop :=
  ∃ σ : Equiv.Perm V, ∀ i j, (i, j) ∈ X ↔ σ i = j

noncomputable def joinP (P X Y : Finset (V × V)) : Finset (V × V) :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

noncomputable def meetP (P X Y : Finset (V × V)) : Finset (V × V) :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

noncomputable def cellCostAux (A : V → Finset V) : Nat :=
  let P := Pof A
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset (V × V)),
    (∀ X, legalP X → ∃! i, X ∈ F i) ∧
    ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legalP X) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, joinP P X Y ∈ F i ∧ meetP P X Y ∈ F i}

noncomputable def graphP (σ : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.filter (fun e : V × V => σ e.1 = e.2)

lemma mem_graphP (σ : Equiv.Perm V) (i j : V) : (i, j) ∈ graphP σ ↔ σ i = j := by
  simp [graphP]

lemma legalP_graphP (σ : Equiv.Perm V) : legalP (graphP σ) :=
  ⟨σ, mem_graphP σ⟩

lemma graphP_inj : Function.Injective graphP := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have : (i, σ i) ∈ graphP τ := by
    rw [← h, mem_graphP]
  exact ((mem_graphP τ i (σ i)).1 this).symm

lemma eq_graphP_of_legalP {X : Finset (V × V)} (h : legalP X) :
    ∃ σ : Equiv.Perm V, X = graphP σ := by
  rcases h with ⟨σ, hσ⟩
  refine ⟨σ, ?_⟩
  ext ⟨i, j⟩
  rw [hσ, mem_graphP]

lemma joinP_inter (P X Y : Finset (V × V)) :
    joinP P X Y ∩ P = (X ∩ P) ∪ (Y ∩ P) := by
  ext e
  simp [joinP]
  tauto

lemma joinP_sdiff (P X Y : Finset (V × V)) :
    joinP P X Y \ P = (X \ P) ∩ (Y \ P) := by
  ext e
  simp [joinP]
  tauto

lemma meetP_inter (P X Y : Finset (V × V)) :
    meetP P X Y ∩ P = (X ∩ P) ∩ (Y ∩ P) := by
  ext e
  simp [meetP]
  tauto

lemma meetP_sdiff (P X Y : Finset (V × V)) :
    meetP P X Y \ P = (X \ P) ∪ (Y \ P) := by
  ext e
  simp [meetP]
  tauto

lemma cellCostAux_mem (A : V → Finset V) :
    cellCostAux A ∈ {k : Nat | ∃ F : Fin k → Finset (Finset (V × V)),
      (∀ X, legalP X → ∃! i, X ∈ F i) ∧
      ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legalP X) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i, joinP (Pof A) X Y ∈ F i ∧ meetP (Pof A) X Y ∈ F i} := by
  apply Nat.sInf_mem
  refine ⟨Fintype.card (Equiv.Perm V), ?_⟩
  let e := Fintype.equivFin (Equiv.Perm V)
  refine ⟨fun i => {graphP (e.symm i)}, ?_, ?_⟩
  · intro X hX
    rcases eq_graphP_of_legalP hX with ⟨σ, rfl⟩
    refine ⟨e σ, by simp, ?_⟩
    intro j hj
    simp only [Finset.mem_singleton] at hj
    have hsig : σ = e.symm j := graphP_inj hj
    exact (e.symm_apply_eq.1 hsig.symm)
  · intro i
    refine ⟨⟨graphP (e.symm i), Finset.mem_singleton_self _⟩, ?_, ?_⟩
    · intro X hX
      rw [Finset.mem_singleton.1 hX]
      exact legalP_graphP _
    · intro X hX Y hY
      rw [Finset.mem_singleton.1 hX, Finset.mem_singleton.1 hY]
      have hj : joinP (Pof A) (graphP (e.symm i)) (graphP (e.symm i)) = graphP (e.symm i) := by
        ext x; simp [joinP]
      have hm : meetP (Pof A) (graphP (e.symm i)) (graphP (e.symm i)) = graphP (e.symm i) := by
        ext x; simp [meetP]
      rw [hj, hm]
      exact ⟨Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩

lemma piece_hit_le_one (P : Finset (V × V)) (S : Finset (Finset (V × V)))
    (hLeg : ∀ X ∈ S, legalP X)
    (hCl : ∀ X ∈ S, ∀ Y ∈ S, joinP P X Y ∈ S ∧ meetP P X Y ∈ S) :
    (S.filter (fun X => (X ∩ P).card ≤ 1)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro X hXf Y hYf
  rw [Finset.mem_filter] at hXf hYf
  by_contra hne
  rcases eq_graphP_of_legalP (hLeg X hXf.1) with ⟨σ, rfl⟩
  rcases eq_graphP_of_legalP (hLeg Y hYf.1) with ⟨τ, rfl⟩
  have hst : σ ≠ τ := fun h => hne (by rw [h])
  have hex : ∃ i₀ : V, σ i₀ ≠ τ i₀ := by
    by_contra h
    push Not at h
    exact hst (Equiv.ext h)
  rcases hex with ⟨i₀, hi₀⟩
  rcases hCl _ hXf.1 _ hYf.1 with ⟨hJoin, hMeet⟩
  rcases eq_graphP_of_legalP (hLeg _ hJoin) with ⟨ρJ, hρJ⟩
  rcases eq_graphP_of_legalP (hLeg _ hMeet) with ⟨ρM, hρM⟩
  have row_alt : ∀ i : V, σ i ≠ τ i →
      ((i, σ i) ∈ P ∧ (i, τ i) ∉ P) ∨ ((i, σ i) ∉ P ∧ (i, τ i) ∈ P) := by
    intro i hi
    by_cases h1 : (i, σ i) ∈ P <;> by_cases h2 : (i, τ i) ∈ P
    · exfalso
      have hm1 : (i, σ i) ∈ graphP ρJ := by
        rw [← hρJ]; simp [joinP, mem_graphP, h1]
      have hm2 : (i, τ i) ∈ graphP ρJ := by
        rw [← hρJ]; simp [joinP, mem_graphP, h2]
      rw [mem_graphP] at hm1 hm2
      exact hi (hm1.symm.trans hm2)
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · exfalso
      have hm1 : (i, σ i) ∈ graphP ρM := by
        rw [← hρM]; simp [meetP, mem_graphP, h1]
      have hm2 : (i, τ i) ∈ graphP ρM := by
        rw [← hρM]; simp [meetP, mem_graphP, h2]
      rw [mem_graphP] at hm1 hm2
      exact hi (hm1.symm.trans hm2)
  have col_alt : ∀ i₁ i₂ j : V, σ i₁ = j → τ i₂ = j → i₁ ≠ i₂ →
      ((i₁, j) ∈ P ∧ (i₂, j) ∉ P) ∨ ((i₁, j) ∉ P ∧ (i₂, j) ∈ P) := by
    intro i₁ i₂ j hσ1 hτ2 hi
    by_cases h1 : (i₁, j) ∈ P <;> by_cases h2 : (i₂, j) ∈ P
    · exfalso
      have hm1 : (i₁, j) ∈ graphP ρJ := by
        rw [← hρJ]; simp [joinP, mem_graphP, hσ1, h1]
      have hm2 : (i₂, j) ∈ graphP ρJ := by
        rw [← hρJ]; simp [joinP, mem_graphP, hτ2, h2]
      rw [mem_graphP] at hm1 hm2
      exact hi (ρJ.injective (hm1.trans hm2.symm))
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
    · exfalso
      have hm1 : (i₁, j) ∈ graphP ρM := by
        rw [← hρM]; simp [meetP, mem_graphP, hσ1, h1]
      have hm2 : (i₂, j) ∈ graphP ρM := by
        rw [← hρM]; simp [meetP, mem_graphP, hτ2, h2]
      rw [mem_graphP] at hm1 hm2
      exact hi (ρM.injective (hm1.trans hm2.symm))
  rcases row_alt i₀ hi₀ with ⟨hP0, hNP0⟩ | ⟨hNP0, hP0⟩
  · let j₀ := σ i₀
    let i₁ := τ.symm j₀
    have hi₁0 : i₁ ≠ i₀ := by
      intro heq
      have : τ i₀ = j₀ := by rw [← heq]; exact τ.apply_symm_apply j₀
      exact hi₀ this.symm
    have hτ1 : τ i₁ = j₀ := τ.apply_symm_apply j₀
    have hNP1 : (i₁, j₀) ∉ P := by
      rcases col_alt i₀ i₁ j₀ rfl hτ1 hi₁0.symm with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact False.elim (h hP0)
    have hσ1_ne : σ i₁ ≠ τ i₁ := by
      intro heq
      rw [hτ1] at heq
      exact hi₁0 (σ.injective heq)
    have hP1 : (i₁, σ i₁) ∈ P := by
      rcases row_alt i₁ hσ1_ne with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · rw [hτ1] at h; exact False.elim (hNP1 h)
    have hcard : 2 ≤ (graphP σ ∩ P).card := by
      have hsub : {(i₀, σ i₀), (i₁, σ i₁)} ⊆ graphP σ ∩ P := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl, hP0⟩
        · exact Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl, hP1⟩
      have hne_pair : (i₀, σ i₀) ≠ (i₁, σ i₁) := by
        intro heq
        exact hi₁0 (congrArg Prod.fst heq).symm
      calc 2 = ({(i₀, σ i₀), (i₁, σ i₁)} : Finset (V × V)).card := by
              rw [Finset.card_pair hne_pair]
        _ ≤ (graphP σ ∩ P).card := Finset.card_le_card hsub
    omega
  · let j₀ := τ i₀
    let i₁ := σ.symm j₀
    have hi₁0 : i₁ ≠ i₀ := by
      intro heq
      have : σ i₀ = j₀ := by rw [← heq]; exact σ.apply_symm_apply j₀
      exact hi₀ this
    have hσ1 : σ i₁ = j₀ := σ.apply_symm_apply j₀
    have hNP1 : (i₁, j₀) ∉ P := by
      rcases col_alt i₁ i₀ j₀ hσ1 rfl hi₁0 with ⟨_, h⟩ | ⟨h, _⟩
      · exact False.elim (h hP0)
      · exact h
    have hτ1_ne : σ i₁ ≠ τ i₁ := by
      intro heq
      rw [hσ1] at heq
      exact hi₁0 (τ.injective heq.symm)
    have hP1 : (i₁, τ i₁) ∈ P := by
      rcases row_alt i₁ hτ1_ne with ⟨h, _⟩ | ⟨_, h⟩
      · rw [hσ1] at h; exact False.elim (hNP1 h)
      · exact h
    have hcard : 2 ≤ (graphP τ ∩ P).card := by
      have hsub : {(i₀, τ i₀), (i₁, τ i₁)} ⊆ graphP τ ∩ P := by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact Finset.mem_inter.2 ⟨(mem_graphP τ _ _).2 rfl, hP0⟩
        · exact Finset.mem_inter.2 ⟨(mem_graphP τ _ _).2 rfl, hP1⟩
      have hne_pair : (i₀, τ i₀) ≠ (i₁, τ i₁) := by
        intro heq
        exact hi₁0 (congrArg Prod.fst heq).symm
      calc 2 = ({(i₀, τ i₀), (i₁, τ i₁)} : Finset (V × V)).card := by
              rw [Finset.card_pair hne_pair]
        _ ≤ (graphP τ ∩ P).card := Finset.card_le_card hsub
    omega

lemma exists_max_in_piece (P : Finset (V × V)) (S : Finset (Finset (V × V)))
    (hNe : S.Nonempty)
    (hCl : ∀ X ∈ S, ∀ Y ∈ S, joinP P X Y ∈ S ∧ meetP P X Y ∈ S) :
    ∃ Xmax ∈ S, ∀ X ∈ S, X ∩ P ⊆ Xmax ∩ P ∧ Xmax \ P ⊆ X \ P := by
  have hgen : ∀ T : Finset (Finset (V × V)), T.Nonempty → T ⊆ S →
      ∃ M ∈ S, ∀ X ∈ T, X ∩ P ⊆ M ∩ P ∧ M \ P ⊆ X \ P := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | @insert A T hA ih =>
      intro _ hsub
      have hAS : A ∈ S := hsub (Finset.mem_insert_self A T)
      by_cases hTe : T.Nonempty
      · have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        rcases ih hTe hTS with ⟨M, hMS, hM⟩
        refine ⟨joinP P A M, (hCl A hAS M hMS).1, ?_⟩
        intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hXT
        · refine ⟨?_, ?_⟩
          · rw [joinP_inter]; exact Finset.subset_union_left
          · rw [joinP_sdiff]; exact Finset.inter_subset_left
        · rcases hM X hXT with ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rw [joinP_inter]; exact Finset.Subset.trans h1 Finset.subset_union_right
          · rw [joinP_sdiff]; exact Finset.Subset.trans Finset.inter_subset_right h2
      · rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        refine ⟨A, hAS, ?_⟩
        intro X hX
        rw [Finset.mem_singleton.1 hX]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  exact hgen S hNe Finset.Subset.rfl

lemma exists_min_in_piece (P : Finset (V × V)) (S : Finset (Finset (V × V)))
    (hNe : S.Nonempty)
    (hCl : ∀ X ∈ S, ∀ Y ∈ S, joinP P X Y ∈ S ∧ meetP P X Y ∈ S) :
    ∃ Xmin ∈ S, ∀ X ∈ S, Xmin ∩ P ⊆ X ∩ P ∧ X \ P ⊆ Xmin \ P := by
  have hgen : ∀ T : Finset (Finset (V × V)), T.Nonempty → T ⊆ S →
      ∃ M ∈ S, ∀ X ∈ T, M ∩ P ⊆ X ∩ P ∧ X \ P ⊆ M \ P := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
    | @insert A T hA ih =>
      intro _ hsub
      have hAS : A ∈ S := hsub (Finset.mem_insert_self A T)
      by_cases hTe : T.Nonempty
      · have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
        rcases ih hTe hTS with ⟨M, hMS, hM⟩
        refine ⟨meetP P A M, (hCl A hAS M hMS).2, ?_⟩
        intro X hX
        rcases Finset.mem_insert.1 hX with rfl | hXT
        · refine ⟨?_, ?_⟩
          · rw [meetP_inter]; exact Finset.inter_subset_left
          · rw [meetP_sdiff]; exact Finset.subset_union_left
        · rcases hM X hXT with ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · rw [meetP_inter]; exact Finset.Subset.trans Finset.inter_subset_right h1
          · rw [meetP_sdiff]; exact Finset.Subset.trans h2 Finset.subset_union_right
      · rw [Finset.not_nonempty_iff_eq_empty] at hTe
        subst hTe
        refine ⟨A, hAS, ?_⟩
        intro X hX
        rw [Finset.mem_singleton.1 hX]
        exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  exact hgen S hNe Finset.Subset.rfl

noncomputable def orb (π : Equiv.Perm V) (i : V) : Finset V :=
  Finset.univ.image (fun n : Fin 6 => (π ^ n.val) i)

lemma perm_pow_add (π : Equiv.Perm V) (a b : Nat) (i : V) :
    (π ^ (a + b)) i = (π ^ a) ((π ^ b) i) := by
  rw [pow_add, Equiv.Perm.mul_apply]

lemma pow_period (π : Equiv.Perm V) (i : V) :
    ∃ m : Nat, 0 < m ∧ m ≤ 6 ∧ (π ^ m) i = i := by
  have hlt : Fintype.card V < Fintype.card (Fin 7) := by simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin 7 => (π ^ n.val) i) hlt with
    ⟨a, b, hab, heq⟩
  have hne : a.val ≠ b.val := Fin.val_ne_of_ne hab
  rcases lt_or_gt_of_ne hne with h | h
  · refine ⟨b.val - a.val, by omega, by omega, ?_⟩
    have hadd : a.val + (b.val - a.val) = b.val := by omega
    apply (π ^ a.val).injective
    rw [← perm_pow_add, hadd, heq]
  · refine ⟨a.val - b.val, by omega, by omega, ?_⟩
    have hadd : b.val + (a.val - b.val) = a.val := by omega
    apply (π ^ b.val).injective
    rw [← perm_pow_add, hadd, heq]

lemma pow_mem_orb (π : Equiv.Perm V) (i : V) (k : Nat) : (π ^ k) i ∈ orb π i := by
  rcases pow_period π i with ⟨m, hm0, hm6, hpm⟩
  have hmul : ∀ q : Nat, (π ^ (m * q)) i = i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, add_comm, perm_pow_add, ih, hpm]
  have hk : k = k % m + m * (k / m) := by
    have := Nat.div_add_mod k m
    omega
  have hkr : (π ^ k) i = (π ^ (k % m)) i := by
    conv_lhs => rw [hk, perm_pow_add, hmul (k / m)]
  rw [hkr]
  have hlt : k % m < 6 := lt_of_lt_of_le (Nat.mod_lt k hm0) hm6
  exact Finset.mem_image.2 ⟨⟨k % m, hlt⟩, Finset.mem_univ _, rfl⟩

lemma mem_orb_self (π : Equiv.Perm V) (i : V) : i ∈ orb π i := by
  simpa using pow_mem_orb π i 0

lemma orb_eq_of_mem (π : Equiv.Perm V) {i j : V} (hj : j ∈ orb π i) :
    orb π i = orb π j := by
  rcases Finset.mem_image.1 hj with ⟨a, _, ha⟩
  rcases pow_period π i with ⟨m, hm0, _, hpm⟩
  have hmul : ∀ q : Nat, (π ^ (m * q)) i = i := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, add_comm, perm_pow_add, ih, hpm]
  have hi_mem : i ∈ orb π j := by
    have hge : a.val ≤ m * 6 := by
      have : 1 ≤ m := hm0
      have : a.val < 6 := a.isLt
      nlinarith
    have hadd : m * 6 - a.val + a.val = m * 6 := by omega
    have heq : (π ^ (m * 6 - a.val)) j = i := by
      rw [← ha, ← perm_pow_add, hadd, hmul 6]
    rw [← heq]
    exact pow_mem_orb π j (m * 6 - a.val)
  ext x
  constructor
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨b, _, hb⟩
    rcases Finset.mem_image.1 hi_mem with ⟨c, _, hc⟩
    rw [← hb, ← hc, ← perm_pow_add]
    exact pow_mem_orb π j (b.val + c.val)
  · intro hx
    rcases Finset.mem_image.1 hx with ⟨b, _, hb⟩
    rw [← hb, ← ha, ← perm_pow_add]
    exact pow_mem_orb π i (b.val + a.val)

lemma piece_sum_good (P : Finset (V × V)) (S : Finset (Finset (V × V)))
    (hNe : S.Nonempty)
    (hLeg : ∀ X ∈ S, legalP X)
    (hCl : ∀ X ∈ S, ∀ Y ∈ S, joinP P X Y ∈ S ∧ meetP P X Y ∈ S) :
    ∃ p : Int × Int, goodEis p = true ∧ (∑ X ∈ S, zC ^ (X ∩ P).card) = evalEis p := by
  rcases exists_max_in_piece P S hNe hCl with ⟨Xmax, hXmaxS, hMax⟩
  rcases exists_min_in_piece P S hNe hCl with ⟨Xmin, hXminS, hMin⟩
  rcases eq_graphP_of_legalP (hLeg Xmax hXmaxS) with ⟨σmax, rfl⟩
  rcases eq_graphP_of_legalP (hLeg Xmin hXminS) with ⟨σmin, rfl⟩
  let π : Equiv.Perm V := σmin⁻¹ * σmax
  let D : Finset V := Finset.univ.filter (fun i : V => σmax i ≠ σmin i)
  let mP : Nat := ((Finset.univ \ D).filter (fun i : V => (i, σmin i) ∈ P)).card
  have hπ_ne : ∀ i : V, π i ≠ i ↔ i ∈ D := by
    intro i
    simp only [π, D, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
  have hDP : ∀ i ∈ D, (i, σmax i) ∈ P ∧ (i, σmin i) ∉ P := by
    intro i hi
    have hne : σmax i ≠ σmin i := (Finset.mem_filter.1 hi).2
    constructor
    · by_contra hnp
      have h1 : (i, σmax i) ∈ graphP σmax \ P :=
        Finset.mem_sdiff.2 ⟨(mem_graphP σmax _ _).2 rfl, hnp⟩
      have h2 := (hMin _ hXmaxS).2 h1
      have hm := (Finset.mem_sdiff.1 h2).1
      rw [mem_graphP] at hm
      exact hne hm.symm
    · by_contra hp
      have h1 : (i, σmin i) ∈ graphP σmin ∩ P :=
        Finset.mem_inter.2 ⟨(mem_graphP σmin _ _).2 rfl, hp⟩
      have h2 := (hMax _ hXminS).1 h1
      have hm := (Finset.mem_inter.1 h2).1
      rw [mem_graphP] at hm
      exact hne hm
  let B : Finset (V × V) → Finset V := fun X => D.filter (fun i => (i, σmax i) ∈ X)
  have hX_prop : ∀ X ∈ S, ∃ σ : Equiv.Perm V, X = graphP σ ∧
      (∀ i ∉ D, σ i = σmin i) ∧
      (∀ i ∈ D, σ i = σmax i ∨ σ i = σmin i) ∧
      (∀ i ∈ D, i ∈ B X ↔ (i, σ i) ∈ P) ∧
      (∀ i ∈ B X, orb π i ⊆ B X) ∧
      (X ∩ P).card = mP + (B X).card := by
    intro X hXS
    rcases eq_graphP_of_legalP (hLeg X hXS) with ⟨σ, rfl⟩
    have hNotD : ∀ i ∉ D, σ i = σmin i := by
      intro i hiD
      have heq : σmax i = σmin i := by
        by_contra hne
        exact hiD (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      by_cases hp : (i, σmin i) ∈ P
      · have h1 : (i, σmin i) ∈ graphP σmin ∩ P :=
          Finset.mem_inter.2 ⟨(mem_graphP σmin _ _).2 rfl, hp⟩
        have h2 := (hMin _ hXS).1 h1
        rw [Finset.mem_inter, mem_graphP] at h2
        exact h2.1
      · have h1 : (i, σmin i) ∈ graphP σmax \ P :=
          Finset.mem_sdiff.2 ⟨(mem_graphP σmax _ _).2 heq, hp⟩
        have h2 := (hMax _ hXS).2 h1
        rw [Finset.mem_sdiff, mem_graphP] at h2
        exact h2.1
    have hInD : ∀ i ∈ D, σ i = σmax i ∨ σ i = σmin i := by
      intro i hiD
      by_cases hp : (i, σ i) ∈ P
      · left
        have h1 : (i, σ i) ∈ graphP σ ∩ P :=
          Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl, hp⟩
        have h2 := (hMax _ hXS).1 h1
        rw [Finset.mem_inter, mem_graphP] at h2
        exact h2.1.symm
      · right
        have h1 : (i, σ i) ∈ graphP σ \ P :=
          Finset.mem_sdiff.2 ⟨(mem_graphP σ _ _).2 rfl, hp⟩
        have h2 := (hMin _ hXS).2 h1
        rw [Finset.mem_sdiff, mem_graphP] at h2
        exact h2.1.symm
    have hB_iff : ∀ i ∈ D, i ∈ B (graphP σ) ↔ (i, σ i) ∈ P := by
      intro i hiD
      simp only [B, Finset.mem_filter, mem_graphP, hiD, true_and]
      constructor
      · intro heq
        rw [heq]
        exact (hDP i hiD).1
      · intro hp
        rcases hInD i hiD with h | h
        · exact h
        · exfalso; rw [h] at hp; exact (hDP i hiD).2 hp
    have hB_step : ∀ i ∈ B (graphP σ), π i ∈ B (graphP σ) := by
      intro i hiB
      have hiD : i ∈ D := (Finset.mem_filter.1 hiB).1
      have hσi : σ i = σmax i := (mem_graphP σ i (σmax i)).1 (Finset.mem_filter.1 hiB).2
      have hπi_D : π i ∈ D := by
        rw [← hπ_ne]
        intro heq
        exact (hπ_ne i).2 hiD (π.injective heq)
      have hmin_eq : σmin (π i) = σmax i := by
        simp [π]
      have hne_i : π i ≠ i := (hπ_ne i).2 hiD
      have hσπ_ne : σ (π i) ≠ σmin (π i) := by
        rw [hmin_eq, ← hσi]
        intro heq
        exact hne_i (σ.injective heq)
      have hσπ_max : σ (π i) = σmax (π i) := by
        rcases hInD (π i) hπi_D with h | h
        · exact h
        · exact False.elim (hσπ_ne h)
      exact Finset.mem_filter.2 ⟨hπi_D, (mem_graphP σ _ _).2 hσπ_max⟩
    have hB_orb : ∀ i ∈ B (graphP σ), orb π i ⊆ B (graphP σ) := by
      intro i hiB x hx
      rcases Finset.mem_image.1 hx with ⟨n, _, rfl⟩
      induction n.val with
      | zero => simpa using hiB
      | succ k ih =>
        rw [add_comm, perm_pow_add]
        simpa using hB_step _ ih
    have hcard : (graphP σ ∩ P).card = mP + (B (graphP σ)).card := by
      let H := Finset.univ.filter (fun i : V => (i, σ i) ∈ P)
      have hbij : (graphP σ ∩ P).card = H.card := by
        apply Finset.card_bij (fun e _ => e.1)
        · intro e he
          rw [Finset.mem_inter, mem_graphP] at he
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [he.1]
          exact he.2
        · intro e1 he1 e2 he2 heq
          rw [Finset.mem_inter, mem_graphP] at he1 he2
          exact Prod.ext heq (by rw [← he1.1, ← he2.1, heq])
        · intro i hi
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨(i, σ i), Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl, hi⟩, rfl⟩
      have hsplit : H.card = (H \ D).card + (H ∩ D).card := (Finset.card_sdiff_add_card_inter H D).symm
      have h1 : H \ D = (Finset.univ \ D).filter (fun i : V => (i, σmin i) ∈ P) := by
        ext i
        simp only [H, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hnd⟩
          refine ⟨hnd, ?_⟩
          rwa [← hNotD i hnd]
        · rintro ⟨hnd, hp⟩
          refine ⟨?_, hnd⟩
          rwa [hNotD i hnd]
      have h2 : H ∩ D = B (graphP σ) := by
        ext i
        simp only [H, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hp, hd⟩
          exact (hB_iff i hd).2 hp
        · intro hb
          have hd : i ∈ D := (Finset.mem_filter.1 hb).1
          exact ⟨(hB_iff i hd).1 hb, hd⟩
      rw [hbij, hsplit, h1, h2]
    exact ⟨σ, rfl, hNotD, hInD, hB_iff, hB_orb, hcard⟩
  let Orbs : Finset (Finset V) := D.image (orb π)
  have hOrbs_sub : ∀ C ∈ Orbs, C ⊆ D := by
    intro C hC
    rcases Finset.mem_image.1 hC with ⟨i, hiD, rfl⟩
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨n, _, rfl⟩
    rw [← hπ_ne]
    intro heq
    have : π i = i := (π ^ n.val).injective (by
      calc (π ^ n.val) (π i) = π ((π ^ n.val) i) := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
        _ = (π ^ n.val) i := heq)
    exact (hπ_ne i).2 hiD this
  have hOrbs_card : ∀ C ∈ Orbs, 2 ≤ C.card := by
    intro C hC
    rcases Finset.mem_image.1 hC with ⟨i, hiD, rfl⟩
    have hsub : {i, π i} ⊆ orb π i := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_orb_self π x
      · simpa using pow_mem_orb π i 1
    have hne : i ≠ π i := ((hπ_ne i).2 hiD).symm
    calc 2 = ({i, π i} : Finset V).card := by rw [Finset.card_pair hne]
      _ ≤ (orb π i).card := Finset.card_le_card hsub
  have hOrbs_disj : (Orbs : Set (Finset V)).PairwiseDisjoint id := by
    simp only [Set.PairwiseDisjoint, Set.Pairwise, Function.onFun, id_eq]
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hC₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.1 hC₂ with ⟨i₂, _, rfl⟩
    exact hne ((orb_eq_of_mem π hx1).trans (orb_eq_of_mem π hx2).symm)
  have hOrbs_union : Orbs.biUnion id = D := by
    ext x
    simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨C, ⟨i, hiD, rfl⟩, hx⟩
      exact hOrbs_sub _ (Finset.mem_image.2 ⟨i, hiD, rfl⟩) hx
    · intro hxD
      exact ⟨orb π x, ⟨x, hxD, rfl⟩, mem_orb_self π x⟩
  have hOrbs_sum : ∑ C ∈ Orbs, C.card = D.card := by
    rw [← hOrbs_union, Finset.card_biUnion hOrbs_disj]
    rfl
  have hOrbs_le3 : Orbs.card ≤ 3 := by
    have h2 : 2 * Orbs.card ≤ ∑ C ∈ Orbs, C.card := by
      calc 2 * Orbs.card = ∑ _ ∈ Orbs, 2 := by simp [mul_comm]
        _ ≤ ∑ C ∈ Orbs, C.card := Finset.sum_le_sum hOrbs_card
    have hD6 : D.card ≤ 6 := by
      simpa using Finset.card_le_univ D
    omega
  have hmP_add_D : mP + D.card ≤ 6 := by
    have h1 : mP ≤ (Finset.univ \ D).card := Finset.card_filter_le _ _
    have h2 : (Finset.univ \ D).card + D.card = 6 := by
      have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) D
      simpa using this
    omega
  let U : Finset (V × V) → Finset (Finset V) := fun X => Orbs.filter (fun C => C ⊆ B X)
  have hUB : ∀ X ∈ S, B X = (U X).biUnion id := by
    intro X hXS
    rcases hX_prop X hXS with ⟨σ, _, _, _, _, hB_orb, _⟩
    ext i
    simp only [U, Finset.mem_biUnion, Finset.mem_filter, id_eq]
    constructor
    · intro hiB
      have hiD : i ∈ D := (Finset.mem_filter.1 hiB).1
      exact ⟨orb π i, ⟨Finset.mem_image.2 ⟨i, hiD, rfl⟩, hB_orb i hiB⟩, mem_orb_self π i⟩
    · rintro ⟨C, ⟨_, hsub⟩, hiC⟩
      exact hsub hiC
  have hU_card : ∀ X ∈ S, (B X).card = ∑ C ∈ U X, C.card := by
    intro X hXS
    rw [hUB X hXS, Finset.card_biUnion]
    · rfl
    · intro C₁ hC₁ C₂ hC₂ hne
      exact hOrbs_disj (Finset.mem_filter.1 hC₁).1 (Finset.mem_filter.1 hC₂).1 hne
  have hU_inj : ∀ X ∈ S, ∀ Y ∈ S, U X = U Y → X = Y := by
    intro X hXS Y hYS hUeq
    have hBeq : B X = B Y := by
      rw [hUB X hXS, hUB Y hYS, hUeq]
    rcases hX_prop X hXS with ⟨σ, rfl, hNσ, hIσ, hBσ, _, _⟩
    rcases hX_prop Y hYS with ⟨τ, rfl, hNτ, hIτ, hBτ, _, _⟩
    congr 1
    apply Equiv.ext
    intro i
    by_cases hiD : i ∈ D
    · have hiff : i ∈ B (graphP σ) ↔ i ∈ B (graphP τ) := by rw [hBeq]
      have hb1 : i ∈ B (graphP σ) ↔ σ i = σmax i := by
        simp [B, hiD, mem_graphP, eq_comm]
      have hb2 : i ∈ B (graphP τ) ↔ τ i = σmax i := by
        simp [B, hiD, mem_graphP, eq_comm]
      rw [hb1, hb2] at hiff
      rcases hIσ i hiD with h1 | h1 <;> rcases hIτ i hiD with h2 | h2
      · rw [h1, h2]
      · exfalso; have := hiff.1 h1; exact (Finset.mem_filter.1 hiD).2 (this.symm.trans h2)
      · exfalso; have := hiff.2 h2; exact (Finset.mem_filter.1 hiD).2 (this.symm.trans h1)
      · rw [h1, h2]
    · rw [hNσ i hiD, hNτ i hiD]
  have hU_min : U (graphP σmin) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro C hC
    rw [Finset.mem_filter] at hC
    rcases Finset.mem_image.1 hC.1 with ⟨i, hiD, rfl⟩
    have hiB := hC.2 (mem_orb_self π i)
    have heq : σmin i = σmax i := (mem_graphP σmin i (σmax i)).1 (Finset.mem_filter.1 hiB).2
    exact (Finset.mem_filter.1 hiD).2 heq.symm
  have hU_max : U (graphP σmax) = Orbs := by
    ext C
    simp only [U, Finset.mem_filter, and_iff_left_iff_imp]
    intro hC
    intro x hx
    exact Finset.mem_filter.2 ⟨hOrbs_sub C hC hx, (mem_graphP σmax _ _).2 rfl⟩
  have hB_join : ∀ X ∈ S, ∀ Y ∈ S, B (joinP P X Y) = B X ∪ B Y := by
    intro X _ Y _
    ext i
    simp only [B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hiD, hj⟩
      have hmem : (i, σmax i) ∈ joinP P X Y ∩ P := Finset.mem_inter.2 ⟨hj, (hDP i hiD).1⟩
      rw [joinP_inter, Finset.mem_union] at hmem
      rcases hmem with h | h
      · left; exact ⟨hiD, (Finset.mem_inter.1 h).1⟩
      · right; exact ⟨hiD, (Finset.mem_inter.1 h).1⟩
    · rintro (⟨hiD, hx⟩ | ⟨hiD, hy⟩)
      · refine ⟨hiD, ?_⟩
        have hmem : (i, σmax i) ∈ (X ∩ P) ∪ (Y ∩ P) :=
          Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hx, (hDP i hiD).1⟩)
        rw [← joinP_inter] at hmem
        exact (Finset.mem_inter.1 hmem).1
      · refine ⟨hiD, ?_⟩
        have hmem : (i, σmax i) ∈ (X ∩ P) ∪ (Y ∩ P) :=
          Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, (hDP i hiD).1⟩)
        rw [← joinP_inter] at hmem
        exact (Finset.mem_inter.1 hmem).1
  have hB_meet : ∀ X ∈ S, ∀ Y ∈ S, B (meetP P X Y) = B X ∩ B Y := by
    intro X _ Y _
    ext i
    simp only [B, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨hiD, hm⟩
      have hmem : (i, σmax i) ∈ meetP P X Y ∩ P := Finset.mem_inter.2 ⟨hm, (hDP i hiD).1⟩
      rw [meetP_inter, Finset.mem_inter] at hmem
      exact ⟨⟨hiD, (Finset.mem_inter.1 hmem.1).1⟩, ⟨hiD, (Finset.mem_inter.1 hmem.2).1⟩⟩
    · rintro ⟨⟨hiD, hx⟩, ⟨_, hy⟩⟩
      refine ⟨hiD, ?_⟩
      have hmem : (i, σmax i) ∈ (X ∩ P) ∩ (Y ∩ P) :=
        Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨hx, (hDP i hiD).1⟩, Finset.mem_inter.2 ⟨hy, (hDP i hiD).1⟩⟩
      rw [← meetP_inter] at hmem
      exact (Finset.mem_inter.1 hmem).1
  have hU_join : ∀ X ∈ S, ∀ Y ∈ S, U (joinP P X Y) = U X ∪ U Y := by
    intro X hXS Y hYS
    ext C
    simp only [U, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hC, hsub⟩
      rw [hB_join X hXS Y hYS] at hsub
      rcases Finset.mem_image.1 hC with ⟨i, _, rfl⟩
      have hi := hsub (mem_orb_self π i)
      rw [Finset.mem_union] at hi
      rcases hi with hiX | hiY
      · left
        rcases hX_prop X hXS with ⟨_, _, _, _, _, hBorb, _⟩
        exact ⟨hC, hBorb i hiX⟩
      · right
        rcases hX_prop Y hYS with ⟨_, _, _, _, _, hBorb, _⟩
        exact ⟨hC, hBorb i hiY⟩
    · rintro (⟨hC, hsub⟩ | ⟨hC, hsub⟩)
      · refine ⟨hC, ?_⟩
        rw [hB_join X hXS Y hYS]
        exact Finset.Subset.trans hsub Finset.subset_union_left
      · refine ⟨hC, ?_⟩
        rw [hB_join X hXS Y hYS]
        exact Finset.Subset.trans hsub Finset.subset_union_right
  have hU_meet : ∀ X ∈ S, ∀ Y ∈ S, U (meetP P X Y) = U X ∩ U Y := by
    intro X hXS Y hYS
    ext C
    simp only [U, Finset.mem_inter, Finset.mem_filter]
    rw [hB_meet X hXS Y hYS]
    constructor
    · rintro ⟨hC, hsub⟩
      exact ⟨⟨hC, Finset.Subset.trans hsub Finset.inter_subset_left⟩,
        ⟨hC, Finset.Subset.trans hsub Finset.inter_subset_right⟩⟩
    · rintro ⟨⟨hC, h1⟩, ⟨_, h2⟩⟩
      exact ⟨hC, Finset.subset_inter h1 h2⟩
  let e : Fin Orbs.card ≃ Orbs := (Finset.equivFin Orbs).symm
  let Uf : Finset (V × V) → Finset (Fin Orbs.card) := fun X =>
    Finset.univ.filter (fun t => (e t).1 ∈ U X)
  have hUf_card : ∀ X ∈ S, (X ∩ P).card = mP + ∑ t ∈ Uf X, (e t).1.card := by
    intro X hXS
    rcases hX_prop X hXS with ⟨_, _, _, _, _, _, hcard⟩
    rw [hcard, hU_card X hXS]
    congr 1
    symm
    apply Finset.sum_bij (fun t _ => (e t).1)
    · intro t ht
      exact (Finset.mem_filter.1 ht).2
    · intro t1 _ t2 _ h
      exact e.injective (Subtype.ext h)
    · intro C hC
      have hCOrbs : C ∈ Orbs := (Finset.mem_filter.1 hC).1
      refine ⟨e.symm ⟨C, hCOrbs⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa using hC
      · simp
    · intro _ _
      rfl
  have hUf_inj : ∀ X ∈ S, ∀ Y ∈ S, Uf X = Uf Y → X = Y := by
    intro X hXS Y hYS heq
    apply hU_inj X hXS Y hYS
    ext C
    constructor
    · intro hC
      have hCOrbs : C ∈ Orbs := (Finset.mem_filter.1 hC).1
      let t := e.symm ⟨C, hCOrbs⟩
      have ht : t ∈ Uf X := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [t] using hC⟩
      rw [heq] at ht
      simpa [t] using (Finset.mem_filter.1 ht).2
    · intro hC
      have hCOrbs : C ∈ Orbs := (Finset.mem_filter.1 hC).1
      let t := e.symm ⟨C, hCOrbs⟩
      have ht : t ∈ Uf Y := Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [t] using hC⟩
      rw [← heq] at ht
      simpa [t] using (Finset.mem_filter.1 ht).2
  have hUf_min : Uf (graphP σmin) = ∅ := by
    ext t
    simp [Uf, hU_min]
  have hUf_max : Uf (graphP σmax) = Finset.univ := by
    ext t
    simp [Uf, hU_max]
  have hUf_join : ∀ X ∈ S, ∀ Y ∈ S, Uf (joinP P X Y) = Uf X ∪ Uf Y := by
    intro X hXS Y hYS
    ext t
    simp [Uf, hU_join X hXS Y hYS]
  have hUf_meet : ∀ X ∈ S, ∀ Y ∈ S, Uf (meetP P X Y) = Uf X ∩ Uf Y := by
    intro X hXS Y hYS
    ext t
    simp [Uf, hU_meet X hXS Y hYS]
  let L : Finset (Finset (Fin Orbs.card)) := S.image Uf
  have hSum_eq : ∑ X ∈ S, zC ^ (X ∩ P).card =
      zC ^ mP * ∑ W ∈ L, zC ^ (∑ t ∈ W, (e t).1.card) := by
    rw [Finset.mul_sum]
    have himg : ∑ W ∈ L, zC ^ mP * zC ^ (∑ t ∈ W, (e t).1.card) =
        ∑ X ∈ S, zC ^ mP * zC ^ (∑ t ∈ Uf X, (e t).1.card) := by
      apply Finset.sum_image
      intro X hXS Y hYS h
      exact hUf_inj X hXS Y hYS h
    rw [himg]
    apply Finset.sum_congr rfl
    intro X hXS
    rw [hUf_card X hXS, pow_add]
  have hL_empty : ∅ ∈ L := Finset.mem_image.2 ⟨graphP σmin, hXminS, hUf_min⟩
  have hL_univ : Finset.univ ∈ L := Finset.mem_image.2 ⟨graphP σmax, hXmaxS, hUf_max⟩
  have hL_join : ∀ W1 ∈ L, ∀ W2 ∈ L, W1 ∪ W2 ∈ L := by
    intro W1 h1 W2 h2
    rcases Finset.mem_image.1 h1 with ⟨X, hXS, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨Y, hYS, rfl⟩
    exact Finset.mem_image.2 ⟨joinP P X Y, (hCl X hXS Y hYS).1, hUf_join X hXS Y hYS⟩
  have hL_meet : ∀ W1 ∈ L, ∀ W2 ∈ L, W1 ∩ W2 ∈ L := by
    intro W1 h1 W2 h2
    rcases Finset.mem_image.1 h1 with ⟨X, hXS, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨Y, hYS, rfl⟩
    exact Finset.mem_image.2 ⟨meetP P X Y, (hCl X hXS Y hYS).2, hUf_meet X hXS Y hYS⟩
  have hOrbs_sum_e : ∑ t : Fin Orbs.card, (e t).1.card = D.card := by
    rw [← hOrbs_sum]
    apply Finset.sum_bij (fun t _ => (e t).1)
    · intro t _; exact (e t).2
    · intro t1 _ t2 _ h; exact e.injective (Subtype.ext h)
    · intro C hC; exact ⟨e.symm ⟨C, hC⟩, Finset.mem_univ _, by simp⟩
    · intro _ _; rfl
  rw [hSum_eq]
  have hr : Orbs.card = 0 ∨ Orbs.card = 1 ∨ Orbs.card = 2 ∨ Orbs.card = 3 := by omega
  rcases hr with hr | hr | hr | hr
  · have hmP7 : mP < 7 := by omega
    refine ⟨zPow mP, check_r0 ⟨mP, hmP7⟩, ?_⟩
    have hL0 : L = {∅} := by
      ext W
      constructor
      · intro _
        rw [Finset.mem_singleton]
        ext t
        exact Fin.elim0 (hr ▸ t)
      · intro hW
        rw [Finset.mem_singleton.1 hW]
        exact hL_empty
    rw [hL0, Finset.sum_singleton]
    simp [evalEis_zPow]
  · have hmP7 : mP < 7 := by omega
    let k0 := (e ⟨0, by omega⟩).1.card
    have hk0_ge : 2 ≤ k0 := hOrbs_card _ (e ⟨0, by omega⟩).2
    have hk0_le : mP + k0 ≤ 6 := by
      have : k0 = D.card := by
        rw [← hOrbs_sum_e]
        have h1 : (Finset.univ : Finset (Fin Orbs.card)) = {⟨0, by omega⟩} := by
          ext t
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          ext; have := t.isLt; omega
        rw [h1, Finset.sum_singleton]
      omega
    have hk0_7 : k0 < 7 := by omega
    refine ⟨mulZ (addPair (zPow 0) (zPow k0)) mP,
      check_r1 ⟨k0, hk0_7⟩ ⟨mP, hmP7⟩ hk0_ge hk0_le, ?_⟩
    let eq1 : Fin Orbs.card ≃ Fin 1 := Equiv.cast (congrArg Fin hr)
    let L1 : Finset (Finset (Fin 1)) := L.image (Finset.map eq1.toEmbedding)
    have hL1_empty : ∅ ∈ L1 := Finset.mem_image.2 ⟨∅, hL_empty, by simp⟩
    have hL1_univ : Finset.univ ∈ L1 := by
      refine Finset.mem_image.2 ⟨Finset.univ, hL_univ, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
        Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨eq1.symm x, by simp⟩
    have hL1_eq : L1 = {∅, Finset.univ} := by
      ext W
      constructor
      · intro _
        rcases finset1_cases W with rfl | rfl <;> simp
      · intro hW
        rcases Finset.mem_insert.1 hW with rfl | hW'
        · exact hL1_empty
        · rw [Finset.mem_singleton.1 hW']; exact hL1_univ
    have hne1 : (∅ : Finset (Fin 1)) ≠ Finset.univ := by decide
    have hsum1 : ∑ W ∈ L, zC ^ (∑ t ∈ W, (e t).1.card) =
        zC ^ 0 + zC ^ k0 := by
      have himg : ∑ W ∈ L1, zC ^ (∑ t ∈ W, (e (eq1.symm t)).1.card) =
          ∑ W ∈ L, zC ^ (∑ t ∈ W, (e t).1.card) := by
        rw [Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro W _
          congr 1
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro t _
          simp
        · intro W1 _ W2 _ h
          exact Finset.map_injective eq1.toEmbedding h
      rw [← himg, hL1_eq, Finset.sum_pair hne1]
      simp only [Finset.sum_empty, Fin.sum_univ_one]
      have hz : eq1.symm 0 = ⟨0, by omega⟩ := by
        ext; have := (eq1.symm (0 : Fin 1)).isLt; omega
      rw [hz]
    rw [hsum1, evalEis_mulZ, evalEis_addPair, evalEis_zPow, evalEis_zPow, mul_comm]
  · let eq2 : Fin Orbs.card ≃ Fin 2 := Equiv.cast (congrArg Fin hr)
    let k0 := (e (eq2.symm 0)).1.card
    let k1 := (e (eq2.symm 1)).1.card
    have hk0_ge : 2 ≤ k0 := hOrbs_card _ (e (eq2.symm 0)).2
    have hk1_ge : 2 ≤ k1 := hOrbs_card _ (e (eq2.symm 1)).2
    have hk_sum : k0 + k1 = D.card := by
      rw [← hOrbs_sum_e]
      have h2 : ∑ t : Fin 2, (e (eq2.symm t)).1.card = ∑ t : Fin Orbs.card, (e t).1.card :=
        Equiv.sum_comp eq2.symm (fun t => (e t).1.card)
      rw [← h2, Fin.sum_univ_two]
    have hmP_le : mP + k0 + k1 ≤ 6 := by omega
    have hk0_5 : k0 < 5 := by omega
    have hk1_5 : k1 < 5 := by omega
    have hmP_3 : mP < 3 := by omega
    let L2 : Finset (Finset (Fin 2)) := L.image (Finset.map eq2.toEmbedding)
    let b01 : Bool := decide (({0} : Finset (Fin 2)) ∈ L2)
    let b10 : Bool := decide (({1} : Finset (Fin 2)) ∈ L2)
    refine ⟨maskSum2 k0 k1 mP b01 b10,
      check_r2 ⟨k0, hk0_5⟩ ⟨k1, hk1_5⟩ ⟨mP, hmP_3⟩ b01 b10 hk0_ge hk1_ge hmP_le, ?_⟩
    have hL2_empty : ∅ ∈ L2 := Finset.mem_image.2 ⟨∅, hL_empty, by simp⟩
    have hL2_univ : Finset.univ ∈ L2 := by
      refine Finset.mem_image.2 ⟨Finset.univ, hL_univ, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
        Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨eq2.symm x, by simp⟩
    have hsum2 : ∑ W ∈ L, zC ^ (∑ t ∈ W, (e t).1.card) =
        ∑ W ∈ L2, zC ^ (∑ t ∈ W, (e (eq2.symm t)).1.card) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro W _
        congr 1
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro t _
        simp
      · intro W1 _ W2 _ h
        exact Finset.map_injective eq2.toEmbedding h
    have hsum2_eq : ∑ W ∈ L2, zC ^ (∑ t ∈ W, (e (eq2.symm t)).1.card) =
        ∑ W : Finset (Fin 2), if W ∈ L2 then zC ^ (∑ t ∈ W, (e (eq2.symm t)).1.card) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext W
      simp
    rw [hsum2, hsum2_eq]
    have hU2_sum : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by
      decide
    have hsplit2 : ∑ W : Finset (Fin 2), (if W ∈ L2 then zC ^ (∑ t ∈ W, (e (eq2.symm t)).1.card) else 0) =
        (if (∅ : Finset (Fin 2)) ∈ L2 then zC ^ 0 else 0) +
        (if ({0} : Finset (Fin 2)) ∈ L2 then zC ^ k0 else 0) +
        (if ({1} : Finset (Fin 2)) ∈ L2 then zC ^ k1 else 0) +
        (if (Finset.univ : Finset (Fin 2)) ∈ L2 then zC ^ (k0 + k1) else 0) := by
      rw [hU2_sum]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_two, Fin.isValue]
      ring
    rw [hsplit2]
    simp only [hL2_empty, hL2_univ, ↓reduceIte, maskSum2, evalEis_mulZ, evalEis_addPair,
      evalEis_zPow]
    have hb01_eq : (if ({0} : Finset (Fin 2)) ∈ L2 then zC ^ k0 else 0) =
        evalEis (if b01 then zPow k0 else (0, 0)) := by
      cases hb : b01
      · simp [b01] at hb
        simp [hb, evalEis]
      · simp [b01] at hb
        simp [hb, evalEis_zPow]
    have hb10_eq : (if ({1} : Finset (Fin 2)) ∈ L2 then zC ^ k1 else 0) =
        evalEis (if b10 then zPow k1 else (0, 0)) := by
      cases hb : b10
      · simp [b10] at hb
        simp [hb, evalEis]
      · simp [b10] at hb
        simp [hb, evalEis_zPow]
    rw [hb01_eq, hb10_eq]
    ring
  · let eq3 : Fin Orbs.card ≃ Fin 3 := Equiv.cast (congrArg Fin hr)
    have h3_sum : ∑ t : Fin 3, (e (eq3.symm t)).1.card = D.card := by
      rw [← hOrbs_sum_e]
      exact Equiv.sum_comp eq3.symm (fun t => (e t).1.card)
    have h0ge : 2 ≤ (e (eq3.symm 0)).1.card := hOrbs_card _ (e (eq3.symm 0)).2
    have h1ge : 2 ≤ (e (eq3.symm 1)).1.card := hOrbs_card _ (e (eq3.symm 1)).2
    have h2ge : 2 ≤ (e (eq3.symm 2)).1.card := hOrbs_card _ (e (eq3.symm 2)).2
    rw [Fin.sum_univ_three] at h3_sum
    have hk0 : (e (eq3.symm 0)).1.card = 2 := by omega
    have hk1 : (e (eq3.symm 1)).1.card = 2 := by omega
    have hk2 : (e (eq3.symm 2)).1.card = 2 := by omega
    have hmP0 : mP = 0 := by omega
    let L3 : Finset (Finset (Fin 3)) := L.image (Finset.map eq3.toEmbedding)
    have hL3_join : ∀ A ∈ L3, ∀ B ∈ L3, A ∪ B ∈ L3 := by
      intro A hA B hB
      rcases Finset.mem_image.1 hA with ⟨W1, hW1, rfl⟩
      rcases Finset.mem_image.1 hB with ⟨W2, hW2, rfl⟩
      exact Finset.mem_image.2 ⟨W1 ∪ W2, hL_join W1 hW1 W2 hW2, by simp [Finset.map_union]⟩
    have hL3_meet : ∀ A ∈ L3, ∀ B ∈ L3, A ∩ B ∈ L3 := by
      intro A hA B hB
      rcases Finset.mem_image.1 hA with ⟨W1, hW1, rfl⟩
      rcases Finset.mem_image.1 hB with ⟨W2, hW2, rfl⟩
      exact Finset.mem_image.2 ⟨W1 ∩ W2, hL_meet W1 hW1 W2 hW2, by simp [Finset.map_inter]⟩
    have hL3_empty : ∅ ∈ L3 := Finset.mem_image.2 ⟨∅, hL_empty, by simp⟩
    have hL3_univ : Finset.univ ∈ L3 := by
      refine Finset.mem_image.2 ⟨Finset.univ, hL_univ, ?_⟩
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
        Equiv.coe_toEmbedding, true_and, iff_true]
      exact ⟨eq3.symm x, by simp⟩
    let b1 := decide (({0} : Finset (Fin 3)) ∈ L3)
    let b2 := decide (({1} : Finset (Fin 3)) ∈ L3)
    let b4 := decide (({2} : Finset (Fin 3)) ∈ L3)
    let b3 := decide (({0, 1} : Finset (Fin 3)) ∈ L3)
    let b5 := decide (({0, 2} : Finset (Fin 3)) ∈ L3)
    let b6 := decide (({1, 2} : Finset (Fin 3)) ∈ L3)
    have hvalid : maskValid3 b1 b2 b3 b4 b5 b6 = true := by
      simp only [maskValid3, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq,
        b1, b2, b3, b4, b5, b6]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · by_cases h1 : ({0} : Finset (Fin 3)) ∈ L3 <;> by_cases h2 : ({1} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} by decide] using hL3_join _ h1 _ h2
        · left; right; exact h2
        · left; left; exact h1
        · left; left; exact h1
      · by_cases h1 : ({0} : Finset (Fin 3)) ∈ L3 <;> by_cases h4 : ({2} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} by decide] using hL3_join _ h1 _ h4
        · left; right; exact h4
        · left; left; exact h1
        · left; left; exact h1
      · by_cases h2 : ({1} : Finset (Fin 3)) ∈ L3 <;> by_cases h4 : ({2} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} by decide] using hL3_join _ h2 _ h4
        · left; right; exact h4
        · left; left; exact h2
        · left; left; exact h2
      · by_cases h3 : ({0, 1} : Finset (Fin 3)) ∈ L3 <;> by_cases h5 : ({0, 2} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({0, 1} : Finset (Fin 3)) ∩ {0, 2} = {0} by decide] using hL3_meet _ h3 _ h5
        · left; right; exact h5
        · left; left; exact h3
        · left; left; exact h3
      · by_cases h3 : ({0, 1} : Finset (Fin 3)) ∈ L3 <;> by_cases h6 : ({1, 2} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({0, 1} : Finset (Fin 3)) ∩ {1, 2} = {1} by decide] using hL3_meet _ h3 _ h6
        · left; right; exact h6
        · left; left; exact h3
        · left; left; exact h3
      · by_cases h5 : ({0, 2} : Finset (Fin 3)) ∈ L3 <;> by_cases h6 : ({1, 2} : Finset (Fin 3)) ∈ L3
        · right; simpa [show ({0, 2} : Finset (Fin 3)) ∩ {1, 2} = {2} by decide] using hL3_meet _ h5 _ h6
        · left; right; exact h6
        · left; left; exact h5
        · left; left; exact h5
    refine ⟨maskSum3 b1 b2 b3 b4 b5 b6, check_r3 b1 b2 b3 b4 b5 b6 hvalid, ?_⟩
    rw [hmP0, pow_zero, one_mul]
    have hsum3 : ∑ W ∈ L, zC ^ (∑ t ∈ W, (e t).1.card) =
        ∑ W ∈ L3, zC ^ (∑ t ∈ W, (e (eq3.symm t)).1.card) := by
      symm
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro W _
        congr 1
        rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro t _
        simp
      · intro W1 _ W2 _ h
        exact Finset.map_injective eq3.toEmbedding h
    have hsum3_eq : ∑ W ∈ L3, zC ^ (∑ t ∈ W, (e (eq3.symm t)).1.card) =
        ∑ W : Finset (Fin 3), if W ∈ L3 then zC ^ (∑ t ∈ W, (e (eq3.symm t)).1.card) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext W
      simp
    rw [hsum3, hsum3_eq]
    have hU3_sum : (Finset.univ : Finset (Finset (Fin 3))) =
        {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, Finset.univ} := by
      decide
    rw [hU3_sum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Finset.sum_empty, Finset.sum_singleton, Fin.sum_univ_three, hk0, hk1, hk2]
    simp only [hL3_empty, hL3_univ, ↓reduceIte, maskSum3, evalEis_addPair, evalEis_addPair3,
      evalEis_zPow]
    have hb_eq : ∀ (S0 : Finset (Fin 3)) (k : Nat),
        (if S0 ∈ L3 then zC ^ k else 0) = evalEis (if decide (S0 ∈ L3) then zPow k else (0, 0)) := by
      intro S0 k
      by_cases hS : S0 ∈ L3
      · simp [hS, evalEis_zPow]
      · simp [hS, evalEis]
    rw [hb_eq {0} 2, hb_eq {1} 2, hb_eq {2} 2, hb_eq {0, 1} 4, hb_eq {0, 2} 4, hb_eq {1, 2} 4]
    ring

noncomputable def permM (A : V → Finset V) : ℂ :=
  ∑ σ : Equiv.Perm V, ∏ i : V, if i ∈ A (σ i) then zC else 1

lemma permM_eq_sum (A : V → Finset V) :
    permM A = ∑ σ : Equiv.Perm V, zC ^ (graphP σ ∩ Pof A).card := by
  apply Finset.sum_congr rfl
  intro σ _
  have hcard : (graphP σ ∩ Pof A).card = (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card := by
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      rw [Finset.mem_inter, mem_graphP] at he
      have hP : e.1 ∈ A e.2 := (Finset.mem_filter.1 he.2).2
      rw [← he.1] at hP
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_inter, mem_graphP] at he1 he2
      exact Prod.ext heq (by rw [← he1.1, ← he2.1, heq])
    · intro i hi
      have hA : i ∈ A (σ i) := (Finset.mem_filter.1 hi).2
      exact ⟨(i, σ i), Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩⟩, rfl⟩
  rw [hcard]
  have hprod : ∏ i : V, (if i ∈ A (σ i) then zC else (1 : ℂ)) =
      ∏ i ∈ Finset.univ.filter (fun i : V => i ∈ A (σ i)), zC := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rw [hprod, Finset.prod_const]

lemma sum_perm_over_partition (A : V → Finset V) (k : Nat)
    (F : Fin k → Finset (Finset (V × V)))
    (hPart : ∀ X, legalP X → ∃! i, X ∈ F i)
    (hLeg : ∀ i, ∀ X ∈ F i, legalP X) :
    permM A = ∑ i : Fin k, ∑ X ∈ F i, zC ^ (X ∩ Pof A).card := by
  rw [permM_eq_sum]
  let g : Equiv.Perm V → Fin k := fun σ => Classical.choose (hPart (graphP σ) (legalP_graphP σ))
  have hg_mem : ∀ σ, graphP σ ∈ F (g σ) := fun σ =>
    (Classical.choose_spec (hPart (graphP σ) (legalP_graphP σ))).1
  have hg_uniq : ∀ σ i, graphP σ ∈ F i → g σ = i := fun σ i hi =>
    ((Classical.choose_spec (hPart (graphP σ) (legalP_graphP σ))).2 i hi).symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_bij (fun σ _ => graphP σ)
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [← hσ.2]
    exact hg_mem σ
  · intro σ1 _ σ2 _ h
    exact graphP_inj h
  · intro X hX
    rcases eq_graphP_of_legalP (hLeg i X hX) with ⟨σ, rfl⟩
    exact ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg_uniq σ i hX⟩, rfl⟩
  · intro _ _; rfl

lemma cellCost_ge_hit_le_one (A : V → Finset V) :
    (Finset.univ.filter (fun σ : Equiv.Perm V =>
      (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1)).card ≤ cellCostAux A := by
  rcases cellCostAux_mem A with ⟨F, hPart, hPiece⟩
  let S := Finset.univ.filter (fun σ : Equiv.Perm V =>
    (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1)
  have hcard : ∀ σ ∈ S, (graphP σ ∩ Pof A).card ≤ 1 := by
    intro σ hσ
    have hle := (Finset.mem_filter.1 hσ).2
    have hbij : (graphP σ ∩ Pof A).card =
        (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card := by
      apply Finset.card_bij (fun e _ => e.1)
      · intro e he
        rw [Finset.mem_inter, mem_graphP] at he
        have hP : e.1 ∈ A e.2 := (Finset.mem_filter.1 he.2).2
        rw [← he.1] at hP
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP⟩
      · intro e1 he1 e2 he2 heq
        rw [Finset.mem_inter, mem_graphP] at he1 he2
        exact Prod.ext heq (by rw [← he1.1, ← he2.1, heq])
      · intro i hi
        have hA : i ∈ A (σ i) := (Finset.mem_filter.1 hi).2
        exact ⟨(i, σ i), Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hA⟩⟩, rfl⟩
    omega
  let g : Equiv.Perm V → Fin (cellCostAux A) := fun σ =>
    Classical.choose (hPart (graphP σ) (legalP_graphP σ))
  have hinj : ∀ σ₁ ∈ S, ∀ σ₂ ∈ S, g σ₁ = g σ₂ → σ₁ = σ₂ := by
    intro σ₁ h1 σ₂ h2 heq
    have hm1 : graphP σ₁ ∈ F (g σ₁) :=
      (Classical.choose_spec (hPart (graphP σ₁) (legalP_graphP σ₁))).1
    have hm2 : graphP σ₂ ∈ F (g σ₁) := by
      rw [heq]
      exact (Classical.choose_spec (hPart (graphP σ₂) (legalP_graphP σ₂))).1
    rcases hPiece (g σ₁) with ⟨_, hLeg, hCl⟩
    have hle1 := piece_hit_le_one (Pof A) (F (g σ₁)) hLeg hCl
    rw [Finset.card_le_one] at hle1
    have hgp := hle1 (graphP σ₁) (Finset.mem_filter.2 ⟨hm1, hcard σ₁ h1⟩)
      (graphP σ₂) (Finset.mem_filter.2 ⟨hm2, hcard σ₂ h2⟩)
    exact graphP_inj hgp
  calc S.card ≤ (Finset.univ : Finset (Fin (cellCostAux A))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = cellCostAux A := Finset.card_fin _

lemma cellCost_ge_im_perm (A : V → Finset V) :
    (permM A).im ≤ (cellCostAux A : ℝ) := by
  rcases cellCostAux_mem A with ⟨F, hPart, hPiece⟩
  rw [sum_perm_over_partition A (cellCostAux A) F hPart (fun i => (hPiece i).2.1)]
  rw [Complex.im_sum]
  have hle : ∑ i : Fin (cellCostAux A), (∑ X ∈ F i, zC ^ (X ∩ Pof A).card).im ≤
      ∑ _i : Fin (cellCostAux A), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    rcases hPiece i with ⟨hNe, hLeg, hCl⟩
    rcases piece_sum_good (Pof A) (F i) hNe hLeg hCl with ⟨p, hp, heq⟩
    rw [heq]
    exact evalEis_im_le_one p hp
  simpa using hle

lemma cellCost_ge_rot_re_perm (A : V → Finset V) (Φ : ℝ)
    (h1 : Real.pi / 2 ≤ Φ) (h2 : Φ ≤ 3 * Real.pi / 2) :
    ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * permM A).re ≤ (cellCostAux A : ℝ) := by
  rcases cellCostAux_mem A with ⟨F, hPart, hPiece⟩
  rw [sum_perm_over_partition A (cellCostAux A) F hPart (fun i => (hPiece i).2.1)]
  rw [Finset.mul_sum, Complex.re_sum]
  have hle : ∑ i : Fin (cellCostAux A),
      ((⟨Real.cos Φ, -Real.sin Φ⟩ : ℂ) * ∑ X ∈ F i, zC ^ (X ∩ Pof A).card).re ≤
      ∑ _i : Fin (cellCostAux A), (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    rcases hPiece i with ⟨hNe, hLeg, hCl⟩
    rcases piece_sum_good (Pof A) (F i) hNe hLeg hCl with ⟨p, hp, heq⟩
    rw [heq]
    exact evalEis_rot_re_le_one p hp Φ h1 h2
  simpa using hle

lemma cellCost_const (T : Finset V) : 720 ≤ cellCostAux (fun _ => T) := by
  let A : V → Finset V := fun _ => T
  rcases cellCostAux_mem A with ⟨F, hPart, hPiece⟩
  have hcard_eq : ∀ σ : Equiv.Perm V, (graphP σ ∩ Pof A).card = T.card := by
    intro σ
    apply Finset.card_bij (fun e _ => e.1)
    · intro e he
      rw [Finset.mem_inter, mem_graphP] at he
      exact (Finset.mem_filter.1 he.2).2
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_inter, mem_graphP] at he1 he2
      exact Prod.ext heq (by rw [← he1.1, ← he2.1, heq])
    · intro i hi
      exact ⟨(i, σ i), Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
  have hgraph_card : ∀ σ : Equiv.Perm V, (graphP σ).card = 6 := by
    intro σ
    rw [← Fintype.card_fin 6]
    apply Finset.card_bij (fun e _ => e.1)
    · intro _ _; exact Finset.mem_univ _
    · intro e1 he1 e2 he2 heq
      rw [mem_graphP] at he1 he2
      exact Prod.ext heq (by rw [← he1, ← he2, heq])
    · intro i _; exact ⟨(i, σ i), (mem_graphP σ _ _).2 rfl, rfl⟩
  let g : Equiv.Perm V → Fin (cellCostAux A) := fun σ =>
    Classical.choose (hPart (graphP σ) (legalP_graphP σ))
  have hinj : ∀ σ₁ ∈ (Finset.univ : Finset (Equiv.Perm V)),
      ∀ σ₂ ∈ (Finset.univ : Finset (Equiv.Perm V)), g σ₁ = g σ₂ → σ₁ = σ₂ := by
    intro σ₁ _ σ₂ _ heq
    have hm1 : graphP σ₁ ∈ F (g σ₁) :=
      (Classical.choose_spec (hPart (graphP σ₁) (legalP_graphP σ₁))).1
    have hm2 : graphP σ₂ ∈ F (g σ₁) := by
      rw [heq]
      exact (Classical.choose_spec (hPart (graphP σ₂) (legalP_graphP σ₂))).1
    rcases hPiece (g σ₁) with ⟨_, hLeg, hCl⟩
    have hJoin := (hCl _ hm1 _ hm2).1
    rcases eq_graphP_of_legalP (hLeg _ hJoin) with ⟨ρ, hρ⟩
    have h1 : (graphP σ₁ ∩ Pof A).card = T.card := hcard_eq σ₁
    have hJ : (joinP (Pof A) (graphP σ₁) (graphP σ₂) ∩ Pof A).card = T.card := by
      rw [hρ]; exact hcard_eq ρ
    rw [joinP_inter] at hJ
    have heq_inter : graphP σ₁ ∩ Pof A = graphP σ₁ ∩ Pof A ∪ graphP σ₂ ∩ Pof A :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have h2sub1 : graphP σ₂ ∩ Pof A ⊆ graphP σ₁ ∩ Pof A := by
      rw [heq_inter]; exact Finset.subset_union_right
    have h2 : (graphP σ₂ ∩ Pof A).card = T.card := hcard_eq σ₂
    have heq_p : graphP σ₂ ∩ Pof A = graphP σ₁ ∩ Pof A :=
      Finset.eq_of_subset_of_card_le h2sub1 (by omega)
    have hMeet := (hCl _ hm1 _ hm2).2
    rcases eq_graphP_of_legalP (hLeg _ hMeet) with ⟨ρ', hρ'⟩
    have hM : (meetP (Pof A) (graphP σ₁) (graphP σ₂) ∩ Pof A).card = T.card := by
      rw [hρ']; exact hcard_eq ρ'
    have hM_sdiff : (meetP (Pof A) (graphP σ₁) (graphP σ₂) \ Pof A).card = 6 - T.card := by
      have hc1 : (graphP ρ' ∩ Pof A).card + (graphP ρ' \ Pof A).card = 6 := by
        rw [Finset.card_inter_add_card_sdiff, hgraph_card ρ']
      rw [← hρ'] at hc1
      omega
    have h1_sdiff : (graphP σ₁ \ Pof A).card = 6 - T.card := by
      have hc1 : (graphP σ₁ ∩ Pof A).card + (graphP σ₁ \ Pof A).card = 6 := by
        rw [Finset.card_inter_add_card_sdiff, hgraph_card σ₁]
      omega
    have h2_sdiff : (graphP σ₂ \ Pof A).card = 6 - T.card := by
      have hc1 : (graphP σ₂ ∩ Pof A).card + (graphP σ₂ \ Pof A).card = 6 := by
        rw [Finset.card_inter_add_card_sdiff, hgraph_card σ₂]
      omega
    rw [meetP_sdiff] at hM_sdiff
    have heq_sd1 : graphP σ₁ \ Pof A = graphP σ₁ \ Pof A ∪ graphP σ₂ \ Pof A :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have h2sd1 : graphP σ₂ \ Pof A ⊆ graphP σ₁ \ Pof A := by
      rw [heq_sd1]; exact Finset.subset_union_right
    have heq_s : graphP σ₂ \ Pof A = graphP σ₁ \ Pof A :=
      Finset.eq_of_subset_of_card_le h2sd1 (by omega)
    have hgp : graphP σ₁ = graphP σ₂ := by
      ext e
      by_cases he : e ∈ Pof A
      · have : e ∈ graphP σ₁ ∩ Pof A ↔ e ∈ graphP σ₂ ∩ Pof A := by rw [heq_p]
        simpa [he] using this
      · have : e ∈ graphP σ₁ \ Pof A ↔ e ∈ graphP σ₂ \ Pof A := by rw [heq_s]
        simpa [he] using this
    exact graphP_inj hgp
  calc 720 = Fintype.card (Equiv.Perm V) := by rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    _ = (Finset.univ : Finset (Equiv.Perm V)).card := rfl
    _ ≤ (Finset.univ : Finset (Fin (cellCostAux A))).card :=
        Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    _ = cellCostAux A := Finset.card_fin _

lemma cellCost_compl (A : V → Finset V) :
    cellCostAux (fun j => Finset.univ \ A j) = cellCostAux A := by
  have hP : Pof (fun j => Finset.univ \ A j) = Finset.univ \ Pof A := by
    ext ⟨i, j⟩
    simp [Pof]
  have hset : ∀ X Y,
      joinP (Finset.univ \ Pof A) X Y = meetP (Pof A) X Y ∧
      meetP (Finset.univ \ Pof A) X Y = joinP (Pof A) X Y := by
    intro X Y
    constructor
    · ext e; simp [joinP, meetP]; tauto
    · ext e; simp [joinP, meetP]; tauto
  unfold cellCostAux
  apply congrArg sInf
  ext k
  rw [hP]
  constructor
  · rintro ⟨F, hPart, hPiece⟩
    refine ⟨F, hPart, fun i => ?_⟩
    rcases hPiece i with ⟨hNe, hLeg, hCl⟩
    refine ⟨hNe, hLeg, fun X hX Y hY => ?_⟩
    rcases hCl X hX Y hY with ⟨h1, h2⟩
    rcases hset X Y with ⟨hj, hm⟩
    exact ⟨hm ▸ h2, hj ▸ h1⟩
  · rintro ⟨F, hPart, hPiece⟩
    refine ⟨F, hPart, fun i => ?_⟩
    rcases hPiece i with ⟨hNe, hLeg, hCl⟩
    refine ⟨hNe, hLeg, fun X hX Y hY => ?_⟩
    rcases hCl X hX Y hY with ⟨h1, h2⟩
    rcases hset X Y with ⟨hj, hm⟩
    exact ⟨hj ▸ h2, hm ▸ h1⟩

end ClassicalPart

lemma tan_ne_pi_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    ∀ k : ℤ, x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
  intro k heq
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    nlinarith [Real.pi_pos]

lemma tan_nonneg_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    0 ≤ Real.tan x := by
  have h := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx0
  simpa using h

lemma tan_le_one_of_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 4) :
    Real.tan x ≤ 1 := by
  have h := Real.strictMonoOn_tan.monotoneOn
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx1
  simpa [Real.tan_pi_div_four] using h

lemma tan_add_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Real.pi / 4) :
    Real.tan a + Real.tan b ≤ Real.tan (a + b) := by
  have ha1 : a ≤ Real.pi / 4 := by linarith
  have hb1 : b ≤ Real.pi / 4 := by linarith
  rw [Real.tan_add (Or.inl ⟨tan_ne_pi_div_two ha ha1, tan_ne_pi_div_two hb hb1⟩)]
  have hta0 := tan_nonneg_of_Icc ha ha1
  have htb0 := tan_nonneg_of_Icc hb hb1
  have hta1 := tan_le_one_of_Icc ha ha1
  have htb1 := tan_le_one_of_Icc hb hb1
  have hprod0 : 0 ≤ Real.tan a * Real.tan b := mul_nonneg hta0 htb0
  have hprod_lt : Real.tan a * Real.tan b < 1 := by
    by_cases haeq : a = Real.pi / 4
    · have hb0 : b = 0 := by linarith
      simp [hb0]
    · have halt : a < Real.pi / 4 := lt_of_le_of_ne ha1 haeq
      have htalt : Real.tan a < 1 := by
        have h := Real.strictMonoOn_tan
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ halt
        simpa [Real.tan_pi_div_four] using h
      nlinarith
  have hden : 0 < 1 - Real.tan a * Real.tan b := by linarith
  rw [le_div_iff₀ hden]
  have hsum0 : 0 ≤ Real.tan a + Real.tan b := add_nonneg hta0 htb0
  nlinarith

lemma tan_sum_univ_le (θ : V → ℝ)
    (h0 : ∀ i : V, 0 ≤ θ i) (hs : ∑ i : V, θ i ≤ Real.pi / 4) :
    ∑ i : V, Real.tan (θ i) ≤ 1 := by
  rw [Fin.sum_univ_six] at hs ⊢
  have h01 := tan_add_ge (a := θ 0) (b := θ 1) (h0 0) (h0 1) (by linarith [h0 2, h0 3, h0 4, h0 5])
  have h012 := tan_add_ge (a := θ 0 + θ 1) (b := θ 2)
    (by linarith [h0 0, h0 1]) (h0 2) (by linarith [h0 3, h0 4, h0 5])
  have h34 := tan_add_ge (a := θ 3) (b := θ 4) (h0 3) (h0 4) (by linarith [h0 0, h0 1, h0 2, h0 5])
  have h345 := tan_add_ge (a := θ 3 + θ 4) (b := θ 5)
    (by linarith [h0 3, h0 4]) (h0 5) (by linarith [h0 0, h0 1, h0 2])
  have hall := tan_add_ge (a := θ 0 + θ 1 + θ 2) (b := θ 3 + θ 4 + θ 5)
    (by linarith [h0 0, h0 1, h0 2]) (by linarith [h0 3, h0 4, h0 5]) (by linarith)
  have hassoc : θ 0 + θ 1 + θ 2 + (θ 3 + θ 4 + θ 5) = θ 0 + θ 1 + θ 2 + θ 3 + θ 4 + θ 5 := by ring
  rw [hassoc] at hall
  have hle1 := tan_le_one_of_Icc (by linarith [h0 0, h0 1, h0 2, h0 3, h0 4, h0 5]) hs
  linarith

lemma cos_mul_cos_le (a b : ℝ) :
    Real.cos a * Real.cos b ≤ Real.cos ((a + b) / 2) ^ 2 := by
  have h1 := Real.two_mul_cos_mul_cos a b
  have h2 := Real.cos_le_one (a - b)
  have h3 := Real.cos_two_mul ((a + b) / 2)
  have heq : 2 * ((a + b) / 2) = a + b := by ring
  rw [heq] at h3
  linarith

lemma cos_prod_le_cos_avg (x : V → ℝ)
    (hx : ∀ i : V, -(Real.pi / 6) ≤ x i ∧ x i ≤ Real.pi / 6) :
    ∏ i : V, Real.cos (x i) ≤ Real.cos ((∑ i : V, x i) / 6) ^ 6 := by
  let μ := (∑ i : V, x i) / 6
  have hcos_pos : ∀ y : ℝ, -(Real.pi / 6) ≤ y → y ≤ Real.pi / 6 → 0 < Real.cos y := by
    intro y hy1 hy2
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hμ_bd : -(Real.pi / 6) ≤ μ ∧ μ ≤ Real.pi / 6 := by
    have hs1 : -(Real.pi) ≤ ∑ i : V, x i := by
      calc -(Real.pi) = ∑ _i : V, -(Real.pi / 6) := by simp; ring
        _ ≤ ∑ i : V, x i := Finset.sum_le_sum fun i _ => (hx i).1
    have hs2 : ∑ i : V, x i ≤ Real.pi := by
      calc ∑ i : V, x i ≤ ∑ _i : V, (Real.pi / 6) := Finset.sum_le_sum fun i _ => (hx i).2
        _ = Real.pi := by simp; ring
    exact ⟨by dsimp [μ]; linarith, by dsimp [μ]; linarith⟩
  let a01 := (x 0 + x 1) / 2
  let a23 := (x 2 + x 3) / 2
  let a45 := (x 4 + x 5) / 2
  let b03 := (a01 + a23) / 2
  let b4μ := (a45 + μ) / 2
  have ha01_pos : 0 ≤ Real.cos a01 := le_of_lt (hcos_pos a01 (by dsimp [a01]; linarith [(hx 0).1, (hx 1).1]) (by dsimp [a01]; linarith [(hx 0).2, (hx 1).2]))
  have ha23_pos : 0 ≤ Real.cos a23 := le_of_lt (hcos_pos a23 (by dsimp [a23]; linarith [(hx 2).1, (hx 3).1]) (by dsimp [a23]; linarith [(hx 2).2, (hx 3).2]))
  have ha45_pos : 0 ≤ Real.cos a45 := le_of_lt (hcos_pos a45 (by dsimp [a45]; linarith [(hx 4).1, (hx 5).1]) (by dsimp [a45]; linarith [(hx 4).2, (hx 5).2]))
  have hb03_pos : 0 ≤ Real.cos b03 := le_of_lt (hcos_pos b03 (by dsimp [b03, a01, a23]; linarith [(hx 0).1, (hx 1).1, (hx 2).1, (hx 3).1]) (by dsimp [b03, a01, a23]; linarith [(hx 0).2, (hx 1).2, (hx 2).2, (hx 3).2]))
  have hb4μ_pos : 0 ≤ Real.cos b4μ := le_of_lt (hcos_pos b4μ (by dsimp [b4μ, a45]; linarith [(hx 4).1, (hx 5).1, hμ_bd.1]) (by dsimp [b4μ, a45]; linarith [(hx 4).2, (hx 5).2, hμ_bd.2]))
  have hc0 : 0 ≤ Real.cos (x 0) := le_of_lt (hcos_pos _ (hx 0).1 (hx 0).2)
  have hc1 : 0 ≤ Real.cos (x 1) := le_of_lt (hcos_pos _ (hx 1).1 (hx 1).2)
  have hc2 : 0 ≤ Real.cos (x 2) := le_of_lt (hcos_pos _ (hx 2).1 (hx 2).2)
  have hc3 : 0 ≤ Real.cos (x 3) := le_of_lt (hcos_pos _ (hx 3).1 (hx 3).2)
  have hc4 : 0 ≤ Real.cos (x 4) := le_of_lt (hcos_pos _ (hx 4).1 (hx 4).2)
  have hc5 : 0 ≤ Real.cos (x 5) := le_of_lt (hcos_pos _ (hx 5).1 (hx 5).2)
  have hcμ : 0 < Real.cos μ := hcos_pos _ hμ_bd.1 hμ_bd.2
  have h01 : Real.cos (x 0) * Real.cos (x 1) ≤ Real.cos a01 ^ 2 := cos_mul_cos_le (x 0) (x 1)
  have h23 : Real.cos (x 2) * Real.cos (x 3) ≤ Real.cos a23 ^ 2 := cos_mul_cos_le (x 2) (x 3)
  have h45 : Real.cos (x 4) * Real.cos (x 5) ≤ Real.cos a45 ^ 2 := cos_mul_cos_le (x 4) (x 5)
  have hm01 : Real.cos a01 * Real.cos a23 ≤ Real.cos b03 ^ 2 := cos_mul_cos_le a01 a23
  have hm4μ : Real.cos a45 * Real.cos μ ≤ Real.cos b4μ ^ 2 := cos_mul_cos_le a45 μ
  have havg : (b03 + b4μ) / 2 = μ := by
    dsimp [b03, b4μ, a01, a23, a45, μ]
    rw [Fin.sum_univ_six]
    ring
  have hm03 : Real.cos b03 * Real.cos b4μ ≤ Real.cos μ ^ 2 := by
    rw [← havg]
    exact cos_mul_cos_le b03 b4μ
  have hstep1 : (∏ i : V, Real.cos (x i)) * Real.cos μ ^ 2 ≤
      (Real.cos a01 * Real.cos a23) ^ 2 * (Real.cos a45 * Real.cos μ) ^ 2 := by
    have hp6 : ∏ i : V, Real.cos (x i) =
        (Real.cos (x 0) * Real.cos (x 1)) * (Real.cos (x 2) * Real.cos (x 3)) *
          (Real.cos (x 4) * Real.cos (x 5)) := by
      rw [Fin.prod_univ_six]; ring
    rw [hp6]
    have ha : (Real.cos (x 0) * Real.cos (x 1)) * (Real.cos (x 2) * Real.cos (x 3)) ≤
        (Real.cos a01 * Real.cos a23) ^ 2 := by
      calc (Real.cos (x 0) * Real.cos (x 1)) * (Real.cos (x 2) * Real.cos (x 3))
          ≤ Real.cos a01 ^ 2 * Real.cos a23 ^ 2 :=
            mul_le_mul h01 h23 (mul_nonneg hc2 hc3) (sq_nonneg _)
        _ = (Real.cos a01 * Real.cos a23) ^ 2 := by ring
    have hb : (Real.cos (x 4) * Real.cos (x 5)) * Real.cos μ ^ 2 ≤
        (Real.cos a45 * Real.cos μ) ^ 2 := by
      calc (Real.cos (x 4) * Real.cos (x 5)) * Real.cos μ ^ 2
          ≤ Real.cos a45 ^ 2 * Real.cos μ ^ 2 :=
            mul_le_mul_of_nonneg_right h45 (sq_nonneg _)
        _ = (Real.cos a45 * Real.cos μ) ^ 2 := by ring
    calc ((Real.cos (x 0) * Real.cos (x 1)) * (Real.cos (x 2) * Real.cos (x 3)) *
          (Real.cos (x 4) * Real.cos (x 5))) * Real.cos μ ^ 2
        = ((Real.cos (x 0) * Real.cos (x 1)) * (Real.cos (x 2) * Real.cos (x 3))) *
          ((Real.cos (x 4) * Real.cos (x 5)) * Real.cos μ ^ 2) := by ring
      _ ≤ (Real.cos a01 * Real.cos a23) ^ 2 * (Real.cos a45 * Real.cos μ) ^ 2 :=
          mul_le_mul ha hb (mul_nonneg (mul_nonneg hc4 hc5) (sq_nonneg _)) (sq_nonneg _)
  have hstep2 : (Real.cos a01 * Real.cos a23) ^ 2 * (Real.cos a45 * Real.cos μ) ^ 2 ≤
      (Real.cos b03 * Real.cos b4μ) ^ 4 := by
    have ha := pow_le_pow_left₀ (mul_nonneg ha01_pos ha23_pos) hm01 2
    have hb := pow_le_pow_left₀ (mul_nonneg ha45_pos (le_of_lt hcμ)) hm4μ 2
    calc (Real.cos a01 * Real.cos a23) ^ 2 * (Real.cos a45 * Real.cos μ) ^ 2
        ≤ (Real.cos b03 ^ 2) ^ 2 * (Real.cos b4μ ^ 2) ^ 2 :=
          mul_le_mul ha hb (sq_nonneg _) (sq_nonneg _)
      _ = (Real.cos b03 * Real.cos b4μ) ^ 4 := by ring
  have hstep3 : (Real.cos b03 * Real.cos b4μ) ^ 4 ≤ Real.cos μ ^ 8 := by
    calc (Real.cos b03 * Real.cos b4μ) ^ 4
        ≤ (Real.cos μ ^ 2) ^ 4 := pow_le_pow_left₀ (mul_nonneg hb03_pos hb4μ_pos) hm03 4
      _ = Real.cos μ ^ 8 := by ring
  have h8 : (∏ i : V, Real.cos (x i)) * Real.cos μ ^ 2 ≤ Real.cos μ ^ 6 * Real.cos μ ^ 2 := by
    calc (∏ i : V, Real.cos (x i)) * Real.cos μ ^ 2
        ≤ Real.cos μ ^ 8 := le_trans hstep1 (le_trans hstep2 hstep3)
      _ = Real.cos μ ^ 6 * Real.cos μ ^ 2 := by ring
  exact le_of_mul_le_mul_right h8 (sq_pos_of_pos hcμ)

lemma cos_pi_div_nine_lt : Real.cos (Real.pi / 9) ^ 6 < Real.sqrt 2 / 2 := by
  let c := Real.cos (Real.pi / 9)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_gt : 1 / 2 < c := by
    have h := Real.strictAntiOn_cos
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (show Real.pi / 9 < Real.pi / 3 by linarith [Real.pi_pos])
    simpa [Real.cos_pi_div_three] using h
  have h3c : 4 * c ^ 3 - 3 * c = 1 / 2 := by
    have h := Real.cos_three_mul (Real.pi / 9)
    have heq : 3 * (Real.pi / 9) = Real.pi / 3 := by ring
    rw [heq, Real.cos_pi_div_three] at h
    exact h.symm
  have hc_lt : c < 47 / 50 := by
    by_contra hge
    push Not at hge
    have h1 : 4 * (47 / 50 : ℝ) ^ 3 - 3 * (47 / 50 : ℝ) ≤ 4 * c ^ 3 - 3 * c := by
      have hfac : (4 * c ^ 3 - 3 * c) - (4 * (47 / 50 : ℝ) ^ 3 - 3 * (47 / 50 : ℝ)) =
          (c - 47 / 50) * (4 * (c ^ 2 + c * (47 / 50) + (47 / 50) ^ 2) - 3) := by ring
      have hpos1 : 0 ≤ c - 47 / 50 := by linarith
      have hpos2 : 0 ≤ 4 * (c ^ 2 + c * (47 / 50) + (47 / 50) ^ 2) - 3 := by nlinarith
      linarith [mul_nonneg hpos1 hpos2]
    rw [h3c] at h1
    norm_num at h1
  have h6 : c ^ 6 < (47 / 50 : ℝ) ^ 6 := pow_lt_pow_left₀ hc_lt (le_of_lt hc_pos) (by norm_num)
  have h12 : ((47 / 50 : ℝ) ^ 6) ^ 2 < 1 / 2 := by norm_num
  have hsqrt : (47 / 50 : ℝ) ^ 6 < Real.sqrt 2 / 2 := by
    rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    nlinarith
  exact lt_trans h6 hsqrt

lemma cos_pi_div_twelve_lt : Real.cos (Real.pi / 12) ^ 6 < Real.sqrt 3 / 2 := by
  let c := Real.cos (Real.pi / 12)
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h2c : 2 * c ^ 2 - 1 = Real.sqrt 3 / 2 := by
    have h := Real.cos_two_mul (Real.pi / 12)
    have heq : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
    rw [heq, Real.cos_pi_div_six] at h
    exact h.symm
  have hc2_lt : c ^ 2 < 15 / 16 := by
    have hs : Real.sqrt 3 < 7 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hc6_lt : c ^ 6 < (15 / 16 : ℝ) ^ 3 := by
    have heq : c ^ 6 = (c ^ 2) ^ 3 := by ring
    rw [heq]
    exact pow_lt_pow_left₀ hc2_lt (sq_nonneg c) (by norm_num)
  have hsqrt : (15 / 16 : ℝ) ^ 3 < Real.sqrt 3 / 2 := by
    rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num)]
    norm_num
  exact lt_trans hc6_lt hsqrt

noncomputable def massAux (w : Finset V → Nat) : Nat := Finset.univ.sum w

noncomputable def hitSum (w : Finset V → Nat) (i : V) : Nat :=
  (Finset.univ.filter (fun T : Finset V => i ∈ T)).sum w

noncomputable def totalAux (w : Finset V → Nat) : Nat :=
  Finset.univ.sum (fun A : V → Finset V =>
    cellCostAux A * Finset.univ.prod (fun j => w (A j)))

lemma hitSum_le_massAux (w : Finset V → Nat) (i : V) : hitSum w i ≤ massAux w := by
  apply Finset.sum_le_sum_of_subset
  intro T _; exact Finset.mem_univ T

lemma perm_expectation (w : Finset V → Nat) :
    ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℂ)) * permM A =
      (720 : ℂ) * ∏ i : V, (((massAux w : ℂ) - (hitSum w i : ℂ)) + (hitSum w i : ℂ) * zC) := by
  have h1 : ∀ A : V → Finset V,
      (∏ j : V, (w (A j) : ℂ)) * permM A =
        ∑ σ : Equiv.Perm V, ∏ j : V, (w (A j) : ℂ) * (if σ.symm j ∈ A j then zC else 1) := by
    intro A
    simp only [permM, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    have hcomp : ∏ i : V, (if i ∈ A (σ i) then zC else (1 : ℂ)) =
        ∏ j : V, (if σ.symm j ∈ A j then zC else (1 : ℂ)) := by
      have := Equiv.prod_comp σ.symm (fun j => if j ∈ A (σ j) then zC else (1 : ℂ))
      simpa using this.symm
    rw [hcomp, ← Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hσ : ∀ σ : Equiv.Perm V,
      ∑ A : V → Finset V, ∏ j : V, (w (A j) : ℂ) * (if σ.symm j ∈ A j then zC else 1) =
        ∏ i : V, (((massAux w : ℂ) - (hitSum w i : ℂ)) + (hitSum w i : ℂ) * zC) := by
    intro σ
    rw [← Fintype.prod_sum (fun j T => (w T : ℂ) * (if σ.symm j ∈ T then zC else 1))]
    have hreidx := Equiv.prod_comp σ (fun j => ∑ T : Finset V, (w T : ℂ) * (if σ.symm j ∈ T then zC else 1))
    rw [← hreidx]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Equiv.symm_apply_apply]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
      (fun T => i ∈ T) (fun T => (w T : ℂ) * (if i ∈ T then zC else 1))
    rw [← hsplit]
    have hs1 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => i ∈ T),
        (w T : ℂ) * (if i ∈ T then zC else 1) = (hitSum w i : ℂ) * zC := by
      trans ∑ T ∈ Finset.univ.filter (fun T : Finset V => i ∈ T), (w T : ℂ) * zC
      · apply Finset.sum_congr rfl
        intro T hT
        simp only [(Finset.mem_filter.1 hT).2, ↓reduceIte]
      · rw [← Finset.sum_mul]
        simp only [hitSum, Nat.cast_sum]
    have hs2 : ∑ T ∈ Finset.univ.filter (fun T : Finset V => ¬ i ∈ T),
        (w T : ℂ) * (if i ∈ T then zC else 1) = (massAux w : ℂ) - (hitSum w i : ℂ) := by
      trans ∑ T ∈ Finset.univ.filter (fun T : Finset V => ¬ i ∈ T), (w T : ℂ)
      · apply Finset.sum_congr rfl
        intro T hT
        simp only [(Finset.mem_filter.1 hT).2, ↓reduceIte, mul_one]
      · have hms := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
          (fun T => i ∈ T) (fun T => (w T : ℂ))
        have hhit : ∑ T ∈ Finset.univ.filter (fun T : Finset V => i ∈ T), (w T : ℂ) = (hitSum w i : ℂ) := by
          simp only [hitSum, Nat.cast_sum]
        have htot : ∑ T : Finset V, (w T : ℂ) = (massAux w : ℂ) := by
          simp only [massAux, Nat.cast_sum]
        rw [hhit, htot] at hms
        exact eq_sub_of_add_eq' hms
    rw [hs1, hs2, add_comm]
  trans ∑ _σ : Equiv.Perm V,
      ∏ i : V, (((massAux w : ℂ) - (hitSum w i : ℂ)) + (hitSum w i : ℂ) * zC)
  · apply Finset.sum_congr rfl
    intro σ _
    exact hσ σ
  · have h720 : ((Nat.factorial 6 : Nat) : ℂ) = 720 := by norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, h720]

lemma hit_le_one_expectation (w : Finset V → Nat) :
    (720 : ℝ) * (massAux w : ℝ) ^ 6 -
      (720 : ℝ) * (massAux w : ℝ) ^ 4 *
        ∑ i : V, ∑ j : V, (if i < j then (hitSum w i : ℝ) * (hitSum w j : ℝ) else 0) ≤
      (totalAux w : ℝ) := by
  have hpt : ∀ (A : V → Finset V) (σ : Equiv.Perm V),
      1 - ∑ i : V, ∑ j : V, (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) ≤
        if (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1 then 1 else 0 := by
    intro A σ
    by_cases hle : (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1
    · rw [if_pos hle]
      have hnn : 0 ≤ ∑ i : V, ∑ j : V,
          (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) := by
        apply Finset.sum_nonneg; intro i _
        apply Finset.sum_nonneg; intro j _
        split_ifs <;> norm_num
      linarith
    · rw [if_neg hle]
      have hlt : 1 < (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card := by omega
      rcases Finset.one_lt_card.1 hlt with ⟨a, ha, b, hb, hab⟩
      rw [Finset.mem_filter] at ha hb
      have hge1 : (1 : ℝ) ≤ ∑ i : V, ∑ j : V,
          (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) := by
        rcases lt_or_gt_of_ne hab with hlt_ab | hlt_ba
        · have h1 : (1 : ℝ) ≤ ∑ j : V, (if a < j ∧ a ∈ A (σ a) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) := by
            have := Finset.single_le_sum (f := fun j : V =>
                if a < j ∧ a ∈ A (σ a) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ b)
            simpa [hlt_ab, ha.2, hb.2] using this
          have h2 : ∑ j : V, (if a < j ∧ a ∈ A (σ a) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) ≤
              ∑ i : V, ∑ j : V, (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) :=
            Finset.single_le_sum
              (f := fun i : V => ∑ j : V, if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)
              (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
              (Finset.mem_univ a)
          exact le_trans h1 h2
        · have h1 : (1 : ℝ) ≤ ∑ j : V, (if b < j ∧ b ∈ A (σ b) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) := by
            have := Finset.single_le_sum (f := fun j : V =>
                if b < j ∧ b ∈ A (σ b) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)
              (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ a)
            simpa [hlt_ba, ha.2, hb.2] using this
          have h2 : ∑ j : V, (if b < j ∧ b ∈ A (σ b) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) ≤
              ∑ i : V, ∑ j : V, (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) :=
            Finset.single_le_sum
              (f := fun i : V => ∑ j : V, if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)
              (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
              (Finset.mem_univ b)
          exact le_trans h1 h2
      linarith
  have hA_bd : ∀ A : V → Finset V,
      (720 : ℝ) - ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
        (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) ≤ (cellCostAux A : ℝ) := by
    intro A
    have hsum_σ := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hpt A σ)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin] at hsum_σ
    have hcost : ∑ σ : Equiv.Perm V,
        (if (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1 then (1 : ℝ) else 0) ≤
        (cellCostAux A : ℝ) := by
      have hf : ∑ σ : Equiv.Perm V,
          (if (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1 then (1 : ℝ) else 0) =
          ((Finset.univ.filter (fun σ : Equiv.Perm V =>
            (Finset.univ.filter (fun i : V => i ∈ A (σ i))).card ≤ 1)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hf]
      exact_mod_cast cellCost_ge_hit_le_one A
    have h720 : ((6 : Nat).factorial : ℝ) = 720 := by norm_num
    rw [nsmul_eq_mul, h720, mul_one] at hsum_σ
    exact le_trans hsum_σ hcost
  have havg : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
      ((720 : ℝ) - ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
        (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) ≤ (totalAux w : ℝ) := by
    have h1 : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
        ((720 : ℝ) - ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
          (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) ≤
        ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) * (cellCostAux A : ℝ) :=
      Finset.sum_le_sum (fun A _ =>
        mul_le_mul_of_nonneg_left (hA_bd A) (Finset.prod_nonneg fun k _ => Nat.cast_nonneg _))
    have htot : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) * (cellCostAux A : ℝ) =
        (totalAux w : ℝ) := by
      simp only [totalAux, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
      apply Finset.sum_congr rfl
      intro A _
      ring
    rwa [htot] at h1
  have hmass_sum : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) = (massAux w : ℝ) ^ 6 := by
    rw [← Fintype.prod_sum (fun (_ : V) (T : Finset V) => (w T : ℝ))]
    simp only [massAux, Nat.cast_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpair_sum : ∀ (σ : Equiv.Perm V) (i j : V), i < j →
      ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
        (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) =
        (massAux w : ℝ) ^ 4 * (hitSum w i : ℝ) * (hitSum w j : ℝ) := by
    intro σ i j hij
    have hne : σ i ≠ σ j := fun h => ne_of_lt hij (σ.injective h)
    have hprod_eq : ∀ A : V → Finset V,
        (∏ k : V, (w (A k) : ℝ)) *
          (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) =
          ∏ k : V, (w (A k) : ℝ) *
            (if k = σ i then (if i ∈ A k then (1 : ℝ) else 0)
             else if k = σ j then (if j ∈ A k then (1 : ℝ) else 0) else 1) := by
      intro A
      let f : V → ℝ := fun k => if k = σ i then (if i ∈ A k then (1 : ℝ) else 0)
        else if k = σ j then (if j ∈ A k then (1 : ℝ) else 0) else 1
      have hk1 : ∏ k : V, f k =
          (if i ∈ A (σ i) then (1 : ℝ) else 0) * (if j ∈ A (σ j) then (1 : ℝ) else 0) := by
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ (σ i))]
        have hj_mem : σ j ∈ Finset.univ.erase (σ i) := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase (Finset.univ.erase (σ i)) f hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase (σ i)).erase (σ j), f k = 1 := by
          apply Finset.prod_eq_one
          intro k hk
          have hk2 : k ≠ σ j := (Finset.mem_erase.1 hk).1
          have hk1' : k ≠ σ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
          simp only [f, hk1', hk2, ↓reduceIte]
        rw [hrest, mul_one]
        simp only [f, hne.symm, ↓reduceIte]
      have hk2 : (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0) = ∏ k : V, f k := by
        rw [hk1]
        by_cases hi : i ∈ A (σ i) <;> by_cases hj : j ∈ A (σ j) <;> simp only [hij, hi, hj,
          and_self, and_true, and_false, ↓reduceIte, mul_one, mul_zero]
      rw [hk2, ← Finset.prod_mul_distrib]
    let g : V → Finset V → ℝ := fun k T => (w T : ℝ) *
      (if k = σ i then (if i ∈ T then (1 : ℝ) else 0)
       else if k = σ j then (if j ∈ T then (1 : ℝ) else 0) else 1)
    trans ∑ A : V → Finset V, ∏ k : V, g k (A k)
    · apply Finset.sum_congr rfl; intro A _; exact hprod_eq A
    rw [← Fintype.prod_sum g]
    let G : V → ℝ := fun k => ∑ T : Finset V, g k T
    change ∏ k : V, G k = _
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ (σ i))]
    have hj_mem : σ j ∈ Finset.univ.erase (σ i) := Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase (σ i)) G hj_mem]
    have hs_i : G (σ i) = (hitSum w i : ℝ) := by
      simp only [G, g, ↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hitSum, Nat.cast_sum]
    have hs_j : G (σ j) = (hitSum w j : ℝ) := by
      simp only [G, g, hne.symm, ↓reduceIte, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hitSum, Nat.cast_sum]
    have hs_rest : ∏ k ∈ (Finset.univ.erase (σ i)).erase (σ j), G k = (massAux w : ℝ) ^ 4 := by
      have hterm : ∀ k ∈ (Finset.univ.erase (σ i)).erase (σ j), G k = (massAux w : ℝ) := by
        intro k hk
        have hk2 : k ≠ σ j := (Finset.mem_erase.1 hk).1
        have hk1' : k ≠ σ i := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
        simp only [G, g, hk1', hk2, ↓reduceIte, mul_one, massAux, Nat.cast_sum]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
      have hcard4 : ((Finset.univ.erase (σ i)).erase (σ j)).card = 4 := by
        rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard4]
    rw [hs_i, hs_j, hs_rest]
    ring
  have hLHS : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
      ((720 : ℝ) - ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
        (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) =
      (720 : ℝ) * (massAux w : ℝ) ^ 6 - (720 : ℝ) * (massAux w : ℝ) ^ 4 *
        ∑ i : V, ∑ j : V, (if i < j then (hitSum w i : ℝ) * (hitSum w j : ℝ) else 0) := by
    have hsplit_sub : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
        ((720 : ℝ) - ∑ σ : Equiv.Perm V, ∑ i : V, ∑ j : V,
          (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) =
        (∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) * (720 : ℝ)) -
          (∑ A : V → Finset V, ∑ σ : Equiv.Perm V, (∏ k : V, (w (A k) : ℝ)) *
            ∑ i : V, ∑ j : V, (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro A _
      rw [mul_sub, Finset.mul_sum]
    rw [hsplit_sub]
    have hp1 : ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) * (720 : ℝ) =
        (720 : ℝ) * (massAux w : ℝ) ^ 6 := by
      rw [← Finset.sum_mul, hmass_sum, mul_comm]
    rw [hp1]
    apply congrArg ((720 : ℝ) * (massAux w : ℝ) ^ 6 - ·)
    rw [Finset.sum_comm]
    have hσ_term : ∀ σ : Equiv.Perm V,
        ∑ A : V → Finset V, (∏ k : V, (w (A k) : ℝ)) *
          (∑ i : V, ∑ j : V, (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)) =
          (massAux w : ℝ) ^ 4 * ∑ i : V, ∑ j : V,
            (if i < j then (hitSum w i : ℝ) * (hitSum w j : ℝ) else 0) := by
      intro σ
      trans ∑ A : V → Finset V, ∑ i : V, ∑ j : V,
          (∏ k : V, (w (A k) : ℝ)) * (if i < j ∧ i ∈ A (σ i) ∧ j ∈ A (σ j) then (1 : ℝ) else 0)
      · apply Finset.sum_congr rfl; intro A _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · rw [if_pos hij, hpair_sum σ i j hij, mul_assoc]
      · simp only [hij, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    trans ∑ _σ : Equiv.Perm V, (massAux w : ℝ) ^ 4 * ∑ i : V, ∑ j : V,
        (if i < j then (hitSum w i : ℝ) * (hitSum w j : ℝ) else 0)
    · apply Finset.sum_congr rfl; intro σ _; exact hσ_term σ
    have h720 : ((Nat.factorial 6 : Nat) : ℝ) = 720 := by norm_num
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, h720]
    ring
  linarith

lemma univ_sdiff_sdiff (T : Finset V) : Finset.univ \ (Finset.univ \ T) = T := by
  ext x; simp

noncomputable def wCompl (w : Finset V → Nat) : Finset V → Nat :=
  fun T => w (Finset.univ \ T)

lemma massAux_wCompl (w : Finset V → Nat) : massAux (wCompl w) = massAux w := by
  let e : Finset V ≃ Finset V :=
    ⟨fun T => Finset.univ \ T, fun T => Finset.univ \ T, univ_sdiff_sdiff, univ_sdiff_sdiff⟩
  exact Equiv.sum_comp e w

lemma hitSum_wCompl (w : Finset V → Nat) (i : V) :
    hitSum (wCompl w) i = massAux w - hitSum w i := by
  have h1 : hitSum (wCompl w) i = (Finset.univ.filter (fun T : Finset V => ¬ i ∈ T)).sum w := by
    unfold hitSum wCompl
    apply Finset.sum_bij (fun T _ => Finset.univ \ T)
    · intro T hT
      have hi : i ∈ T := (Finset.mem_filter.1 hT).2
      simp [hi]
    · intro T1 _ T2 _ h
      have := congrArg (fun S => Finset.univ \ S) h
      simpa [univ_sdiff_sdiff] using this
    · intro T hT
      have hni : i ∉ T := (Finset.mem_filter.1 hT).2
      exact ⟨Finset.univ \ T, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hni]⟩,
        univ_sdiff_sdiff T⟩
    · intro _ _; rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset V))
    (fun T => i ∈ T) w
  have hm : (Finset.univ : Finset (Finset V)).sum w = massAux w := rfl
  have hh : (Finset.univ.filter (fun T : Finset V => i ∈ T)).sum w = hitSum w i := rfl
  rw [hm, hh] at hsplit
  rw [h1]
  exact Nat.eq_sub_of_add_eq' hsplit

lemma totalAux_wCompl (w : Finset V → Nat) : totalAux (wCompl w) = totalAux w := by
  let e : (V → Finset V) ≃ (V → Finset V) :=
    ⟨fun A j => Finset.univ \ A j, fun A j => Finset.univ \ A j,
      fun A => funext (fun j => univ_sdiff_sdiff (A j)),
      fun A => funext (fun j => univ_sdiff_sdiff (A j))⟩
  unfold totalAux wCompl
  trans ∑ A : V → Finset V, cellCostAux (e A) * ∏ j : V, w (e A j)
  · apply Finset.sum_congr rfl
    intro A _
    rw [← cellCost_compl A]
    rfl
  · exact Equiv.sum_comp e (fun A => cellCostAux A * ∏ j : V, w (A j))

lemma sum_sq_ge_sq_sum (p : V → ℝ) :
    (∑ i : V, p i) ^ 2 ≤ 6 * ∑ i : V, p i ^ 2 := by
  rw [Fin.sum_univ_six, Fin.sum_univ_six]
  have h : 0 ≤ (p 0 - p 1) ^ 2 + (p 0 - p 2) ^ 2 + (p 0 - p 3) ^ 2 +
      (p 0 - p 4) ^ 2 + (p 0 - p 5) ^ 2 + (p 1 - p 2) ^ 2 + (p 1 - p 3) ^ 2 +
      (p 1 - p 4) ^ 2 + (p 1 - p 5) ^ 2 + (p 2 - p 3) ^ 2 + (p 2 - p 4) ^ 2 +
      (p 2 - p 5) ^ 2 + (p 3 - p 4) ^ 2 + (p 3 - p 5) ^ 2 + (p 4 - p 5) ^ 2 := by
    positivity
  linarith

lemma sum_lt_pairs (p : V → ℝ) :
    2 * ∑ i : V, ∑ j : V, (if i < j then p i * p j else 0) =
      (∑ i : V, p i) ^ 2 - ∑ i : V, p i ^ 2 := by
  simp only [Fin.sum_univ_six, Fin.lt_def]
  norm_num
  ring

noncomputable def vOf (p : ℝ) : ℂ := ((1 - p : ℝ) : ℂ) + (p : ℂ) * zC

noncomputable def θOf (p : ℝ) : ℝ := Real.arctan (Real.sqrt 3 * p / (2 - p))

lemma vOf_polar (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ θOf p ∧ θOf p ≤ Real.pi / 3 ∧
      vOf p = (‖vOf p‖ : ℂ) * ⟨Real.cos (θOf p), Real.sin (θOf p)⟩ ∧
      ‖vOf p‖ * Real.cos (θOf p - Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.tan (θOf p) = Real.sqrt 3 * p / (2 - p) := by
  have h2p : 1 ≤ 2 - p := by linarith
  have ht0 : 0 ≤ Real.sqrt 3 * p / (2 - p) :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg 3) hp0) (by linarith)
  have ht3 : Real.sqrt 3 * p / (2 - p) ≤ Real.sqrt 3 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.sqrt_nonneg 3]
  have hθ0 : 0 ≤ θOf p := Real.arctan_nonneg.2 ht0
  have hθ3 : θOf p ≤ Real.pi / 3 := by
    have htan : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
      rw [← Real.tan_pi_div_three]
      exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [← htan]
    exact Real.arctan_mono ht3
  have hvre : (vOf p).re = 1 - p / 2 := by
    simp [vOf, zC]; ring
  have hvim : (vOf p).im = Real.sqrt 3 / 2 * p := by
    simp [vOf, zC]; ring
  have hvr_pos : 0 < (vOf p).re := by linarith
  have htan_eq : Real.tan (θOf p) = Real.sqrt 3 * p / (2 - p) := Real.tan_arctan _
  have ht_eq : Real.sqrt 3 * p / (2 - p) = (vOf p).im / (vOf p).re := by
    rw [hvre, hvim]
    field_simp
  have hnorm_sq : ‖vOf p‖ ^ 2 = (vOf p).re ^ 2 * (1 + (Real.sqrt 3 * p / (2 - p)) ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ht_eq]
    field_simp
  have hsqrt_pos : 0 < Real.sqrt (1 + (Real.sqrt 3 * p / (2 - p)) ^ 2) := by positivity
  have hnorm_eq : ‖vOf p‖ = (vOf p).re * Real.sqrt (1 + (Real.sqrt 3 * p / (2 - p)) ^ 2) := by
    have hsq_r : ((vOf p).re * Real.sqrt (1 + (Real.sqrt 3 * p / (2 - p)) ^ 2)) ^ 2 = ‖vOf p‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    nlinarith [norm_nonneg (vOf p), mul_pos hvr_pos hsqrt_pos]
  have hv_polar : vOf p = (‖vOf p‖ : ℂ) * ⟨Real.cos (θOf p), Real.sin (θOf p)⟩ := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        θOf, Real.cos_arctan]
      rw [hnorm_eq]
      field_simp
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        θOf, Real.sin_arctan]
      rw [hnorm_eq, ht_eq]
      field_simp
  have hcos_eq : ‖vOf p‖ * Real.cos (θOf p - Real.pi / 6) = Real.sqrt 3 / 2 := by
    have hre_c : ‖vOf p‖ * Real.cos (θOf p) = 1 - p / 2 := by
      have := congrArg Complex.re hv_polar
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at this
      linarith [hvre]
    have him_c : ‖vOf p‖ * Real.sin (θOf p) = Real.sqrt 3 / 2 * p := by
      have := congrArg Complex.im hv_polar
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at this
      linarith [hvim]
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    linear_combination (Real.sqrt 3 / 2) * hre_c + (1 / 2) * him_c
  exact ⟨hθ0, hθ3, hv_polar, hcos_eq, htan_eq⟩

lemma polar_prod_six (r : V → ℝ) (θ : V → ℝ) :
    ∏ i : V, ((r i : ℂ) * ⟨Real.cos (θ i), Real.sin (θ i)⟩) =
      ((∏ i : V, r i : ℝ) : ℂ) * ⟨Real.cos (∑ i : V, θ i), Real.sin (∑ i : V, θ i)⟩ := by
  have hmul : ∀ a b : ℝ,
      (⟨Real.cos a, Real.sin a⟩ : ℂ) * ⟨Real.cos b, Real.sin b⟩ =
        ⟨Real.cos (a + b), Real.sin (a + b)⟩ := by
    intro a b
    apply Complex.ext
    · simp [Real.cos_add]
    · simp [Real.sin_add]; ring
  rw [Fin.prod_univ_six, Fin.prod_univ_six, Fin.sum_univ_six]
  have hreord :
      ((r 0 : ℂ) * ⟨Real.cos (θ 0), Real.sin (θ 0)⟩) *
      ((r 1 : ℂ) * ⟨Real.cos (θ 1), Real.sin (θ 1)⟩) *
      ((r 2 : ℂ) * ⟨Real.cos (θ 2), Real.sin (θ 2)⟩) *
      ((r 3 : ℂ) * ⟨Real.cos (θ 3), Real.sin (θ 3)⟩) *
      ((r 4 : ℂ) * ⟨Real.cos (θ 4), Real.sin (θ 4)⟩) *
      ((r 5 : ℂ) * ⟨Real.cos (θ 5), Real.sin (θ 5)⟩) =
      ((r 0 * r 1 * r 2 * r 3 * r 4 * r 5 : ℝ) : ℂ) *
      ((⟨Real.cos (θ 0), Real.sin (θ 0)⟩ : ℂ) * ⟨Real.cos (θ 1), Real.sin (θ 1)⟩ *
        ⟨Real.cos (θ 2), Real.sin (θ 2)⟩ * ⟨Real.cos (θ 3), Real.sin (θ 3)⟩ *
        ⟨Real.cos (θ 4), Real.sin (θ 4)⟩ * ⟨Real.cos (θ 5), Real.sin (θ 5)⟩) := by
    push_cast; ring
  rw [hreord, hmul, hmul, hmul, hmul, hmul]

lemma cos_eq_one_of_Icc {x : ℝ} (h1 : -(Real.pi / 6) ≤ x) (h2 : x ≤ Real.pi / 6)
    (hc : Real.cos x = 1) : x = 0 := by
  by_cases hx : 0 ≤ x
  · by_contra hne
    have hlt : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
    have hcos := Real.strictAntiOn_cos
      ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨hx, by linarith [Real.pi_pos]⟩ hlt
    rw [Real.cos_zero, hc] at hcos
    exact False.elim (lt_irrefl 1 hcos)
  · have hx' : 0 < -x := by linarith
    have hcos := Real.strictAntiOn_cos
      ⟨le_refl 0, le_of_lt Real.pi_pos⟩
      ⟨le_of_lt hx', by linarith [Real.pi_pos]⟩ hx'
    rw [Real.cos_zero, Real.cos_neg, hc] at hcos
    exact False.elim (lt_irrefl 1 hcos)

lemma p_le_two_div_sqrt3_mul_tan (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ (2 / Real.sqrt 3) * (Real.sqrt 3 * x / (2 - x)) := by
  have h2x : 0 < 2 - x := by linarith
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos h3 h2x)]
  have h1 : x * Real.sqrt 3 * (2 - x) ≤ 2 * (Real.sqrt 3 * x) := by
    have hsq : 0 ≤ Real.sqrt 3 * x ^ 2 := mul_nonneg (Real.sqrt_nonneg 3) (sq_nonneg x)
    linarith
  linarith

lemma p_eq_half_of_tan (x : ℝ) (_hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (ht : 1 / Real.sqrt 3 = Real.sqrt 3 * x / (2 - x)) : x = 1 / 2 := by
  have h2x : 0 < 2 - x := by linarith
  have h3 : 0 < Real.sqrt 3 := by positivity
  have h3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [div_eq_div_iff h3.ne' h2x.ne'] at ht
  nlinarith

lemma single_le_univ_sum {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (a0 : α) :
    f a0 ≤ ∑ a : α, f a :=
  Finset.single_le_sum (fun a _ => hf a) (Finset.mem_univ a0)

lemma lower_bound_of_le (w : Finset V → Nat) (hm : 0 < massAux w)
    (hΦ : ∑ i : V, θOf ((hitSum w i : ℝ) / (massAux w : ℝ)) ≤ 3 * Real.pi / 2) :
    27 * (6 : Nat).factorial * (massAux w) ^ 6 ≤ 64 * totalAux w ∧
      (27 * (6 : Nat).factorial * (massAux w) ^ 6 = 64 * totalAux w →
        (∀ i : V, 2 * hitSum w i = massAux w) ∧ ∀ T : Finset V, 0 < w T → T.card = 3) := by
  let M : ℝ := (massAux w : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.2 hm
  let p : V → ℝ := fun i => (hitSum w i : ℝ) / M
  have hp_bd : ∀ i : V, 0 ≤ p i ∧ p i ≤ 1 := by
    intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos), ?_⟩
    rw [div_le_one hM_pos]
    exact Nat.cast_le.2 (hitSum_le_massAux w i)
  let θ : V → ℝ := fun i => θOf (p i)
  let Φ : ℝ := ∑ i : V, θ i
  have hpol : ∀ i : V, 0 ≤ θ i ∧ θ i ≤ Real.pi / 3 ∧
      vOf (p i) = (‖vOf (p i)‖ : ℂ) * ⟨Real.cos (θ i), Real.sin (θ i)⟩ ∧
      ‖vOf (p i)‖ * Real.cos (θ i - Real.pi / 6) = Real.sqrt 3 / 2 ∧
      Real.tan (θ i) = Real.sqrt 3 * p i / (2 - p i) :=
    fun i => vOf_polar (p i) (hp_bd i).1 (hp_bd i).2
  have hΦ_nonneg : 0 ≤ Φ := Finset.sum_nonneg fun i _ => (hpol i).1
  have hv_prod : ∏ i : V, vOf (p i) =
      ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) * ⟨Real.cos Φ, Real.sin Φ⟩ := by
    trans ∏ i : V, ((‖vOf (p i)‖ : ℂ) * ⟨Real.cos (θ i), Real.sin (θ i)⟩)
    · apply Finset.prod_congr rfl; intro i _; exact (hpol i).2.2.1
    · exact polar_prod_six (fun i => ‖vOf (p i)‖) θ
  have hperm_exp : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℂ)) * permM A =
      (720 : ℂ) * (M : ℂ) ^ 6 * ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) * ⟨Real.cos Φ, Real.sin Φ⟩ := by
    rw [perm_expectation]
    have hfac : ∏ i : V, (((massAux w : ℂ) - (hitSum w i : ℂ)) + (hitSum w i : ℂ) * zC) =
        (M : ℂ) ^ 6 * ∏ i : V, vOf (p i) := by
      have hM6 : (M : ℂ) ^ 6 = ∏ _i : V, (M : ℂ) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hM6, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hmul_p : M * p i = (hitSum w i : ℝ) := mul_div_cancel₀ _ hM_pos.ne'
      have hmul_c : (M : ℂ) * (p i : ℂ) = (hitSum w i : ℂ) := by
        rw [← Complex.ofReal_mul, hmul_p, Complex.ofReal_natCast]
      rw [vOf, mul_add, Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, hmul_c]
      have hM_eq : (M : ℂ) = (massAux w : ℂ) := Complex.ofReal_natCast _
      rw [← hM_eq, ← mul_assoc, hmul_c]
    rw [hfac, hv_prod]
    ring
  have hcos_prod_id : (∏ i : V, ‖vOf (p i)‖) * (∏ i : V, Real.cos (θ i - Real.pi / 6)) = 27 / 64 := by
    rw [← Finset.prod_mul_distrib]
    trans ∏ _i : V, (Real.sqrt 3 / 2)
    · apply Finset.prod_congr rfl; intro i _; exact (hpol i).2.2.2.1
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 3 / 2) ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 / 64 := by ring
        _ = 27 / 64 := by rw [h3]; norm_num
  have hcos_bd : ∀ i : V, -(Real.pi / 6) ≤ θ i - Real.pi / 6 ∧ θ i - Real.pi / 6 ≤ Real.pi / 6 := by
    intro i; exact ⟨by linarith [(hpol i).1], by linarith [(hpol i).2.1]⟩
  have hcos_pos : ∀ i : V, 0 < Real.cos (θ i - Real.pi / 6) := by
    intro i
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(hcos_bd i).1, Real.pi_pos],
      by linarith [(hcos_bd i).2, Real.pi_pos]⟩
  have hcos_prod_pos : 0 < ∏ i : V, Real.cos (θ i - Real.pi / 6) :=
    Finset.prod_pos fun i _ => hcos_pos i
  have h720 : ((6 : Nat).factorial : ℝ) = 720 := by norm_num
  by_cases h1 : Φ ≤ Real.pi / 4
  · have htan_sum : ∑ i : V, Real.tan (θ i) ≤ 1 := tan_sum_univ_le θ (fun i => (hpol i).1) h1
    have hp_le_tan : ∀ i : V, p i ≤ (2 / Real.sqrt 3) * Real.tan (θ i) := by
      intro i
      rw [(hpol i).2.2.2.2]
      exact p_le_two_div_sqrt3_mul_tan (p i) (hp_bd i).1 (hp_bd i).2
    have hp_sum : ∑ i : V, p i ≤ 2 / Real.sqrt 3 := by
      calc ∑ i : V, p i ≤ ∑ i : V, (2 / Real.sqrt 3) * Real.tan (θ i) :=
            Finset.sum_le_sum fun i _ => hp_le_tan i
        _ = (2 / Real.sqrt 3) * ∑ i : V, Real.tan (θ i) := by rw [← Finset.mul_sum]
        _ ≤ (2 / Real.sqrt 3) * 1 := mul_le_mul_of_nonneg_left htan_sum (by positivity)
        _ = 2 / Real.sqrt 3 := mul_one _
    have hsq3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hpair_bd : ∑ i : V, ∑ j : V, (if i < j then p i * p j else 0) ≤ 5 / 9 := by
      have h1' := sum_lt_pairs p
      have h2' := sum_sq_ge_sq_sum p
      have h3' : (∑ i : V, p i) ^ 2 ≤ 4 / 3 := by
        calc (∑ i : V, p i) ^ 2 ≤ (2 / Real.sqrt 3) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => (hp_bd i).1) hp_sum 2
          _ = 4 / 3 := hsq3
      linarith
    have hhit_bd := hit_le_one_expectation w
    have hpair_eq : ∑ i : V, ∑ j : V, (if i < j then (hitSum w i : ℝ) * (hitSum w j : ℝ) else 0) =
        M ^ 2 * ∑ i : V, ∑ j : V, (if i < j then p i * p j else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte, p]
        field_simp
      · simp only [hij, ↓reduceIte, mul_zero]
    rw [hpair_eq] at hhit_bd
    have hstrict : (27 * (6 : Nat).factorial * (massAux w) ^ 6 : ℝ) < (64 * totalAux w : ℝ) := by
      have hM6_pos : 0 < M ^ 6 := pow_pos hM_pos 6
      have h320 : 320 * M ^ 6 ≤ (totalAux w : ℝ) := by
        have : 720 * M ^ 6 - 720 * M ^ 4 * (M ^ 2 * (5 / 9)) ≤ (totalAux w : ℝ) := by
          have hmle : 720 * M ^ 4 * (M ^ 2 * ∑ i : V, ∑ j : V, (if i < j then p i * p j else 0)) ≤
              720 * M ^ 4 * (M ^ 2 * (5 / 9)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hpair_bd (sq_nonneg M)
          linarith
        linarith
      rw [h720]
      change 27 * 720 * M ^ 6 < 64 * (totalAux w : ℝ)
      linarith
    have hstrict_nat : 27 * (6 : Nat).factorial * (massAux w) ^ 6 < 64 * totalAux w := by
      rw [← @Nat.cast_lt ℝ]
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hstrict
    exact ⟨le_of_lt hstrict_nat, fun heq => absurd heq (ne_of_lt hstrict_nat)⟩
  · push Not at h1
    by_cases h2 : Φ < Real.pi / 2
    · have him_bd : (∑ A : V → Finset V, (∏ j : V, (w (A j) : ℂ)) * permM A).im ≤
          (totalAux w : ℝ) := by
        rw [Complex.im_sum]
        have h1' : ∑ A : V → Finset V, ((∏ j : V, (w (A j) : ℂ)) * permM A).im =
            ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (permM A).im := by
          apply Finset.sum_congr rfl
          intro A _
          have hreal : (∏ j : V, (w (A j) : ℂ)) = ((∏ j : V, (w (A j) : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hreal]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [h1']
        have h2' : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (permM A).im ≤
            ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (cellCostAux A : ℝ) :=
          Finset.sum_le_sum fun A _ =>
            mul_le_mul_of_nonneg_left (cellCost_ge_im_perm A) (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
        have htot : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (cellCostAux A : ℝ) =
            (totalAux w : ℝ) := by
          simp only [totalAux, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
          apply Finset.sum_congr rfl; intro A _; ring
        rwa [htot] at h2'
      rw [hperm_exp] at him_bd
      have him_eq : ((720 : ℂ) * (M : ℂ) ^ 6 * ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) *
          (⟨Real.cos Φ, Real.sin Φ⟩ : ℂ)).im =
          720 * M ^ 6 * (∏ i : V, ‖vOf (p i)‖) * Real.sin Φ := by
        have hc : (720 : ℂ) * (M : ℂ) ^ 6 * ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) =
            ((720 * M ^ 6 * ∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hc]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [him_eq] at him_bd
      have havg_cos : ∏ i : V, Real.cos (θ i - Real.pi / 6) ≤
          Real.cos (Real.pi / 6 - Φ / 6) ^ 6 := by
        have h := cos_prod_le_cos_avg (fun i => θ i - Real.pi / 6) hcos_bd
        have heq : (∑ i : V, (θ i - Real.pi / 6)) / 6 = -(Real.pi / 6 - Φ / 6) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp [Φ]; ring
        rw [heq, Real.cos_neg] at h
        exact h
      have hsin_gt : ∏ i : V, Real.cos (θ i - Real.pi / 6) < Real.sin Φ := by
        by_cases h3 : Φ ≤ Real.pi / 3
        · have hs1 : Real.sqrt 2 / 2 < Real.sin Φ := by
            have := Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
            simpa [Real.sin_pi_div_four] using this
          have hc1 : Real.cos (Real.pi / 6 - Φ / 6) ≤ Real.cos (Real.pi / 9) := by
            have hle := Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (show Real.pi / 9 ≤ Real.pi / 6 - Φ / 6 by linarith)
            exact hle
          have hc_pos : 0 ≤ Real.cos (Real.pi / 6 - Φ / 6) :=
            le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
          have hc6 := pow_le_pow_left₀ hc_pos hc1 6
          exact lt_of_le_of_lt (le_trans havg_cos hc6) (lt_trans cos_pi_div_nine_lt hs1)
        · push Not at h3
          have hs1 : Real.sqrt 3 / 2 < Real.sin Φ := by
            have := Real.strictMonoOn_sin
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h3
            simpa [Real.sin_pi_div_three] using this
          have hc1 : Real.cos (Real.pi / 6 - Φ / 6) ≤ Real.cos (Real.pi / 12) := by
            have hle := Real.strictAntiOn_cos.antitoneOn
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
              (show Real.pi / 12 ≤ Real.pi / 6 - Φ / 6 by linarith)
            exact hle
          have hc_pos : 0 ≤ Real.cos (Real.pi / 6 - Φ / 6) :=
            le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
          have hc6 := pow_le_pow_left₀ hc_pos hc1 6
          exact lt_of_le_of_lt (le_trans havg_cos hc6) (lt_trans cos_pi_div_twelve_lt hs1)
      have hstrict : (27 * (6 : Nat).factorial * (massAux w) ^ 6 : ℝ) < (64 * totalAux w : ℝ) := by
        have hM6_pos : 0 < M ^ 6 := pow_pos hM_pos 6
        have hnorm_prod_pos : 0 < ∏ i : V, ‖vOf (p i)‖ := by
          rw [← eq_div_iff hcos_prod_pos.ne'] at hcos_prod_id
          rw [hcos_prod_id]
          positivity
        have hgt : 720 * M ^ 6 * (27 / 64) < 720 * M ^ 6 * (∏ i : V, ‖vOf (p i)‖) * Real.sin Φ := by
          have h1'' : (27 / 64 : ℝ) < (∏ i : V, ‖vOf (p i)‖) * Real.sin Φ := by
            rw [← hcos_prod_id]
            exact mul_lt_mul_of_pos_left hsin_gt hnorm_prod_pos
          have h2'' := mul_lt_mul_of_pos_left h1'' (by positivity : 0 < 720 * M ^ 6)
          linarith
        rw [h720]
        change 27 * 720 * M ^ 6 < 64 * (totalAux w : ℝ)
        linarith
      have hstrict_nat : 27 * (6 : Nat).factorial * (massAux w) ^ 6 < 64 * totalAux w := by
        rw [← @Nat.cast_lt ℝ]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact hstrict
      exact ⟨le_of_lt hstrict_nat, fun heq => absurd heq (ne_of_lt hstrict_nat)⟩
    · have h2ge : Real.pi / 2 ≤ Φ := le_of_not_gt h2
      let u : ℂ := ⟨Real.cos Φ, -Real.sin Φ⟩
      have hre_bd : (u * ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℂ)) * permM A).re ≤
          (totalAux w : ℝ) := by
        rw [Finset.mul_sum, Complex.re_sum]
        have h1' : ∑ A : V → Finset V, (u * ((∏ j : V, (w (A j) : ℂ)) * permM A)).re =
            ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (u * permM A).re := by
          apply Finset.sum_congr rfl
          intro A _
          have hreal : (∏ j : V, (w (A j) : ℂ)) = ((∏ j : V, (w (A j) : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          have hass : u * ((∏ j : V, (w (A j) : ℂ)) * permM A) =
              ((∏ j : V, (w (A j) : ℝ) : ℝ) : ℂ) * (u * permM A) := by
            rw [hreal]; ring
          rw [hass]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [h1']
        have h2' : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (u * permM A).re ≤
            ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (cellCostAux A : ℝ) :=
          Finset.sum_le_sum fun A _ =>
            mul_le_mul_of_nonneg_left (cellCost_ge_rot_re_perm A Φ h2ge hΦ)
              (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
        have htot : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (cellCostAux A : ℝ) =
            (totalAux w : ℝ) := by
          simp only [totalAux, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
          apply Finset.sum_congr rfl; intro A _; ring
        rwa [htot] at h2'
      rw [hperm_exp] at hre_bd
      have hre_eq : (u * ((720 : ℂ) * (M : ℂ) ^ 6 * ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) *
          (⟨Real.cos Φ, Real.sin Φ⟩ : ℂ))).re =
          720 * M ^ 6 * (∏ i : V, ‖vOf (p i)‖) := by
        have huc : u * (⟨Real.cos Φ, Real.sin Φ⟩ : ℂ) = 1 := by
          apply Complex.ext
          · simp only [u, Complex.mul_re, Complex.one_re]
            have hcs := Real.cos_sq_add_sin_sq Φ
            linear_combination hcs
          · simp [u]; ring
        have hass : u * ((720 : ℂ) * (M : ℂ) ^ 6 * ((∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) *
            ⟨Real.cos Φ, Real.sin Φ⟩) =
            ((720 * M ^ 6 * ∏ i : V, ‖vOf (p i)‖ : ℝ) : ℂ) * (u * ⟨Real.cos Φ, Real.sin Φ⟩) := by
          push_cast; ring
        rw [hass, huc, mul_one, Complex.ofReal_re]
      rw [hre_eq] at hre_bd
      have hcos_le1 : ∏ i : V, Real.cos (θ i - Real.pi / 6) ≤ 1 := by
        have h6 : ∀ c : V → ℝ, (∀ i, 0 ≤ c i) → (∀ i, c i ≤ 1) → ∏ i : V, c i ≤ 1 := by
          intro c hc0 hc1
          rw [Fin.prod_univ_six]
          have m01 : c 0 * c 1 ≤ 1 :=
            (mul_le_mul (hc1 0) (hc1 1) (hc0 1) zero_le_one).trans_eq (one_mul 1)
          have m02 : c 0 * c 1 * c 2 ≤ 1 :=
            (mul_le_mul m01 (hc1 2) (hc0 2) zero_le_one).trans_eq (one_mul 1)
          have m03 : c 0 * c 1 * c 2 * c 3 ≤ 1 :=
            (mul_le_mul m02 (hc1 3) (hc0 3) zero_le_one).trans_eq (one_mul 1)
          have m04 : c 0 * c 1 * c 2 * c 3 * c 4 ≤ 1 :=
            (mul_le_mul m03 (hc1 4) (hc0 4) zero_le_one).trans_eq (one_mul 1)
          exact (mul_le_mul m04 (hc1 5) (hc0 5) zero_le_one).trans_eq (one_mul 1)
        exact h6 (fun i => Real.cos (θ i - Real.pi / 6))
          (fun i => le_of_lt (hcos_pos i)) (fun i => Real.cos_le_one _)
      have hnorm_ge : 27 / 64 ≤ ∏ i : V, ‖vOf (p i)‖ := by
        have hnorm_nn : 0 ≤ ∏ i : V, ‖vOf (p i)‖ := Finset.prod_nonneg fun i _ => norm_nonneg _
        calc (27 / 64 : ℝ) = (∏ i : V, ‖vOf (p i)‖) * (∏ i : V, Real.cos (θ i - Real.pi / 6)) :=
              hcos_prod_id.symm
          _ ≤ (∏ i : V, ‖vOf (p i)‖) * 1 := mul_le_mul_of_nonneg_left hcos_le1 hnorm_nn
          _ = ∏ i : V, ‖vOf (p i)‖ := mul_one _
      have hle_real : (27 * (6 : Nat).factorial * (massAux w) ^ 6 : ℝ) ≤ (64 * totalAux w : ℝ) := by
        rw [h720]
        change 27 * 720 * M ^ 6 ≤ 64 * (totalAux w : ℝ)
        have hM6_pos : 0 ≤ M ^ 6 := pow_nonneg (le_of_lt hM_pos) 6
        have hmul1 : 720 * M ^ 6 * (27 / 64) ≤ 720 * M ^ 6 * (∏ i : V, ‖vOf (p i)‖) :=
          mul_le_mul_of_nonneg_left hnorm_ge (by positivity)
        linarith
      have hle_nat : 27 * (6 : Nat).factorial * (massAux w) ^ 6 ≤ 64 * totalAux w := by
        rw [← @Nat.cast_le ℝ]
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact hle_real
      refine ⟨hle_nat, fun heq => ?_⟩
      have heq_real : 27 * 720 * M ^ 6 = 64 * (totalAux w : ℝ) := by
        have : (27 * (6 : Nat).factorial * (massAux w) ^ 6 : ℝ) = (64 * totalAux w : ℝ) := by
          have := congrArg (Nat.cast : Nat → ℝ) heq
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
          exact this
        rw [h720] at this
        exact this
      have hM6_pos : 0 < M ^ 6 := pow_pos hM_pos 6
      have hnorm_eq : ∏ i : V, ‖vOf (p i)‖ = 27 / 64 := by
        have hge : 720 * M ^ 6 * (∏ i : V, ‖vOf (p i)‖) ≤ 720 * M ^ 6 * (27 / 64) := by linarith
        have hle2 : ∏ i : V, ‖vOf (p i)‖ ≤ 27 / 64 :=
          le_of_mul_le_mul_left hge (by positivity : 0 < 720 * M ^ 6)
        exact le_antisymm hle2 hnorm_ge
      have hcos_prod_eq : ∏ i : V, Real.cos (θ i - Real.pi / 6) = 1 := by
        rw [hnorm_eq] at hcos_prod_id
        linarith
      have hcos_each : ∀ i : V, Real.cos (θ i - Real.pi / 6) = 1 := by
        intro i
        by_contra hne
        have hlt : Real.cos (θ i - Real.pi / 6) < 1 :=
          lt_of_le_of_ne (Real.cos_le_one _) hne
        have hrest : ∏ j ∈ Finset.univ.erase i, Real.cos (θ j - Real.pi / 6) ≤ 1 := by
          have hsub : ∀ s : Finset V, ∏ j ∈ s, Real.cos (θ j - Real.pi / 6) ≤ 1 := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s has ih =>
              rw [Finset.prod_insert has]
              exact (mul_le_mul (Real.cos_le_one _) ih
                (Finset.prod_nonneg fun j _ => le_of_lt (hcos_pos j)) zero_le_one).trans_eq (one_mul 1)
          exact hsub _
        have hmul_lt : Real.cos (θ i - Real.pi / 6) *
            ∏ j ∈ Finset.univ.erase i, Real.cos (θ j - Real.pi / 6) < 1 := by
          have hpos_i := hcos_pos i
          calc Real.cos (θ i - Real.pi / 6) *
                ∏ j ∈ Finset.univ.erase i, Real.cos (θ j - Real.pi / 6)
              ≤ Real.cos (θ i - Real.pi / 6) * 1 := mul_le_mul_of_nonneg_left hrest (le_of_lt hpos_i)
            _ < 1 := by linarith
        rw [Finset.mul_prod_erase Finset.univ (fun j => Real.cos (θ j - Real.pi / 6))
          (Finset.mem_univ i)] at hmul_lt
        linarith
      have hθ_each : ∀ i : V, θ i = Real.pi / 6 := by
        intro i
        have := cos_eq_one_of_Icc (hcos_bd i).1 (hcos_bd i).2 (hcos_each i)
        linarith
      have hp_each : ∀ i : V, p i = 1 / 2 := by
        intro i
        have htan := (hpol i).2.2.2.2
        rw [hθ_each i] at htan
        have htan6 : Real.tan (Real.pi / 6) = 1 / Real.sqrt 3 := by
          rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_six, Real.cos_pi_div_six]
          ring
        rw [htan6] at htan
        exact p_eq_half_of_tan (p i) (hp_bd i).1 (hp_bd i).2 htan
      have hhit_eq : ∀ i : V, 2 * hitSum w i = massAux w := by
        intro i
        have hpi := hp_each i
        dsimp [p, M] at hpi
        rw [div_eq_iff hM_pos.ne'] at hpi
        have hr : (2 * hitSum w i : ℝ) = (massAux w : ℝ) := by linarith
        rw [← @Nat.cast_inj ℝ]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        exact hr
      refine ⟨hhit_eq, fun T hT => ?_⟩
      have hΦ_pi : Φ = Real.pi := by
        dsimp [Φ]
        trans ∑ _i : V, (Real.pi / 6)
        · apply Finset.sum_congr rfl; intro i _; exact hθ_each i
        · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have hu_eq : u = -1 := by
        apply Complex.ext
        · simp [u, hΦ_pi]
        · simp [u, hΦ_pi]
      have hsum_zero : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) *
          ((cellCostAux A : ℝ) - (u * permM A).re) = 0 := by
        have htot : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (cellCostAux A : ℝ) =
            (totalAux w : ℝ) := by
          simp only [totalAux, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod]
          apply Finset.sum_congr rfl; intro A _; ring
        have hperm_re : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (u * permM A).re =
            720 * M ^ 6 * (27 / 64) := by
          have h1' : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) * (u * permM A).re =
              (u * ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℂ)) * permM A).re := by
            rw [Finset.mul_sum, Complex.re_sum]
            apply Finset.sum_congr rfl; intro A _
            have hreal : (∏ j : V, (w (A j) : ℂ)) = ((∏ j : V, (w (A j) : ℝ) : ℝ) : ℂ) := by
              push_cast; rfl
            have hass : u * ((∏ j : V, (w (A j) : ℂ)) * permM A) =
                ((∏ j : V, (w (A j) : ℝ) : ℝ) : ℂ) * (u * permM A) := by
              rw [hreal]; ring
            rw [hass]
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          rw [h1', hperm_exp, hre_eq, hnorm_eq]
        have hsub : ∑ A : V → Finset V, (∏ j : V, (w (A j) : ℝ)) *
            ((cellCostAux A : ℝ) - (u * permM A).re) =
            (totalAux w : ℝ) - 720 * M ^ 6 * (27 / 64) := by
          rw [← htot, ← hperm_re, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro A _; ring
        rw [hsub]
        linarith
      let A0 : V → Finset V := fun _ => T
      have hterm0 : (∏ j : V, (w (A0 j) : ℝ)) * ((cellCostAux A0 : ℝ) - (u * permM A0).re) = 0 := by
        have hnn : ∀ A : V → Finset V,
            0 ≤ (∏ j : V, (w (A j) : ℝ)) * ((cellCostAux A : ℝ) - (u * permM A).re) := fun A =>
          mul_nonneg (Finset.prod_nonneg fun j _ => Nat.cast_nonneg _)
            (sub_nonneg.2 (cellCost_ge_rot_re_perm A Φ h2ge hΦ))
        have hle := single_le_univ_sum (fun A : V → Finset V =>
          (∏ j : V, (w (A j) : ℝ)) * ((cellCostAux A : ℝ) - (u * permM A).re)) hnn A0
        have hge := hnn A0
        linarith
      have hprod_pos : 0 < ∏ j : V, (w (A0 j) : ℝ) := by
        apply Finset.prod_pos
        intro j _
        exact Nat.cast_pos.2 hT
      have hcost_eq : (cellCostAux A0 : ℝ) = (u * permM A0).re := by
        rcases mul_eq_zero.1 hterm0 with h | h
        · exact absurd h hprod_pos.ne'
        · linarith
      have hperm_A0 : permM A0 = (720 : ℂ) * zC ^ T.card := by
        rw [permM_eq_sum]
        have hcard_eq : ∀ σ : Equiv.Perm V, (graphP σ ∩ Pof A0).card = T.card := by
          intro σ
          apply Finset.card_bij (fun e _ => e.1)
          · intro e he
            rw [Finset.mem_inter] at he
            exact (Finset.mem_filter.1 he.2).2
          · intro e1 he1 e2 he2 heq
            rw [Finset.mem_inter, mem_graphP] at he1 he2
            exact Prod.ext heq (by rw [← he1.1, ← he2.1, heq])
          · intro i hi
            exact ⟨(i, σ i), Finset.mem_inter.2 ⟨(mem_graphP σ _ _).2 rfl,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
        trans ∑ _σ : Equiv.Perm V, zC ^ T.card
        · apply Finset.sum_congr rfl; intro σ _; rw [hcard_eq σ]
        · have h720c : ((Nat.factorial 6 : Nat) : ℂ) = 720 := by norm_num
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, h720c]
      rw [hu_eq, hperm_A0] at hcost_eq
      have hcost720 : (720 : ℝ) ≤ (cellCostAux A0 : ℝ) := Nat.cast_le.2 (cellCost_const T)
      have hre_ge1 : 1 ≤ -(zC ^ T.card).re := by
        have : ((-1 : ℂ) * ((720 : ℂ) * zC ^ T.card)).re = -720 * (zC ^ T.card).re := by
          simp
        rw [this] at hcost_eq
        linarith
      have hcard_le6 : T.card ≤ 6 := by simpa using Finset.card_le_univ T
      interval_cases hc : T.card
      · simp at hre_ge1; linarith
      · have : zC.re = 1 / 2 := rfl; simp [this] at hre_ge1; linarith
      · have hre2 : (zC ^ 2).re = -1 / 2 := by rw [zC_sq]; simp [zC]; norm_num
        rw [hre2] at hre_ge1; linarith
      · rfl
      · have hre4 : (zC ^ 4).re = -1 / 2 := by
          rw [show zC ^ 4 = zC * zC ^ 3 by ring, zC_cube]; simp [zC]; norm_num
        rw [hre4] at hre_ge1; linarith
      · have hre5 : (zC ^ 5).re = 1 / 2 := by
          rw [show zC ^ 5 = zC ^ 2 * zC ^ 3 by ring, zC_cube, zC_sq]; simp [zC]; norm_num
        rw [hre5] at hre_ge1; linarith
      · have hre6 : (zC ^ 6).re = 1 := by rw [zC_six]; simp
        rw [hre6] at hre_ge1; linarith

lemma θOf_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    θOf (1 - x) = Real.pi / 3 - θOf x := by
  have h1x0 : 0 ≤ 1 - x := by linarith
  have h1x1 : 1 - x ≤ 1 := by linarith
  have hpol_x := vOf_polar x hx0 hx1
  have hpol_1x := vOf_polar (1 - x) h1x0 h1x1
  have hne_pi3 : ∀ k : ℤ, Real.pi / 3 ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    intro k heq
    have h1 : (1 / 3 : ℝ) * Real.pi = ((2 * (k : ℝ) + 1) / 2) * Real.pi := by linarith
    have h2 : (1 / 3 : ℝ) = (2 * (k : ℝ) + 1) / 2 := mul_right_cancel₀ Real.pi_ne_zero h1
    have h3 : (2 : ℝ) = 3 * (2 * (k : ℝ) + 1) := by linarith
    have hmod : (2 : ℤ) = 3 * (2 * k + 1) := by exact_mod_cast h3
    omega
  have hne_θx : ∀ k : ℤ, θOf x ≠ (2 * (k : ℝ) + 1) * Real.pi / 2 := by
    intro k heq
    have h0 := hpol_x.1
    have h3 := hpol_x.2.1
    rcases le_or_gt 0 k with hk | hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      nlinarith [Real.pi_pos]
  have htan_sub : Real.tan (Real.pi / 3 - θOf x) =
      (Real.tan (Real.pi / 3) - Real.tan (θOf x)) /
        (1 + Real.tan (Real.pi / 3) * Real.tan (θOf x)) :=
    Real.tan_sub (Or.inl ⟨hne_pi3, hne_θx⟩)
  rw [Real.tan_pi_div_three, hpol_x.2.2.2.2] at htan_sub
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2x : 0 < 2 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have htan_eq : Real.tan (Real.pi / 3 - θOf x) = Real.sqrt 3 * (1 - x) / (2 - (1 - x)) := by
    rw [htan_sub, show 2 - (1 - x) = 1 + x by ring]
    have hden : 1 + Real.sqrt 3 * (Real.sqrt 3 * x / (2 - x)) ≠ 0 := by
      have : 0 ≤ Real.sqrt 3 * (Real.sqrt 3 * x / (2 - x)) := by positivity
      linarith
    field_simp
    rw [h3_sq]
    ring
  have htan_1x : Real.tan (θOf (1 - x)) = Real.sqrt 3 * (1 - x) / (2 - (1 - x)) :=
    hpol_1x.2.2.2.2
  rw [← htan_1x] at htan_eq
  have harc := congrArg Real.arctan htan_eq
  rw [Real.arctan_tan (by linarith [hpol_x.2.1, Real.pi_pos])
        (by linarith [hpol_x.1, Real.pi_pos]),
      Real.arctan_tan (by linarith [hpol_1x.1, Real.pi_pos])
        (by linarith [hpol_1x.2.1, Real.pi_pos])] at harc
  exact harc.symm

lemma lower_bound_all (w : Finset V → Nat) (hm : 0 < massAux w) :
    27 * (6 : Nat).factorial * (massAux w) ^ 6 ≤ 64 * totalAux w ∧
      (27 * (6 : Nat).factorial * (massAux w) ^ 6 = 64 * totalAux w →
        (∀ i : V, 2 * hitSum w i = massAux w) ∧ ∀ T : Finset V, 0 < w T → T.card = 3) := by
  by_cases hΦ : ∑ i : V, θOf ((hitSum w i : ℝ) / (massAux w : ℝ)) ≤ 3 * Real.pi / 2
  · exact lower_bound_of_le w hm hΦ
  · push Not at hΦ
    let w' := wCompl w
    have hm' : 0 < massAux w' := by rwa [massAux_wCompl]
    have hM_pos : (0 : ℝ) < (massAux w : ℝ) := Nat.cast_pos.2 hm
    have hθ_compl : ∀ i : V, θOf ((hitSum w' i : ℝ) / (massAux w' : ℝ)) =
        Real.pi / 3 - θOf ((hitSum w i : ℝ) / (massAux w : ℝ)) := by
      intro i
      have hsub : (hitSum w' i : ℝ) / (massAux w' : ℝ) =
          1 - (hitSum w i : ℝ) / (massAux w : ℝ) := by
        rw [massAux_wCompl, hitSum_wCompl]
        have hle := hitSum_le_massAux w i
        rw [Nat.cast_sub hle, sub_div, div_self hM_pos.ne']
      rw [hsub]
      refine θOf_one_sub _ (div_nonneg (Nat.cast_nonneg _) (le_of_lt hM_pos)) ?_
      rw [div_le_one hM_pos]
      exact Nat.cast_le.2 (hitSum_le_massAux w i)
    have hΦ' : ∑ i : V, θOf ((hitSum w' i : ℝ) / (massAux w' : ℝ)) ≤ 3 * Real.pi / 2 := by
      rw [Finset.sum_congr rfl (fun i _ => hθ_compl i)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h6pi : ((6 : Nat) : ℝ) * (Real.pi / 3) = 2 * Real.pi := by norm_num; ring
      rw [h6pi]
      linarith [Real.pi_pos]
    rcases lower_bound_of_le w' hm' hΦ' with ⟨hle, heq⟩
    rw [massAux_wCompl, totalAux_wCompl] at hle heq
    refine ⟨hle, fun h => ?_⟩
    rcases heq h with ⟨hhit', hcard'⟩
    refine ⟨fun i => ?_, fun T hT => ?_⟩
    · have hi := hhit' i
      rw [hitSum_wCompl] at hi
      have hle_i := hitSum_le_massAux w i
      omega
    · have hTw' : 0 < w' (Finset.univ \ T) := by
        simpa [w', wCompl, univ_sdiff_sdiff T] using hT
      have hc := hcard' (Finset.univ \ T) hTw'
      have hsc : (Finset.univ \ T).card + T.card = 6 := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) T
        simpa using this
      omega

def S0a : Finset V := {0, 1, 2}
def S0b : Finset V := {3, 4, 5}

lemma S0a_ne_S0b : S0a ≠ S0b := by decide

lemma mem_S0a_iff (i : V) : i ∈ S0a ↔ i.val < 3 := by
  fin_cases i <;> decide

lemma mem_S0b_iff (i : V) : i ∈ S0b ↔ ¬ (i.val < 3) := by
  fin_cases i <;> decide

def w0 (T : Finset V) : Nat := if T = S0a ∨ T = S0b then 1 else 0

def Aof (b : V → Bool) : V → Finset V := fun j => if b j then S0b else S0a

lemma Aof_inj : Function.Injective Aof := by
  intro b1 b2 h
  ext j
  have hj := congrFun h j
  by_cases h1 : b1 j <;> by_cases h2 : b2 j <;> simp [Aof, h1, h2, S0a_ne_S0b, S0a_ne_S0b.symm] at hj ⊢

lemma massAux_w0 : massAux w0 = 2 := by
  unfold massAux
  have hsub : ∑ T : Finset V, w0 T = ∑ T ∈ ({S0a, S0b} : Finset (Finset V)), w0 T := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro T _ hT
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    simp [w0, hT.1, hT.2]
  rw [hsub, Finset.sum_pair S0a_ne_S0b]
  simp [w0]

lemma totalAux_w0 : totalAux w0 = ∑ b : V → Bool, cellCostAux (Aof b) := by
  unfold totalAux
  have himg : ∑ A : V → Finset V, cellCostAux A * ∏ j : V, w0 (A j) =
      ∑ A ∈ Finset.univ.image Aof, cellCostAux A * ∏ j : V, w0 (A j) := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro A _ hA
    have hex : ∃ j : V, A j ≠ S0a ∧ A j ≠ S0b := by
      by_contra h
      push Not at h
      apply hA
      refine Finset.mem_image.2 ⟨fun j => decide (A j = S0b), Finset.mem_univ _, ?_⟩
      funext j
      by_cases hb : A j = S0b
      · simp only [Aof, hb, decide_true]
        rfl
      · have ha : A j = S0a := by
          rcases Classical.em (A j = S0a) with h' | h'
          · exact h'
          · exact False.elim (hb (h j h'))
        simp only [Aof, hb, decide_false]
        exact ha.symm
    rcases hex with ⟨j, ha, hb⟩
    have hw : w0 (A j) = 0 := by simp [w0, ha, hb]
    have hprod : ∏ k : V, w0 (A k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hw
    rw [hprod, mul_zero]
  rw [himg, Finset.sum_image (fun b1 _ b2 _ h => Aof_inj h)]
  apply Finset.sum_congr rfl
  intro b _
  have hprod : ∏ j : V, w0 (Aof b j) = 1 := by
    apply Finset.prod_eq_one
    intro j _
    cases hb : b j <;> simp [Aof, hb, w0]
  rw [hprod, mul_one]

def flipRow (i : V) : V := i + 3

lemma flipRow_invol (i : V) : flipRow (flipRow i) = i := by
  fin_cases i <;> decide

lemma flipRow_ne (i : V) : flipRow i ≠ i := by
  fin_cases i <;> decide

lemma flipRow_lt3 (i : V) : (flipRow i).val < 3 ↔ ¬ (i.val < 3) := by
  fin_cases i <;> decide

def shouldSwap (b : V → Bool) (σ : Equiv.Perm V) (i : V) : Bool :=
  if i.val < 3 then b (σ i) && !b (σ (flipRow i)) else !b (σ i) && b (σ (flipRow i))

lemma shouldSwap_flip (b : V → Bool) (σ : Equiv.Perm V) (i : V) :
    shouldSwap b σ (flipRow i) = shouldSwap b σ i := by
  fin_cases i <;> simp [shouldSwap, flipRow, Bool.and_comm]

def swapRows (b : V → Bool) (σ : Equiv.Perm V) : Equiv.Perm V :=
  ⟨fun i => if shouldSwap b σ i then flipRow i else i,
   fun i => if shouldSwap b σ i then flipRow i else i,
   fun i => by
     by_cases h : shouldSwap b σ i
     · simp [h, shouldSwap_flip, flipRow_invol]
     · simp [h],
   fun i => by
     by_cases h : shouldSwap b σ i
     · simp [h, shouldSwap_flip, flipRow_invol]
     · simp [h]⟩

def canon (b : V → Bool) (σ : Equiv.Perm V) : Equiv.Perm V :=
  (swapRows b σ).trans σ

lemma canon_apply (b : V → Bool) (σ : Equiv.Perm V) (i : V) :
    canon b σ i = if shouldSwap b σ i then σ (flipRow i) else σ i := by
  simp only [canon, Equiv.trans_apply, swapRows, Equiv.coe_fn_mk]
  split_ifs <;> rfl

lemma shouldSwap_canon (b : V → Bool) (σ : Equiv.Perm V) (i : V) :
    shouldSwap b (canon b σ) i = false := by
  by_cases h3 : i.val < 3
  · have hf3 : ¬ (flipRow i).val < 3 := fun h => ((flipRow_lt3 i).1 h) h3
    simp only [shouldSwap, h3, hf3, ↓reduceIte, canon_apply, flipRow_invol]
    cases h1 : b (σ i) <;> cases h2 : b (σ (flipRow i)) <;> simp_all
  · have hf3 : (flipRow i).val < 3 := (flipRow_lt3 i).2 h3
    simp only [shouldSwap, h3, hf3, ↓reduceIte, canon_apply, flipRow_invol]
    cases h1 : b (σ i) <;> cases h2 : b (σ (flipRow i)) <;> simp_all

lemma canon_id_of_not_swap (b : V → Bool) (γ : Equiv.Perm V)
    (h : ∀ i : V, shouldSwap b γ i = false) : canon b γ = γ := by
  ext i
  simp [canon_apply, h i]

lemma sigma_mem_canon_pair (b : V → Bool) (σ : Equiv.Perm V) (i : V) :
    (canon b σ i = σ i ∧ canon b σ (flipRow i) = σ (flipRow i)) ∨
    (canon b σ i = σ (flipRow i) ∧ canon b σ (flipRow i) = σ i) := by
  by_cases h : shouldSwap b σ i
  · right; simp [canon_apply, h, shouldSwap_flip, flipRow_invol]
  · left; simp [canon_apply, h, shouldSwap_flip]

section WitnessClassical

open Classical

lemma cellCost_Aof_le (b : V → Bool) :
    cellCostAux (Aof b) ≤ ((Finset.univ : Finset (Equiv.Perm V)).image (canon b)).card := by
  let C := (Finset.univ : Finset (Equiv.Perm V)).image (canon b)
  let e : Fin C.card ≃ C := (Finset.equivFin C).symm
  let F : Fin C.card → Finset (Finset (V × V)) := fun c =>
    (Finset.univ.filter (fun σ : Equiv.Perm V => canon b σ = (e c).1)).image graphP
  unfold cellCostAux
  apply Nat.sInf_le
  refine ⟨F, ?_, ?_⟩
  · intro X hX
    rcases eq_graphP_of_legalP hX with ⟨σ, rfl⟩
    have hmem : canon b σ ∈ C := Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩
    refine ⟨e.symm ⟨canon b σ, hmem⟩, ?_, ?_⟩
    · refine Finset.mem_image.2 ⟨σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simp
    · intro c hc
      rcases Finset.mem_image.1 hc with ⟨τ, hτ, hgt⟩
      have hst : τ = σ := graphP_inj hgt
      subst hst
      have heq : (e c).1 = canon b τ := (Finset.mem_filter.1 hτ).2.symm
      exact e.injective (Subtype.ext (by simp [heq]))
  · intro c
    let γ := (e c).1
    have hγ_mem : γ ∈ C := (e c).2
    rcases Finset.mem_image.1 hγ_mem with ⟨σ0, _, hσ0⟩
    have hFc_ne : (F c).Nonempty := by
      refine ⟨graphP σ0, Finset.mem_image.2 ⟨σ0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hσ0⟩, rfl⟩⟩
    refine ⟨hFc_ne, ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_image.1 hX with ⟨σ, _, rfl⟩
      exact legalP_graphP σ
    · intro X hX Y hY
      rcases Finset.mem_image.1 hX with ⟨σ, hσf, rfl⟩
      rcases Finset.mem_image.1 hY with ⟨τ, hτf, rfl⟩
      have hσ : canon b σ = γ := (Finset.mem_filter.1 hσf).2
      have hτ : canon b τ = γ := (Finset.mem_filter.1 hτf).2
      have hγ_sw : ∀ i, shouldSwap b γ i = false := by
        intro i; rw [← hσ]; exact shouldSwap_canon b σ i
      have hσ_pair : ∀ i, σ i = γ i ∨ σ i = γ (flipRow i) := by
        intro i
        rcases sigma_mem_canon_pair b σ i with ⟨h1, _⟩ | ⟨_, h2⟩
        · left; rw [← h1, hσ]
        · right; rw [← h2, hσ]
      have hτ_pair : ∀ i, τ i = γ i ∨ τ i = γ (flipRow i) := by
        intro i
        rcases sigma_mem_canon_pair b τ i with ⟨h1, _⟩ | ⟨_, h2⟩
        · left; rw [← h1, hτ]
        · right; rw [← h2, hτ]
      have hpair_of : ∀ ρ : Equiv.Perm V, canon b ρ = γ → ∀ i : V,
          (ρ i = γ i ↔ ρ (flipRow i) = γ (flipRow i)) ∧
          (ρ i = γ (flipRow i) ↔ ρ (flipRow i) = γ i) := by
        intro ρ hρ i
        have hne : γ i ≠ γ (flipRow i) := fun h => (flipRow_ne i).symm (γ.injective h)
        rcases sigma_mem_canon_pair b ρ i with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hρ] at ha hb
          refine ⟨by rw [← ha, ← hb]; simp, ?_⟩
          constructor <;> intro h
          · exact False.elim (hne (ha.trans h))
          · exact False.elim (hne (hb.trans h).symm)
        · rw [hρ] at ha hb
          refine ⟨?_, by rw [← ha, ← hb]; simp⟩
          constructor <;> intro h
          · exact False.elim (hne (hb.trans h).symm)
          · exact False.elim (hne (ha.trans h))
      have hpair_set : ∀ i : V, (σ i = γ i ↔ σ (flipRow i) = γ (flipRow i)) ∧
          (σ i = γ (flipRow i) ↔ σ (flipRow i) = γ i) ∧
          (τ i = γ i ↔ τ (flipRow i) = γ (flipRow i)) ∧
          (τ i = γ (flipRow i) ↔ τ (flipRow i) = γ i) :=
        fun i => ⟨(hpair_of σ hσ i).1, (hpair_of σ hσ i).2, (hpair_of τ hτ i).1, (hpair_of τ hτ i).2⟩
      have hagree_flip : ∀ i, (σ (flipRow i) = τ (flipRow i)) ↔ (σ i = τ i) := by
        intro i
        rcases hσ_pair i with hs | hs <;> rcases hτ_pair i with ht | ht
        · have hs' := (hpair_set i).1.1 hs
          have ht' := (hpair_set i).2.2.1.1 ht
          simp [hs, ht, hs', ht']
        · have hs' := (hpair_set i).1.1 hs
          have ht' := (hpair_set i).2.2.2.1 ht
          have hne : γ i ≠ γ (flipRow i) := fun h => (flipRow_ne i).symm (γ.injective h)
          simp [hs, ht, hs', ht', hne, hne.symm]
        · have hs' := (hpair_set i).2.1.1 hs
          have ht' := (hpair_set i).2.2.1.1 ht
          have hne : γ i ≠ γ (flipRow i) := fun h => (flipRow_ne i).symm (γ.injective h)
          simp [hs, ht, hs', ht', hne, hne.symm]
        · have hs' := (hpair_set i).2.1.1 hs
          have ht' := (hpair_set i).2.2.2.1 ht
          simp [hs, ht, hs', ht']
      let fJ : V → V := fun i => if σ i = τ i then σ i else γ i
      let fM : V → V := fun i => if σ i = τ i then σ i else γ (flipRow i)
      have hf_inj_aux : ∀ (g : V → V), (∀ i, g i = γ i ∨ g i = γ (flipRow i)) →
          (∀ i, g i = g (flipRow i) → False) → Function.Injective g := by
        intro g hg hne x y hxy
        rcases hg x with hx | hx <;> rcases hg y with hy | hy
        · exact γ.injective (hx.symm.trans (hxy.trans hy))
        · have heq : x = flipRow y := γ.injective (hx.symm.trans (hxy.trans hy))
          subst heq
          exact False.elim (hne y hxy.symm)
        · have heq : flipRow x = y := γ.injective (hx.symm.trans (hxy.trans hy))
          subst heq
          exact False.elim (hne x hxy)
        · exact (Equiv.injective ⟨flipRow, flipRow, flipRow_invol, flipRow_invol⟩)
            (γ.injective (hx.symm.trans (hxy.trans hy)))
      have hfJ_inj : Function.Injective fJ := by
        apply hf_inj_aux fJ
        · intro i
          by_cases h : σ i = τ i
          · dsimp only [fJ]; rw [if_pos h]; exact hσ_pair i
          · dsimp only [fJ]; rw [if_neg h]; left; rfl
        · intro i heq
          have hflip := hagree_flip i
          by_cases h : σ i = τ i
          · have hf : σ (flipRow i) = τ (flipRow i) := hflip.2 h
            dsimp only [fJ] at heq; rw [if_pos h, if_pos hf] at heq
            exact flipRow_ne i (σ.injective heq).symm
          · have hf : σ (flipRow i) ≠ τ (flipRow i) := mt hflip.1 h
            dsimp only [fJ] at heq; rw [if_neg h, if_neg hf] at heq
            exact flipRow_ne i (γ.injective heq).symm
      have hfM_inj : Function.Injective fM := by
        apply hf_inj_aux fM
        · intro i
          by_cases h : σ i = τ i
          · dsimp only [fM]; rw [if_pos h]; exact hσ_pair i
          · dsimp only [fM]; rw [if_neg h]; right; rfl
        · intro i heq
          have hflip := hagree_flip i
          by_cases h : σ i = τ i
          · have hf : σ (flipRow i) = τ (flipRow i) := hflip.2 h
            dsimp only [fM] at heq; rw [if_pos h, if_pos hf] at heq
            exact flipRow_ne i (σ.injective heq).symm
          · have hf : σ (flipRow i) ≠ τ (flipRow i) := mt hflip.1 h
            dsimp only [fM] at heq; rw [if_neg h, if_neg hf, flipRow_invol] at heq
            exact flipRow_ne i (γ.injective heq)
      let σJ : Equiv.Perm V := Equiv.ofBijective fJ ((Fintype.bijective_iff_injective_and_card fJ).2 ⟨hfJ_inj, rfl⟩)
      let σM : Equiv.Perm V := Equiv.ofBijective fM ((Fintype.bijective_iff_injective_and_card fM).2 ⟨hfM_inj, rfl⟩)
      have hP_iff : ∀ i j : V, (i, j) ∈ Pof (Aof b) ↔ (b j = true ∧ ¬ i.val < 3) ∨ (b j = false ∧ i.val < 3) := by
        intro i j
        unfold Pof
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Aof]
        cases hb : b j
        · simp [hb, mem_S0a_iff]
        · simp [hb, mem_S0b_iff]
      have hγP : ∀ i : V, b (γ i) ≠ b (γ (flipRow i)) →
          (i, γ i) ∈ Pof (Aof b) ∧ (i, γ (flipRow i)) ∉ Pof (Aof b) := by
        intro i hbne
        have hsw := hγ_sw i
        rw [hP_iff, hP_iff]
        by_cases h3 : i.val < 3
        · simp only [shouldSwap, h3, ↓reduceIte] at hsw
          cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;>
            rw [h1, h2] at hsw hbne <;>
            first | exact absurd hsw (by decide) | exact False.elim (hbne rfl) | simp [h1, h2, h3]
        · simp only [shouldSwap, h3, ↓reduceIte] at hsw
          cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;>
            rw [h1, h2] at hsw hbne <;>
            first | exact absurd hsw (by decide) | exact False.elim (hbne rfl) | simp [h1, h2, h3]
      have hdisagree_b : ∀ i : V, σ i ≠ τ i → b (γ i) ≠ b (γ (flipRow i)) := by
        intro i hne hbeq
        have hswσ : shouldSwap b σ i = false := by
          have : b (σ i) = b (σ (flipRow i)) := by
            rcases sigma_mem_canon_pair b σ i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              (rw [hσ] at ha hb; rw [← ha, ← hb, hbeq])
          by_cases h3 : i.val < 3 <;> simp [shouldSwap, h3, this]
        have hswτ : shouldSwap b τ i = false := by
          have : b (τ i) = b (τ (flipRow i)) := by
            rcases sigma_mem_canon_pair b τ i with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
              (rw [hτ] at ha hb; rw [← ha, ← hb, hbeq])
          by_cases h3 : i.val < 3 <;> simp [shouldSwap, h3, this]
        have h1 : σ i = γ i := by rw [← hσ, canon_apply, hswσ]; simp
        have h2 : τ i = γ i := by rw [← hτ, canon_apply, hswτ]; simp
        exact hne (h1.trans h2.symm)
      have hJoin_eq : joinP (Pof (Aof b)) (graphP σ) (graphP τ) = graphP σJ := by
        ext ⟨i, j⟩
        rw [mem_graphP]
        change (i, j) ∈ joinP (Pof (Aof b)) (graphP σ) (graphP τ) ↔ fJ i = j
        by_cases hst : σ i = τ i
        · dsimp only [fJ]
          rw [if_pos hst]
          simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graphP]
          rw [← hst]
          by_cases hp : (i, j) ∈ Pof (Aof b) <;>
            simp only [hp, not_true_eq_false, not_false_eq_true, and_true, and_false,
              or_false, false_or, or_self, and_self]
        · have hbne := hdisagree_b i hst
          rcases hγP i hbne with ⟨hPin, hPout⟩
          have hcases : (σ i = γ i ∧ τ i = γ (flipRow i)) ∨ (σ i = γ (flipRow i) ∧ τ i = γ i) := by
            rcases hσ_pair i with hs | hs <;> rcases hτ_pair i with ht | ht
            · exact False.elim (hst (hs.trans ht.symm))
            · left; exact ⟨hs, ht⟩
            · right; exact ⟨hs, ht⟩
            · exact False.elim (hst (hs.trans ht.symm))
          dsimp only [fJ]
          rw [if_neg hst]
          simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graphP]
          rcases hcases with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · rw [hs, ht]
            constructor
            · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨(h1 | h1), hp⟩)
              · exact False.elim (hst (by rw [hs, ht, h1, h2]))
              · exact h1
              · rw [← h1] at hp; exact False.elim (hPout hp)
            · intro hj; right; exact ⟨Or.inl hj, hj ▸ hPin⟩
          · rw [hs, ht]
            constructor
            · rintro (⟨⟨h1, h2⟩, _⟩ | ⟨(h1 | h1), hp⟩)
              · exact False.elim (hst (by rw [hs, ht, h1, h2]))
              · rw [← h1] at hp; exact False.elim (hPout hp)
              · exact h1
            · intro hj; right; exact ⟨Or.inr hj, hj ▸ hPin⟩
      have hMeet_eq : meetP (Pof (Aof b)) (graphP σ) (graphP τ) = graphP σM := by
        ext ⟨i, j⟩
        rw [mem_graphP]
        change (i, j) ∈ meetP (Pof (Aof b)) (graphP σ) (graphP τ) ↔ fM i = j
        by_cases hst : σ i = τ i
        · dsimp only [fM]
          rw [if_pos hst]
          simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graphP]
          rw [← hst]
          by_cases hp : (i, j) ∈ Pof (Aof b) <;>
            simp only [hp, not_true_eq_false, not_false_eq_true, and_true, and_false,
              or_false, false_or, or_self, and_self]
        · have hbne := hdisagree_b i hst
          rcases hγP i hbne with ⟨hPin, hPout⟩
          have hcases : (σ i = γ i ∧ τ i = γ (flipRow i)) ∨ (σ i = γ (flipRow i) ∧ τ i = γ i) := by
            rcases hσ_pair i with hs | hs <;> rcases hτ_pair i with ht | ht
            · exact False.elim (hst (hs.trans ht.symm))
            · left; exact ⟨hs, ht⟩
            · right; exact ⟨hs, ht⟩
            · exact False.elim (hst (hs.trans ht.symm))
          dsimp only [fM]
          rw [if_neg hst]
          simp only [meetP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, mem_graphP]
          rcases hcases with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · rw [hs, ht]
            constructor
            · rintro (⟨(h1 | h1), hp⟩ | ⟨⟨h1, h2⟩, _⟩)
              · rw [← h1] at hp; exact False.elim (hp hPin)
              · exact h1
              · exact False.elim (hst (by rw [hs, ht, h1, h2]))
            · intro hj; left; exact ⟨Or.inr hj, hj ▸ hPout⟩
          · rw [hs, ht]
            constructor
            · rintro (⟨(h1 | h1), hp⟩ | ⟨⟨h1, h2⟩, _⟩)
              · exact h1
              · rw [← h1] at hp; exact False.elim (hp hPin)
              · exact False.elim (hst (by rw [hs, ht, h1, h2]))
            · intro hj; left; exact ⟨Or.inl hj, hj ▸ hPout⟩
      have hcanonJ : canon b σJ = γ := by
        ext i
        rw [canon_apply]
        have hflip := hagree_flip i
        by_cases hst : σ i = τ i
        · have hf : σ (flipRow i) = τ (flipRow i) := hflip.2 hst
          have hs1 : σJ i = σ i := by dsimp only [σJ, fJ]; exact if_pos hst
          have hs2 : σJ (flipRow i) = σ (flipRow i) := by dsimp only [σJ, fJ]; exact if_pos hf
          have hsw : shouldSwap b σJ i = shouldSwap b σ i := by
            by_cases h3 : i.val < 3 <;> simp only [shouldSwap, h3, hs1, hs2]
          rw [hsw, ← hσ, canon_apply]
          split_ifs with hsw' <;> simp [hs1, hs2]
        · have hf : σ (flipRow i) ≠ τ (flipRow i) := mt hflip.1 hst
          have hs1 : σJ i = γ i := by dsimp only [σJ, fJ]; exact if_neg hst
          have hs2 : σJ (flipRow i) = γ (flipRow i) := by dsimp only [σJ, fJ]; exact if_neg hf
          have hsw : shouldSwap b σJ i = shouldSwap b γ i := by
            by_cases h3 : i.val < 3 <;> simp only [shouldSwap, h3, hs1, hs2]
          rw [hsw, hγ_sw i]
          simp [hs1]
      have hcanonM : canon b σM = γ := by
        ext i
        rw [canon_apply]
        have hflip := hagree_flip i
        by_cases hst : σ i = τ i
        · have hf : σ (flipRow i) = τ (flipRow i) := hflip.2 hst
          have hs1 : σM i = σ i := by dsimp only [σM, fM]; exact if_pos hst
          have hs2 : σM (flipRow i) = σ (flipRow i) := by dsimp only [σM, fM]; exact if_pos hf
          have hsw : shouldSwap b σM i = shouldSwap b σ i := by
            by_cases h3 : i.val < 3 <;> simp only [shouldSwap, h3, hs1, hs2]
          rw [hsw, ← hσ, canon_apply]
          split_ifs with hsw' <;> simp [hs1, hs2]
        · have hf : σ (flipRow i) ≠ τ (flipRow i) := mt hflip.1 hst
          have hbne := hdisagree_b i hst
          have hs1 : σM i = γ (flipRow i) := by dsimp only [σM, fM]; exact if_neg hst
          have hs2 : σM (flipRow i) = γ i := by
            change (if σ (flipRow i) = τ (flipRow i) then σ (flipRow i)
              else γ (flipRow (flipRow i))) = γ i
            rw [if_neg hf, flipRow_invol]
          have hsw : shouldSwap b σM i = true := by
            have hγsw := hγ_sw i
            by_cases h3 : i.val < 3
            · simp only [shouldSwap, h3, ↓reduceIte] at hγsw
              simp only [shouldSwap, h3, ↓reduceIte, hs1, hs2]
              cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;>
                rw [h1, h2] at hγsw hbne <;>
                first | exact absurd hγsw (by decide) | exact False.elim (hbne rfl) | simp [h1, h2]
            · simp only [shouldSwap, h3, ↓reduceIte] at hγsw
              simp only [shouldSwap, h3, ↓reduceIte, hs1, hs2]
              cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;>
                rw [h1, h2] at hγsw hbne <;>
                first | exact absurd hγsw (by decide) | exact False.elim (hbne rfl) | simp [h1, h2]
          rw [hsw]
          simp [hs2]
      rw [hJoin_eq, hMeet_eq]
      exact ⟨Finset.mem_image.2 ⟨σJ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcanonJ⟩, rfl⟩,
        Finset.mem_image.2 ⟨σM, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcanonM⟩, rfl⟩⟩

end WitnessClassical

def pairGoodCount : Nat :=
  (Finset.univ.filter (fun f : Fin 3 → Bool × Bool => ∀ t : Fin 3, !(f t).1 || (f t).2)).card

theorem pairGoodCount_eq : pairGoodCount = 27 := by
  decide

lemma sum_canon_card :
    ∑ b : V → Bool, ((Finset.univ : Finset (Equiv.Perm V)).image (canon b)).card = 19440 := by
  have hmem_iff : ∀ (b : V → Bool) (γ : Equiv.Perm V),
      γ ∈ (Finset.univ : Finset (Equiv.Perm V)).image (canon b) ↔
        ∀ t : Fin 3, !(b (γ ⟨t.val, by omega⟩)) || b (γ (flipRow ⟨t.val, by omega⟩)) := by
    intro b γ
    constructor
    · intro h
      rcases Finset.mem_image.1 h with ⟨σ, _, rfl⟩
      intro t
      have hsw := shouldSwap_canon b σ ⟨t.val, by omega⟩
      have hlt : (⟨t.val, by omega⟩ : V).val < 3 := t.isLt
      simp only [shouldSwap, hlt, ↓reduceIte, Bool.and_eq_false_eq_eq_false_or_eq_false,
        Bool.not_eq_false'] at hsw
      cases h1 : b (canon b σ ⟨t.val, by omega⟩) <;>
        cases h2 : b (canon b σ (flipRow ⟨t.val, by omega⟩)) <;> simp_all
    · intro h
      refine Finset.mem_image.2 ⟨γ, Finset.mem_univ _, canon_id_of_not_swap b γ fun i => ?_⟩
      by_cases h3 : i.val < 3
      · have ht := h ⟨i.val, h3⟩
        simp only [shouldSwap, h3, ↓reduceIte]
        cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;> simp_all
      · have h3f : (flipRow i).val < 3 := (flipRow_lt3 i).2 h3
        have ht := h ⟨(flipRow i).val, h3f⟩
        have hfe1 : (⟨(⟨(flipRow i).val, h3f⟩ : Fin 3).val, by omega⟩ : V) = flipRow i := rfl
        rw [hfe1, flipRow_invol] at ht
        simp only [shouldSwap, h3, ↓reduceIte]
        cases h1 : b (γ i) <;> cases h2 : b (γ (flipRow i)) <;>
          rw [h1, h2] at ht <;>
          first | exact absurd ht (by decide) | simp [h1, h2]
  have hswap : ∑ b : V → Bool, ((Finset.univ : Finset (Equiv.Perm V)).image (canon b)).card =
      ∑ γ : Equiv.Perm V, ∑ b : V → Bool,
        if (∀ t : Fin 3, !(b (γ ⟨t.val, by omega⟩)) || b (γ (flipRow ⟨t.val, by omega⟩))) then 1 else 0 := by
    trans ∑ b : V → Bool, ∑ γ : Equiv.Perm V,
        if (∀ t : Fin 3, !(b (γ ⟨t.val, by omega⟩)) || b (γ (flipRow ⟨t.val, by omega⟩))) then 1 else 0
    · apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply Finset.card_bij (fun γ _ => γ)
      · intro γ hγ
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmem_iff b γ).1 hγ⟩
      · intro _ _ _ _ h; exact h
      · intro γ hγ
        exact ⟨γ, (hmem_iff b γ).2 (Finset.mem_filter.1 hγ).2, rfl⟩
    · exact Finset.sum_comm
  rw [hswap]
  have hγ_count : ∀ γ : Equiv.Perm V,
      (∑ b : V → Bool,
        if (∀ t : Fin 3, !(b (γ ⟨t.val, by omega⟩)) || b (γ (flipRow ⟨t.val, by omega⟩))) then 1 else 0) = 27 := by
    intro γ
    let idx : Fin 3 → Bool → V := fun t flag =>
      if flag then flipRow ⟨t.val, by omega⟩ else ⟨t.val, by omega⟩
    have hidx_inj : Function.Injective (fun p : Fin 3 × Bool => idx p.1 p.2) := by
      decide
    let idxEquiv : Fin 3 × Bool ≃ V :=
      Equiv.ofBijective (fun p => idx p.1 p.2)
        ((Fintype.bijective_iff_injective_and_card _).2 ⟨hidx_inj, by decide⟩)
    let e : (V → Bool) ≃ (Fin 3 → Bool × Bool) :=
      { toFun := fun b t => (b (γ ⟨t.val, by omega⟩), b (γ (flipRow ⟨t.val, by omega⟩)))
        invFun := fun f v =>
          let p := idxEquiv.symm (γ.symm v)
          if p.2 then (f p.1).2 else (f p.1).1
        left_inv := fun b => by
          ext v
          obtain ⟨⟨t, flag⟩, ht⟩ := idxEquiv.surjective (γ.symm v)
          have hsym : idxEquiv.symm (γ.symm v) = (t, flag) := idxEquiv.symm_apply_eq.2 ht.symm
          have hv : v = γ (idx t flag) := by
            have := congrArg γ ht
            simpa [idxEquiv] using this.symm
          dsimp only
          rw [hsym]
          cases flag <;> simp [idx, hv]
        right_inv := fun f => by
          ext t
          · have h0 : idxEquiv (t, false) = ⟨t.val, by omega⟩ := by simp [idxEquiv, idx]
            have hs0 : idxEquiv.symm (γ.symm (γ ⟨t.val, by omega⟩)) = (t, false) := by
              rw [γ.symm_apply_apply, ← h0, idxEquiv.symm_apply_apply]
            dsimp only
            rw [hs0]
            rfl
          · have h1 : idxEquiv (t, true) = flipRow ⟨t.val, by omega⟩ := by simp [idxEquiv, idx]
            have hs1 : idxEquiv.symm (γ.symm (γ (flipRow ⟨t.val, by omega⟩))) = (t, true) := by
              rw [γ.symm_apply_apply, ← h1, idxEquiv.symm_apply_apply]
            dsimp only
            rw [hs1]
            rfl }
    have hbij : (∑ b : V → Bool,
        if (∀ t : Fin 3, !(b (γ ⟨t.val, by omega⟩)) || b (γ (flipRow ⟨t.val, by omega⟩))) then 1 else 0) =
        pairGoodCount := by
      unfold pairGoodCount
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply Finset.card_bij (fun b _ => e b)
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨Finset.mem_univ _, by simpa [e] using hb.2⟩
      · intro b1 _ b2 _ h; exact e.injective h
      · intro f hf
        rw [Finset.mem_filter] at hf
        refine ⟨e.symm f, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply f⟩
        have hfa := hf.2
        have heq := e.apply_symm_apply f
        intro t
        have hpair := congrFun heq t
        have h1 : (e (e.symm f) t).1 = (f t).1 := congrArg Prod.fst hpair
        have h2 : (e (e.symm f) t).2 = (f t).2 := congrArg Prod.snd hpair
        change e.symm f (γ ⟨t.val, by omega⟩) = (f t).1 at h1
        change e.symm f (γ (flipRow ⟨t.val, by omega⟩)) = (f t).2 at h2
        rw [h1, h2]
        exact hfa t
    rw [hbij, pairGoodCount_eq]
  trans ∑ _γ : Equiv.Perm V, 27
  · apply Finset.sum_congr rfl; intro γ _; exact hγ_count γ
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num

lemma witness_exists :
    ∃ w : Finset V → Nat, 0 < massAux w ∧ 27 * (6 : Nat).factorial * (massAux w) ^ 6 = 64 * totalAux w := by
  refine ⟨w0, by rw [massAux_w0]; omega, ?_⟩
  have hle : totalAux w0 ≤ 19440 := by
    rw [totalAux_w0, ← sum_canon_card]
    exact Finset.sum_le_sum fun b _ => cellCost_Aof_le b
  have hge := (lower_bound_all w0 (by rw [massAux_w0]; omega)).1
  rw [massAux_w0] at hge ⊢
  have hfac : (6 : Nat).factorial = 720 := by decide
  rw [hfac] at hge ⊢
  omega

lemma cellCostAux_eq_gen (A : V → Finset V)
    (deq : DecidableEq (V × V))
    (dp : DecidablePred (fun e : V × V => e.1 ∈ A e.2)) :
    sInf {k : Nat | ∃ F : Fin k → Finset (Finset (V × V)),
      (∀ X, (∃ σ : Equiv.Perm V, ∀ i j, (i, j) ∈ X ↔ σ i = j) → ∃! i, X ∈ F i) ∧
      ∀ i, (F i).Nonempty ∧
        (∀ X ∈ F i, ∃ σ : Equiv.Perm V, ∀ i j, (i, j) ∈ X ↔ σ i = j) ∧
        ∀ X ∈ F i, ∀ Y ∈ F i,
          (@max (Finset (V × V)) (@Finset.instMax (V × V) deq)
            (@sdiff (Finset (V × V)) (@Finset.instSDiff (V × V) deq)
              (@min (Finset (V × V)) (@Finset.instMin (V × V) deq) X Y)
              (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))
            (@min (Finset (V × V)) (@Finset.instMin (V × V) deq)
              (@max (Finset (V × V)) (@Finset.instMax (V × V) deq) X Y)
              (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))) ∈ F i ∧
          (@max (Finset (V × V)) (@Finset.instMax (V × V) deq)
            (@sdiff (Finset (V × V)) (@Finset.instSDiff (V × V) deq)
              (@max (Finset (V × V)) (@Finset.instMax (V × V) deq) X Y)
              (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))
            (@min (Finset (V × V)) (@Finset.instMin (V × V) deq)
              (@min (Finset (V × V)) (@Finset.instMin (V × V) deq) X Y)
              (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))) ∈ F i} =
    cellCostAux A := by
  unfold cellCostAux legalP
  apply congrArg sInf
  ext k
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun F => and_congr Iff.rfl <| forall_congr' fun i =>
    and_congr Iff.rfl <| and_congr Iff.rfl <| forall₂_congr fun X _ => forall₂_congr fun Y _ => ?_
  have h1 : (@max (Finset (V × V)) (@Finset.instMax (V × V) deq)
      (@sdiff (Finset (V × V)) (@Finset.instSDiff (V × V) deq)
        (@min (Finset (V × V)) (@Finset.instMin (V × V) deq) X Y)
        (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))
      (@min (Finset (V × V)) (@Finset.instMin (V × V) deq)
        (@max (Finset (V × V)) (@Finset.instMax (V × V) deq) X Y)
        (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))) = joinP (Pof A) X Y := by
    unfold joinP Pof
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
  have h2 : (@max (Finset (V × V)) (@Finset.instMax (V × V) deq)
      (@sdiff (Finset (V × V)) (@Finset.instSDiff (V × V) deq)
        (@max (Finset (V × V)) (@Finset.instMax (V × V) deq) X Y)
        (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))
      (@min (Finset (V × V)) (@Finset.instMin (V × V) deq)
        (@min (Finset (V × V)) (@Finset.instMin (V × V) deq) X Y)
        (@Finset.filter (V × V) (fun e => e.1 ∈ A e.2) dp Finset.univ))) = meetP (Pof A) X Y := by
    unfold meetP Pof
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
  rw [h1, h2]

end PEqualNP.Outside.L_pcx_514_aux

theorem PEqualNP.Outside.L_pcx_514 : (letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let V := Fin 6
let cellCost := fun (A : V → Finset V) =>
  let P := Finset.univ.filter (fun e : V × V => e.1 ∈ A e.2)
  let legal := fun (X : Finset (V × V)) =>
    ∃ σ : Equiv.Perm V, ∀ i j, (i,j) ∈ X ↔ σ i = j
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset (V × V)),
    (∀ X, legal X → ∃! i, X ∈ F i) ∧
    ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i}
let mass := fun w : Finset V → Nat => Finset.univ.sum w
let total := fun w : Finset V → Nat =>
  Finset.univ.sum (fun A : V → Finset V =>
    cellCost A * Finset.univ.prod (fun j => w (A j)))
(∀ w, 0 < mass w →
  let goal := 27 * (6 : Nat).factorial * (mass w)^6
  goal ≤ 64 * total w ∧ (goal = 64 * total w →
    (∀ i : V, 2 * (Finset.univ.filter (fun T : Finset V => i ∈ T)).sum w = mass w) ∧
    ∀ T : Finset V, 0 < w T → T.card = 3)) ∧
∃ w, 0 < mass w ∧ 27 * (6 : Nat).factorial * (mass w)^6 = 64 * total w) := by
  dsimp only
  have hmass : ∀ w, Finset.univ.sum w = PEqualNP.Outside.L_pcx_514_aux.massAux w := fun _ => rfl
  have htotal : ∀ (fV : Fintype (Fin 6 → Finset (Fin 6)))
      (deq : DecidableEq (Fin 6 × Fin 6))
      (dp : ∀ A : Fin 6 → Finset (Fin 6), DecidablePred (fun e : Fin 6 × Fin 6 => e.1 ∈ A e.2))
      (w : Finset (Fin 6) → Nat),
      @Finset.sum (Fin 6 → Finset (Fin 6)) Nat _ (@Finset.univ (Fin 6 → Finset (Fin 6)) fV)
        (fun A : Fin 6 → Finset (Fin 6) =>
          sInf {k : Nat | ∃ F : Fin k → Finset (Finset (Fin 6 × Fin 6)),
            (∀ X, (∃ σ : Equiv.Perm (Fin 6), ∀ i j, (i, j) ∈ X ↔ σ i = j) → ∃! i, X ∈ F i) ∧
            ∀ i, (F i).Nonempty ∧
              (∀ X ∈ F i, ∃ σ : Equiv.Perm (Fin 6), ∀ i j, (i, j) ∈ X ↔ σ i = j) ∧
              ∀ X ∈ F i, ∀ Y ∈ F i,
                (@Max.max (Finset (Fin 6 × Fin 6)) (@Finset.instMax (Fin 6 × Fin 6) deq)
                  (@SDiff.sdiff (Finset (Fin 6 × Fin 6)) (@Finset.instSDiff (Fin 6 × Fin 6) deq)
                    (@Min.min (Finset (Fin 6 × Fin 6)) (@Finset.instMin (Fin 6 × Fin 6) deq) X Y)
                    (@Finset.filter (Fin 6 × Fin 6) (fun e => e.1 ∈ A e.2) (dp A) Finset.univ))
                  (@Min.min (Finset (Fin 6 × Fin 6)) (@Finset.instMin (Fin 6 × Fin 6) deq)
                    (@Max.max (Finset (Fin 6 × Fin 6)) (@Finset.instMax (Fin 6 × Fin 6) deq) X Y)
                    (@Finset.filter (Fin 6 × Fin 6) (fun e => e.1 ∈ A e.2) (dp A) Finset.univ))) ∈ F i ∧
                (@Max.max (Finset (Fin 6 × Fin 6)) (@Finset.instMax (Fin 6 × Fin 6) deq)
                  (@SDiff.sdiff (Finset (Fin 6 × Fin 6)) (@Finset.instSDiff (Fin 6 × Fin 6) deq)
                    (@Max.max (Finset (Fin 6 × Fin 6)) (@Finset.instMax (Fin 6 × Fin 6) deq) X Y)
                    (@Finset.filter (Fin 6 × Fin 6) (fun e => e.1 ∈ A e.2) (dp A) Finset.univ))
                  (@Min.min (Finset (Fin 6 × Fin 6)) (@Finset.instMin (Fin 6 × Fin 6) deq)
                    (@Min.min (Finset (Fin 6 × Fin 6)) (@Finset.instMin (Fin 6 × Fin 6) deq) X Y)
                    (@Finset.filter (Fin 6 × Fin 6) (fun e => e.1 ∈ A e.2) (dp A) Finset.univ))) ∈ F i} *
          Finset.univ.prod (fun j => w (A j))) =
      PEqualNP.Outside.L_pcx_514_aux.totalAux w := by
    intro fV deq dp w
    unfold PEqualNP.Outside.L_pcx_514_aux.totalAux
    have h_univ : ∀ f1 f2 : Fintype (Fin 6 → Finset (Fin 6)),
        @Finset.univ (Fin 6 → Finset (Fin 6)) f1 = @Finset.univ (Fin 6 → Finset (Fin 6)) f2 :=
      fun f1 f2 => by rw [Subsingleton.elim f1 f2]
    apply Finset.sum_congr (h_univ fV _)
    intro A _
    rw [PEqualNP.Outside.L_pcx_514_aux.cellCostAux_eq_gen A deq (dp A)]
  have hhit : ∀ (dp : ∀ i : Fin 6, DecidablePred (fun T : Finset (Fin 6) => i ∈ T)) w i,
      @Finset.sum (Finset (Fin 6)) Nat _
        (@Finset.filter (Finset (Fin 6)) (fun T => i ∈ T) (dp i) Finset.univ) w =
      PEqualNP.Outside.L_pcx_514_aux.hitSum w i := by
    intro dp w i
    unfold PEqualNP.Outside.L_pcx_514_aux.hitSum
    congr 2
  let fV0 : Fintype (Fin 6 → Finset (Fin 6)) :=
    @Pi.instFintype (Fin 6) (fun _ => Finset (Fin 6))
      (fun a b => Classical.propDecidable (a = b)) (Fin.fintype 6) (fun _ => Finset.fintype)
  let deq0 : DecidableEq (Fin 6 × Fin 6) := fun a b => Classical.propDecidable (a = b)
  let dp0 : ∀ A : Fin 6 → Finset (Fin 6), DecidablePred (fun e : Fin 6 × Fin 6 => e.1 ∈ A e.2) :=
    fun A e => Classical.propDecidable (e.1 ∈ A e.2)
  let dph0 : ∀ i : Fin 6, DecidablePred (fun T : Finset (Fin 6) => i ∈ T) :=
    fun i T => Classical.propDecidable (i ∈ T)
  refine ⟨fun w hm => ?_, ?_⟩
  · rw [hmass w] at hm
    rw [hmass w, htotal fV0 deq0 dp0 w]
    have h := PEqualNP.Outside.L_pcx_514_aux.lower_bound_all w hm
    refine ⟨h.1, fun heq => ?_⟩
    rcases h.2 heq with ⟨h1, h2⟩
    refine ⟨fun i => ?_, h2⟩
    rw [hhit dph0 w i]
    exact h1 i
  · rcases PEqualNP.Outside.L_pcx_514_aux.witness_exists with ⟨w, hm, heq⟩
    refine ⟨w, ?_, ?_⟩
    · rw [hmass w]; exact hm
    · rw [hmass w, htotal fV0 deq0 dp0 w]; exact heq
