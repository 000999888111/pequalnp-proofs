import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7322

def ipSet (k : ℕ) : Finset (Fin k → Bool × Bool) :=
  Finset.univ.filter (fun z => (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)

def nodeSol (k : ℕ) (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) : Finset (Fin k → Bool × Bool) :=
  Finset.univ.filter (fun z =>
    ∀ r ∈ E, Finset.univ.sum (fun m : Fin k =>
      (if (z m).1 = true then (r.1 m).1 else (0 : ZMod 4)) +
      (if (z m).2 = true then (r.1 m).2 else (0 : ZMod 4))) + r.2 = 0)

def lin {k : ℕ} (z : Fin k → Bool × Bool) (v : Fin k → ZMod 4 × ZMod 4) : ZMod 4 :=
  Finset.univ.sum (fun m : Fin k =>
    (if (z m).1 = true then (v m).1 else (0 : ZMod 4)) +
    (if (z m).2 = true then (v m).2 else (0 : ZMod 4)))

noncomputable def chi (a : ZMod 4) : ℂ := Complex.I ^ a.val

lemma chi_zero : chi 0 = 1 := by simp [chi]

lemma chi_add (a b : ZMod 4) : chi (a + b) = chi a * chi b := by
  unfold chi
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 4, pow_add, pow_mul, Complex.I_pow_four,
    one_pow, mul_one]

lemma chi_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

lemma chi_pow (a : ZMod 4) (t : ℕ) : chi a ^ t = chi ((t : ZMod 4) * a) := by
  induction t with
  | zero => simp [chi_zero]
  | succ t ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, chi_add]

lemma norm_chi (a : ZMod 4) : ‖chi a‖ = 1 := by simp [chi]

lemma zmod4_cases (a : ZMod 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  revert a; decide

lemma chi_one : chi 1 = Complex.I := by
  have h : (1 : ZMod 4).val = 1 := rfl
  rw [chi, h, pow_one]

lemma chi_two : chi 2 = -1 := by
  have h : (2 : ZMod 4).val = 2 := rfl
  rw [chi, h, Complex.I_sq]

lemma chi_three : chi 3 = -Complex.I := by
  have h : (3 : ZMod 4).val = 3 := rfl
  rw [chi, h, pow_succ, Complex.I_sq]; ring

lemma geom (w : ZMod 4) : ∑ t ∈ Finset.range 4, chi w ^ t = if w = 0 then 4 else 0 := by
  rcases zmod4_cases w with rfl | rfl | rfl | rfl
  · rw [ite_eq_left rfl, chi_zero]; simp
  · rw [ite_eq_right (by decide), chi_one]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (1 + Complex.I) * Complex.I_sq
  · rw [ite_eq_right (by decide), chi_two]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  · rw [ite_eq_right (by decide), chi_three]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    linear_combination (1 - Complex.I) * Complex.I_sq

lemma G_bound (a b : ZMod 4) : Complex.normSq (1 + chi a + chi b - chi a * chi b) ≤ 8 := by
  rcases zmod4_cases a with rfl | rfl | rfl | rfl <;>
  rcases zmod4_cases b with rfl | rfl | rfl | rfl <;>
  simp [chi_zero, chi_one, chi_two, chi_three, Complex.normSq_apply] <;> norm_num

def sgnR (R : Type*) [CommRing R] {k : ℕ} (z : Fin k → Bool × Bool) : R :=
  ∏ m : Fin k, (if (z m).1 = true ∧ (z m).2 = true then (-1 : R) else 1)

lemma sgnR_eq (R : Type*) [CommRing R] {k : ℕ} (z : Fin k → Bool × Bool) :
    sgnR R z = (-1 : R) ^ (Finset.univ.filter
      (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card := by
  unfold sgnR
  rw [Finset.prod_ite]
  simp

lemma sgnR_of_mem (R : Type*) [CommRing R] {k : ℕ} (z : Fin k → Bool × Bool) (hz : z ∈ ipSet k) :
    sgnR R z = 1 := by
  rw [sgnR_eq]
  apply Even.neg_one_pow
  rw [Nat.even_iff]
  simpa [ipSet] using hz

noncomputable def ph {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (c : ZMod 4)
    (z : Fin k → Bool × Bool) : ℂ :=
  chi (lin z v + c) * sgnR ℂ z

def upd {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (t : ZMod 4) (u : Fin k → ZMod 4 × ZMod 4) :
    Fin k → ZMod 4 × ZMod 4 :=
  fun m => ((v m).1 + t * (u m).1, (v m).2 + t * (u m).2)

lemma lin_upd {k : ℕ} (z : Fin k → Bool × Bool) (v u : Fin k → ZMod 4 × ZMod 4) (t : ZMod 4) :
    lin z (upd v t u) = lin z v + t * lin z u := by
  unfold lin upd
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  split_ifs <;> ring

lemma ph_twist {k : ℕ} (v u : Fin k → ZMod 4 × ZMod 4) (c d : ZMod 4) (t : ℕ)
    (z : Fin k → Bool × Bool) :
    chi (lin z u + d) ^ t * ph v c z = ph (upd v (t : ZMod 4) u) (c + (t : ZMod 4) * d) z := by
  unfold ph
  rw [chi_pow, lin_upd, ← mul_assoc, ← chi_add]
  congr 2
  ring

lemma nodeSol_nil (k : ℕ) : nodeSol k [] = Finset.univ := by
  ext z; simp [nodeSol]

lemma nodeSol_cons (k : ℕ) (r : (Fin k → ZMod 4 × ZMod 4) × ZMod 4)
    (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) :
    nodeSol k (r :: E) = (nodeSol k E).filter (fun z => lin z r.1 + r.2 = 0) := by
  ext z
  rw [Finset.mem_filter]
  simp only [nodeSol, Finset.mem_filter, Finset.mem_univ, true_and, List.forall_mem_cons]
  exact and_comm

lemma step (k : ℕ) (r : (Fin k → ZMod 4 × ZMod 4) × ZMod 4)
    (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) (v : Fin k → ZMod 4 × ZMod 4) (c : ZMod 4) :
    4 * ∑ z ∈ nodeSol k (r :: E), ph v c z =
      ∑ t ∈ Finset.range 4, ∑ z ∈ nodeSol k E,
        ph (upd v (t : ZMod 4) r.1) (c + (t : ZMod 4) * r.2) z := by
  rw [nodeSol_cons, Finset.sum_filter]
  simp_rw [← ph_twist]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul, geom]
  split_ifs <;> ring

noncomputable def gfun {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (m : Fin k) (p : Bool × Bool) : ℂ :=
  chi (if p.1 = true then (v m).1 else 0) * chi (if p.2 = true then (v m).2 else 0) *
    (if p.1 = true ∧ p.2 = true then (-1 : ℂ) else 1)

lemma ph_prod {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (c : ZMod 4) (z : Fin k → Bool × Bool) :
    ph v c z = chi c * ∏ m : Fin k, gfun v m (z m) := by
  unfold ph lin sgnR gfun
  simp only [chi_add, chi_sum, Finset.prod_mul_distrib]
  ring

lemma gfun_sum {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (m : Fin k) :
    ∑ p : Bool × Bool, gfun v m p = 1 + chi (v m).1 + chi (v m).2 - chi (v m).1 * chi (v m).2 := by
  unfold gfun
  rw [Fintype.sum_prod_type]
  simp [chi_zero]
  ring

lemma gfun_sum_norm {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (m : Fin k) :
    ‖∑ p : Bool × Bool, gfun v m p‖ ≤ Real.sqrt 8 := by
  rw [gfun_sum, Complex.norm_def]
  exact Real.sqrt_le_sqrt (G_bound _ _)

lemma sum_ph_univ {k : ℕ} (v : Fin k → ZMod 4 × ZMod 4) (c : ZMod 4) :
    ∑ z : Fin k → Bool × Bool, ph v c z = chi c * ∏ m : Fin k, ∑ p : Bool × Bool, gfun v m p := by
  rw [Finset.sum_congr rfl (fun z _ => ph_prod v c z), ← Finset.mul_sum]
  congr 1
  rw [Fintype.prod_sum]

theorem main_bound (k : ℕ) (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) :
    ∀ (v : Fin k → ZMod 4 × ZMod 4) (c : ZMod 4),
      ‖∑ z ∈ nodeSol k E, ph v c z‖ ≤ Real.sqrt 8 ^ k := by
  induction E with
  | nil =>
    intro v c
    rw [nodeSol_nil, sum_ph_univ, norm_mul, norm_chi, one_mul, norm_prod]
    calc ∏ m : Fin k, ‖∑ p : Bool × Bool, gfun v m p‖ ≤ ∏ _m : Fin k, Real.sqrt 8 :=
          Finset.prod_le_prod₀ (fun m _ => norm_nonneg _) (fun m _ => gfun_sum_norm v m)
      _ = Real.sqrt 8 ^ k := by simp
  | cons r E ih =>
    intro v c
    have h4 := step k r E v c
    have hn : ‖(4 : ℂ) * ∑ z ∈ nodeSol k (r :: E), ph v c z‖ ≤ 4 * Real.sqrt 8 ^ k := by
      rw [h4]
      calc ‖∑ t ∈ Finset.range 4, ∑ z ∈ nodeSol k E,
              ph (upd v (t : ZMod 4) r.1) (c + (t : ZMod 4) * r.2) z‖
          ≤ ∑ t ∈ Finset.range 4, ‖∑ z ∈ nodeSol k E,
              ph (upd v (t : ZMod 4) r.1) (c + (t : ZMod 4) * r.2) z‖ := norm_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.range 4, Real.sqrt 8 ^ k := Finset.sum_le_sum (fun t _ => ih _ _)
        _ = 4 * Real.sqrt 8 ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    rw [norm_mul, Complex.norm_ofNat] at hn
    linarith

lemma ph_zero {k : ℕ} (z : Fin k → Bool × Bool) : ph 0 0 z = sgnR ℂ z := by
  simp [ph, lin, chi_zero]

lemma card_le_sqrt (k : ℕ) (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4))
    (h : nodeSol k E ⊆ ipSet k) : ((nodeSol k E).card : ℝ) ≤ Real.sqrt 8 ^ k := by
  have hsum : ∑ z ∈ nodeSol k E, ph 0 0 z = ((nodeSol k E).card : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z hz
    rw [ph_zero, sgnR_of_mem ℂ z (h hz), Nat.cast_one]
  have hb := main_bound k E 0 0
  rw [hsum, Complex.norm_natCast] at hb
  exact hb

theorem part1 (k : ℕ) (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4))
    (h : nodeSol k E ⊆ ipSet k) : (nodeSol k E).card ^ 2 ≤ 8 ^ k := by
  have h1 := card_le_sqrt k E h
  have h2 : ((nodeSol k E).card : ℝ) ^ 2 ≤ (Real.sqrt 8 ^ k) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  rw [← pow_mul, pow_mul', Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)] at h2
  exact_mod_cast h2

lemma ipSet_card (k : ℕ) : (2 * (ipSet k).card : ℝ) = 4 ^ k + 2 ^ k := by
  have hcard : ((ipSet k).card : ℝ) = ∑ z : Fin k → Bool × Bool,
      (if (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0
        then (1:ℝ) else 0) := by
    rw [ipSet, Finset.natCast_card_filter]
  have hpt : ∀ z : Fin k → Bool × Bool,
      2 * (if (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0
        then (1:ℝ) else 0) = 1 + sgnR ℝ z := by
    intro z
    rw [sgnR_eq]
    rcases Nat.mod_two_eq_zero_or_one
      (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card with h | h
    · rw [ite_eq_left h, Even.neg_one_pow (Nat.even_iff.mpr h)]; norm_num
    · rw [ite_eq_right (by omega), Odd.neg_one_pow (Nat.odd_iff.mpr h)]; norm_num
  have hsgn : ∑ z : Fin k → Bool × Bool, sgnR ℝ z = 2 ^ k := by
    unfold sgnR
    rw [← Fintype.prod_sum (fun (_ : Fin k) (p : Bool × Bool) =>
      if p.1 = true ∧ p.2 = true then (-1:ℝ) else 1)]
    have h2 : ∑ p : Bool × Bool, (if p.1 = true ∧ p.2 = true then (-1:ℝ) else 1) = 2 := by
      rw [Fintype.sum_prod_type]; simp; norm_num
    simp only [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Finset.mul_sum, Finset.sum_congr rfl (fun z _ => hpt z), Finset.sum_add_distrib, hsgn]
  simp

theorem part2 (k : ℕ) (F : List (List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)))
    (hF : ∀ E ∈ F, nodeSol k E ⊆ ipSet k)
    (hcov : ∀ z ∈ ipSet k, ∃ E ∈ F, z ∈ nodeSol k E) :
    2 ^ k < 4 * F.length ^ 2 := by
  classical
  have hs0 : (0:ℝ) ≤ Real.sqrt 8 ^ k := by positivity
  have hs2 : (Real.sqrt 8 ^ k) ^ 2 = (8:ℝ) ^ k := by
    rw [← pow_mul, pow_mul', Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)]
  have hsub : ipSet k ⊆ F.toFinset.biUnion (nodeSol k) := by
    intro z hz
    obtain ⟨E, hE, hzE⟩ := hcov z hz
    exact Finset.mem_biUnion.2 ⟨E, List.mem_toFinset.2 hE, hzE⟩
  have hI : ((ipSet k).card : ℝ) ≤ F.length * Real.sqrt 8 ^ k := by
    calc ((ipSet k).card : ℝ) ≤ ((F.toFinset.biUnion (nodeSol k)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ E ∈ F.toFinset, ((nodeSol k E).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _E ∈ F.toFinset, Real.sqrt 8 ^ k :=
          Finset.sum_le_sum (fun E hE => card_le_sqrt k E (hF E (List.mem_toFinset.1 hE)))
      _ = F.toFinset.card * Real.sqrt 8 ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ F.length * Real.sqrt 8 ^ k := by
          gcongr; exact_mod_cast List.toFinset_card_le F
  have hcard := ipSet_card k
  have hA : (0:ℝ) < 2 ^ k := by positivity
  have h4 : (4:ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h8 : (8:ℝ) ^ k = (2 ^ k) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have key : ((4:ℝ) ^ k + 2 ^ k) ^ 2 ≤ 4 * (F.length : ℝ) ^ 2 * 8 ^ k := by
    have hle : (4:ℝ) ^ k + 2 ^ k ≤ 2 * (F.length * Real.sqrt 8 ^ k) := by linarith
    have hnn : (0:ℝ) ≤ (4:ℝ) ^ k + 2 ^ k := by positivity
    calc ((4:ℝ) ^ k + 2 ^ k) ^ 2 ≤ (2 * (F.length * Real.sqrt 8 ^ k)) ^ 2 :=
          pow_le_pow_left₀ hnn hle 2
      _ = 4 * (F.length : ℝ) ^ 2 * (Real.sqrt 8 ^ k) ^ 2 := by ring
      _ = 4 * (F.length : ℝ) ^ 2 * 8 ^ k := by rw [hs2]
  have hfin : (2:ℝ) ^ k < 4 * (F.length : ℝ) ^ 2 := by
    rw [h4, h8] at key
    by_contra hcon0
    have hcon := not_lt.mp hcon0
    have h3 : (0:ℝ) < (2 ^ k) ^ 3 := by positivity
    have h2 : (0:ℝ) < (2 ^ k) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hcon h3.le]
  exact_mod_cast hfin

end PEqualNP.Outside.L_lib_7322

theorem PEqualNP.Outside.L_lib_7322 : (∀ (k : ℕ),
  let ipSet : Finset (Fin k → Bool × Bool) :=
    Finset.univ.filter (fun z => (Finset.univ.filter (fun m : Fin k => (z m).1 = true ∧ (z m).2 = true)).card % 2 = 0)
  let nodeSol (E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)) : Finset (Fin k → Bool × Bool) :=
    Finset.univ.filter (fun z =>
      ∀ r ∈ E, Finset.univ.sum (fun m : Fin k =>
        (if (z m).1 = true then (r.1 m).1 else (0 : ZMod 4)) +
        (if (z m).2 = true then (r.1 m).2 else (0 : ZMod 4))) + r.2 = 0)
  (∀ E : List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4),
    nodeSol E ⊆ ipSet → (nodeSol E).card ^ 2 ≤ 8 ^ k) ∧
  (∀ F : List (List ((Fin k → ZMod 4 × ZMod 4) × ZMod 4)),
    (∀ E ∈ F, nodeSol E ⊆ ipSet) →
    (∀ z ∈ ipSet, ∃ E ∈ F, z ∈ nodeSol E) →
    2 ^ k < 4 * F.length ^ 2)) := by
  intro k
  exact ⟨fun E hE => PEqualNP.Outside.L_lib_7322.part1 k E hE,
    fun F hF hcov => PEqualNP.Outside.L_lib_7322.part2 k F hF hcov⟩
