import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_508_aux

private def legalOf (b : Nat) (X : Finset (Fin b × Fin b)) : Prop :=
  ∃ σ : Equiv.Perm (Fin b), ∀ i j : Fin b, (i, j) ∈ X ↔ σ i = j

private def graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => σ e.1 = e.2)

private lemma mem_graphOf {b : Nat} (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    (i, j) ∈ graphOf σ ↔ σ i = j := by
  simp [graphOf]

private lemma eq_graphOf_of_legal {b : Nat} {X : Finset (Fin b × Fin b)} {σ : Equiv.Perm (Fin b)}
    (h : ∀ i j : Fin b, (i, j) ∈ X ↔ σ i = j) : X = graphOf σ := by
  ext ⟨i, j⟩
  rw [h, mem_graphOf]

private lemma graphOf_legal {b : Nat} (σ : Equiv.Perm (Fin b)) : legalOf b (graphOf σ) :=
  ⟨σ, mem_graphOf σ⟩

private lemma graphOf_inj {b : Nat} : Function.Injective (@graphOf b) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  have hmem : (i, σ i) ∈ graphOf τ := by
    rw [← h, mem_graphOf]
  exact ((mem_graphOf τ i (σ i)).mp hmem).symm

private def boardP (b : Nat) (A : Fin b → Finset (Fin b)) : Finset (Fin b × Fin b) :=
  Finset.univ.filter (fun e : Fin b × Fin b => e.1 ∈ A e.2)

private def joinP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)

private def meetP {α : Type*} [DecidableEq α] (P X Y : Finset α) : Finset α :=
  ((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)

private def isPiece {b : Nat} (P : Finset (Fin b × Fin b))
    (S : Finset (Finset (Fin b × Fin b))) : Prop :=
  S.Nonempty ∧
  (∀ X ∈ S, legalOf b X) ∧
  (∀ X ∈ S, ∀ Y ∈ S, joinP P X Y ∈ S ∧ meetP P X Y ∈ S)

private def isValidPart {b : Nat} (P : Finset (Fin b × Fin b)) {k : Nat}
    (F : Fin k → Finset (Finset (Fin b × Fin b))) : Prop :=
  (∀ X : Finset (Fin b × Fin b), legalOf b X → ∃! i : Fin k, X ∈ F i) ∧
  (∀ i : Fin k, isPiece P (F i))

private noncomputable def costOf (b : Nat) (A : Fin b → Finset (Fin b)) : Nat :=
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset (Fin b × Fin b)), isValidPart (boardP b A) F}

private noncomputable def totalOf (b : Nat) (w : Finset (Fin b) → Nat) : Nat :=
  Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
    costOf b A * Finset.univ.prod (fun j : Fin b => w (A j)))

private lemma exists_singleton_part (b : Nat) (P : Finset (Fin b × Fin b)) :
    ∃ F : Fin (b.factorial) → Finset (Finset (Fin b × Fin b)), isValidPart P F := by
  have hcard : Fintype.card (Equiv.Perm (Fin b)) = b.factorial := by
    simp [Fintype.card_perm]
  let eP : Fin (b.factorial) ≃ Equiv.Perm (Fin b) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => {graphOf (eP i)}, ?_, ?_⟩
  · intro X ⟨σ, hσ⟩
    have hX : X = graphOf σ := eq_graphOf_of_legal hσ
    subst hX
    refine ⟨eP.symm σ, by simp, ?_⟩
    intro j hj
    simp only [Finset.mem_singleton] at hj
    exact eP.eq_symm_apply.mpr (graphOf_inj hj.symm)
  · intro i
    refine ⟨⟨graphOf (eP i), by simp⟩, ?_, ?_⟩
    · intro X hX
      simp only [Finset.mem_singleton] at hX
      rw [hX]
      exact graphOf_legal (eP i)
    · intro X hX Y hY
      simp only [Finset.mem_singleton] at hX hY ⊢
      subst hX
      subst hY
      constructor
      · ext e; by_cases hp : e ∈ P <;> simp [joinP, hp]
      · ext e; by_cases hp : e ∈ P <;> simp [meetP, hp]

private lemma costOf_attained (b : Nat) (A : Fin b → Finset (Fin b)) :
    ∃ F : Fin (costOf b A) → Finset (Finset (Fin b × Fin b)),
      isValidPart (boardP b A) F := by
  have hne : {k : Nat | ∃ F : Fin k → Finset (Finset (Fin b × Fin b)),
      isValidPart (boardP b A) F}.Nonempty :=
    ⟨b.factorial, exists_singleton_part b (boardP b A)⟩
  exact Nat.sInf_mem hne

private lemma costOf_le_of_valid {b k : Nat} {A : Fin b → Finset (Fin b)}
    {F : Fin k → Finset (Finset (Fin b × Fin b))} (hF : isValidPart (boardP b A) F) :
    costOf b A ≤ k :=
  Nat.sInf_le ⟨F, hF⟩

private lemma costOf_le_factorial (b : Nat) (A : Fin b → Finset (Fin b)) :
    costOf b A ≤ b.factorial :=
  Nat.sInf_le (exists_singleton_part b (boardP b A))

private lemma costOf_diag (b : Nat) (S : Finset (Fin b)) :
    costOf b (fun _ => S) = b.factorial := by
  apply le_antisymm (costOf_le_factorial b (fun _ => S))
  rcases costOf_attained b (fun _ => S) with ⟨F, hcov, hpiece⟩
  have hsub : ∀ i : Fin (costOf b (fun _ => S)), ∀ X ∈ F i, ∀ Y ∈ F i, X = Y := by
    intro i X hX Y hY
    rcases (hpiece i).2.1 X hX with ⟨σ, hσ⟩
    rcases (hpiece i).2.1 Y hY with ⟨τ, hτ⟩
    have hZ : joinP (boardP b (fun _ => S)) X Y ∈ F i := ((hpiece i).2.2 X hX Y hY).1
    rcases (hpiece i).2.1 _ hZ with ⟨ρ, hρ⟩
    have hXeq := eq_graphOf_of_legal hσ
    have hYeq := eq_graphOf_of_legal hτ
    have hZeq := eq_graphOf_of_legal hρ
    rw [hXeq, hYeq]
    congr 1
    apply Equiv.ext
    intro r
    by_cases hr : r ∈ S
    · have h1 : (r, σ r) ∈ joinP (boardP b (fun _ => S)) X Y := by
        simp only [joinP, Finset.mem_union, Finset.mem_inter, boardP, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right
        exact ⟨Or.inl ((hσ r (σ r)).mpr rfl), hr⟩
      have h2 : (r, τ r) ∈ joinP (boardP b (fun _ => S)) X Y := by
        simp only [joinP, Finset.mem_union, Finset.mem_inter, boardP, Finset.mem_filter,
          Finset.mem_univ, true_and]
        right
        exact ⟨Or.inr ((hτ r (τ r)).mpr rfl), hr⟩
      have e1 : ρ r = σ r := (hρ r (σ r)).mp h1
      have e2 : ρ r = τ r := (hρ r (τ r)).mp h2
      exact e1.symm.trans e2
    · have h3 : (r, ρ r) ∈ joinP (boardP b (fun _ => S)) X Y := (hρ r (ρ r)).mpr rfl
      simp only [joinP, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, boardP,
        Finset.mem_filter, Finset.mem_univ, true_and, hr, and_false, or_false] at h3
      have e1 : σ r = ρ r := (hσ r (ρ r)).mp h3.1.1
      have e2 : τ r = ρ r := (hτ r (ρ r)).mp h3.1.2
      exact e1.trans e2.symm
  let f : Equiv.Perm (Fin b) → Fin (costOf b (fun _ => S)) :=
    fun σ => Classical.choose (hcov (graphOf σ) (graphOf_legal σ))
  have hf_mem : ∀ σ : Equiv.Perm (Fin b), graphOf σ ∈ F (f σ) :=
    fun σ => (Classical.choose_spec (hcov (graphOf σ) (graphOf_legal σ))).1
  have hf_inj : Function.Injective f := by
    intro σ τ hEq
    have h1 : graphOf σ ∈ F (f σ) := hf_mem σ
    have h2 : graphOf τ ∈ F (f σ) := by rw [hEq]; exact hf_mem τ
    exact graphOf_inj (hsub (f σ) _ h1 _ h2)
  have hcard := Fintype.card_le_of_injective f hf_inj
  simpa [Fintype.card_perm] using hcard

private def tilde {α : Type*} [Fintype α] [DecidableEq α] (P X : Finset α) : Finset α :=
  Finset.univ.filter (fun e => if e ∈ P then e ∈ X else e ∉ X)

private lemma mem_tilde {α : Type*} [Fintype α] [DecidableEq α] (P X : Finset α) (e : α) :
    e ∈ tilde P X ↔ (if e ∈ P then e ∈ X else e ∉ X) := by
  simp [tilde]

private lemma tilde_joinP {α : Type*} [Fintype α] [DecidableEq α] (P X Y : Finset α) :
    tilde P (joinP P X Y) = tilde P X ∪ tilde P Y := by
  ext e
  by_cases hP : e ∈ P <;> simp [mem_tilde, joinP, hP] <;> tauto

private lemma tilde_meetP {α : Type*} [Fintype α] [DecidableEq α] (P X Y : Finset α) :
    tilde P (meetP P X Y) = tilde P X ∩ tilde P Y := by
  ext e
  by_cases hP : e ∈ P <;> simp [mem_tilde, meetP, hP] <;> tauto

private lemma piece_has_min_max {b : Nat} {P : Finset (Fin b × Fin b)}
    {S : Finset (Finset (Fin b × Fin b))} (hS : isPiece P S) :
    ∃ Xmin ∈ S, ∃ Xmax ∈ S, ∀ X ∈ S,
      tilde P Xmin ⊆ tilde P X ∧ tilde P X ⊆ tilde P Xmax := by
  have haux : ∀ T : Finset (Finset (Fin b × Fin b)), T ⊆ S → T.Nonempty →
      ∃ Xmin ∈ S, ∃ Xmax ∈ S, ∀ X ∈ T,
        tilde P Xmin ⊆ tilde P X ∧ tilde P X ⊆ tilde P Xmax := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _ hne
        exact absurd hne Finset.not_nonempty_empty
    | @insert A T hA ih =>
        intro hsub _
        have hAS : A ∈ S := hsub (Finset.mem_insert_self A T)
        by_cases hTe : T.Nonempty
        · have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
          rcases ih hTS hTe with ⟨Xmin, hminS, Xmax, hmaxS, hT⟩
          refine ⟨meetP P A Xmin, (hS.2.2 A hAS Xmin hminS).2,
            joinP P A Xmax, (hS.2.2 A hAS Xmax hmaxS).1, ?_⟩
          intro X hX
          rw [tilde_meetP, tilde_joinP]
          rcases Finset.mem_insert.mp hX with rfl | hXT
          · exact ⟨Finset.inter_subset_left, Finset.subset_union_left⟩
          · exact ⟨Finset.inter_subset_right.trans (hT X hXT).1,
              (hT X hXT).2.trans Finset.subset_union_right⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hTe
          subst hTe
          refine ⟨A, hAS, A, hAS, ?_⟩
          intro X hX
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hX
          subst hX
          exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  exact haux S (Finset.Subset.refl S) hS.1

private noncomputable def z6 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private noncomputable def rot (θ : ℝ) : ℂ := ⟨Real.cos θ, -Real.sin θ⟩

private noncomputable def cis (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

private lemma cis_zero : cis 0 = 1 := by
  apply Complex.ext <;> simp [cis]

private lemma cis_add (α β : ℝ) : cis α * cis β = cis (α + β) := by
  apply Complex.ext <;> simp [cis, Real.cos_add, Real.sin_add] <;> ring

private lemma z6_eq_cis : z6 = cis (Real.pi / 3) := by
  apply Complex.ext <;> simp [z6, cis, Real.cos_pi_div_three, Real.sin_pi_div_three]

private lemma z6_pow_eq_cis (k : Nat) : z6 ^ k = cis (k * (Real.pi / 3)) := by
  induction k with
  | zero => simp [cis_zero]
  | succ k ih =>
      rw [pow_succ, ih, z6_eq_cis, cis_add]
      congr 1
      push_cast
      ring

private lemma z6_pow_two : z6 ^ 2 = ⟨-(1 / 2), Real.sqrt 3 / 2⟩ := by
  apply Complex.ext <;> simp [z6, pow_two] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma z6_pow_three : z6 ^ 3 = -1 := by
  rw [pow_succ, z6_pow_two]
  apply Complex.ext <;> simp [z6] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma z6_pow_four : z6 ^ 4 = ⟨-(1 / 2), -(Real.sqrt 3 / 2)⟩ := by
  rw [pow_succ, z6_pow_three]
  apply Complex.ext <;> simp [z6]

private lemma z6_pow_five : z6 ^ 5 = ⟨1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  rw [pow_succ, z6_pow_four]
  apply Complex.ext <;> simp [z6] <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

private lemma norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [cis]
  rw [Real.cos_sq_add_sin_sq]
  simp

private lemma norm_rot (θ : ℝ) : ‖rot θ‖ = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp only [rot, neg_sq]
  rw [Real.cos_sq_add_sin_sq]
  simp

private lemma norm_z6_pow (k : Nat) : ‖z6 ^ k‖ = 1 := by
  rw [z6_pow_eq_cis]
  exact norm_cis _

private lemma rot_mul_re_le_norm (θ : ℝ) (w : ℂ) : (rot θ * w).re ≤ ‖w‖ := by
  calc (rot θ * w).re ≤ ‖rot θ * w‖ := Complex.re_le_norm _
    _ = ‖rot θ‖ * ‖w‖ := norm_mul _ _
    _ = ‖w‖ := by rw [norm_rot, one_mul]

private lemma rot_mul_cis_re (θ α : ℝ) : (rot θ * cis α).re = Real.cos (α - θ) := by
  simp only [rot, cis, Complex.mul_re, Real.cos_sub]
  ring

private lemma rot_mul_z6_pow_re (θ : ℝ) (k : Nat) :
    (rot θ * z6 ^ k).re = Real.cos (k * (Real.pi / 3) - θ) := by
  rw [z6_pow_eq_cis, rot_mul_cis_re]

private lemma rot_mul_one_add_z6_five_re_le_one (θ : ℝ)
    (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) :
    (rot θ * (1 + z6 ^ 5)).re ≤ 1 := by
  have hre : (rot θ * (1 + z6 ^ 5)).re = Real.sqrt 3 * Real.cos (θ + Real.pi / 6) := by
    rw [z6_pow_five]
    simp only [rot, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
      Real.cos_add, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linear_combination -(Real.cos θ / 2) * h3
  rw [hre]
  have hcos : Real.cos (θ + Real.pi / 6) ≤ 1 / 2 := by
    have hlo : Real.pi / 3 ≤ θ + Real.pi / 6 := by linarith
    have hhi : θ + Real.pi / 6 ≤ 5 * Real.pi / 3 := by linarith
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    by_cases hle : θ + Real.pi / 6 ≤ Real.pi
    · rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, hle⟩ hlo
    · push Not at hle
      rw [← Real.cos_two_pi_sub (θ + Real.pi / 6), ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hsq : Real.sqrt 3 ≤ 2 := by
    have : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by norm_num
    linarith
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

private lemma norm_one_add_z6_two : ‖1 + z6 ^ 2‖ = 1 := by
  rw [z6_pow_two, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (1 + -(1 / 2 : ℝ)) ^ 2 + (0 + Real.sqrt 3 / 2) ^ 2 = 1 := by nlinarith
  rw [this, Real.sqrt_one]

private lemma norm_one_add_z6_four : ‖1 + z6 ^ 4‖ = 1 := by
  rw [z6_pow_four, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : (1 + -(1 / 2 : ℝ)) ^ 2 + (0 + -(Real.sqrt 3 / 2)) ^ 2 = 1 := by nlinarith
  rw [this, Real.sqrt_one]

private lemma one_add_z6_three : (1 : ℂ) + z6 ^ 3 = 0 := by
  rw [z6_pow_three]; ring

private lemma one_add_z6_two_add_z6_four : (1 : ℂ) + z6 ^ 2 + z6 ^ 4 = 0 := by
  rw [z6_pow_two, z6_pow_four]
  apply Complex.ext <;> simp <;> ring

private lemma one_add_z6_two_add_z6_five : (1 : ℂ) + z6 ^ 2 + z6 ^ 5 = 1 := by
  rw [z6_pow_two, z6_pow_five]
  apply Complex.ext <;> simp <;> ring

private lemma one_add_z6_three_add_z6_five : (1 : ℂ) + z6 ^ 3 + z6 ^ 5 = z6 ^ 5 := by
  rw [z6_pow_three]; ring

private lemma piece_sum_cases {b : Nat} (hb : b ≤ 5) {P : Finset (Fin b × Fin b)}
    {S : Finset (Finset (Fin b × Fin b))} (hS : isPiece P S) :
    ‖∑ X ∈ S, z6 ^ (X ∩ P).card‖ ≤ 1 ∨ ∑ X ∈ S, z6 ^ (X ∩ P).card = 1 + z6 ^ 5 := by
  rcases piece_has_min_max hS with ⟨Xmin, hminS, Xmax, hmaxS, hminmax⟩
  rcases hS.2.1 Xmin hminS with ⟨σmin, hσmin⟩
  rcases hS.2.1 Xmax hmaxS with ⟨σmax, hσmax⟩
  have hXmin_eq := eq_graphOf_of_legal hσmin
  have hXmax_eq := eq_graphOf_of_legal hσmax
  have hmin_notP : ∀ e, e ∈ Xmin → e ∉ Xmax → e ∉ P := by
    intro e h1 h2 hP
    have ht1 : e ∈ tilde P Xmin := by simp [mem_tilde, hP, h1]
    have ht2 : e ∈ tilde P Xmax := (hminmax Xmax hmaxS).1 ht1
    simp [mem_tilde, hP] at ht2
    exact h2 ht2
  have hmax_inP : ∀ e, e ∈ Xmax → e ∉ Xmin → e ∈ P := by
    intro e h1 h2
    by_contra hP
    have ht1 : e ∈ tilde P Xmin := by simp [mem_tilde, hP, h2]
    have ht2 : e ∈ tilde P Xmax := (hminmax Xmax hmaxS).1 ht1
    simp [mem_tilde, hP] at ht2
    exact ht2 h1
  have hsand : ∀ X ∈ S, Xmin ∩ Xmax ⊆ X ∧ X ⊆ Xmin ∪ Xmax := by
    intro X hX
    constructor
    · intro e he
      rcases Finset.mem_inter.mp he with ⟨h1, h2⟩
      by_cases hP : e ∈ P
      · have ht : e ∈ tilde P X := (hminmax X hX).1 (by simp [mem_tilde, hP, h1])
        simpa [mem_tilde, hP] using ht
      · by_contra hne
        have ht : e ∈ tilde P Xmax := (hminmax X hX).2 (by simp [mem_tilde, hP, hne])
        simp [mem_tilde, hP] at ht
        exact ht h2
    · intro e he
      rw [Finset.mem_union]
      by_cases hP : e ∈ P
      · right
        have ht : e ∈ tilde P Xmax := (hminmax X hX).2 (by simp [mem_tilde, hP, he])
        simpa [mem_tilde, hP] using ht
      · left
        by_contra hne
        have ht : e ∈ tilde P X := (hminmax X hX).1 (by simp [mem_tilde, hP, hne])
        simp [mem_tilde, hP] at ht
        exact ht he
  let π : Equiv.Perm (Fin b) := σmin.symm * σmax
  have hπ_apply : ∀ i : Fin b, σmin (π i) = σmax i := by
    intro i
    change σmin (σmin.symm (σmax i)) = σmax i
    simp
  have hπ_ne_iff : ∀ i : Fin b, π i ≠ i ↔ σmax i ≠ σmin i := by
    intro i
    constructor
    · intro h heq
      apply h
      apply σmin.injective
      rw [hπ_apply, heq]
    · intro h heq
      apply h
      rw [← hπ_apply, heq]
  let supp : Finset (Fin b) := Finset.univ.filter (fun i => π i ≠ i)
  let c0 : Nat := (Finset.univ.filter (fun i => π i = i ∧ (i, σmin i) ∈ P)).card
  let U : Finset (Fin b × Fin b) → Finset (Fin b) :=
    fun X => supp.filter (fun i => (i, σmax i) ∈ X)
  have hU_props : ∀ X ∈ S,
      (∀ i ∈ supp, (i, σmax i) ∈ X ↔ (i, σmin i) ∉ X) ∧
      (X ∩ P).card = c0 + (U X).card ∧
      (∀ i : Fin b, π i ∈ U X ↔ i ∈ U X) := by
    intro X hX
    rcases hS.2.1 X hX with ⟨σ, hσ⟩
    have hsub := hsand X hX
    have hσ_choice : ∀ i : Fin b, σ i = σmin i ∨ σ i = σmax i := by
      intro i
      have hmem : (i, σ i) ∈ Xmin ∪ Xmax := hsub.2 ((hσ i (σ i)).mpr rfl)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · left; exact ((hσmin i (σ i)).mp h1).symm
      · right; exact ((hσmax i (σ i)).mp h2).symm
    have hxor : ∀ i ∈ supp, (i, σmax i) ∈ X ↔ (i, σmin i) ∉ X := by
      intro i hi
      have hne : σmax i ≠ σmin i := (hπ_ne_iff i).mp (Finset.mem_filter.mp hi).2
      rw [hσ i (σmax i), hσ i (σmin i)]
      rcases hσ_choice i with h1 | h2
      · rw [h1]; simp [hne, hne.symm]
      · rw [h2]; simp [hne]
    have hcard : (X ∩ P).card = c0 + (U X).card := by
      have heq1 : X ∩ P = (Finset.univ.filter (fun i : Fin b => (i, σ i) ∈ P)).image
          (fun i : Fin b => (i, σ i)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, hσ]
        constructor
        · rintro ⟨rfl, hP⟩
          exact ⟨i, hP, rfl⟩
        · rintro ⟨i', hP, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨rfl, hP⟩
      rw [heq1, Finset.card_image_of_injective _ (fun i1 i2 h => (Prod.mk.inj h).1)]
      let A := Finset.univ.filter (fun i : Fin b => π i = i ∧ (i, σmin i) ∈ P)
      let B := U X
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        have h1 : π i = i := (Finset.mem_filter.mp hiA).2.1
        have h2 : π i ≠ i := (Finset.mem_filter.mp (Finset.mem_filter.mp hiB).1).2
        exact h2 h1
      have hunion : Finset.univ.filter (fun i : Fin b => (i, σ i) ∈ P) = A ∪ B := by
        ext i
        simp only [A, B, U, supp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hfix : π i = i
        · have heqm : σmax i = σmin i := by rw [← hπ_apply, hfix]
          have hσi : σ i = σmin i := by
            rcases hσ_choice i with h1 | h2
            · exact h1
            · rw [h2, heqm]
          simp [hfix, hσi]
        · have hne : σmax i ≠ σmin i := (hπ_ne_iff i).mp hfix
          simp only [hfix, false_and, false_or, not_false_eq_true, true_and, hσ]
          rcases hσ_choice i with h1 | h2
          · rw [h1]
            have hnotP : (i, σmin i) ∉ P := by
              apply hmin_notP (i, σmin i) ((hσmin i (σmin i)).mpr rfl)
              rw [hσmax]; exact hne
            simp [hnotP, hne.symm]
          · rw [h2]
            have hinP : (i, σmax i) ∈ P := by
              apply hmax_inP (i, σmax i) ((hσmax i (σmax i)).mpr rfl)
              rw [hσmin]; exact hne.symm
            simp [hinP, hfix]
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hinv : ∀ i : Fin b, π i ∈ U X ↔ i ∈ U X := by
      have hsub_img : (U X).image π ⊆ U X := by
        intro j hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        simp only [U, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hπne : π (π i) ≠ π i := fun heq => hi.1 (π.injective heq)
        refine ⟨hπne, ?_⟩
        rw [hσ]
        have hσi : σ i = σmax i := (hσ i (σmax i)).mp hi.2
        rcases hσ_choice (π i) with h1 | h2
        · exfalso
          have : σ (π i) = σ i := by rw [h1, hπ_apply, hσi]
          exact hi.1 (σ.injective this)
        · exact h2
      have heq_img : (U X).image π = U X := by
        apply Finset.eq_of_subset_of_card_le hsub_img
        rw [Finset.card_image_of_injective _ π.injective]
      intro i
      constructor
      · intro h
        rw [← heq_img] at h
        rcases Finset.mem_image.mp h with ⟨i', hi', heq⟩
        exact π.injective heq ▸ hi'
      · intro h
        exact hsub_img (Finset.mem_image.mpr ⟨i, h, rfl⟩)
    exact ⟨hxor, hcard, hinv⟩
  have hU_inj : Set.InjOn U S := by
    intro X hX Y hY heq
    rcases hS.2.1 X hX with ⟨σX, hσX⟩
    rcases hS.2.1 Y hY with ⟨σY, hσY⟩
    rw [eq_graphOf_of_legal hσX, eq_graphOf_of_legal hσY]
    congr 1
    apply Equiv.ext
    intro i
    have hcX : σX i = σmin i ∨ σX i = σmax i := by
      have hmem := (hsand X hX).2 ((hσX i (σX i)).mpr rfl)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · left; exact ((hσmin i (σX i)).mp h1).symm
      · right; exact ((hσmax i (σX i)).mp h2).symm
    have hcY : σY i = σmin i ∨ σY i = σmax i := by
      have hmem := (hsand Y hY).2 ((hσY i (σY i)).mpr rfl)
      rcases Finset.mem_union.mp hmem with h1 | h2
      · left; exact ((hσmin i (σY i)).mp h1).symm
      · right; exact ((hσmax i (σY i)).mp h2).symm
    by_cases hfix : π i = i
    · have heqm : σmax i = σmin i := by rw [← hπ_apply, hfix]
      rcases hcX with h1 | h1 <;> rcases hcY with h2 | h2 <;> simp [h1, h2, heqm]
    · have hiS : i ∈ supp := by simp [supp, hfix]
      have hiff : i ∈ U X ↔ i ∈ U Y := by rw [heq]
      simp only [U, Finset.mem_filter, hiS, true_and, hσX, hσY] at hiff
      by_cases hm : σX i = σmax i
      · rw [hm, hiff.mp hm]
      · have hmY : σY i ≠ σmax i := fun h => hm (hiff.mpr h)
        have hx1 : σX i = σmin i := hcX.resolve_right hm
        have hy1 : σY i = σmin i := hcY.resolve_right hmY
        rw [hx1, hy1]
  let Uset : Finset (Finset (Fin b)) := S.image U
  have hsum_eq : ∑ X ∈ S, z6 ^ (X ∩ P).card = z6 ^ c0 * ∑ A ∈ Uset, z6 ^ A.card := by
    rw [Finset.mul_sum, Finset.sum_image (fun X hX Y hY h => hU_inj hX hY h)]
    refine Finset.sum_congr rfl ?_
    intro X hX
    rw [(hU_props X hX).2.1, pow_add]
  have hEmpty_mem : (∅ : Finset (Fin b)) ∈ Uset := by
    refine Finset.mem_image.mpr ⟨Xmin, hminS, ?_⟩
    ext i
    simp only [U, supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hne hmem
    exact (hπ_ne_iff i).mp hne ((hσmin i (σmax i)).mp hmem).symm
  have hSupp_mem : supp ∈ Uset := by
    refine Finset.mem_image.mpr ⟨Xmax, hmaxS, ?_⟩
    ext i
    simp only [U, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact (hσmax i (σmax i)).mpr rfl
  let orbitOf : Fin b → Finset (Fin b) := fun i => Finset.univ.filter (fun j => π.SameCycle i j)
  let nonTriv : Finset (Finset (Fin b)) := supp.image orbitOf
  have horb_mem : ∀ i, i ∈ orbitOf i := fun i => by simp [orbitOf, Equiv.Perm.SameCycle.refl]
  have horb_sub_supp : ∀ i ∈ supp, orbitOf i ⊆ supp := by
    intro i hi j hj
    simp only [orbitOf, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
    intro hfix
    rcases hj with ⟨k, hk⟩
    have hpow : ∀ n : ℤ, (π ^ n) j = j := by
      intro n
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
      | pred n ih =>
          have hsym : π⁻¹ j = j := by
            conv_lhs => rw [← hfix]
            rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          rw [zpow_sub_one, Equiv.Perm.mul_apply, hsym, ih]
    have hji : i = j := by
      have : (π ^ (-k)) ((π ^ k) i) = (π ^ (-k)) j := congrArg (fun x => (π ^ (-k)) x) hk
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply,
        hpow (-k)] at this
      exact this
    exact hi (hji ▸ hfix)
  have horb_card_ge2 : ∀ O ∈ nonTriv, 2 ≤ O.card := by
    intro O hO
    rcases Finset.mem_image.mp hO with ⟨i, hi, rfl⟩
    have hne : π i ≠ i := (Finset.mem_filter.mp hi).2
    have h1 : i ∈ orbitOf i := horb_mem i
    have h2 : π i ∈ orbitOf i := by
      simp only [orbitOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by simp⟩
    have hsub : ({i, π i} : Finset (Fin b)) ⊆ orbitOf i := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact h1
      · rw [Finset.mem_singleton.mp hx2]; exact h2
    calc 2 = ({i, π i} : Finset (Fin b)).card := by rw [Finset.card_pair hne.symm]
      _ ≤ (orbitOf i).card := Finset.card_le_card hsub
  have horb_disj : (nonTriv : Set (Finset (Fin b))).PairwiseDisjoint id := by
    intro O1 hO1 O2 hO2 hne
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hO1 with ⟨i1, _, rfl⟩
    rcases Finset.mem_image.mp hO2 with ⟨i2, _, rfl⟩
    have hc1 : π.SameCycle i1 x := (Finset.mem_filter.mp hx1).2
    have hc2 : π.SameCycle i2 x := (Finset.mem_filter.mp hx2).2
    have hc12 : π.SameCycle i1 i2 := hc1.trans hc2.symm
    apply hne
    ext y
    simp only [orbitOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hc12.symm.trans h, fun h => hc12.trans h⟩
  have hbiUnion : nonTriv.biUnion id = supp := by
    ext x
    simp only [Finset.mem_biUnion, id, nonTriv, Finset.mem_image]
    constructor
    · rintro ⟨O, ⟨i, hi, rfl⟩, hxO⟩
      exact horb_sub_supp i hi hxO
    · intro hx
      exact ⟨orbitOf x, ⟨x, hx, rfl⟩, horb_mem x⟩
  have hsum_orb : ∑ O ∈ nonTriv, O.card = supp.card := by
    rw [← hbiUnion, Finset.card_biUnion horb_disj]
    rfl
  have hsupp_le5 : supp.card ≤ 5 := le_trans (by simpa using Finset.card_le_univ supp) hb
  have hnt_le2 : nonTriv.card ≤ 2 := by
    have hge : 2 * nonTriv.card ≤ ∑ O ∈ nonTriv, O.card := by
      calc 2 * nonTriv.card = ∑ _O ∈ nonTriv, 2 := by simp [mul_comm]
        _ ≤ ∑ O ∈ nonTriv, O.card := Finset.sum_le_sum (fun O hO => horb_card_ge2 O hO)
    omega
  have hU_orb_union : ∀ A ∈ Uset, ∀ O ∈ nonTriv, (∃ x ∈ O, x ∈ A) → O ⊆ A := by
    intro A hA O hO ⟨x, hxO, hxA⟩
    rcases Finset.mem_image.mp hA with ⟨X, hXS, rfl⟩
    rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩
    have hinv := (hU_props X hXS).2.2
    have hpow_inv : ∀ k : ℤ, ∀ y : Fin b, (π ^ k) y ∈ U X ↔ y ∈ U X := by
      intro k
      induction k using Int.induction_on with
      | zero => intro y; simp
      | succ k ih =>
          intro y
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv]
      | pred k ih =>
          intro y
          rw [zpow_sub_one, Equiv.Perm.mul_apply]
          have hsym : ∀ z, π⁻¹ z ∈ U X ↔ z ∈ U X := by
            intro z
            rw [← hinv (π⁻¹ z), ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          rw [ih, hsym]
    intro y hyO
    have hc1 : π.SameCycle i x := (Finset.mem_filter.mp hxO).2
    have hc2 : π.SameCycle i y := (Finset.mem_filter.mp hyO).2
    rcases hc1.symm.trans hc2 with ⟨k, hk⟩
    rw [← hk, hpow_inv k x]
    exact hxA
  have hU_sub_supp : ∀ A ∈ Uset, A ⊆ supp := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨X, _, rfl⟩
    exact Finset.filter_subset _ _
  have hc0_zero_of_full : supp.card = 5 → c0 = 0 := by
    intro h5
    have hall : supp = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      have hbu : (Finset.univ : Finset (Fin b)).card = b := Fintype.card_fin b
      omega
    have he : Finset.univ.filter (fun i : Fin b => π i = i ∧ (i, σmin i) ∈ P) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      have hi : i ∈ supp := by rw [hall]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2 h.1
    simp [c0, he]
  have hnt_cases : nonTriv.card = 0 ∨ nonTriv.card = 1 ∨ nonTriv.card = 2 := by omega
  rcases hnt_cases with h0 | h1 | h2
  · have hntE : nonTriv = ∅ := Finset.card_eq_zero.mp h0
    have hsuppE : supp = ∅ := by rw [← hbiUnion, hntE]; simp
    have hUset_eq : Uset = {∅} := by
      ext A
      simp only [Finset.mem_singleton]
      constructor
      · intro hA
        exact Finset.subset_empty.mp (hsuppE ▸ hU_sub_supp A hA)
      · rintro rfl; exact hEmpty_mem
    left
    rw [hsum_eq, hUset_eq, Finset.sum_singleton, Finset.card_empty, pow_zero, mul_one, norm_z6_pow]
  · rcases Finset.card_eq_one.mp h1 with ⟨O1, hO1eq⟩
    have hO1_mem : O1 ∈ nonTriv := by rw [hO1eq]; simp
    have hsupp_eq : supp = O1 := by rw [← hbiUnion, hO1eq]; simp
    have hUset_eq : Uset = {∅, O1} := by
      ext A
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hA
        by_cases hne : A.Nonempty
        · right
          rcases hne with ⟨x, hxA⟩
          have hxO1 : x ∈ O1 := hsupp_eq ▸ hU_sub_supp A hA hxA
          exact Finset.Subset.antisymm (hsupp_eq ▸ hU_sub_supp A hA)
            (hU_orb_union A hA O1 hO1_mem ⟨x, hxO1, hxA⟩)
        · left; exact Finset.not_nonempty_iff_eq_empty.mp hne
      · rintro (rfl | rfl)
        · exact hEmpty_mem
        · exact hsupp_eq ▸ hSupp_mem
    have hk_ge : 2 ≤ O1.card := horb_card_ge2 O1 hO1_mem
    have hk_le : O1.card ≤ 5 := hsupp_eq ▸ hsupp_le5
    have hO1_ne : (∅ : Finset (Fin b)) ≠ O1 := by
      intro h; have := congrArg Finset.card h; simp at this; omega
    have hsum1 : ∑ X ∈ S, z6 ^ (X ∩ P).card = z6 ^ c0 * (1 + z6 ^ O1.card) := by
      rw [hsum_eq, hUset_eq, Finset.sum_pair hO1_ne]; simp
    rw [hsum1]
    interval_cases hk : O1.card
    · left; rw [norm_mul, norm_z6_pow, one_mul, norm_one_add_z6_two]
    · left; rw [one_add_z6_three, mul_zero, norm_zero]; norm_num
    · left; rw [norm_mul, norm_z6_pow, one_mul, norm_one_add_z6_four]
    · right
      have hc0 : c0 = 0 := hc0_zero_of_full (by rw [hsupp_eq, hk])
      rw [hc0, pow_zero, one_mul]
  · rcases Finset.card_eq_two.mp h2 with ⟨O1, O2, hne12, hnt_eq⟩
    have hO1_mem : O1 ∈ nonTriv := by rw [hnt_eq]; simp
    have hO2_mem : O2 ∈ nonTriv := by rw [hnt_eq]; simp
    have hdisj12 : Disjoint O1 O2 := horb_disj hO1_mem hO2_mem hne12
    have hsupp_eq : supp = O1 ∪ O2 := by rw [← hbiUnion, hnt_eq]; simp
    have hk1_ge : 2 ≤ O1.card := horb_card_ge2 O1 hO1_mem
    have hk2_ge : 2 ≤ O2.card := horb_card_ge2 O2 hO2_mem
    have hk_sum : O1.card + O2.card = supp.card := by
      rw [hsupp_eq, Finset.card_union_of_disjoint hdisj12]
    have hk_le : O1.card + O2.card ≤ 5 := hk_sum.symm ▸ hsupp_le5
    have hA_cases : ∀ A ∈ Uset, A = ∅ ∨ A = O1 ∨ A = O2 ∨ A = O1 ∪ O2 := by
      intro A hA
      have hsub : A ⊆ O1 ∪ O2 := hsupp_eq ▸ hU_sub_supp A hA
      by_cases h1A : ∃ x ∈ O1, x ∈ A
      · have hO1A : O1 ⊆ A := hU_orb_union A hA O1 hO1_mem h1A
        by_cases h2A : ∃ x ∈ O2, x ∈ A
        · right; right; right
          exact Finset.Subset.antisymm hsub (Finset.union_subset hO1A (hU_orb_union A hA O2 hO2_mem h2A))
        · right; left
          apply Finset.Subset.antisymm _ hO1A
          intro x hxA
          rcases Finset.mem_union.mp (hsub hxA) with h1 | h2
          · exact h1
          · exfalso; exact h2A ⟨x, h2, hxA⟩
      · by_cases h2A : ∃ x ∈ O2, x ∈ A
        · right; right; left
          apply Finset.Subset.antisymm _ (hU_orb_union A hA O2 hO2_mem h2A)
          intro x hxA
          rcases Finset.mem_union.mp (hsub hxA) with h1 | h2
          · exfalso; exact h1A ⟨x, h1, hxA⟩
          · exact h2
        · left
          ext x
          simp only [Finset.notMem_empty, iff_false]
          intro hxA
          rcases Finset.mem_union.mp (hsub hxA) with h1 | h2
          · exact h1A ⟨x, h1, hxA⟩
          · exact h2A ⟨x, h2, hxA⟩
    have hU_ne01 : (∅ : Finset (Fin b)) ≠ O1 := fun h => by
      have := congrArg Finset.card h; simp at this; omega
    have hU_ne02 : (∅ : Finset (Fin b)) ≠ O2 := fun h => by
      have := congrArg Finset.card h; simp at this; omega
    have hU_ne0u : (∅ : Finset (Fin b)) ≠ O1 ∪ O2 := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_empty, Finset.card_union_of_disjoint hdisj12] at this; omega
    have hU_ne1u : O1 ≠ O1 ∪ O2 := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_union_of_disjoint hdisj12] at this; omega
    have hU_ne2u : O2 ≠ O1 ∪ O2 := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_union_of_disjoint hdisj12] at this; omega
    have hcard_u : (O1 ∪ O2).card = O1.card + O2.card := Finset.card_union_of_disjoint hdisj12
    have hSuppU : O1 ∪ O2 ∈ Uset := hsupp_eq ▸ hSupp_mem
    by_cases h1m : O1 ∈ Uset
    · by_cases h2m : O2 ∈ Uset
      · have hUset_eq : Uset = {∅, O1, O2, O1 ∪ O2} := by
          ext A
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact hA_cases A
          · rintro (rfl | rfl | rfl | rfl) <;> assumption
        have hsum4 : ∑ X ∈ S, z6 ^ (X ∩ P).card =
            z6 ^ c0 * ((1 + z6 ^ O1.card) * (1 + z6 ^ O2.card)) := by
          rw [hsum_eq, hUset_eq]
          rw [Finset.sum_insert (by simp [hU_ne01, hU_ne02, hU_ne0u])]
          rw [Finset.sum_insert (by simp [hne12, hU_ne1u])]
          rw [Finset.sum_pair hU_ne2u]
          rw [Finset.card_empty, pow_zero, hcard_u, pow_add]
          ring
        left
        rw [hsum4, norm_mul, norm_z6_pow, one_mul, norm_mul]
        have hk1_le : O1.card ≤ 3 := by omega
        have hk2_le : O2.card ≤ 3 := by omega
        interval_cases hk1 : O1.card <;> interval_cases hk2 : O2.card
        · rw [norm_one_add_z6_two]; norm_num
        · rw [one_add_z6_three, norm_zero, mul_zero]; norm_num
        · rw [one_add_z6_three, norm_zero, zero_mul]; norm_num
        · omega
      · have hUset_eq : Uset = {∅, O1, O1 ∪ O2} := by
          ext A
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hA
            rcases hA_cases A hA with rfl | rfl | rfl | rfl
            · left; rfl
            · right; left; rfl
            · exact absurd hA h2m
            · right; right; rfl
          · rintro (rfl | rfl | rfl) <;> assumption
        have hsum3 : ∑ X ∈ S, z6 ^ (X ∩ P).card =
            z6 ^ c0 * (1 + z6 ^ O1.card + z6 ^ (O1.card + O2.card)) := by
          rw [hsum_eq, hUset_eq]
          rw [Finset.sum_insert (by simp [hU_ne01, hU_ne0u])]
          rw [Finset.sum_pair hU_ne1u]
          rw [Finset.card_empty, pow_zero, hcard_u]
          ring
        left
        rw [hsum3, norm_mul, norm_z6_pow, one_mul]
        have hk1_le : O1.card ≤ 3 := by omega
        have hk2_le : O2.card ≤ 3 := by omega
        interval_cases hk1 : O1.card <;> interval_cases hk2 : O2.card
        · rw [show (2 : Nat) + 2 = 4 by rfl, one_add_z6_two_add_z6_four, norm_zero]; norm_num
        · rw [show (2 : Nat) + 3 = 5 by rfl, one_add_z6_two_add_z6_five, norm_one]
        · rw [show (3 : Nat) + 2 = 5 by rfl, one_add_z6_three_add_z6_five, norm_z6_pow]
        · omega
    · by_cases h2m : O2 ∈ Uset
      · have hUset_eq : Uset = {∅, O2, O1 ∪ O2} := by
          ext A
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hA
            rcases hA_cases A hA with rfl | rfl | rfl | rfl
            · left; rfl
            · exact absurd hA h1m
            · right; left; rfl
            · right; right; rfl
          · rintro (rfl | rfl | rfl) <;> assumption
        have hsum3 : ∑ X ∈ S, z6 ^ (X ∩ P).card =
            z6 ^ c0 * (1 + z6 ^ O2.card + z6 ^ (O1.card + O2.card)) := by
          rw [hsum_eq, hUset_eq]
          rw [Finset.sum_insert (by simp [hU_ne02, hU_ne0u])]
          rw [Finset.sum_pair hU_ne2u]
          rw [Finset.card_empty, pow_zero, hcard_u]
          ring
        left
        rw [hsum3, norm_mul, norm_z6_pow, one_mul]
        have hk1_le : O1.card ≤ 3 := by omega
        have hk2_le : O2.card ≤ 3 := by omega
        interval_cases hk1 : O1.card <;> interval_cases hk2 : O2.card
        · rw [show (2 : Nat) + 2 = 4 by rfl, one_add_z6_two_add_z6_four, norm_zero]; norm_num
        · rw [show (2 : Nat) + 3 = 5 by rfl, one_add_z6_three_add_z6_five, norm_z6_pow]
        · rw [show (3 : Nat) + 2 = 5 by rfl, one_add_z6_two_add_z6_five, norm_one]
        · omega
      · have hUset_eq : Uset = {∅, O1 ∪ O2} := by
          ext A
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hA
            rcases hA_cases A hA with rfl | rfl | rfl | rfl
            · left; rfl
            · exact absurd hA h1m
            · exact absurd hA h2m
            · right; rfl
          · rintro (rfl | rfl) <;> assumption
        have hsum2 : ∑ X ∈ S, z6 ^ (X ∩ P).card =
            z6 ^ c0 * (1 + z6 ^ (O1.card + O2.card)) := by
          rw [hsum_eq, hUset_eq, Finset.sum_pair hU_ne0u, Finset.card_empty, pow_zero, hcard_u]
        rw [hsum2]
        have h45 : O1.card + O2.card = 4 ∨ O1.card + O2.card = 5 := by omega
        rcases h45 with h4 | h5
        · left
          rw [h4, norm_mul, norm_z6_pow, one_mul, norm_one_add_z6_four]
        · right
          have hc0 : c0 = 0 := hc0_zero_of_full (by omega)
          rw [h5, hc0, pow_zero, one_mul]

private lemma piece_sum_proj_le_one {b : Nat} (hb : b ≤ 5) {P : Finset (Fin b × Fin b)}
    {S : Finset (Finset (Fin b × Fin b))} (hS : isPiece P S)
    {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) :
    (rot θ * ∑ X ∈ S, z6 ^ (X ∩ P).card).re ≤ 1 := by
  rcases piece_sum_cases hb hS with hle | heq
  · exact le_trans (rot_mul_re_le_norm θ _) hle
  · rw [heq]
    exact rot_mul_one_add_z6_five_re_le_one θ h1 h2

private lemma costOf_ge_proj {b : Nat} (hb : b ≤ 5) (A : Fin b → Finset (Fin b))
    {θ : ℝ} (h1 : Real.pi / 6 ≤ θ) (h2 : θ ≤ 3 * Real.pi / 2) :
    (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re ≤
      (costOf b A : ℝ) := by
  rcases costOf_attained b A with ⟨F, hcov, hpiece⟩
  have hsum_part : ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card =
      ∑ i : Fin (costOf b A), ∑ X ∈ F i, z6 ^ (X ∩ boardP b A).card := by
    have hdisj : ((Finset.univ : Finset (Fin (costOf b A))) :
        Set (Fin (costOf b A))).PairwiseDisjoint F := by
      intro i _ j _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro X hXi hXj
      rcases hcov X ((hpiece i).2.1 X hXi) with ⟨i0, _, huniq⟩
      exact hne ((huniq i hXi).trans (huniq j hXj).symm)
    have hunion : Finset.univ.biUnion F = Finset.univ.image (@graphOf b) := by
      ext X
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, hXi⟩
        rcases (hpiece i).2.1 X hXi with ⟨σ, hσ⟩
        exact ⟨σ, (eq_graphOf_of_legal hσ).symm⟩
      · rintro ⟨σ, rfl⟩
        rcases hcov (graphOf σ) (graphOf_legal σ) with ⟨i, hi, _⟩
        exact ⟨i, hi⟩
    rw [← Finset.sum_biUnion hdisj, hunion,
      Finset.sum_image (fun σ _ τ _ h => graphOf_inj h)]
  rw [hsum_part, Finset.mul_sum, Complex.re_sum]
  calc ∑ i : Fin (costOf b A), (rot θ * ∑ X ∈ F i, z6 ^ (X ∩ boardP b A).card).re
      ≤ ∑ _i : Fin (costOf b A), (1 : ℝ) :=
        Finset.sum_le_sum (fun i _ => piece_sum_proj_le_one hb (hpiece i) h1 h2)
    _ = (costOf b A : ℝ) := by simp

private noncomputable def eps0 : ℝ :=
  min (1 / 100) (min ((1 - Real.cos (Real.pi / 60)) / 2)
    ((1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 30))

private lemma cos_lt_one_of_pos_le_pi {x : ℝ} (h1 : 0 < x) (h2 : x ≤ Real.pi) :
    Real.cos x < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1

private lemma eps0_pos : 0 < eps0 := by
  have hpi := Real.pi_pos
  have h60 : Real.cos (Real.pi / 60) < 1 := cos_lt_one_of_pos_le_pi (by linarith) (by linarith)
  have h12 : Real.cos (Real.pi / 12) < 1 := cos_lt_one_of_pos_le_pi (by linarith) (by linarith)
  dsimp [eps0]
  refine lt_min (by norm_num) (lt_min (by linarith) ?_)
  exact div_pos (by linarith) (by positivity)

private lemma sum_weight_perm_z6 (b : Nat) (w : Finset (Fin b) → Nat)
    (hM : 0 < Finset.univ.sum w) :
    let M : ℝ := ((Finset.univ.sum w : Nat) : ℝ)
    let q : Fin b → ℝ :=
      fun i => (((Finset.univ.filter (fun S : Finset (Fin b) => i ∈ S)).sum w : Nat) : ℝ) / M
    ∑ A : Fin b → Finset (Fin b),
        (∏ j : Fin b, (w (A j) : ℂ)) *
          (∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card) =
      (b.factorial : ℂ) * (M : ℂ) ^ b *
        ∏ i : Fin b, (((1 - q i : ℝ) : ℂ) + (q i : ℂ) * z6) := by
  intro M q
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  have hcard_inter : ∀ (A : Fin b → Finset (Fin b)) (σ : Equiv.Perm (Fin b)),
      z6 ^ (graphOf σ ∩ boardP b A).card =
        ∏ i : Fin b, (if i ∈ A (σ i) then z6 else 1) := by
    intro A σ
    have heq : graphOf σ ∩ boardP b A =
        (Finset.univ.filter (fun i : Fin b => i ∈ A (σ i))).image (fun i : Fin b => (i, σ i)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_inter, mem_graphOf, boardP, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨rfl, hmem⟩
        exact ⟨i, hmem, rfl⟩
      · rintro ⟨i', hmem, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨rfl, hmem⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  calc ∑ A : Fin b → Finset (Fin b),
          (∏ j : Fin b, (w (A j) : ℂ)) *
            (∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card)
      = ∑ σ : Equiv.Perm (Fin b), ∑ A : Fin b → Finset (Fin b),
          (∏ j : Fin b, (w (A j) : ℂ)) * z6 ^ (graphOf σ ∩ boardP b A).card := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
    _ = ∑ σ : Equiv.Perm (Fin b),
          ∏ i : Fin b, ∑ S : Finset (Fin b), (w S : ℂ) * (if i ∈ S then z6 else 1) := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          let eA : (Fin b → Finset (Fin b)) ≃ (Fin b → Finset (Fin b)) :=
            Equiv.arrowCongr σ (Equiv.refl _)
          have hcomp : ∀ A : Fin b → Finset (Fin b),
              (∏ j : Fin b, (w (A j) : ℂ)) * z6 ^ (graphOf σ ∩ boardP b A).card =
              ∏ i : Fin b, ((w (A (σ i)) : ℂ) * (if i ∈ A (σ i) then z6 else 1)) := by
            intro A
            rw [hcard_inter A σ, ← Equiv.prod_comp σ (fun j => (w (A j) : ℂ)),
              ← Finset.prod_mul_distrib]
          simp_rw [hcomp]
          have hreindex : ∑ A : Fin b → Finset (Fin b),
              ∏ i : Fin b, ((w (A (σ i)) : ℂ) * (if i ∈ A (σ i) then z6 else 1)) =
              ∑ B : Fin b → Finset (Fin b),
                ∏ i : Fin b, ((w (B i) : ℂ) * (if i ∈ B i then z6 else 1)) := by
            refine Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl _))
              (fun B => ∏ i : Fin b, ((w (B i) : ℂ) * (if i ∈ B i then z6 else 1)))
          rw [hreindex, Fintype.prod_sum]
    _ = (b.factorial : ℂ) *
          ∏ i : Fin b, ∑ S : Finset (Fin b), (w S : ℂ) * (if i ∈ S then z6 else 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (b.factorial : ℂ) * (M : ℂ) ^ b *
          ∏ i : Fin b, (((1 - q i : ℝ) : ℂ) + (q i : ℂ) * z6) := by
          rw [mul_assoc]
          congr 1
          have hterm : ∀ i : Fin b,
              ∑ S : Finset (Fin b), (w S : ℂ) * (if i ∈ S then z6 else 1) =
              (M : ℂ) * (((1 - q i : ℝ) : ℂ) + (q i : ℂ) * z6) := by
            intro i
            let S1 := Finset.univ.filter (fun S : Finset (Fin b) => i ∈ S)
            let S0 := Finset.univ.filter (fun S : Finset (Fin b) => i ∉ S)
            have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin b)))
              (fun S => i ∈ S) (fun S => (w S : ℂ) * (if i ∈ S then z6 else 1))
            have hpartW := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin b)))
              (fun S => i ∈ S) w
            have hs1 : ∑ S ∈ S1, (w S : ℂ) * (if i ∈ S then z6 else 1) =
                ((S1.sum w : Nat) : ℂ) * z6 := by
              rw [Nat.cast_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl ?_
              intro S hS
              have hi : i ∈ S := (Finset.mem_filter.mp hS).2
              simp [hi]
            have hs0 : ∑ S ∈ S0, (w S : ℂ) * (if i ∈ S then z6 else 1) =
                ((S0.sum w : Nat) : ℂ) := by
              rw [Nat.cast_sum]
              refine Finset.sum_congr rfl ?_
              intro S hS
              have hi : i ∉ S := (Finset.mem_filter.mp hS).2
              simp [hi]
            have hsum_eq : ∑ S : Finset (Fin b), (w S : ℂ) * (if i ∈ S then z6 else 1) =
                ((S0.sum w : Nat) : ℂ) + ((S1.sum w : Nat) : ℂ) * z6 := by
              rw [← hpart, hs1, hs0, add_comm]
            rw [hsum_eq]
            have hS0 : ((S0.sum w : Nat) : ℝ) = M * (1 - q i) := by
              have hW : ((S1.sum w : Nat) : ℝ) + ((S0.sum w : Nat) : ℝ) = M := by
                dsimp [M, S1, S0]
                exact_mod_cast hpartW
              dsimp [q, S1]
              field_simp [hMpos.ne']
              linarith
            have hS1 : ((S1.sum w : Nat) : ℝ) = M * q i := by
              dsimp [q, S1]
              field_simp [hMpos.ne']
            have hS0C : ((S0.sum w : Nat) : ℂ) = (M : ℂ) * ((1 - q i : ℝ) : ℂ) := by
              exact_mod_cast hS0
            have hS1C : ((S1.sum w : Nat) : ℂ) = (M : ℂ) * (q i : ℂ) := by
              exact_mod_cast hS1
            rw [hS0C, hS1C]
            ring
          rw [Finset.prod_congr rfl (fun i _ => hterm i), Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private noncomputable def chordR (q : ℝ) : ℝ := Real.sqrt (1 - q + q ^ 2)

private noncomputable def chordPhi (q : ℝ) : ℝ := Real.arctan (Real.sqrt 3 * q / (2 - q))

private lemma chord_props {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 < chordR q ∧
    0 ≤ chordPhi q ∧ chordPhi q ≤ Real.pi / 3 ∧
    (((1 - q : ℝ) : ℂ) + (q : ℂ) * z6) = (chordR q : ℂ) * cis (chordPhi q) ∧
    chordR q * Real.cos (chordPhi q - Real.pi / 6) = Real.sqrt 3 / 2 ∧
    Real.sqrt 3 / 2 ≤ chordR q := by
  have hpoly : 3 / 4 ≤ 1 - q + q ^ 2 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hrpos : 0 < chordR q := Real.sqrt_pos.mpr (by linarith)
  have hr_sq : chordR q ^ 2 = 1 - q + q ^ 2 := Real.sq_sqrt (by linarith)
  have hden : 0 < 2 - q := by linarith
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hx_nn : 0 ≤ Real.sqrt 3 * q / (2 - q) := div_nonneg (mul_nonneg hsq3_nn hq0) hden.le
  have hx_le : Real.sqrt 3 * q / (2 - q) ≤ Real.sqrt 3 := by
    rw [div_le_iff₀ hden]
    nlinarith
  have hphi0 : 0 ≤ chordPhi q := by
    rw [← Real.arctan_zero]
    exact Real.arctan_mono hx_nn
  have hphi1 : chordPhi q ≤ Real.pi / 3 := by
    rw [← Real.arctan_sqrt_three]
    exact Real.arctan_mono hx_le
  have hsqrt_x : Real.sqrt (1 + (Real.sqrt 3 * q / (2 - q)) ^ 2) = 2 * chordR q / (2 - q) := by
    have h1 : 1 + (Real.sqrt 3 * q / (2 - q)) ^ 2 = (2 * chordR q / (2 - q)) ^ 2 := by
      field_simp [hden.ne']
      nlinarith
    rw [h1, Real.sqrt_sq (div_nonneg (by linarith) hden.le)]
  have hrcos : chordR q * Real.cos (chordPhi q) = 1 - q / 2 := by
    dsimp [chordPhi]
    rw [Real.cos_arctan, hsqrt_x]
    field_simp [hden.ne', hrpos.ne']
  have hrsin : chordR q * Real.sin (chordPhi q) = Real.sqrt 3 / 2 * q := by
    dsimp [chordPhi]
    rw [Real.sin_arctan, hsqrt_x]
    field_simp [hden.ne', hrpos.ne']
  have hpolar : (((1 - q : ℝ) : ℂ) + (q : ℂ) * z6) = (chordR q : ℂ) * cis (chordPhi q) := by
    apply Complex.ext
    · simp only [z6, cis, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        zero_mul, sub_zero, hrcos]
      ring
    · simp only [z6, cis, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        zero_mul, add_zero, zero_add, hrsin]
      ring
  have hchord : chordR q * Real.cos (chordPhi q - Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    have h1 : chordR q * (Real.cos (chordPhi q) * (Real.sqrt 3 / 2) +
        Real.sin (chordPhi q) * (1 / 2)) =
      (chordR q * Real.cos (chordPhi q)) * (Real.sqrt 3 / 2) +
        (chordR q * Real.sin (chordPhi q)) * (1 / 2) := by ring
    rw [h1, hrcos, hrsin]
    ring
  have hrge : Real.sqrt 3 / 2 ≤ chordR q := by
    have hcos_le : Real.cos (chordPhi q - Real.pi / 6) ≤ 1 := Real.cos_le_one _
    nlinarith
  exact ⟨hrpos, hphi0, hphi1, hpolar, hchord, hrge⟩

private lemma prod_cis {b : Nat} (r φ : Fin b → ℝ) :
    ∏ i : Fin b, ((r i : ℂ) * cis (φ i)) =
      ((∏ i : Fin b, r i : ℝ) : ℂ) * cis (∑ i : Fin b, φ i) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · exact (Complex.ofReal_prod Finset.univ r).symm
  · have haux : ∀ s : Finset (Fin b), ∏ i ∈ s, cis (φ i) = cis (∑ i ∈ s, φ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [cis_zero]
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, cis_add]
    exact haux Finset.univ

private lemma cos_le_cos_of_abs {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ |y|) (hy : |y| ≤ Real.pi) :
    Real.cos y ≤ Real.cos x := by
  rw [← Real.cos_abs y]
  exact Real.strictAntiOn_cos.antitoneOn ⟨h0, le_trans hxy hy⟩ ⟨le_trans h0 hxy, hy⟩ hxy

private lemma cos_sub_symm (x y : ℝ) : Real.cos (x - y) = Real.cos (y - x) := by
  rw [← Real.cos_neg (x - y), neg_sub]

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h1 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have h2 : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have h3 : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have h4 : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul h2 h3 h4 (le_trans h1 h2)

private lemma prod_le_one_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := prod_le_prod_nonneg hf0 hf1
    _ = 1 := by simp

private lemma cos_prod_small_sum_le {b : Nat} (hb2 : 2 ≤ b) (x : Fin b → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hsum : ∑ i : Fin b, x i < Real.pi / 6) :
    (∏ i : Fin b, Real.cos (Real.pi / 6 - x i)) ≤
      Real.cos (Real.pi / 6 - ∑ i : Fin b, x i) * Real.cos (Real.pi / 12) := by
  have hpi := Real.pi_pos
  have hxi_le : ∀ i, x i ≤ ∑ j : Fin b, x j :=
    fun i => Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
  have hcos_pos : ∀ i, 0 < Real.cos (Real.pi / 6 - x i) := fun i =>
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hxi_le i], by linarith [hx0 i]⟩
  have hex_small : ∃ i1 : Fin b, x i1 ≤ Real.pi / 12 := by
    by_contra hall
    push Not at hall
    have hlt : (b : ℝ) * (Real.pi / 12) < ∑ i : Fin b, x i := by
      calc (b : ℝ) * (Real.pi / 12) = ∑ _i : Fin b, (Real.pi / 12) := by simp
        _ < ∑ i : Fin b, x i :=
            Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) (fun i _ => hall i)
    have hb_cast : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    have h2 : 2 * (Real.pi / 12) ≤ (b : ℝ) * (Real.pi / 12) :=
      mul_le_mul_of_nonneg_right hb_cast (by linarith)
    linarith
  rcases hex_small with ⟨i1, hi1⟩
  have hex_other : ∃ i0 : Fin b, i0 ≠ i1 := by
    by_cases h0 : (⟨0, by omega⟩ : Fin b) = i1
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      have := congrArg Fin.val (heq.trans h0.symm)
      simp at this
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_other with ⟨i0, hi0_ne⟩
  have hcos_i0 : Real.cos (Real.pi / 6 - x i0) ≤ Real.cos (Real.pi / 6 - ∑ i : Fin b, x i) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hx0 i)]⟩
      ⟨by linarith [hxi_le i0], by linarith [hx0 i0]⟩
      (by linarith [hxi_le i0])
  have hcos_i1 : Real.cos (Real.pi / 6 - x i1) ≤ Real.cos (Real.pi / 12) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [hx0 i1]⟩ (by linarith)
  have h1 : ∏ i : Fin b, Real.cos (Real.pi / 6 - x i) =
      Real.cos (Real.pi / 6 - x i0) *
        (Real.cos (Real.pi / 6 - x i1) *
          ∏ i ∈ (Finset.univ.erase i0).erase i1, Real.cos (Real.pi / 6 - x i)) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    congr 1
    exact (Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi0_ne.symm, Finset.mem_univ i1⟩)).symm
  rw [h1]
  have hrest_le : ∏ i ∈ (Finset.univ.erase i0).erase i1, Real.cos (Real.pi / 6 - x i) ≤ 1 :=
    prod_le_one_nonneg (fun i _ => (hcos_pos i).le) (fun i _ => Real.cos_le_one _)
  have hrest_nn : 0 ≤ ∏ i ∈ (Finset.univ.erase i0).erase i1, Real.cos (Real.pi / 6 - x i) :=
    Finset.prod_nonneg (fun i _ => (hcos_pos i).le)
  have hstep1 : Real.cos (Real.pi / 6 - x i1) *
      ∏ i ∈ (Finset.univ.erase i0).erase i1, Real.cos (Real.pi / 6 - x i) ≤
      Real.cos (Real.pi / 12) :=
    le_trans (mul_le_of_le_one_right (hcos_pos i1).le hrest_le) hcos_i1
  have hstep2 : 0 ≤ Real.cos (Real.pi / 6 - x i1) *
      ∏ i ∈ (Finset.univ.erase i0).erase i1, Real.cos (Real.pi / 6 - x i) :=
    mul_nonneg (hcos_pos i1).le hrest_nn
  have hcos_nn : 0 ≤ Real.cos (Real.pi / 6 - ∑ i : Fin b, x i) :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith,
      by linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => hx0 i)]⟩).le
  exact mul_le_mul hcos_i0 hstep1 hstep2 hcos_nn

private lemma clamped_chord_bound {b : Nat} (hb2 : 2 ≤ b) (hb5 : b ≤ 5)
    (q : Fin b → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    let a : ℝ := Real.sqrt 3 / 2
    let Φ : ℝ := ∑ i : Fin b, chordPhi (q i)
    let θ : ℝ := max (Real.pi / 6) (min (3 * Real.pi / 2) Φ)
    Real.pi / 6 ≤ θ ∧ θ ≤ 3 * Real.pi / 2 ∧
    a ^ b ≤ (∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ) ∧
    ((Φ < Real.pi / 6 ∨ 3 * Real.pi / 2 < Φ ∨ Real.pi / 12 < |Φ - (b : ℝ) * (Real.pi / 6)|) →
      a ^ b * (1 + eps0) ≤ (∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) := by
  intro a Φ θ
  have hpi := Real.pi_pos
  have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have hch : ∀ i, 0 < chordR (q i) ∧ 0 ≤ chordPhi (q i) ∧ chordPhi (q i) ≤ Real.pi / 3 ∧
      chordR (q i) * Real.cos (chordPhi (q i) - Real.pi / 6) = a ∧ a ≤ chordR (q i) := by
    intro i
    have hp := chord_props (hq0 i) (hq1 i)
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hθ1 : Real.pi / 6 ≤ θ := le_max_left _ _
  have hθ2 : θ ≤ 3 * Real.pi / 2 := max_le (by linarith) (min_le_left _ _)
  have hprod_chord : (∏ i : Fin b, chordR (q i)) *
      (∏ i : Fin b, Real.cos (chordPhi (q i) - Real.pi / 6)) = a ^ b := by
    rw [← Finset.prod_mul_distrib]
    calc ∏ i : Fin b, (chordR (q i) * Real.cos (chordPhi (q i) - Real.pi / 6))
        = ∏ _i : Fin b, a := Finset.prod_congr rfl (fun i _ => (hch i).2.2.2.1)
      _ = a ^ b := by simp
  have hprodR_pos : 0 < ∏ i : Fin b, chordR (q i) := Finset.prod_pos (fun i _ => (hch i).1)
  have hcos12_pos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have heps_12 : (1 + eps0) * Real.cos (Real.pi / 12) ≤ 1 := by
    have h1 : eps0 ≤ (1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 30 :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have h2 : eps0 ≤ 1 - Real.cos (Real.pi / 12) := by
      have hnn : 0 ≤ 1 - Real.cos (Real.pi / 12) := by linarith [Real.cos_le_one (Real.pi / 12)]
      calc eps0 ≤ (1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 30 := h1
        _ ≤ (1 - Real.cos (Real.pi / 12)) / 1 := div_le_div_of_nonneg_left hnn (by norm_num) (by norm_num)
        _ = 1 - Real.cos (Real.pi / 12) := div_one _
    nlinarith [Real.cos_le_one (Real.pi / 12)]
  have hcos60_pos : 0 < Real.cos (Real.pi / 60) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have heps_60 : (1 + eps0) * Real.cos (Real.pi / 60) ≤ 1 := by
    have h1 : eps0 ≤ (1 - Real.cos (Real.pi / 60)) / 2 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    nlinarith [Real.cos_le_one (Real.pi / 60)]
  have hPhi_le : Φ ≤ (b : ℝ) * (Real.pi / 3) := by
    calc Φ ≤ ∑ _i : Fin b, (Real.pi / 3) := Finset.sum_le_sum (fun i _ => (hch i).2.2.1)
      _ = (b : ℝ) * (Real.pi / 3) := by simp
  have hfrom_prod : ∀ c : ℝ,
      (∏ i : Fin b, Real.cos (chordPhi (q i) - Real.pi / 6)) ≤ c * Real.cos (Real.pi / 12) →
      a ^ b * (1 + eps0) ≤ (∏ i : Fin b, chordR (q i)) * c := by
    intro c hc
    have hab_le : a ^ b ≤ ((∏ i : Fin b, chordR (q i)) * c) * Real.cos (Real.pi / 12) := by
      rw [← hprod_chord, mul_assoc]
      exact mul_le_mul_of_nonneg_left hc hprodR_pos.le
    have hmul : a ^ b * (1 + eps0) * Real.cos (Real.pi / 12) ≤
        ((∏ i : Fin b, chordR (q i)) * c) * Real.cos (Real.pi / 12) := by
      calc a ^ b * (1 + eps0) * Real.cos (Real.pi / 12)
          = a ^ b * ((1 + eps0) * Real.cos (Real.pi / 12)) := by ring
        _ ≤ a ^ b * 1 := mul_le_mul_of_nonneg_left heps_12 (pow_nonneg ha_pos.le b)
        _ = a ^ b := mul_one _
        _ ≤ ((∏ i : Fin b, chordR (q i)) * c) * Real.cos (Real.pi / 12) := hab_le
    exact le_of_mul_le_mul_right hmul hcos12_pos
  have hcase_low : Φ < Real.pi / 6 →
      a ^ b * (1 + eps0) ≤ (∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ) := by
    intro hlt
    have hθeq : θ = Real.pi / 6 := by
      dsimp [θ]
      rw [min_eq_right (by linarith), max_eq_left hlt.le]
    rw [hθeq, cos_sub_symm]
    apply hfrom_prod
    have heq : ∏ i : Fin b, Real.cos (chordPhi (q i) - Real.pi / 6) =
        ∏ i : Fin b, Real.cos (Real.pi / 6 - chordPhi (q i)) :=
      Finset.prod_congr rfl (fun i _ => cos_sub_symm _ _)
    rw [heq]
    exact cos_prod_small_sum_le hb2 (fun i => chordPhi (q i)) (fun i => (hch i).2.1) hlt
  have hcase_high : 3 * Real.pi / 2 < Φ →
      a ^ b * (1 + eps0) ≤ (∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ) := by
    intro hgt
    have hb5_eq : b = 5 := by
      by_contra hne
      have hb4 : (b : ℝ) ≤ 4 := by exact_mod_cast (show b ≤ 4 by omega)
      have h4 : (b : ℝ) * (Real.pi / 3) ≤ 4 * (Real.pi / 3) :=
        mul_le_mul_of_nonneg_right hb4 (by linarith)
      linarith
    have hθeq : θ = 3 * Real.pi / 2 := by
      dsimp [θ]
      rw [min_eq_left hgt.le, max_eq_right (by linarith)]
    rw [hθeq]
    let ψ : Fin b → ℝ := fun i => Real.pi / 3 - chordPhi (q i)
    have hψ_nn : ∀ i, 0 ≤ ψ i := fun i => by dsimp [ψ]; linarith [(hch i).2.2.1]
    have hΨ_eq : ∑ i : Fin b, ψ i = 5 * Real.pi / 3 - Φ := by
      have hb_r : (b : ℝ) = 5 := by exact_mod_cast hb5_eq
      dsimp [ψ, Φ]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hb_r]
      ring
    have hΦ_eq : Φ - 3 * Real.pi / 2 = Real.pi / 6 - ∑ i : Fin b, ψ i := by linarith
    rw [hΦ_eq]
    apply hfrom_prod
    have heq : ∏ i : Fin b, Real.cos (chordPhi (q i) - Real.pi / 6) =
        ∏ i : Fin b, Real.cos (Real.pi / 6 - ψ i) :=
      Finset.prod_congr rfl (fun i _ => by dsimp [ψ]; congr 1; ring)
    rw [heq]
    exact cos_prod_small_sum_le hb2 ψ hψ_nn (by linarith)
  have hbase : a ^ b ≤ (∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ) := by
    by_cases hlt : Φ < Real.pi / 6
    · exact le_trans (le_mul_of_one_le_right (pow_nonneg ha_pos.le b) (by linarith [eps0_pos]))
        (hcase_low hlt)
    · by_cases hgt : 3 * Real.pi / 2 < Φ
      · exact le_trans (le_mul_of_one_le_right (pow_nonneg ha_pos.le b) (by linarith [eps0_pos]))
          (hcase_high hgt)
      · push Not at hlt hgt
        have hθeq : θ = Φ := by
          dsimp [θ]
          rw [min_eq_right hgt, max_eq_right hlt]
        rw [hθeq, sub_self, Real.cos_zero, mul_one]
        calc a ^ b = ∏ _i : Fin b, a := by simp
          _ ≤ ∏ i : Fin b, chordR (q i) :=
              prod_le_prod_nonneg (fun _ _ => ha_pos.le) (fun i _ => (hch i).2.2.2.2)
  refine ⟨hθ1, hθ2, hbase, ?_⟩
  rintro (hlt | hgt | hfar)
  · exact hcase_low hlt
  · exact hcase_high hgt
  · by_cases hlt' : Φ < Real.pi / 6
    · exact hcase_low hlt'
    · by_cases hgt' : 3 * Real.pi / 2 < Φ
      · exact hcase_high hgt'
      · push Not at hlt' hgt'
        have hθeq : θ = Φ := by
          dsimp [θ]
          rw [min_eq_right hgt', max_eq_right hlt']
        rw [hθeq, sub_self, Real.cos_zero, mul_one]
        have hex_i : ∃ i0 : Fin b, Real.pi / 60 < |chordPhi (q i0) - Real.pi / 6| := by
          by_contra hall
          push Not at hall
          have hsum_le : |Φ - (b : ℝ) * (Real.pi / 6)| ≤ (b : ℝ) * (Real.pi / 60) := by
            have hdiff : Φ - (b : ℝ) * (Real.pi / 6) =
                ∑ i : Fin b, (chordPhi (q i) - Real.pi / 6) := by
              dsimp [Φ]
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            rw [hdiff]
            calc |∑ i : Fin b, (chordPhi (q i) - Real.pi / 6)|
                ≤ ∑ i : Fin b, |chordPhi (q i) - Real.pi / 6| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _i : Fin b, (Real.pi / 60) := Finset.sum_le_sum (fun i _ => hall i)
              _ = (b : ℝ) * (Real.pi / 60) := by simp
          have hb_le5 : (b : ℝ) ≤ 5 := by exact_mod_cast hb5
          have h5 : (b : ℝ) * (Real.pi / 60) ≤ 5 * (Real.pi / 60) :=
            mul_le_mul_of_nonneg_right hb_le5 (by linarith only [hpi])
          linarith only [hfar, hsum_le, h5, hpi]
        rcases hex_i with ⟨i0, hi0⟩
        have hcos_i0 : Real.cos (chordPhi (q i0) - Real.pi / 6) ≤ Real.cos (Real.pi / 60) := by
          apply cos_le_cos_of_abs (by linarith only [hpi]) hi0.le
          rw [abs_le]
          constructor <;> linarith only [(hch i0).2.1, (hch i0).2.2.1, hpi]
        have hri0 : a * (1 + eps0) ≤ chordR (q i0) := by
          have hmul : a * (1 + eps0) * Real.cos (Real.pi / 60) ≤
              chordR (q i0) * Real.cos (Real.pi / 60) := by
            calc a * (1 + eps0) * Real.cos (Real.pi / 60)
                = a * ((1 + eps0) * Real.cos (Real.pi / 60)) := by ring
              _ ≤ a * 1 := mul_le_mul_of_nonneg_left heps_60 ha_pos.le
              _ = a := mul_one _
              _ = chordR (q i0) * Real.cos (chordPhi (q i0) - Real.pi / 6) := (hch i0).2.2.2.1.symm
              _ ≤ chordR (q i0) * Real.cos (Real.pi / 60) :=
                  mul_le_mul_of_nonneg_left hcos_i0 (hch i0).1.le
          exact le_of_mul_le_mul_right hmul hcos60_pos
        have hprod_split : ∏ i : Fin b, chordR (q i) =
            chordR (q i0) * ∏ i ∈ Finset.univ.erase i0, chordR (q i) :=
          (Finset.mul_prod_erase _ _ (Finset.mem_univ i0)).symm
        have ha_split : a ^ b = a * ∏ _i ∈ Finset.univ.erase i0, a := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, ← pow_succ']
          congr 1; omega
        rw [hprod_split, ha_split]
        have hrest : ∏ _i ∈ Finset.univ.erase i0, a ≤
            ∏ i ∈ Finset.univ.erase i0, chordR (q i) :=
          prod_le_prod_nonneg (fun _ _ => ha_pos.le) (fun i _ => (hch i).2.2.2.2)
        have hrest_nn : 0 ≤ ∏ _i ∈ Finset.univ.erase i0, a :=
          Finset.prod_nonneg (fun _ _ => ha_pos.le)
        calc a * (∏ _i ∈ Finset.univ.erase i0, a) * (1 + eps0)
            = (a * (1 + eps0)) * (∏ _i ∈ Finset.univ.erase i0, a) := by ring
          _ ≤ chordR (q i0) * (∏ i ∈ Finset.univ.erase i0, chordR (q i)) :=
              mul_le_mul hri0 hrest hrest_nn (hch i0).1.le

private lemma cos_odd_pi_div_six_le {b k : Nat} (hb : b % 2 = 1) {Φ : ℝ}
    (hΦ : |Φ - (b : ℝ) * (Real.pi / 6)| ≤ Real.pi / 12) :
    Real.cos ((k : ℝ) * (Real.pi / 3) - Φ) ≤ Real.cos (Real.pi / 12) := by
  have hpi := Real.pi_pos
  let δ : ℝ := Φ - (b : ℝ) * (Real.pi / 6)
  have hδ1 : -(Real.pi / 12) ≤ δ := (abs_le.mp hΦ).1
  have hδ2 : δ ≤ Real.pi / 12 := (abs_le.mp hΦ).2
  let m : ℤ := 2 * (k : ℤ) - (b : ℤ)
  have hm_odd : m % 2 = 1 := by omega
  let q : ℤ := m / 12
  let r : ℤ := m % 12
  have hmr : m = 12 * q + r := by omega
  have hr_ge : 0 ≤ r := Int.emod_nonneg m (by norm_num)
  have hr_lt : r < 12 := Int.emod_lt_of_pos m (by norm_num)
  have hr_odd : r % 2 = 1 := by omega
  have harg : (k : ℝ) * (Real.pi / 3) - Φ =
      ((r : ℝ) * (Real.pi / 6) - δ) + (q : ℝ) * (2 * Real.pi) := by
    have hcast : (m : ℝ) = 12 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hmr
    have hm_def : (m : ℝ) = 2 * (k : ℝ) - (b : ℝ) := by dsimp [m]; push_cast; ring
    have hpi_eq := congrArg (· * (Real.pi / 6)) (hm_def.symm.trans hcast)
    dsimp [δ]
    linarith
  rw [harg, Real.cos_add_int_mul_two_pi]
  have hr_cases : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 9 ∨ r = 11 := by omega
  rcases hr_cases with hr | hr | hr | hr | hr | hr
  · rw [hr]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)
  · rw [hr]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)
  · rw [hr]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)
  · rw [hr, ← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)
  · rw [hr, ← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)
  · rw [hr, ← Real.cos_two_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩ (by push_cast; linarith)

private lemma block_lower_bound (b : Nat) (hb0 : 0 < b) (hb5 : b ≤ 5)
    (w : Finset (Fin b) → Nat) (hM : 0 < Finset.univ.sum w) :
    let M := Finset.univ.sum w
    let a : ℝ := Real.sqrt 3 / 2
    (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2) ≤ (totalOf b w : ℝ) := by
  intro M a
  have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have ha_lt1 : a < 9 / 10 := by
    have h1 : Real.sqrt 3 < 9 / 5 := by
      have : (3 : ℝ) < (9 / 5) ^ 2 := by norm_num
      calc Real.sqrt 3 < Real.sqrt ((9 / 5) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) this
        _ = 9 / 5 := Real.sqrt_sq (by norm_num)
    dsimp [a]; linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases hb1 : b = 1
  · subst hb1
    have hcost1 : ∀ A : Fin 1 → Finset (Fin 1), costOf 1 A = 1 := by
      intro A
      have hle : costOf 1 A ≤ 1 := by simpa using costOf_le_factorial 1 A
      rcases costOf_attained 1 A with ⟨F, hcov, _⟩
      rcases hcov (graphOf (1 : Equiv.Perm (Fin 1))) (graphOf_legal 1) with ⟨i, _, _⟩
      have hpos : 0 < costOf 1 A := Fin.pos i
      omega
    have htot1 : totalOf 1 w = M := by
      dsimp [totalOf, M]
      simp_rw [hcost1, one_mul, Fin.prod_univ_one]
      let e1 : (Fin 1 → Finset (Fin 1)) ≃ Finset (Fin 1) := Equiv.funUnique (Fin 1) (Finset (Fin 1))
      exact Equiv.sum_comp e1 w
    rw [htot1, show (1 : Nat) % 2 = 1 by rfl]
    simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
    have heps : eps0 ≤ 1 / 100 := min_le_left _ _
    have hle1 : a * (1 + eps0) ≤ 1 := by nlinarith
    have h1 : (M : ℝ) * a * (1 + eps0) = (M : ℝ) * (a * (1 + eps0)) := by ring
    rw [h1]
    nlinarith
  · have hb2 : 2 ≤ b := by omega
    let q : Fin b → ℝ := fun i =>
      (((Finset.univ.filter (fun S : Finset (Fin b) => i ∈ S)).sum w : Nat) : ℝ) / (M : ℝ)
    have hq0 : ∀ i, 0 ≤ q i := fun i => div_nonneg (Nat.cast_nonneg _) hMpos.le
    have hq1 : ∀ i, q i ≤ 1 := by
      intro i
      rw [div_le_one hMpos]
      exact_mod_cast Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    let Φ : ℝ := ∑ i : Fin b, chordPhi (q i)
    let θ : ℝ := max (Real.pi / 6) (min (3 * Real.pi / 2) Φ)
    have hcl := clamped_chord_bound hb2 hb5 q hq0 hq1
    have hθ1 : Real.pi / 6 ≤ θ := hcl.1
    have hθ2 : θ ≤ 3 * Real.pi / 2 := hcl.2.1
    have hproj_sum :
        (b.factorial : ℝ) * (M : ℝ) ^ b *
          ((∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) =
        ∑ A : Fin b → Finset (Fin b),
          ((∏ j : Fin b, (w (A j) : ℝ)) *
            (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re) := by
      have hexp := sum_weight_perm_z6 b w hM
      have hpolar_prod :
          ∏ i : Fin b, (((1 - q i : ℝ) : ℂ) + (q i : ℂ) * z6) =
            ((∏ i : Fin b, chordR (q i) : ℝ) : ℂ) * cis Φ := by
        rw [Finset.prod_congr rfl (fun i _ => (chord_props (hq0 i) (hq1 i)).2.2.2.1)]
        exact prod_cis (fun i => chordR (q i)) (fun i => chordPhi (q i))
      have hmul := congrArg (fun z : ℂ => (rot θ * z).re) hexp
      dsimp only at hmul
      rw [hpolar_prod] at hmul
      have hLHS :
          (rot θ * ∑ A : Fin b → Finset (Fin b),
            (∏ j : Fin b, (w (A j) : ℂ)) *
              (∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card)).re =
          ∑ A : Fin b → Finset (Fin b),
            ((∏ j : Fin b, (w (A j) : ℝ)) *
              (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re) := by
        rw [Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl ?_
        intro A _
        have hW : ∏ j : Fin b, (w (A j) : ℂ) = ((∏ j : Fin b, (w (A j) : ℝ) : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl (fun j _ => by simp)
        rw [hW, mul_left_comm, Complex.re_ofReal_mul]
      have hRHS :
          (rot θ * ((b.factorial : ℂ) * ((M : ℝ) : ℂ) ^ b *
            (((∏ i : Fin b, chordR (q i) : ℝ) : ℂ) * cis Φ))).re =
          (b.factorial : ℝ) * (M : ℝ) ^ b *
            ((∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) := by
        have hreal : (b.factorial : ℂ) * ((M : ℝ) : ℂ) ^ b *
            ((∏ i : Fin b, chordR (q i) : ℝ) : ℂ) =
            (((b.factorial : ℝ) * (M : ℝ) ^ b * (∏ i : Fin b, chordR (q i)) : ℝ) : ℂ) := by
          push_cast; ring
        have hassoc : rot θ * ((b.factorial : ℂ) * ((M : ℝ) : ℂ) ^ b *
            (((∏ i : Fin b, chordR (q i) : ℝ) : ℂ) * cis Φ)) =
            (((b.factorial : ℝ) * (M : ℝ) ^ b * (∏ i : Fin b, chordR (q i)) : ℝ) : ℂ) *
              (rot θ * cis Φ) := by
          rw [← hreal]; ring
        rw [hassoc, Complex.re_ofReal_mul, rot_mul_cis_re]
        ring
      rw [← hRHS, ← hmul, hLHS]
    have hterm_le : ∀ A : Fin b → Finset (Fin b),
        (∏ j : Fin b, (w (A j) : ℝ)) *
          (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re ≤
        (costOf b A : ℝ) * ∏ j : Fin b, (w (A j) : ℝ) := by
      intro A
      rw [mul_comm (costOf b A : ℝ)]
      exact mul_le_mul_of_nonneg_left (costOf_ge_proj hb5 A hθ1 hθ2)
        (Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _))
    have htot_cast : (totalOf b w : ℝ) =
        ∑ A : Fin b → Finset (Fin b), (costOf b A : ℝ) * ∏ j : Fin b, (w (A j) : ℝ) := by
      dsimp [totalOf]
      push_cast
      rfl
    have hmod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    rcases hmod with heven | hodd
    · rw [heven, pow_zero, mul_one, htot_cast]
      calc (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b
          ≤ (b.factorial : ℝ) * (M : ℝ) ^ b *
              ((∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) :=
            mul_le_mul_of_nonneg_left hcl.2.2.1 (by positivity)
        _ = ∑ A : Fin b → Finset (Fin b),
              ((∏ j : Fin b, (w (A j) : ℝ)) *
                (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re) :=
            hproj_sum
        _ ≤ ∑ A : Fin b → Finset (Fin b), (costOf b A : ℝ) * ∏ j : Fin b, (w (A j) : ℝ) :=
            Finset.sum_le_sum (fun A _ => hterm_le A)
    · rw [hodd, pow_one]
      by_cases hfar : Φ < Real.pi / 6 ∨ 3 * Real.pi / 2 < Φ ∨
          Real.pi / 12 < |Φ - (b : ℝ) * (Real.pi / 6)|
      · rw [htot_cast]
        calc (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b * (1 + eps0)
            = (b.factorial : ℝ) * (M : ℝ) ^ b * (a ^ b * (1 + eps0)) := by ring
          _ ≤ (b.factorial : ℝ) * (M : ℝ) ^ b *
                ((∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) :=
              mul_le_mul_of_nonneg_left (hcl.2.2.2 hfar) (by positivity)
          _ = ∑ A : Fin b → Finset (Fin b),
                ((∏ j : Fin b, (w (A j) : ℝ)) *
                  (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re) :=
              hproj_sum
          _ ≤ ∑ A : Fin b → Finset (Fin b), (costOf b A : ℝ) * ∏ j : Fin b, (w (A j) : ℝ) :=
              Finset.sum_le_sum (fun A _ => hterm_le A)
      · push Not at hfar
        rcases hfar with ⟨hge_lo, hle_hi, hclose⟩
        have hθeq : θ = Φ := by
          dsimp [θ]
          rw [min_eq_right hle_hi, max_eq_right hge_lo]
        have hex_S0 : ∃ S0 : Finset (Fin b), (M : ℝ) ≤ (2 ^ b : ℝ) * (w S0 : ℝ) := by
          by_contra hall
          push Not at hall
          have hlt : (∑ S : Finset (Fin b), (2 ^ b : ℝ) * (w S : ℝ)) <
              ∑ _S : Finset (Fin b), (M : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun S _ => hall S)
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
            Fintype.card_fin, nsmul_eq_mul] at hlt
          have hMsum : ∑ S : Finset (Fin b), (w S : ℝ) = (M : ℝ) := by
            dsimp [M]; push_cast; rfl
          rw [hMsum] at hlt
          rw [Nat.cast_pow, Nat.cast_ofNat] at hlt
          exact lt_irrefl _ hlt
        rcases hex_S0 with ⟨S0, hS0⟩
        let A0 : Fin b → Finset (Fin b) := fun _ => S0
        have hW0_ge : (M : ℝ) ^ b / (2 : ℝ) ^ 25 ≤ ∏ j : Fin b, (w (A0 j) : ℝ) := by
          have h1 : (M : ℝ) ^ b ≤ ((2 ^ b : ℝ) * (w S0 : ℝ)) ^ b :=
            pow_le_pow_left₀ hMpos.le hS0 b
          rw [mul_pow, ← pow_mul] at h1
          have hbb : b * b ≤ 25 := by nlinarith
          have h2le : (2 : ℝ) ^ (b * b) ≤ (2 : ℝ) ^ 25 :=
            pow_le_pow_right₀ (by norm_num) hbb
          have hprod0 : ∏ j : Fin b, (w (A0 j) : ℝ) = (w S0 : ℝ) ^ b := by simp [A0]
          rw [hprod0, div_le_iff₀ (by positivity)]
          calc (M : ℝ) ^ b ≤ (2 : ℝ) ^ (b * b) * (w S0 : ℝ) ^ b := h1
            _ ≤ (2 : ℝ) ^ 25 * (w S0 : ℝ) ^ b :=
                mul_le_mul_of_nonneg_right h2le (pow_nonneg (Nat.cast_nonneg _) b)
            _ = (w S0 : ℝ) ^ b * (2 : ℝ) ^ 25 := mul_comm _ _
        have hdiag_proj :
            (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A0).card).re =
              (b.factorial : ℝ) * Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ) := by
          have hcard_each : ∀ σ : Equiv.Perm (Fin b),
              (graphOf σ ∩ boardP b A0).card = S0.card := by
            intro σ
            have heq : graphOf σ ∩ boardP b A0 = S0.image (fun i : Fin b => (i, σ i)) := by
              ext ⟨i, j⟩
              simp only [Finset.mem_inter, mem_graphOf, boardP, A0, Finset.mem_filter,
                Finset.mem_univ, true_and, Finset.mem_image]
              constructor
              · rintro ⟨rfl, hi⟩; exact ⟨i, hi, rfl⟩
              · rintro ⟨i', hi', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact ⟨rfl, hi'⟩
            rw [heq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
          simp_rw [hcard_each]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, mul_comm (rot θ), mul_assoc, hθeq]
          have hcast : (b.factorial : ℂ) = ((b.factorial : ℝ) : ℂ) := by simp
          rw [hcast, Complex.re_ofReal_mul, rot_mul_z6_pow_re]
        have hcos_le : Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ) ≤ Real.cos (Real.pi / 12) :=
          cos_odd_pi_div_six_le hodd hclose
        have hslack_A0 :
            (∏ j : Fin b, (w (A0 j) : ℝ)) *
              (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A0).card).re +
            (b.factorial : ℝ) * ((M : ℝ) ^ b / (2 : ℝ) ^ 25) * (1 - Real.cos (Real.pi / 12)) ≤
            (costOf b A0 : ℝ) * ∏ j : Fin b, (w (A0 j) : ℝ) := by
          rw [hdiag_proj, costOf_diag b S0]
          have h1 : 0 ≤ 1 - Real.cos (Real.pi / 12) := by linarith [Real.cos_le_one (Real.pi / 12)]
          have hW0_nn : 0 ≤ ∏ j : Fin b, (w (A0 j) : ℝ) :=
            Finset.prod_nonneg (fun j _ => Nat.cast_nonneg _)
          have hfac_nn : (0 : ℝ) ≤ (b.factorial : ℝ) := Nat.cast_nonneg _
          have hdiff : (1 - Real.cos (Real.pi / 12)) ≤
              1 - Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ) := by linarith
          calc (∏ j : Fin b, (w (A0 j) : ℝ)) *
                  ((b.factorial : ℝ) * Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ)) +
                (b.factorial : ℝ) * ((M : ℝ) ^ b / (2 : ℝ) ^ 25) * (1 - Real.cos (Real.pi / 12))
              ≤ (∏ j : Fin b, (w (A0 j) : ℝ)) *
                  ((b.factorial : ℝ) * Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ)) +
                (b.factorial : ℝ) * (∏ j : Fin b, (w (A0 j) : ℝ)) *
                  (1 - Real.cos ((S0.card : ℝ) * (Real.pi / 3) - Φ)) := by
                  gcongr
            _ = (b.factorial : ℝ) * ∏ j : Fin b, (w (A0 j) : ℝ) := by ring
        have hsum_slack :
            (∑ A : Fin b → Finset (Fin b),
              ((∏ j : Fin b, (w (A0 j) : ℝ)) * 0 +
                (∏ j : Fin b, (w (A j) : ℝ)) *
                  (rot θ * ∑ σ : Equiv.Perm (Fin b), z6 ^ (graphOf σ ∩ boardP b A).card).re)) +
            (b.factorial : ℝ) * ((M : ℝ) ^ b / (2 : ℝ) ^ 25) * (1 - Real.cos (Real.pi / 12)) ≤
            (totalOf b w : ℝ) := by
          rw [htot_cast]
          simp only [mul_zero, zero_add]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ A0),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ A0)]
          have hrest := Finset.sum_le_sum (s := Finset.univ.erase A0) (fun A _ => hterm_le A)
          linarith
        simp only [mul_zero, zero_add] at hsum_slack
        rw [← hproj_sum] at hsum_slack
        have hab_le1 : a ^ b ≤ 1 := pow_le_one₀ ha_pos.le (by linarith)
        have heps_le : eps0 ≤ (1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 25 := by
          have h1 : eps0 ≤ (1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 30 :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hnn : 0 ≤ 1 - Real.cos (Real.pi / 12) := by linarith [Real.cos_le_one (Real.pi / 12)]
          have h2 : (2 : ℝ) ^ 25 ≤ (2 : ℝ) ^ 30 := by norm_num
          exact le_trans h1 (div_le_div_of_nonneg_left hnn (by positivity) h2)
        have hterm1 : (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b ≤
            (b.factorial : ℝ) * (M : ℝ) ^ b *
              ((∏ i : Fin b, chordR (q i)) * Real.cos (Φ - θ)) :=
          mul_le_mul_of_nonneg_left hcl.2.2.1 (by positivity)
        have hterm2 : (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b * eps0 ≤
            (b.factorial : ℝ) * ((M : ℝ) ^ b / (2 : ℝ) ^ 25) * (1 - Real.cos (Real.pi / 12)) := by
          have hnn : 0 ≤ (b.factorial : ℝ) * (M : ℝ) ^ b := by positivity
          calc (b.factorial : ℝ) * (M : ℝ) ^ b * a ^ b * eps0
              ≤ (b.factorial : ℝ) * (M : ℝ) ^ b * 1 * eps0 := by
                have := eps0_pos.le
                gcongr
            _ = (b.factorial : ℝ) * (M : ℝ) ^ b * eps0 := by ring
            _ ≤ (b.factorial : ℝ) * (M : ℝ) ^ b * ((1 - Real.cos (Real.pi / 12)) / (2 : ℝ) ^ 25) :=
                mul_le_mul_of_nonneg_left heps_le hnn
            _ = (b.factorial : ℝ) * ((M : ℝ) ^ b / (2 : ℝ) ^ 25) * (1 - Real.cos (Real.pi / 12)) := by
                ring
        linarith

private lemma inj_partition_bounds {b m k : Nat} (hb1 : 1 ≤ b) (hbm : b ≤ m)
    (P : Finset (Fin b × Fin m)) (F : Fin k → Finset (Finset (Fin b × Fin m)))
    (hcov : ∀ X : Finset (Fin b × Fin m),
      (∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j) → ∃! i : Fin k, X ∈ F i)
    (hpiece : ∀ i : Fin k, (F i).Nonempty ∧
      (∀ X ∈ F i, ∃ f : Fin b ↪ Fin m, ∀ r c, (r, c) ∈ X ↔ f r = c) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
        joinP P X Y ∈ F i ∧ meetP P X Y ∈ F i) :
    let colType : Fin m → Finset (Fin b) := fun j => Finset.univ.filter (fun i : Fin b => (i, j) ∈ P)
    let w : Finset (Fin b) → Nat := fun S => (Finset.univ.filter (fun j : Fin m => colType j = S)).card
    Finset.univ.sum w = m ∧
    Nat.choose m b ≤ k ∧
    totalOf b w ≤ b.factorial * k + b.factorial * (m ^ b - m.descFactorial b) := by
  intro colType w
  have hw_sum : Finset.univ.sum w = m := by
    dsimp [w]
    rw [← Finset.card_eq_sum_card_fiberwise (f := colType) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    simp
  let graphEmb : (Fin b ↪ Fin m) → Finset (Fin b × Fin m) :=
    fun f => Finset.univ.filter (fun e : Fin b × Fin m => f e.1 = e.2)
  have hmem_graphEmb : ∀ (f : Fin b ↪ Fin m) (i : Fin b) (j : Fin m),
      (i, j) ∈ graphEmb f ↔ f i = j := by
    intro f i j; simp [graphEmb]
  have himg_graphEmb : ∀ f : Fin b ↪ Fin m, (graphEmb f).image Prod.snd = Finset.univ.image f := by
    intro f
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, hmem_graphEmb]
    exact ⟨fun ⟨i, _, h1, h2⟩ => ⟨i, h1.trans h2⟩, fun ⟨i, h⟩ => ⟨i, j, h, rfl⟩⟩
  let colSet : Fin k → Finset (Fin m) := fun i =>
    (Classical.choose (hpiece i).1).image Prod.snd
  have hcolSet_eq : ∀ (i : Fin k) (X : Finset (Fin b × Fin m)),
      X ∈ F i → X.image Prod.snd = colSet i := by
    intro i X hX
    exact ((hpiece i).2.2 X hX _ (Classical.choose_spec (hpiece i).1)).1
  have hcolSet_card : ∀ i : Fin k, (colSet i).card = b := by
    intro i
    have hX0 := Classical.choose_spec (hpiece i).1
    rcases (hpiece i).2.1 _ hX0 with ⟨f, hf⟩
    have heq : Classical.choose (hpiece i).1 = graphEmb f := by
      ext ⟨r, c⟩; rw [hf, hmem_graphEmb]
    dsimp [colSet]
    rw [heq, himg_graphEmb, Finset.card_image_of_injective _ f.injective]
    simp
  let pieceOfT : Finset (Fin m) → Finset (Fin k) :=
    fun T => Finset.univ.filter (fun i : Fin k => colSet i = T)
  have hpieceOfT_sum :
      ∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin m)), (pieceOfT T).card = k := by
    have hmap : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        colSet i ∈ Finset.powersetCard b (Finset.univ : Finset (Fin m)) := by
      intro i _
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcolSet_card i⟩
    have := Finset.card_eq_sum_card_fiberwise (f := colSet)
      (s := Finset.univ) (t := Finset.powersetCard b (Finset.univ : Finset (Fin m))) hmap
    simpa [pieceOfT] using this.symm
  have hcost_le_pieceOfT : ∀ (f : Fin b → Fin m) (hf : Function.Injective f),
      costOf b (fun r => colType (f r)) ≤ (pieceOfT (Finset.univ.image f)).card := by
    intro f hf
    let T := Finset.univ.image f
    let IT := pieceOfT T
    let eI : Fin IT.card ≃ IT := (Fintype.equivFinOfCardEq (Fintype.card_coe IT)).symm
    let pull : Finset (Fin b × Fin m) → Finset (Fin b × Fin b) :=
      fun X => Finset.univ.filter (fun p : Fin b × Fin b => (p.1, f p.2) ∈ X)
    let F' : Fin IT.card → Finset (Finset (Fin b × Fin b)) :=
      fun idx => (F (eI idx).1).image pull
    apply costOf_le_of_valid (F := F')
    have hpull_emb : ∀ (g : Fin b ↪ Fin m), Finset.univ.image g = T →
        ∃ σ : Equiv.Perm (Fin b), (∀ r, f (σ r) = g r) ∧ pull (graphEmb g) = graphOf σ := by
      intro g hg
      have hex : ∀ r : Fin b, ∃ s : Fin b, f s = g r := by
        intro r
        have : g r ∈ T := by rw [← hg]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        rcases Finset.mem_image.mp this with ⟨s, _, hs⟩
        exact ⟨s, hs⟩
      let σfun : Fin b → Fin b := fun r => Classical.choose (hex r)
      have hσfun : ∀ r, f (σfun r) = g r := fun r => Classical.choose_spec (hex r)
      have hσinj : Function.Injective σfun := by
        intro r1 r2 heq
        apply g.injective
        rw [← hσfun r1, ← hσfun r2, heq]
      let σ : Equiv.Perm (Fin b) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσinj)
      refine ⟨σ, hσfun, ?_⟩
      ext ⟨r, s⟩
      simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, hmem_graphEmb, mem_graphOf]
      change g r = f s ↔ σfun r = s
      rw [← hσfun r]
      exact ⟨fun h => hf h, fun h => congrArg f h⟩
    refine ⟨?_, ?_⟩
    · intro Y ⟨σ, hσ⟩
      have hYeq := eq_graphOf_of_legal hσ
      let g : Fin b ↪ Fin m := ⟨fun r => f (σ r), hf.comp σ.injective⟩
      have hg_img : Finset.univ.image g = T := by
        ext j
        simp only [T, g, Finset.mem_image, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨r, hr⟩ => ⟨σ r, hr⟩, fun ⟨s, hs⟩ => ⟨σ.symm s, by simp [hs]⟩⟩
      rcases hcov (graphEmb g) ⟨g, hmem_graphEmb g⟩ with ⟨i0, hi0_mem, hi0_uniq⟩
      have hi0_IT : i0 ∈ IT := by
        simp only [IT, pieceOfT, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hcolSet_eq i0 (graphEmb g) hi0_mem, himg_graphEmb, hg_img]
      have hpull_eq : pull (graphEmb g) = Y := by
        rw [hYeq]
        ext ⟨r, s⟩
        simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, hmem_graphEmb, mem_graphOf,
          g, Function.Embedding.coeFn_mk]
        exact ⟨fun h => hf h, fun h => congrArg f h⟩
      refine ⟨eI.symm ⟨i0, hi0_IT⟩, ?_, ?_⟩
      · simp only [F', Equiv.apply_symm_apply, Finset.mem_image]
        exact ⟨graphEmb g, hi0_mem, hpull_eq⟩
      · intro idx hYidx
        rcases Finset.mem_image.mp hYidx with ⟨X, hX, hpullX⟩
        rcases (hpiece (eI idx).1).2.1 X hX with ⟨g', hg'⟩
        have hXeq : X = graphEmb g' := by ext ⟨r, c⟩; rw [hg', hmem_graphEmb]
        have hg'eq : g' = g := by
          apply Function.Embedding.ext
          intro r
          have hmem : (r, σ r) ∈ pull X := by rw [hpullX, hYeq, mem_graphOf]
          simp only [pull, Finset.mem_filter, Finset.mem_univ, true_and, hXeq, hmem_graphEmb] at hmem
          exact hmem
        have hXg : X = graphEmb g := by rw [hXeq, hg'eq]
        have hi_eq : (eI idx).1 = i0 := hi0_uniq (eI idx).1 (hXg ▸ hX)
        exact eI.eq_symm_apply.mpr (Subtype.ext hi_eq)
    · intro idx
      refine ⟨?_, ?_, ?_⟩
      · rcases (hpiece (eI idx).1).1 with ⟨X0, hX0⟩
        exact ⟨pull X0, Finset.mem_image.mpr ⟨X0, hX0, rfl⟩⟩
      · intro Y hY
        rcases Finset.mem_image.mp hY with ⟨X, hX, rfl⟩
        rcases (hpiece (eI idx).1).2.1 X hX with ⟨g, hg⟩
        have hXeq : X = graphEmb g := by ext ⟨r, c⟩; rw [hg, hmem_graphEmb]
        have hg_img : Finset.univ.image g = T := by
          rw [← himg_graphEmb, ← hXeq, hcolSet_eq (eI idx).1 X hX]
          exact (Finset.mem_filter.mp (eI idx).2).2
        rcases hpull_emb g hg_img with ⟨σ, _, hpull_g⟩
        rw [hXeq, hpull_g]
        exact graphOf_legal σ
      · intro Y1 hY1 Y2 hY2
        rcases Finset.mem_image.mp hY1 with ⟨X1, hX1, rfl⟩
        rcases Finset.mem_image.mp hY2 with ⟨X2, hX2, rfl⟩
        have hcl := (hpiece (eI idx).1).2.2 X1 hX1 X2 hX2
        constructor
        · refine Finset.mem_image.mpr ⟨joinP P X1 X2, hcl.2.1, ?_⟩
          ext ⟨r, s⟩
          by_cases hP : (r, f s) ∈ P <;> simp [pull, joinP, boardP, colType, hP]
        · refine Finset.mem_image.mpr ⟨meetP P X1 X2, hcl.2.2, ?_⟩
          ext ⟨r, s⟩
          by_cases hP : (r, f s) ∈ P <;> simp [pull, meetP, boardP, colType, hP]
  have hchoose_le : Nat.choose m b ≤ k := by
    rw [← hpieceOfT_sum]
    calc Nat.choose m b
        = (Finset.powersetCard b (Finset.univ : Finset (Fin m))).card := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      _ = ∑ _T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin m)), 1 := by simp
      _ ≤ ∑ T ∈ Finset.powersetCard b (Finset.univ : Finset (Fin m)), (pieceOfT T).card := by
            refine Finset.sum_le_sum ?_
            intro T hT
            have hTcard : T.card = b := (Finset.mem_powersetCard.mp hT).2
            let eT : Fin b ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
            let g : Fin b ↪ Fin m := ⟨fun r => (eT r).1, fun r1 r2 h => eT.injective (Subtype.ext h)⟩
            have hg_apply : ∀ r : Fin b, g r = (eT r).1 := fun _ => rfl
            rcases hcov (graphEmb g) ⟨g, hmem_graphEmb g⟩ with ⟨i0, hi0, _⟩
            have hi0_mem : i0 ∈ pieceOfT T := by
              simp only [pieceOfT, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hcolSet_eq i0 (graphEmb g) hi0, himg_graphEmb]
              ext j
              simp only [Finset.mem_image, Finset.mem_univ, true_and, hg_apply]
              exact ⟨fun ⟨r, hr⟩ => hr ▸ (eT r).2, fun hj => ⟨eT.symm ⟨j, hj⟩, by simp⟩⟩
            exact Finset.card_pos.mpr ⟨i0, hi0_mem⟩
  have htot_as_sum : totalOf b w = ∑ f : Fin b → Fin m, costOf b (fun r => colType (f r)) := by
    dsimp [totalOf]
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin b → Fin m)))
      (g := fun f : Fin b → Fin m => (fun r => colType (f r)))
      (f := fun f : Fin b → Fin m => costOf b (fun r => colType (f r)))
    rw [← hfib]
    refine Finset.sum_congr rfl ?_
    intro A _
    have hcongr : ∑ f ∈ Finset.univ.filter (fun f : Fin b → Fin m => (fun r => colType (f r)) = A),
        costOf b (fun r => colType (f r)) =
        (Finset.univ.filter (fun f : Fin b → Fin m => (fun r => colType (f r)) = A)).card *
          costOf b A := by
      have : ∀ f ∈ Finset.univ.filter (fun f : Fin b → Fin m => (fun r => colType (f r)) = A),
          costOf b (fun r => colType (f r)) = costOf b A := by
        intro f hf
        rw [(Finset.mem_filter.mp hf).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [hcongr, mul_comm]
    congr 1
    have hpi : Finset.univ.filter (fun f : Fin b → Fin m => (fun r => colType (f r)) = A) =
        Fintype.piFinset (fun r : Fin b => Finset.univ.filter (fun j : Fin m => colType j = A r)) := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    rw [hpi, Fintype.card_piFinset]
  let InjSet : Finset (Fin b → Fin m) := Finset.univ.filter Function.Injective
  let NonInjSet : Finset (Fin b → Fin m) := Finset.univ.filter (fun f => ¬ Function.Injective f)
  have hInj_card : InjSet.card = m.descFactorial b := by
    have h1 : InjSet.card = Fintype.card (Fin b ↪ Fin m) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro f1 _ f2 _ h
        exact congrArg DFunLike.coe h
      · intro g _
        exact ⟨g.toFun, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.injective⟩, rfl⟩
    rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hNonInj_card : NonInjSet.card = m ^ b - m.descFactorial b := by
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin b → Fin m))) Function.Injective
    have huniv : (Finset.univ : Finset (Fin b → Fin m)).card = m ^ b := by
      simp [Fintype.card_fun]
    rw [huniv] at hsum
    change InjSet.card + NonInjSet.card = m ^ b at hsum
    omega
  have hInj_sum : ∑ f ∈ InjSet, costOf b (fun r => colType (f r)) ≤ b.factorial * k := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := InjSet)
      (t := Finset.powersetCard b (Finset.univ : Finset (Fin m)))
      (g := fun f : Fin b → Fin m => Finset.univ.image f)
      (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2]; simp⟩)
      (fun f => costOf b (fun r => colType (f r)))
    rw [← hfib, ← hpieceOfT_sum, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro T hT
    have hTcard : T.card = b := (Finset.mem_powersetCard.mp hT).2
    have hfib_card : (InjSet.filter (fun f => Finset.univ.image f = T)).card = b.factorial := by
      let eT : Fin b ≃ T := (Fintype.equivFinOfCardEq (by simpa using hTcard)).symm
      have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin b))).card = b.factorial := by
        simp [Fintype.card_perm]
      rw [← hcard_perm]
      symm
      refine Finset.card_bij (fun σ _ => fun r => (eT (σ r)).1) ?_ ?_ ?_
      · intro σ _
        simp only [InjSet, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun r1 r2 h => σ.injective (eT.injective (Subtype.ext h)), ?_⟩
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, hr⟩ => hr ▸ (eT (σ r)).2,
          fun hj => ⟨σ.symm (eT.symm ⟨j, hj⟩), by simp⟩⟩
      · intro σ1 _ σ2 _ heq
        apply Equiv.ext
        intro r
        exact eT.injective (Subtype.ext (congrFun heq r))
      · intro f hf
        simp only [InjSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hfT : ∀ r, f r ∈ T := fun r => by
          rw [← hf.2]; exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩
        let g : Fin b → Fin b := fun r => eT.symm ⟨f r, hfT r⟩
        have hginj : Function.Injective g := by
          intro r1 r2 h
          have h1 := congrArg (fun x => (eT x).1) h
          simp only [g, Equiv.apply_symm_apply] at h1
          exact hf.1 h1
        refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _, ?_⟩
        funext r
        change (eT (g r)).1 = f r
        simp [g]
    calc ∑ f ∈ InjSet.filter (fun f => Finset.univ.image f = T),
            costOf b (fun r => colType (f r))
        ≤ ∑ _f ∈ InjSet.filter (fun f => Finset.univ.image f = T), (pieceOfT T).card := by
            refine Finset.sum_le_sum ?_
            intro f hf
            have hf1 := Finset.mem_filter.mp hf
            rw [← hf1.2]
            exact hcost_le_pieceOfT f (Finset.mem_filter.mp hf1.1).2
      _ = b.factorial * (pieceOfT T).card := by
            rw [Finset.sum_const, hfib_card, smul_eq_mul]
  have hNonInj_sum : ∑ f ∈ NonInjSet, costOf b (fun r => colType (f r)) ≤
      b.factorial * (m ^ b - m.descFactorial b) := by
    calc ∑ f ∈ NonInjSet, costOf b (fun r => colType (f r))
        ≤ ∑ _f ∈ NonInjSet, b.factorial :=
            Finset.sum_le_sum (fun f _ => costOf_le_factorial b _)
      _ = b.factorial * (m ^ b - m.descFactorial b) := by
            rw [Finset.sum_const, hNonInj_card, smul_eq_mul, mul_comm]
  have htot_le : totalOf b w ≤ b.factorial * k + b.factorial * (m ^ b - m.descFactorial b) := by
    rw [htot_as_sum]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin b → Fin m))
      Function.Injective (fun f => costOf b (fun r => colType (f r)))
    rw [← hsplit]
    exact Nat.add_le_add hInj_sum hNonInj_sum
  exact ⟨hw_sum, hchoose_le, htot_le⟩

private lemma descFactorial_gap_le {b m : Nat} (hb1 : 1 ≤ b) (hb5 : b ≤ 5) (hm : 31 ≤ m) :
    ((m ^ b - m.descFactorial b : Nat) : ℝ) ≤ 10 * (m : ℝ) ^ (b - 1) := by
  have hdesc_le_pow : m.descFactorial b ≤ m ^ b := Nat.descFactorial_le_pow m b
  rw [Nat.cast_sub hdesc_le_pow]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm31 : (31 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsub1 : ((m - 1 : Nat) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
  have hsub2 : ((m - 2 : Nat) : ℝ) = (m : ℝ) - 2 := Nat.cast_sub (by omega)
  have hsub3 : ((m - 3 : Nat) : ℝ) = (m : ℝ) - 3 := Nat.cast_sub (by omega)
  have hsub4 : ((m - 4 : Nat) : ℝ) = (m : ℝ) - 4 := Nat.cast_sub (by omega)
  interval_cases b
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_pow, Nat.cast_mul, hsub1]
    have hdiff : (10 : ℝ) * (m : ℝ) ^ (2 - 1) - ((m : ℝ) ^ 2 - ((m : ℝ) - 1) * (m : ℝ)) =
        9 * (m : ℝ) := by ring
    linarith only [hdiff, show (0 : ℝ) ≤ 9 * (m : ℝ) by positivity]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_pow, Nat.cast_mul, hsub1, hsub2]
    have hdiff : (10 : ℝ) * (m : ℝ) ^ (3 - 1) -
        ((m : ℝ) ^ 3 - ((m : ℝ) - 2) * (((m : ℝ) - 1) * (m : ℝ))) =
        7 * (m : ℝ) ^ 2 + 2 * (m : ℝ) := by ring
    linarith only [hdiff, show (0 : ℝ) ≤ 7 * (m : ℝ) ^ 2 + 2 * (m : ℝ) by positivity]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_pow, Nat.cast_mul, hsub1, hsub2, hsub3]
    have hm1_nn : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith only [hm31]
    have hdiff : (10 : ℝ) * (m : ℝ) ^ (4 - 1) -
        ((m : ℝ) ^ 4 - ((m : ℝ) - 3) * (((m : ℝ) - 2) * (((m : ℝ) - 1) * (m : ℝ)))) =
        4 * (m : ℝ) ^ 3 + 11 * (m : ℝ) * ((m : ℝ) - 1) + 5 * (m : ℝ) := by ring
    linarith only [hdiff,
      show (0 : ℝ) ≤ 4 * (m : ℝ) ^ 3 + 11 * (m : ℝ) * ((m : ℝ) - 1) + 5 * (m : ℝ) by positivity]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.cast_pow, Nat.cast_mul, hsub1, hsub2, hsub3, hsub4]
    have hm2_nn : (0 : ℝ) ≤ (m : ℝ) - 2 := by linarith only [hm31]
    have hdiff : (10 : ℝ) * (m : ℝ) ^ (5 - 1) -
        ((m : ℝ) ^ 5 -
          ((m : ℝ) - 4) * (((m : ℝ) - 3) * (((m : ℝ) - 2) * (((m : ℝ) - 1) * (m : ℝ))))) =
        35 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) + 20 * (m : ℝ) ^ 2 + 24 * (m : ℝ) := by ring
    linarith only [hdiff,
      show (0 : ℝ) ≤ 35 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) + 20 * (m : ℝ) ^ 2 + 24 * (m : ℝ) by
        positivity]

private lemma factorial_le_120 {b : Nat} (hb5 : b ≤ 5) : b.factorial ≤ 120 := by
  interval_cases b <;> decide

private lemma step_ratio_alg {m X k D P1 P2 : ℝ}
    (hm31 : 31 ≤ m) (hX : 0 ≤ X) (hP1 : 0 < P1) (hP2 : 0 < P2)
    (hratio : (1 + 3000 / m) * P2 ≤ P1)
    (hk : X ≤ k + D) (hD : D ≤ 30 / m * X) :
    X * P2 ≤ P1 * k := by
  have hm_pos : 0 < m := by linarith
  have hm3000_pos : 0 < m + 3000 := by linarith
  have hA : P2 * (m + 3000) ≤ P1 * m := by
    have h1 := mul_le_mul_of_nonneg_right hratio hm_pos.le
    have h2 : (1 + 3000 / m) * P2 * m = P2 * (m + 3000) := by field_simp [hm_pos.ne']
    linarith only [h1, h2]
  have hnum : m * m ≤ (m - 30) * (m + 3000) := by nlinarith only [hm31]
  have hmul1 : P2 * (m + 3000) * m ≤ P1 * (m * m) := by
    have := mul_le_mul_of_nonneg_right hA hm_pos.le
    rw [mul_assoc P1] at this
    exact this
  have hmul2 : P1 * (m * m) ≤ P1 * ((m - 30) * (m + 3000)) :=
    mul_le_mul_of_nonneg_left hnum hP1.le
  have hmul3 : P2 * m * (m + 3000) ≤ (P1 * (m - 30)) * (m + 3000) := by
    linarith only [hmul1, hmul2]
  have hcancel : P2 * m ≤ P1 * (m - 30) := le_of_mul_le_mul_right hmul3 hm3000_pos
  have hB : P2 ≤ (1 - 30 / m) * P1 := by
    have h1 : (1 - 30 / m) * P1 * m = P1 * (m - 30) := by field_simp [hm_pos.ne']
    exact le_of_mul_le_mul_right (by linarith only [hcancel, h1]) hm_pos
  have h30 : 30 / m * P1 ≤ P1 - P2 := by linarith only [hB]
  have h2 : D * P1 ≤ X * (P1 - P2) := by
    calc D * P1 ≤ (30 / m * X) * P1 := mul_le_mul_of_nonneg_right hD hP1.le
      _ = X * (30 / m * P1) := by ring
      _ ≤ X * (P1 - P2) := mul_le_mul_of_nonneg_left h30 hX
  have h3 : X * P1 ≤ (k + D) * P1 := mul_le_mul_of_nonneg_right hk hP1.le
  linarith only [h2, h3]

private lemma step_ratio_bound (D : Nat) (hD : 3000 ≤ D)
    {b m k : Nat} (hb1 : 1 ≤ b) (hb5 : b ≤ 5) (hbm : b ≤ m)
    (hchoose : Nat.choose m b ≤ k)
    (hcoll : (b.factorial : ℝ) * (m : ℝ) ^ b * (Real.sqrt 3 / 2) ^ b * (1 + eps0) ^ (b % 2) ≤
      (b.factorial : ℝ) * (k : ℝ) + (b.factorial : ℝ) * ((m ^ b - m.descFactorial b : Nat) : ℝ)) :
    (m.descFactorial b : ℝ) * (Real.sqrt 3 / 2) ^ b * (1 + eps0) ^ (b % 2) *
      ((m - b + 1 : Nat) : ℝ) ^ D ≤
      ((m + 1 : Nat) : ℝ) ^ D * (k : ℝ) := by
  let a : ℝ := Real.sqrt 3 / 2
  have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  have ha_le1 : a ≤ 1 := by
    have : Real.sqrt 3 ≤ 2 := by
      calc Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := by norm_num
    dsimp [a]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmb_pos : (0 : ℝ) < ((m - b + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
  have heps_le : eps0 ≤ 1 / 100 := min_le_left _ _
  have h1eps_pos : 0 < (1 + eps0) ^ (b % 2) := pow_pos (by linarith [eps0_pos]) _
  have h1eps_le2 : (1 + eps0) ^ (b % 2) ≤ 2 := by
    have hmod : b % 2 = 0 ∨ b % 2 = 1 := Nat.mod_two_eq_zero_or_one b
    rcases hmod with h0 | h1
    · rw [h0, pow_zero]; norm_num
    · rw [h1, pow_one]; linarith
  have h1eps_ge1 : 1 ≤ (1 + eps0) ^ (b % 2) := one_le_pow₀ (by linarith [eps0_pos])
  have hmb_le_m : ((m - b + 1 : Nat) : ℝ) ≤ (m : ℝ) := by
    have : m - b + 1 ≤ m := by omega
    exact_mod_cast this
  have hm1_cast : ((m + 1 : Nat) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hinv_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := div_nonneg zero_le_one hm_pos.le
  have h1inv_ge1 : (1 : ℝ) ≤ 1 + 1 / (m : ℝ) := by linarith only [hinv_nn]
  have h1inv_m2 : (-2 : ℝ) ≤ 1 / (m : ℝ) := by linarith only [hinv_nn]
  have hmb_pow_pos : 0 < ((m - b + 1 : Nat) : ℝ) ^ D := pow_pos hmb_pos D
  have hm1_pow_pos : 0 < ((m + 1 : Nat) : ℝ) ^ D :=
    pow_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) D
  have hratio_ge : (1 + 1 / (m : ℝ)) ^ D * ((m - b + 1 : Nat) : ℝ) ^ D ≤
      ((m + 1 : Nat) : ℝ) ^ D := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (by linarith only [hinv_nn]) hmb_pos.le) ?_ D
    rw [hm1_cast]
    have h1 : (1 + 1 / (m : ℝ)) * (m : ℝ) = (m : ℝ) + 1 := by field_simp [hm_pos.ne']
    calc (1 + 1 / (m : ℝ)) * ((m - b + 1 : Nat) : ℝ)
        ≤ (1 + 1 / (m : ℝ)) * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hmb_le_m (by linarith only [hinv_nn])
      _ = (m : ℝ) + 1 := h1
  by_cases hm30 : m ≤ 30
  · have hbern : (2 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ m := by
      have h := one_add_mul_le_pow h1inv_m2 m
      have hmul : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
      linarith only [h, hmul]
    have h256 : (256 : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ D := by
      have h8m : 8 * m ≤ D := by omega
      calc (256 : ℝ) = (2 : ℝ) ^ 8 := by norm_num
        _ ≤ ((1 + 1 / (m : ℝ)) ^ m) ^ 8 := pow_le_pow_left₀ (by norm_num) hbern 8
        _ = (1 + 1 / (m : ℝ)) ^ (8 * m) := by rw [← pow_mul, mul_comm m 8]
        _ ≤ (1 + 1 / (m : ℝ)) ^ D := pow_le_pow_right₀ h1inv_ge1 h8m
    have hbfac_le : (b.factorial : ℝ) ≤ 120 := by exact_mod_cast factorial_le_120 hb5
    have hdesc : (m.descFactorial b : ℝ) = (b.factorial : ℝ) * (Nat.choose m b : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m b
    have hchoose_r : (Nat.choose m b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hchoose
    have hab_le1 : a ^ b ≤ 1 := pow_le_one₀ ha_pos.le ha_le1
    have hprod_le256 : (b.factorial : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) ≤ 256 := by
      have h1 : (b.factorial : ℝ) * a ^ b ≤ (b.factorial : ℝ) :=
        mul_le_of_le_one_right (Nat.cast_nonneg _) hab_le1
      have h2 : (b.factorial : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) ≤ (b.factorial : ℝ) * 2 :=
        mul_le_mul h1 h1eps_le2 h1eps_pos.le (Nat.cast_nonneg _)
      linarith only [h2, hbfac_le]
    have h256P : 256 * ((m - b + 1 : Nat) : ℝ) ^ D ≤ ((m + 1 : Nat) : ℝ) ^ D :=
      le_trans (mul_le_mul_of_nonneg_right h256 hmb_pow_pos.le) hratio_ge
    rw [hdesc]
    have hrearr : (b.factorial : ℝ) * (Nat.choose m b : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) *
        ((m - b + 1 : Nat) : ℝ) ^ D =
        ((b.factorial : ℝ) * a ^ b * (1 + eps0) ^ (b % 2)) *
          ((m - b + 1 : Nat) : ℝ) ^ D * (Nat.choose m b : ℝ) := by ring
    rw [hrearr]
    have h1 : ((b.factorial : ℝ) * a ^ b * (1 + eps0) ^ (b % 2)) *
        ((m - b + 1 : Nat) : ℝ) ^ D ≤ ((m + 1 : Nat) : ℝ) ^ D :=
      le_trans (mul_le_mul_of_nonneg_right hprod_le256 hmb_pow_pos.le) h256P
    exact mul_le_mul h1 hchoose_r (Nat.cast_nonneg _) hm1_pow_pos.le
  · push Not at hm30
    have hbfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
    have hk_ge : (m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2) ≤
        (k : ℝ) + ((m ^ b - m.descFactorial b : Nat) : ℝ) := by
      have h1 : (b.factorial : ℝ) * ((m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2)) ≤
          (b.factorial : ℝ) * ((k : ℝ) + ((m ^ b - m.descFactorial b : Nat) : ℝ)) := by
        linarith only [hcoll]
      exact le_of_mul_le_mul_left h1 hbfac_pos
    have hdesc_le_pow : m.descFactorial b ≤ m ^ b := Nat.descFactorial_le_pow m b
    have hm31 : (31 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm30
    have hdiff_le : ((m ^ b - m.descFactorial b : Nat) : ℝ) ≤ 10 * (m : ℝ) ^ (b - 1) :=
      descFactorial_gap_le hb1 hb5 hm30
    have ha5_ge : (1 : ℝ) / 3 ≤ a ^ b := by
      have ha_sq : a ^ 2 = 3 / 4 := by
        dsimp [a]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have ha_ge : (4 : ℝ) / 5 ≤ a := by
        have hsq : (8 : ℝ) / 5 ≤ Real.sqrt 3 := by
          calc (8 : ℝ) / 5 = Real.sqrt ((8 / 5) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
            _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt (by norm_num)
        dsimp [a]; linarith only [hsq]
      have h1 : a ^ 5 ≤ a ^ b := pow_le_pow_of_le_one ha_pos.le ha_le1 hb5
      have h5 : (1 : ℝ) / 3 ≤ a ^ 5 := by
        have : a ^ 5 = (a ^ 2) ^ 2 * a := by ring
        rw [this, ha_sq]
        nlinarith only [ha_ge]
      exact le_trans h5 h1
    have hbern : 1 + 3000 / (m : ℝ) ≤ (1 + 1 / (m : ℝ)) ^ D := by
      have h := one_add_mul_le_pow h1inv_m2 D
      have hD_r : (3000 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have h3000 : (3000 : ℝ) * (1 / (m : ℝ)) ≤ (D : ℝ) * (1 / (m : ℝ)) :=
        mul_le_mul_of_nonneg_right hD_r hinv_nn
      have hmul : (3000 : ℝ) * (1 / (m : ℝ)) = 3000 / (m : ℝ) := by ring
      linarith only [h, h3000, hmul]
    have hratio_bern : (1 + 3000 / (m : ℝ)) * ((m - b + 1 : Nat) : ℝ) ^ D ≤
        ((m + 1 : Nat) : ℝ) ^ D :=
      le_trans (mul_le_mul_of_nonneg_right hbern hmb_pow_pos.le) hratio_ge
    have hpow_split : (m : ℝ) ^ b = (m : ℝ) * (m : ℝ) ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
    have h10_le : ((m ^ b - m.descFactorial b : Nat) : ℝ) ≤
        30 / (m : ℝ) * ((m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2)) := by
      have h1 : 30 / (m : ℝ) * ((m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2)) =
          (30 * a ^ b * (1 + eps0) ^ (b % 2)) * (m : ℝ) ^ (b - 1) := by
        rw [hpow_split]; field_simp [hm_pos.ne']
      rw [h1]
      have hcoef : (10 : ℝ) ≤ 30 * a ^ b * (1 + eps0) ^ (b % 2) := by
        have h1 : (10 : ℝ) ≤ 30 * a ^ b := by linarith only [ha5_ge]
        exact le_trans h1 (le_mul_of_one_le_right (by linarith only [h1]) h1eps_ge1)
      exact le_trans hdiff_le (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hm_pos.le _))
    have hX_nn : 0 ≤ (m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2) :=
      mul_nonneg (mul_nonneg (pow_nonneg hm_pos.le b) (pow_nonneg ha_pos.le b)) h1eps_pos.le
    have hmain_pow : (m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2) *
        ((m - b + 1 : Nat) : ℝ) ^ D ≤ ((m + 1 : Nat) : ℝ) ^ D * (k : ℝ) :=
      step_ratio_alg hm31 hX_nn hm1_pow_pos hmb_pow_pos hratio_bern hk_ge h10_le
    have hdesc_r : (m.descFactorial b : ℝ) ≤ (m : ℝ) ^ b := by exact_mod_cast hdesc_le_pow
    have hmul_left : (m.descFactorial b : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) ≤
        (m : ℝ) ^ b * a ^ b * (1 + eps0) ^ (b % 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdesc_r (pow_nonneg ha_pos.le b)) h1eps_pos.le
    exact le_trans (mul_le_mul_of_nonneg_right hmul_left hmb_pow_pos.le) hmain_pow

private lemma step_from_partition (D : Nat) (hD : 3000 ≤ D)
    {b m k : Nat} (hb1 : 1 ≤ b) (hb5 : b ≤ 5) (hbm : b ≤ m)
    (P : Finset (Fin b × Fin m)) (F : Fin k → Finset (Finset (Fin b × Fin m)))
    (hcov : ∀ X : Finset (Fin b × Fin m),
      (∃ f : Fin b ↪ Fin m, ∀ i j, (i, j) ∈ X ↔ f i = j) → ∃! i : Fin k, X ∈ F i)
    (hpiece : ∀ i : Fin k, (F i).Nonempty ∧
      (∀ X ∈ F i, ∃ f : Fin b ↪ Fin m, ∀ r c, (r, c) ∈ X ↔ f r = c) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
        joinP P X Y ∈ F i ∧ meetP P X Y ∈ F i) :
    (m.descFactorial b : ℝ) * (Real.sqrt 3 / 2) ^ b * (1 + eps0) ^ (b % 2) *
      ((m - b + 1 : Nat) : ℝ) ^ D ≤
      ((m + 1 : Nat) : ℝ) ^ D * (k : ℝ) := by
  rcases inj_partition_bounds hb1 hbm P F hcov hpiece with ⟨hw_sum, hchoose, htot_le⟩
  let colType : Fin m → Finset (Fin b) :=
    fun j => Finset.univ.filter (fun i : Fin b => (i, j) ∈ P)
  let w : Finset (Fin b) → Nat :=
    fun S => (Finset.univ.filter (fun j : Fin m => colType j = S)).card
  have hw_eq : Finset.univ.sum w = m := hw_sum
  have hMpos : 0 < Finset.univ.sum w := by rw [hw_eq]; omega
  have hblk := block_lower_bound b (by omega) hb5 w hMpos
  rw [hw_eq] at hblk
  have htot_le_r : (totalOf b w : ℝ) ≤
      (b.factorial : ℝ) * (k : ℝ) +
        (b.factorial : ℝ) * ((m ^ b - m.descFactorial b : Nat) : ℝ) := by
    exact_mod_cast htot_le
  exact step_ratio_bound D hD hb1 hb5 hbm hchoose (le_trans hblk htot_le_r)

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let cost := fun (b : Nat) (A : Fin b → Finset (Fin b)) =>
      let Cell := Fin b × Fin b
      let P := Finset.univ.filter (fun e : Cell => e.1 ∈ A e.2)
      let legal := fun (X : Finset Cell) =>
        ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i,j) ∈ X ↔ σ i = j
      sInf {k : Nat | ∃ F : Fin k → Finset (Finset Cell),
        (∀ X, legal X → ∃! i, X ∈ F i) ∧
        ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
          ∀ X ∈ F i, ∀ Y ∈ F i,
            (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
            (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i}
    let total := fun (b : Nat) (w : Finset (Fin b) → Nat) =>
      Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
        cost b A * Finset.univ.prod (fun j => w (A j)))
      let step := fun (prev : Nat → Nat → Nat → Prop) (m h r : Nat) =>
        (m=0 ∧ h=0 ∧ r=1) ∨
        ∃ b : Nat, 1 ≤ b ∧ b ≤ 5 ∧ b ≤ m ∧
          let Cell := Fin b × Fin m
          let legal := fun (X : Finset Cell) =>
            ∃ f : Fin b ↪ Fin m, ∀ i j, (i,j) ∈ X ↔ f i = j
          ∃ (P : Finset Cell) (k : Nat) (F : Fin k → Finset (Finset Cell))
            (leaves : Fin k → Nat),
            (∀ X, legal X → ∃! i, X ∈ F i) ∧
            (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
              ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
                (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
                (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i) ∧
            (∀ i, prev (m-b) (h - b % 2) (leaves i)) ∧ r = Finset.univ.sum leaves
      let tree := fun H : Nat =>
        Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
          (fun m h r => m=0 ∧ h=0 ∧ r=1) (fun _ prev => step prev) H
      let a : ℝ := Real.sqrt 3 / 2
      ∃ ε : ℝ, 0 < ε ∧
        (∀ b : Nat, 0 < b → b ≤ 5 → ∀ w : Finset (Fin b) → Nat,
          let M := Finset.univ.sum w
          0 < M → (b.factorial : ℝ) * (M : ℝ)^b * a^b * (1+ε)^(b % 2)
            ≤ (total b w : ℝ)) ∧
        ∀ n H h r : Nat, tree H n h r →
          (n.factorial : ℝ) * a^n * (1+ε)^h ≤ ((n+1 : Nat) : ℝ)^3000 * r := by
  intro cost total step tree a
  have hcost_eq : ∀ (b : Nat) (A : Fin b → Finset (Fin b)), cost b A = costOf b A := by
    intro b A
    dsimp only [cost, costOf, isValidPart, isPiece, boardP, legalOf]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    refine exists_congr (fun F => and_congr Iff.rfl (forall_congr' (fun i =>
      and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' (fun X => imp_congr Iff.rfl
        (forall_congr' (fun Y => imp_congr Iff.rfl ?_))))))))
    refine and_congr ?_ ?_
    · refine iff_of_eq (congrArg (· ∈ F i) ?_)
      ext e
      simp [joinP]
    · refine iff_of_eq (congrArg (· ∈ F i) ?_)
      ext e
      simp [meetP]
  have htot_eq : ∀ (b : Nat) (w : Finset (Fin b) → Nat), total b w = totalOf b w := by
    intro b w
    dsimp only [total, totalOf]
    refine Finset.sum_congr (by ext A; simp) (fun A _ => by rw [hcost_eq b A])
  refine ⟨eps0, eps0_pos, ?_, ?_⟩
  · intro b hb0 hb5 w M hM
    rw [htot_eq b w]
    exact block_lower_bound b hb0 hb5 w hM
  · suffices hgen : ∀ D : Nat, 3000 ≤ D → ∀ n H h r : Nat, tree H n h r →
        (n.factorial : ℝ) * a ^ n * (1 + eps0) ^ h ≤ ((n + 1 : Nat) : ℝ) ^ D * r by
      exact hgen 3000 (le_refl 3000)
    intro D hD n H
    induction H generalizing n with
    | zero =>
        intro h r ht
        rcases ht with ⟨rfl, rfl, rfl⟩
        simp
    | succ H ih =>
        intro h r ht
        rcases ht with ⟨rfl, rfl, rfl⟩ | ⟨b, hb1, hb5, hbn, P, k, F, leaves, hcov, hpiece, hprev, hr⟩
        · simp
        · have hpiece' : ∀ i : Fin k, (F i).Nonempty ∧
              (∀ X ∈ F i, ∃ f : Fin b ↪ Fin n, ∀ r c, (r, c) ∈ X ↔ f r = c) ∧
              ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
                joinP P X Y ∈ F i ∧ meetP P X Y ∈ F i := by
            intro i
            refine ⟨(hpiece i).1, (hpiece i).2.1, ?_⟩
            intro X hX Y hY
            have hcl := (hpiece i).2.2 X hX Y hY
            refine ⟨?_, ?_, ?_⟩
            · ext j
              have hmem := congrArg (j ∈ ·) hcl.1
              simpa using hmem
            · exact (iff_of_eq (congrArg (· ∈ F i) (by ext e; simp [joinP]))).mpr hcl.2.1
            · exact (iff_of_eq (congrArg (· ∈ F i) (by ext e; simp [meetP]))).mpr hcl.2.2
          have hratio := step_from_partition D hD hb1 hb5 hbn P F hcov hpiece'
          have hih_sum : (k : ℝ) * (((n - b).factorial : ℝ) * a ^ (n - b) *
              (1 + eps0) ^ (h - b % 2)) ≤ ((n - b + 1 : Nat) : ℝ) ^ D * (r : ℝ) := by
            have hle_each : ∀ i : Fin k,
                ((n - b).factorial : ℝ) * a ^ (n - b) * (1 + eps0) ^ (h - b % 2) ≤
                ((n - b + 1 : Nat) : ℝ) ^ D * (leaves i : ℝ) :=
              fun i => ih (n - b) (h - b % 2) (leaves i) (hprev i)
            have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
              (fun i _ => hle_each i)
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.mul_sum] at hsum
            have hrcast : ∑ i : Fin k, (leaves i : ℝ) = (r : ℝ) := by
              rw [hr]; push_cast; rfl
            rw [hrcast] at hsum
            exact hsum
          have ha_pos : 0 < a := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
          have htail_nn : 0 ≤ ((n - b).factorial : ℝ) * a ^ (n - b) * (1 + eps0) ^ (h - b % 2) := by
            have := eps0_pos.le
            positivity
          have hfac : (n.factorial : ℝ) = ((n - b).factorial : ℝ) * (n.descFactorial b : ℝ) := by
            exact_mod_cast (Nat.factorial_mul_descFactorial hbn).symm
          have ha_pow : a ^ n = a ^ (n - b) * a ^ b := by
            rw [← pow_add, Nat.sub_add_cancel hbn]
          have heps_pow : (1 + eps0) ^ h ≤ (1 + eps0) ^ (h - b % 2) * (1 + eps0) ^ (b % 2) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by linarith [eps0_pos]) (by omega)
          have hmb_pow_pos : 0 < ((n - b + 1 : Nat) : ℝ) ^ D :=
            pow_pos (Nat.cast_pos.mpr (by omega)) D
          have hm1_pow_pos : 0 < ((n + 1 : Nat) : ℝ) ^ D :=
            pow_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) D
          have hmul : (n.factorial : ℝ) * a ^ n * (1 + eps0) ^ h *
              ((n - b + 1 : Nat) : ℝ) ^ D ≤
              ((n + 1 : Nat) : ℝ) ^ D * (r : ℝ) * ((n - b + 1 : Nat) : ℝ) ^ D := by
            have hstep_comb : ∀ P1 P2 : ℝ, 0 ≤ P1 → 0 ≤ P2 →
                (n.descFactorial b : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) * P2 ≤ P1 * (k : ℝ) →
                (k : ℝ) * (((n - b).factorial : ℝ) * a ^ (n - b) * (1 + eps0) ^ (h - b % 2)) ≤
                  P2 * (r : ℝ) →
                (n.factorial : ℝ) * a ^ n * (1 + eps0) ^ h * P2 ≤ P1 * (r : ℝ) * P2 := by
              intro P1 P2 hP1 hP2 hrat hihs
              calc (n.factorial : ℝ) * a ^ n * (1 + eps0) ^ h * P2
                  ≤ (n.factorial : ℝ) * a ^ n *
                      ((1 + eps0) ^ (h - b % 2) * (1 + eps0) ^ (b % 2)) * P2 := by gcongr
                _ = ((n.descFactorial b : ℝ) * a ^ b * (1 + eps0) ^ (b % 2) * P2) *
                      (((n - b).factorial : ℝ) * a ^ (n - b) * (1 + eps0) ^ (h - b % 2)) := by
                    rw [hfac, ha_pow]; ring
                _ ≤ (P1 * (k : ℝ)) *
                      (((n - b).factorial : ℝ) * a ^ (n - b) * (1 + eps0) ^ (h - b % 2)) :=
                    mul_le_mul_of_nonneg_right hrat htail_nn
                _ = P1 * ((k : ℝ) * (((n - b).factorial : ℝ) * a ^ (n - b) *
                      (1 + eps0) ^ (h - b % 2))) := by ring
                _ ≤ P1 * (P2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hihs hP1
                _ = P1 * (r : ℝ) * P2 := by ring
            exact hstep_comb _ _ hm1_pow_pos.le hmb_pow_pos.le hratio hih_sum
          exact le_of_mul_le_mul_right hmul hmb_pow_pos

end PEqualNP.Outside.L_pcx_508_aux

theorem PEqualNP.Outside.L_pcx_508 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let cost := fun (b : Nat) (A : Fin b → Finset (Fin b)) =>
  let Cell := Fin b × Fin b
  let P := Finset.univ.filter (fun e : Cell => e.1 ∈ A e.2)
  let legal := fun (X : Finset Cell) =>
    ∃ σ : Equiv.Perm (Fin b), ∀ i j, (i,j) ∈ X ↔ σ i = j
  sInf {k : Nat | ∃ F : Fin k → Finset (Finset Cell),
    (∀ X, legal X → ∃! i, X ∈ F i) ∧
    ∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
      ∀ X ∈ F i, ∀ Y ∈ F i,
        (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
        (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i}
let total := fun (b : Nat) (w : Finset (Fin b) → Nat) =>
  Finset.univ.sum (fun A : Fin b → Finset (Fin b) =>
    cost b A * Finset.univ.prod (fun j => w (A j)))
  let step := fun (prev : Nat → Nat → Nat → Prop) (m h r : Nat) =>
    (m=0 ∧ h=0 ∧ r=1) ∨
    ∃ b : Nat, 1 ≤ b ∧ b ≤ 5 ∧ b ≤ m ∧
      let Cell := Fin b × Fin m
      let legal := fun (X : Finset Cell) =>
        ∃ f : Fin b ↪ Fin m, ∀ i j, (i,j) ∈ X ↔ f i = j
      ∃ (P : Finset Cell) (k : Nat) (F : Fin k → Finset (Finset Cell))
        (leaves : Fin k → Nat),
        (∀ X, legal X → ∃! i, X ∈ F i) ∧
        (∀ i, (F i).Nonempty ∧ (∀ X ∈ F i, legal X) ∧
          ∀ X ∈ F i, ∀ Y ∈ F i, X.image Prod.snd = Y.image Prod.snd ∧
            (((X ∩ Y) \ P) ∪ ((X ∪ Y) ∩ P)) ∈ F i ∧
            (((X ∪ Y) \ P) ∪ ((X ∩ Y) ∩ P)) ∈ F i) ∧
        (∀ i, prev (m-b) (h - b % 2) (leaves i)) ∧ r = Finset.univ.sum leaves
  let tree := fun H : Nat =>
    Nat.rec (motive := fun _ => Nat → Nat → Nat → Prop)
      (fun m h r => m=0 ∧ h=0 ∧ r=1) (fun _ prev => step prev) H
  let a : ℝ := Real.sqrt 3 / 2
  ∃ ε : ℝ, 0 < ε ∧
    (∀ b : Nat, 0 < b → b ≤ 5 → ∀ w : Finset (Fin b) → Nat,
      let M := Finset.univ.sum w
      0 < M → (b.factorial : ℝ) * (M : ℝ)^b * a^b * (1+ε)^(b % 2)
        ≤ (total b w : ℝ)) ∧
    ∀ n H h r : Nat, tree H n h r →
      (n.factorial : ℝ) * a^n * (1+ε)^h ≤ ((n+1 : Nat) : ℝ)^3000 * r := by
  exact PEqualNP.Outside.L_pcx_508_aux.main
