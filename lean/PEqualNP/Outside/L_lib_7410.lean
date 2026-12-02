import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

namespace PEqualNP.Outside.L_lib_7410

open scoped BigOperators

private def mass {K : ℕ} (v : Fin K → ℚ) : ℚ := ∑ a, |v a|

private lemma mass_nonneg {K : ℕ} (v : Fin K → ℚ) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma eq_zero_of_mass_eq_zero {K : ℕ} {v : Fin K → ℚ}
    (h : mass v = 0) : v = 0 := by
  funext a
  change v a = 0
  have ha : |v a| ≤ mass v :=
    Finset.single_le_sum (fun b _ => abs_nonneg (v b)) (Finset.mem_univ a)
  rw [h] at ha
  exact abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))

private def offDiag {K : ℕ} (G : Matrix (Fin K) (Fin K) ℚ) (a b : Fin K) : ℚ :=
  if a = b then 0 else G a b

private lemma row_split {K : ℕ} (G : Matrix (Fin K) (Fin K) ℚ)
    (hdiag : ∀ a, G a a = 1) (v : Fin K → ℚ) (a : Fin K) :
    G.mulVecLin v a = v a + ∑ b, offDiag G a b * v b := by
  change (∑ b, G a b * v b) = _
  calc
    _ = ∑ b, ((if a = b then v b else 0) + offDiag G a b * v b) := by
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a = b
      · subst b
        simp [offDiag, hdiag]
      · simp [offDiag, h]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

private lemma col_split {K : ℕ} (G : Matrix (Fin K) (Fin K) ℚ) (b : Fin K) :
    (∑ a, |offDiag G a b|) = ∑ a ∈ Finset.univ.erase b, |G a b| := by
  have hbb : |offDiag G b b| = 0 := by simp [offDiag]
  rw [← Finset.sum_erase_add Finset.univ (fun a => |offDiag G a b|) (Finset.mem_univ b),
    hbb, add_zero]
  apply Finset.sum_congr rfl
  intro a ha
  rw [offDiag, if_neg (Finset.ne_of_mem_erase ha)]

private lemma mass_bound {K : ℕ} (G : Matrix (Fin K) (Fin K) ℚ)
    (hdiag : ∀ a, G a a = 1) (r : ℚ) (hcol : ∀ b, (∑ a, |offDiag G a b|) ≤ r)
    (v : Fin K → ℚ) : mass v ≤ mass (G.mulVecLin v) + r * mass v := by
  have hrow (a : Fin K) : |v a| ≤ |G.mulVecLin v a| + ∑ b, |offDiag G a b| * |v b| := by
    have h : v a = G.mulVecLin v a - ∑ b, offDiag G a b * v b := by
      rw [row_split G hdiag, add_sub_cancel_right]
    calc
      _ = |G.mulVecLin v a - ∑ b, offDiag G a b * v b| := congrArg abs h
      _ ≤ |G.mulVecLin v a| + |∑ b, offDiag G a b * v b| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (G.mulVecLin v a) (-(∑ b, offDiag G a b * v b))
      _ ≤ _ := by
        apply add_le_add_right
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun b => offDiag G a b * v b) Finset.univ
  unfold mass
  calc
    _ ≤ ∑ a, (|G.mulVecLin v a| + ∑ b, |offDiag G a b| * |v b|) :=
      Finset.sum_le_sum fun a _ => hrow a
    _ = (∑ a, |G.mulVecLin v a|) + ∑ b, (∑ a, |offDiag G a b|) * |v b| := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun a b => |offDiag G a b| * |v b|)]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro b _
      exact mul_le_mul_of_nonneg_right (hcol b) (abs_nonneg (v b))

private lemma solve_small {K : ℕ} (G : Matrix (Fin K) (Fin K) ℚ)
    (hdiag : ∀ a, G a a = 1) (u : Fin K → ℚ) (r : ℚ)
    (hcol : ∀ b, (∑ a, |offDiag G a b|) ≤ r) (hr : mass u + r < 1) :
    ∃ c : Fin K → ℚ, G.mulVecLin c = -u ∧ mass c < 1 := by
  have hr' : 0 < 1 - r := by linarith [mass_nonneg u]
  have hinj : Function.Injective G.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply eq_zero_of_mass_eq_zero
    have h := mass_bound G hdiag r hcol v
    have hz : mass (0 : Fin K → ℚ) = 0 := by simp [mass]
    rw [hv, hz, zero_add] at h
    have hmul : (1 - r) * mass v ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hmul hr') (mass_nonneg v)
  obtain ⟨c, hc⟩ := (LinearMap.surjective_of_injective hinj) (-u)
  refine ⟨c, hc, ?_⟩
  have hn : mass (-u) = mass u := by simp [mass]
  have h := mass_bound G hdiag r hcol c
  rw [hc, hn] at h
  by_contra! hlarge
  have hmul := mul_le_mul_of_nonneg_left hlarge hr'.le
  rw [mul_one] at hmul
  have hsmall : (1 - r) * mass c ≤ mass u := by linarith
  linarith

private lemma positive_balance {M K : ℕ} (X : Fin K → Fin M → ℚ)
    (habs : ∀ a x, |X a x| = 1) (u : Fin K → ℚ) (G : Matrix (Fin K) (Fin K) ℚ)
    (hu : ∀ a, (∑ x, X a x) = (M : ℚ) * u a)
    (hG : ∀ a b, (∑ x, X a x * X b x) = (M : ℚ) * G a b)
    (c : Fin K → ℚ) (hc : G.mulVecLin c = -u) (hsmall : mass c < 1) :
    ∃ p : Fin M → ℚ, (∀ x, 0 < p x) ∧ ∀ a, (∑ x, p x * X a x) = 0 := by
  let p (x : Fin M) := 1 + ∑ b, c b * X b x
  refine ⟨p, ?_, ?_⟩
  · intro x
    have hbound : |∑ b, c b * X b x| ≤ mass c := by
      simpa only [mass, abs_mul, habs, mul_one] using
        Finset.abs_sum_le_sum_abs (fun b => c b * X b x) Finset.univ
    have hlo := (abs_lt.mp (hbound.trans_lt hsmall)).1
    change 0 < 1 + ∑ b, c b * X b x
    linarith
  · intro a
    calc
      _ = ∑ x, (X a x + ∑ b, c b * (X a x * X b x)) := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp only [p]
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = (∑ x, X a x) + ∑ b, c b * (∑ x, X a x * X b x) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun x b => c b * (X a x * X b x))]
      _ = (M : ℚ) * (u a + ∑ b, G a b * c b) := by
        simp only [hu, hG, mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = 0 := by
        have ha := congrFun hc a
        change (∑ b, G a b * c b) = -u a at ha
        rw [ha, add_neg_cancel, mul_zero]

private lemma clear_weights {M : ℕ} (p : Fin M → ℚ) (hp : ∀ x, 0 < p x) :
    ∃ (D : ℚ) (w : Fin M → ℕ), (∀ x, 0 < w x) ∧ ∀ x, (w x : ℚ) = D * p x := by
  let D : ℚ := ∏ y, ((p y).den : ℚ)
  let w (x : Fin M) : ℕ := (p x).num.natAbs * ∏ y ∈ Finset.univ.erase x, (p y).den
  refine ⟨D, w, ?_, ?_⟩
  · intro x
    exact Nat.mul_pos (Int.natAbs_pos.mpr (ne_of_gt (Rat.num_pos.mpr (hp x))))
      (Finset.prod_pos fun y _ => (p y).pos)
  · intro x
    have hnum : ((p x).num.natAbs : ℚ) = ((p x).num : ℚ) := by
      simpa only [Int.cast_natCast] using
        congrArg (fun n : ℤ => (n : ℚ)) (Int.natAbs_of_nonneg (Rat.num_pos.mpr (hp x)).le)
    have hD : D = (∏ y ∈ Finset.univ.erase x, ((p y).den : ℚ)) * ((p x).den : ℚ) :=
      (Finset.prod_erase_mul Finset.univ (fun y => ((p y).den : ℚ)) (Finset.mem_univ x)).symm
    have hfrac : ((p x).num : ℚ) = ((p x).den : ℚ) * p x := by
      rw [mul_comm]
      exact (div_eq_iff (Nat.cast_ne_zero.mpr (p x).den_ne_zero)).mp (p x).num_div_den
    dsimp only [w]
    rw [Nat.cast_mul, Nat.cast_prod, hnum, hD, hfrac]
    ring

private lemma expand_weights {M K : ℕ} (χ : Fin K → Fin M → ℤ) (hM : 0 < M)
    (p : Fin M → ℚ) (hp : ∀ x, 0 < p x)
    (hbal : ∀ a, (∑ x, p x * (χ a x : ℚ)) = 0) :
    ∃ (N : ℕ) (idx : Fin N → Fin M), 0 < N ∧ ∀ a, (∑ m, χ a (idx m)) = 0 := by
  obtain ⟨D, w, hwpos, hw⟩ := clear_weights p hp
  have hz (a : Fin K) : (∑ x, (w x : ℤ) * χ a x) = 0 := by
    have hr : (∑ x, (w x : ℚ) * (χ a x : ℚ)) = 0 := by
      simp only [hw, mul_assoc, ← Finset.mul_sum, hbal a, mul_zero]
    exact_mod_cast hr
  let S := Σ x : Fin M, Fin (w x)
  let e := Fintype.equivFin S
  let x₀ : Fin M := ⟨0, hM⟩
  have hS : Nonempty S := ⟨⟨x₀, ⟨0, hwpos x₀⟩⟩⟩
  refine ⟨Fintype.card S, fun m => (e.symm m).1, Fintype.card_pos_iff.mpr hS, ?_⟩
  intro a
  calc
    _ = ∑ i : S, χ a i.1 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    _ = ∑ x, (w x : ℤ) * χ a x := by
      rw [Fintype.sum_sigma]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 0 := hz a

private def avg {M K : ℕ} (χ : Fin K → Fin M → ℤ) (a : Fin K) : ℚ :=
  (∑ x, (χ a x : ℚ)) / (M : ℚ)

private def gram {M K : ℕ} (χ : Fin K → Fin M → ℤ) : Matrix (Fin K) (Fin K) ℚ :=
  fun a b => (∑ x, (χ a x : ℚ) * (χ b x : ℚ)) / (M : ℚ)

private lemma finish (M K : ℕ) (χ : Fin K → Fin M → ℤ) (hM : 0 < M)
    (hχ : ∀ a x, χ a x = 1 ∨ χ a x = -1)
    (h : ∀ b, mass (avg χ) + (∑ a ∈ Finset.univ.erase b, |gram χ a b|) < 1) :
    ∃ (N : ℕ) (idx : Fin N → Fin M), 0 < N ∧ ∀ a, (∑ m, χ a (idx m)) = 0 := by
  by_cases hk : K = 0
  · subst K
    exact ⟨M, id, hM, fun a => Fin.elim0 a⟩
  let X (a : Fin K) (x : Fin M) : ℚ := χ a x
  let u := avg χ
  let G := gram χ
  have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hdiag (a : Fin K) : G a a = 1 := by
    change (∑ x, X a x * X a x) / (M : ℚ) = 1
    have hs : (∑ x, X a x * X a x) = (M : ℚ) := by
      calc
        _ = ∑ _x : Fin M, (1 : ℚ) := by
          apply Finset.sum_congr rfl
          intro x _
          rcases hχ a x with hx | hx <;> simp [X, hx]
        _ = _ := by simp
    rw [hs, div_self hM']
  have habs (a : Fin K) (x : Fin M) : |X a x| = 1 := by
    rcases hχ a x with hx | hx <;> simp [X, hx]
  have hu (a : Fin K) : (∑ x, X a x) = (M : ℚ) * u a := by
    change _ = (M : ℚ) * ((∑ x, X a x) / (M : ℚ))
    rw [mul_comm (M : ℚ), div_mul_cancel₀ _ hM']
  have hG (a b : Fin K) : (∑ x, X a x * X b x) = (M : ℚ) * G a b := by
    change _ = (M : ℚ) * ((∑ x, X a x * X b x) / (M : ℚ))
    rw [mul_comm (M : ℚ), div_mul_cancel₀ _ hM']
  let col (b : Fin K) := ∑ a ∈ Finset.univ.erase b, |G a b|
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ col hne
  have hcol (j : Fin K) : (∑ a, |offDiag G a j|) ≤ col b := by
    rw [col_split]
    exact hb j (Finset.mem_univ j)
  obtain ⟨c, hc, hsmall⟩ := solve_small G hdiag u (col b) hcol (h b)
  obtain ⟨p, hp, hbal⟩ := positive_balance X habs u G hu hG c hc hsmall
  exact expand_weights χ hM p hp hbal

end PEqualNP.Outside.L_lib_7410

theorem PEqualNP.Outside.L_lib_7410 : ∀ (M K : ℕ) (χ : Fin K → Fin M → ℤ),
  0 < M →
  (∀ a : Fin K, ∀ x : Fin M, χ a x = 1 ∨ χ a x = -1) →
  let u : Fin K → ℚ := fun a =>
    ((Finset.univ : Finset (Fin M)).sum (fun x => (χ a x : ℚ))) / (M : ℚ)
  let G : Fin K → Fin K → ℚ := fun a b =>
    ((Finset.univ : Finset (Fin M)).sum (fun x => (χ a x : ℚ) * (χ b x : ℚ))) / (M : ℚ)
  (∀ b : Fin K,
    (Finset.univ : Finset (Fin K)).sum (fun a => |u a|) +
    ((Finset.univ : Finset (Fin K)).erase b).sum (fun a => |G a b|) < 1) →
  ∃ (N : ℕ) (idx : Fin N → Fin M),
    0 < N ∧
    ∀ a : Fin K, (Finset.univ : Finset (Fin N)).sum (fun m => χ a (idx m)) = 0 := by
  exact PEqualNP.Outside.L_lib_7410.finish
