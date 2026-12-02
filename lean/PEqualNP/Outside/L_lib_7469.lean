import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

namespace PEqualNP.Outside.L_lib_7469

open MvPolynomial

private lemma coeff_add_at {n : ℕ} {R : Type} [CommRing R]
    (d : Fin n →₀ ℕ) (p q : MvPolynomial (Fin n) R) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  (coeffAddMonoidHom d).map_add p q

private noncomputable def cherryDegree {n : ℕ} (u w : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single u 2 + Finsupp.single w 1

private lemma cherryDegree_sum {n : ℕ} (u w : Fin n) :
    (cherryDegree u w).sum (fun _ e => e) = 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [cherryDegree, Finsupp.add_apply, Finset.sum_add_distrib,
    Finsupp.univ_sum_single_apply]

private lemma cherryDegree_eq {n : ℕ} {u w : Fin n} (huw : u ≠ w) (a b : Fin n) :
    cherryDegree a b = cherryDegree u w ↔ a = u ∧ b = w := by
  constructor
  · intro h
    have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
    have ha : a = u := by
      by_contra hn
      by_cases hb : b = u <;>
        simp [cherryDegree, Finsupp.single_apply, hn, hb, huw.symm] at he
    subst a
    unfold cherryDegree at h
    have hs : Finsupp.single b (1 : ℕ) = Finsupp.single w 1 := add_left_cancel h
    exact ⟨rfl, Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hs⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma threeDistinct_ne {n : ℕ} {u w a b z : Fin n} (huw : u ≠ w)
    (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b) :
    Finsupp.single z 1 + (Finsupp.single a 1 + Finsupp.single b 1) ≠ cherryDegree u w := by
  intro h
  have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
  by_cases hz : z = u
  · subst z
    simp [cherryDegree, Finsupp.single_apply, hza.symm, hzb.symm, huw.symm] at he
  · by_cases ha : a = u
    · subst a
      simp [cherryDegree, Finsupp.single_apply, hz, hab.symm, huw.symm] at he
    · by_cases hb : b = u <;>
        simp [cherryDegree, Finsupp.single_apply, hz, ha, hb, huw.symm] at he

private lemma coeff_square {n : ℕ} {R : Type} [CommRing R] {u w : Fin n}
    (huw : u ≠ w) (a b : Fin n) :
    (X a ^ 2 * X b : MvPolynomial (Fin n) R).coeff (cherryDegree u w) =
      if a = u ∧ b = w then 1 else 0 := by
  rw [X_pow_eq_monomial]
  change (monomial (Finsupp.single a 2) (1 : R) * monomial (Finsupp.single b 1) 1).coeff
    (cherryDegree u w) = _
  rw [monomial_mul_monomial, mul_one, coeff_monomial]
  change (if cherryDegree a b = cherryDegree u w then (1 : R) else 0) = _
  simp only [cherryDegree_eq huw]

private lemma coeff_cherry_term {n : ℕ} {R : Type} [CommRing R]
    {u w a b z : Fin n} (huw : u ≠ w) (hab : a ≠ b) (k : R)
    (hzero : z = a ∨ z = b → k = 0) :
    (C k * (X z * (X a ^ 2 + X a * X b + X b ^ 2 - 1)) : MvPolynomial (Fin n) R).coeff
      (cherryDegree u w) =
      (if a = u ∧ z = w then k else 0) + (if b = u ∧ z = w then k else 0) := by
  by_cases hza : z = a
  · simp [hzero (Or.inl hza)]
  by_cases hzb : z = b
  · simp [hzero (Or.inr hzb)]
  have hm : (X z * (X a * X b) : MvPolynomial (Fin n) R).coeff (cherryDegree u w) = 0 := by
    simp only [X, monomial_mul_monomial, mul_one, coeff_monomial,
      if_neg (threeDistinct_ne huw hab hza hzb)]
  have hx : (X z : MvPolynomial (Fin n) R).coeff (cherryDegree u w) = 0 := by
    rw [coeff_X, if_neg]
    intro h
    have he := congrArg (fun d : Fin n →₀ ℕ => d u) h
    by_cases hz : z = u <;>
      simp [cherryDegree, Finsupp.single_apply, hz, huw.symm] at he
  simp only [mul_sub, mul_add, mul_one, coeff_C_mul, coeff_sub, coeff_add_at, hm, hx,
    sub_zero, add_zero, mul_comm (X z) (X a ^ 2), mul_comm (X z) (X b ^ 2), coeff_square huw,
    mul_ite, mul_one, mul_zero]

private lemma sum_ordered_pair {n : ℕ} {R : Type} [AddCommMonoid R]
    {a b : Fin n} (hab : a < b) (r : R) :
    ((Finset.univ : Finset (Fin n)).sum (fun i =>
      ((Finset.univ : Finset (Fin n)).filter (fun j => i < j)).sum (fun j =>
        if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then r else 0))) = r := by
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj, ne_of_lt hab]
    · simp [hab]
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j hj
    have hrev : ¬ (i = b ∧ j = a) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge hab.le) (Finset.mem_filter.mp hj).2
    simp [hi, hrev]
  · simp

private noncomputable def tripleDegree {n : ℕ} (u v w : Fin n) : Fin n →₀ ℕ :=
  Finsupp.single w 1 + (Finsupp.single u 1 + Finsupp.single v 1)

private lemma tripleDegree_sum {n : ℕ} (u v w : Fin n) :
    (tripleDegree u v w).sum (fun _ e => e) = 3 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [tripleDegree, Finsupp.add_apply, Finset.sum_add_distrib,
    Finsupp.univ_sum_single_apply]
  rfl

private lemma tripleDegree_apply_le {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (i : Fin n) :
    tripleDegree u v w i ≤ 1 := by
  by_cases hu : u = i <;> by_cases hv : v = i <;> by_cases hw : w = i <;>
    simp_all [tripleDegree, Finsupp.single_apply]

private lemma squareDegree_ne_triple {n : ℕ} {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b : Fin n) :
    cherryDegree a b ≠ tripleDegree u v w := by
  intro he
  have h := congrArg (fun d : Fin n →₀ ℕ => d a) he
  have hle := tripleDegree_apply_le huv huw hvw a
  change cherryDegree a b a = tripleDegree u v w a at h
  simp only [cherryDegree, Finsupp.add_apply, Finsupp.single_eq_same] at h
  omega

private lemma coeff_square_triple {n : ℕ} {R : Type} [CommRing R] {u v w : Fin n}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) (a b : Fin n) :
    (X a ^ 2 * X b : MvPolynomial (Fin n) R).coeff (tripleDegree u v w) = 0 := by
  rw [X_pow_eq_monomial]
  change (monomial (Finsupp.single a 2) (1 : R) * monomial (Finsupp.single b 1) 1).coeff
    (tripleDegree u v w) = _
  rw [monomial_mul_monomial, mul_one, coeff_monomial]
  exact if_neg (squareDegree_ne_triple huv huw hvw a b)

private lemma single_ne_triple {n : ℕ} (u v w z : Fin n) :
    Finsupp.single z 1 ≠ tripleDegree u v w := by
  intro h
  have e := congrArg (fun d : Fin n →₀ ℕ => d.sum (fun _ k => k)) h
  simp [Finsupp.sum_single_index, tripleDegree_sum] at e

private lemma coeff_triple_term {n : ℕ} {R : Type} [CommRing R]
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (a b z : Fin n) (r : R) :
    (C r * (X z * (X a ^ 2 + X a * X b + X b ^ 2 - 1)) : MvPolynomial (Fin n) R).coeff
      (tripleDegree u v w) =
      if tripleDegree a b z = tripleDegree u v w then r else 0 := by
  have hm : (X z * (X a * X b) : MvPolynomial (Fin n) R).coeff (tripleDegree u v w) =
      if tripleDegree a b z = tripleDegree u v w then 1 else 0 := by
    rw [show X z * (X a * X b) = monomial (tripleDegree a b z) (1 : R) by
      simp only [X, monomial_mul_monomial, mul_one, tripleDegree], coeff_monomial]
    all_goals by_cases h : tripleDegree a b z = tripleDegree u v w <;> simp [h]
  simp only [mul_sub, mul_add, mul_one, coeff_C_mul, coeff_sub, coeff_add_at, hm,
    coeff_X, if_neg (single_ne_triple u v w z), sub_zero, add_zero, zero_add,
    mul_comm (X z) (X a ^ 2), mul_comm (X z) (X b ^ 2),
    coeff_square_triple huv huw hvw, mul_ite, mul_one, mul_zero]

private lemma tripleDegree_left_mem {n : ℕ} {a b z u v w : Fin n}
    (he : tripleDegree a b z = tripleDegree u v w) : a = u ∨ a = v ∨ a = w := by
  by_contra hd
  push Not at hd
  have h := congrArg (fun d : Fin n →₀ ℕ => d a) he
  change tripleDegree a b z a = tripleDegree u v w a at h
  simp only [tripleDegree, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply,
    if_neg hd.1.symm, if_neg hd.2.1.symm, if_neg hd.2.2.symm, add_zero] at h
  omega

private lemma tripleDegree_right_mem {n : ℕ} {a b z u v w : Fin n}
    (he : tripleDegree a b z = tripleDegree u v w) : b = u ∨ b = v ∨ b = w := by
  apply tripleDegree_left_mem (b := a) (z := z)
  simpa only [tripleDegree, add_comm (Finsupp.single a 1) (Finsupp.single b 1)] using he

private lemma tripleDegree_cancel {n : ℕ} {u v w z : Fin n}
    (he : tripleDegree u v z = tripleDegree u v w) : z = w := by
  unfold tripleDegree at he
  exact Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) (add_right_cancel he)

private noncomputable def edgeTerms {n : ℕ} {R : Type} [CommRing R]
    (B : Fin n → Fin n → R) (a b : Fin n) : MvPolynomial (Fin n) R :=
  C (B a b) * (X a ^ 2 * X b + X a * X b ^ 2)

private noncomputable def vertexTerm {n : ℕ} {R : Type} [CommRing R]
    (A : Fin n → Fin n → Fin n → R) (a b z : Fin n) : MvPolynomial (Fin n) R :=
  C (A a b z) * (X z * (X a ^ 2 + X a * X b + X b ^ 2 - 1))

private noncomputable def pairTerms {n : ℕ} {R : Type} [CommRing R]
    (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R)
    (a b : Fin n) : MvPolynomial (Fin n) R :=
  edgeTerms B a b + Finset.univ.sum (vertexTerm A a b)

private noncomputable def graphPolynomial {n : ℕ} {R : Type} [CommRing R]
    (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R) :
    MvPolynomial (Fin n) R :=
  Finset.univ.sum fun a => (Finset.univ.filter fun b => a < b).sum (pairTerms A B a)

private lemma cubicCoeffZero {n : ℕ} {R : Type} [CommRing R]
    {p : MvPolynomial (Fin n) R} (hp : p.totalDegree ≤ 2)
    {d : Fin n →₀ ℕ} (hd : d.sum (fun _ e => e) = 3) : p.coeff d = 0 := by
  apply coeff_eq_zero_of_totalDegree_lt
  change p.totalDegree < d.sum (fun _ e => e)
  rw [hd]
  exact Nat.lt_succ_of_le hp

private lemma coeff_pair_sum {n : ℕ} {R : Type} [CommRing R]
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    {u v : Fin n} (huv : u ≠ v) (r : R) (d : Fin n →₀ ℕ)
    (hp : ∀ a b : Fin n, a < b → (pairTerms A B a b).coeff d =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then r else 0) :
    (graphPolynomial A B).coeff d = r := by
  unfold graphPolynomial
  simp only [coeff_sum]
  calc
    _ = Finset.univ.sum (fun a : Fin n => (Finset.univ.filter fun b => a < b).sum fun b =>
        if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then r else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b hb
      exact hp a b (Finset.mem_filter.mp hb).2
    _ = r := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact sum_ordered_pair hlt r
      · simpa only [or_comm] using (sum_ordered_pair hgt r)

private lemma edgeTerms_cherryCoeff {n : ℕ} {R : Type} [CommRing R]
    {B : Fin n → Fin n → R} (hBsym : ∀ a b, B a b = B b a)
    {u w a b : Fin n} (huw : u ≠ w) :
    (edgeTerms B a b).coeff (cherryDegree u w) =
      if (a = u ∧ b = w) ∨ (a = w ∧ b = u) then B u w else 0 := by
  rw [edgeTerms, coeff_C_mul, coeff_add_at, mul_comm (X a) (X b ^ 2),
    coeff_square huw, coeff_square huw]
  by_cases h₁ : a = u ∧ b = w
  · obtain ⟨rfl, rfl⟩ := h₁
    simp [huw, huw.symm]
  by_cases h₂ : a = w ∧ b = u
  · obtain ⟨rfl, rfl⟩ := h₂
    simpa [huw, huw.symm] using hBsym a b
  · have hn : ¬ (b = u ∧ a = w) := fun h => h₂ ⟨h.2, h.1⟩
    simp [h₁, h₂, hn]

private lemma noncherry_edge {n : ℕ} {adj : Fin n → Fin n → Prop}
    (hloop : ∀ u, ¬ adj u u) (hsym : ∀ u v, adj u v → adj v u)
    {u v w a b z : Fin n} (huv : u < v) (hab : a < b)
    (huw : ¬ adj u w) (hvw : ¬ adj v w) (he : adj a b)
    (hd : tripleDegree a b z = tripleDegree u v w) : a = u ∧ b = v := by
  have ha := tripleDegree_left_mem hd
  have hb := tripleDegree_right_mem hd
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (hloop _ he).elim
  · exact ⟨rfl, rfl⟩
  · exact (huw he).elim
  · exact ((not_lt_of_ge huv.le) hab).elim
  · exact (hloop _ he).elim
  · exact (hvw he).elim
  · exact (huw (hsym _ _ he)).elim
  · exact (hvw (hsym _ _ he)).elim
  · exact (hloop _ he).elim

private lemma noncherry_zero_ordered {n : ℕ} {R : Type} [CommRing R]
    {adj : Fin n → Fin n → Prop} (hloop : ∀ u, ¬ adj u u)
    (hsym : ∀ u v, adj u v → adj v u)
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    (hA : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    (hdeg : (graphPolynomial A B).totalDegree ≤ 2)
    {u v w : Fin n} (huv : u < v) (huw : ¬ adj u w) (hvw : ¬ adj v w) :
    A u v w = 0 := by
  by_cases hwu : w = u
  · exact hA u v w (Or.inr (Or.inl hwu))
  by_cases hwv : w = v
  · exact hA u v w (Or.inr (Or.inr hwv))
  have hne := ne_of_lt huv
  have huw' : u ≠ w := fun h => hwu h.symm
  have hvw' : v ≠ w := fun h => hwv h.symm
  have hc : (graphPolynomial A B).coeff (tripleDegree u v w) = A u v w := by
    apply coeff_pair_sum hne
    intro a b hab
    have hBcoeff : (edgeTerms B a b).coeff (tripleDegree u v w) = 0 := by
      rw [edgeTerms, coeff_C_mul, coeff_add_at, mul_comm (X a) (X b ^ 2)]
      simp only [coeff_square_triple hne huw' hvw', add_zero, mul_zero]
    have hrev : ¬ (a = v ∧ b = u) := by
      rintro ⟨rfl, rfl⟩
      exact (not_lt_of_ge huv.le) hab
    rw [pairTerms, coeff_add_at, hBcoeff, zero_add, coeff_sum]
    by_cases hpair : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := hpair
      rw [if_pos (Or.inl ⟨rfl, rfl⟩), Finset.sum_eq_single w]
      · rw [vertexTerm, coeff_triple_term hne huw' hvw', if_pos rfl]
      · intro z _ hz
        rw [vertexTerm, coeff_triple_term hne huw' hvw',
          if_neg (fun he => hz (tripleDegree_cancel he))]
      · simp
    · rw [if_neg (fun h => h.elim hpair hrev)]
      apply Finset.sum_eq_zero
      intro z _
      rw [vertexTerm, coeff_triple_term hne huw' hvw']
      split
      · rename_i he
        exact hA a b z (Or.inl fun hadj =>
          hpair (noncherry_edge hloop hsym huv hab huw hvw hadj he))
      · rfl
  exact hc.symm.trans (cubicCoeffZero hdeg (tripleDegree_sum u v w))

private lemma noncherry_zero {n : ℕ} {R : Type} [CommRing R]
    {adj : Fin n → Fin n → Prop} (hloop : ∀ u, ¬ adj u u)
    (hsym : ∀ u v, adj u v → adj v u)
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    (hAsym : ∀ u v w, A u v w = A v u w)
    (hA : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    (hdeg : (graphPolynomial A B).totalDegree ≤ 2)
    (u v w : Fin n) (huw : ¬ adj u w) (hvw : ¬ adj v w) : A u v w = 0 := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · exact noncherry_zero_ordered hloop hsym hA hdeg hlt huw hvw
  · exact hA u u w (Or.inl (hloop u))
  · rw [hAsym u v w]
    exact noncherry_zero_ordered hloop hsym hA hdeg hgt hvw huw

private lemma cherry_zero {n : ℕ} {R : Type} [CommRing R]
    {adj : Fin n → Fin n → Prop} (hloop : ∀ u, ¬ adj u u)
    (htri : ∀ u v w, adj u v → adj v w → ¬ adj u w)
    (hfour : ∀ u w v y, u ≠ w → adj u v → adj v w → adj u y → adj y w → v = y)
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    (hAsym : ∀ u v w, A u v w = A v u w)
    (hA : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    (hBsym : ∀ u v, B u v = B v u) (hB : ∀ u v, ¬ adj u v → B u v = 0)
    (hdeg : (graphPolynomial A B).totalDegree ≤ 2)
    (hnch : ∀ x y z : Fin n, ¬ adj x z → ¬ adj y z → A x y z = 0)
    {u v w : Fin n} (huv : adj u v) (hvw : adj v w) : A u v w = 0 := by
  by_cases huw : u = w
  · exact hA u v w (Or.inr (Or.inl huw.symm))
  have hnuw := htri u v w huv hvw
  have hkeep (y : Fin n) : A u y w = if y = v then A u v w else 0 := by
    by_cases hy : y = v
    · simp [hy]
    rw [if_neg hy]
    by_cases huy : adj u y
    · exact hnch u y w hnuw (fun hyw => hy (hfour u w v y huw huv hvw huy hyw).symm)
    · exact hA u y w (Or.inl huy)
  have hne : u ≠ v := by
    intro h
    subst v
    exact hloop u huv
  have hc : (graphPolynomial A B).coeff (cherryDegree u w) = A u v w := by
    apply coeff_pair_sum hne
    intro a b hab
    rw [pairTerms, coeff_add_at, edgeTerms_cherryCoeff hBsym huw, hB u w hnuw]
    simp only [ite_self, zero_add, coeff_sum]
    rw [Finset.sum_eq_single w]
    · rw [vertexTerm,
        coeff_cherry_term huw (ne_of_lt hab) _ (fun h => hA a b w (Or.inr h))]
      by_cases ha : a = u
      · subst a
        simp [ne_of_gt hab, hkeep b]
      by_cases hb : b = u
      · subst b
        rw [hAsym a u w]
        simp [ha, hkeep a]
      · simp [ha, hb]
    · intro z _ hz
      rw [vertexTerm,
        coeff_cherry_term huw (ne_of_lt hab) _ (fun h => hA a b z (Or.inr h))]
      simp [hz]
    · simp
  exact hc.symm.trans (cubicCoeffZero hdeg (cherryDegree_sum u w))

private lemma edge_zero {n : ℕ} {R : Type} [CommRing R]
    {adj : Fin n → Fin n → Prop} (hloop : ∀ u, ¬ adj u u)
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    (hAzero : ∀ u v w, A u v w = 0)
    (hBsym : ∀ u v, B u v = B v u) (hB : ∀ u v, ¬ adj u v → B u v = 0)
    (hdeg : (graphPolynomial A B).totalDegree ≤ 2) (u v : Fin n) : B u v = 0 := by
  by_cases h : u = v
  · subst v
    exact hB u u (hloop u)
  have hc : (graphPolynomial A B).coeff (cherryDegree u v) = B u v := by
    apply coeff_pair_sum h
    intro a b _
    have he : pairTerms A B a b = edgeTerms B a b := by
      unfold pairTerms
      suffices hs : Finset.univ.sum (vertexTerm A a b) = 0 by rw [hs, add_zero]
      apply Finset.sum_eq_zero
      intro z _
      simp [vertexTerm, hAzero]
    rw [he, edgeTerms_cherryCoeff hBsym h]
  exact hc.symm.trans (cubicCoeffZero hdeg (cherryDegree_sum u v))

private lemma solve {n : ℕ} {R : Type} [CommRing R]
    {adj : Fin n → Fin n → Prop} (hloop : ∀ u, ¬ adj u u)
    (hsym : ∀ u v, adj u v → adj v u)
    (htri : ∀ u v w, adj u v → adj v w → ¬ adj u w)
    (hfour : ∀ u w v y, u ≠ w → adj u v → adj v w → adj u y → adj y w → v = y)
    {A : Fin n → Fin n → Fin n → R} {B : Fin n → Fin n → R}
    (hAsym : ∀ u v w, A u v w = A v u w)
    (hA : ∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0)
    (hBsym : ∀ u v, B u v = B v u) (hB : ∀ u v, ¬ adj u v → B u v = 0)
    (hdeg : (graphPolynomial A B).totalDegree ≤ 2) :
    (∀ u v w, A u v w = 0) ∧ (∀ u v, B u v = 0) := by
  have hnch := noncherry_zero hloop hsym hAsym hA hdeg
  have hch {u v w : Fin n} (huv : adj u v) (hvw : adj v w) : A u v w = 0 :=
    cherry_zero hloop htri hfour hAsym hA hBsym hB hdeg hnch huv hvw
  have hAzero (u v w : Fin n) : A u v w = 0 := by
    by_cases huv : adj u v
    · by_cases hvw : adj v w
      · exact hch huv hvw
      by_cases huw : adj u w
      · rw [hAsym u v w]
        exact hch (hsym u v huv) huw
      · exact hnch u v w huw hvw
    · exact hA u v w (Or.inl huv)
  exact ⟨hAzero, edge_zero hloop hAzero hBsym hB hdeg⟩

end PEqualNP.Outside.L_lib_7469

theorem PEqualNP.Outside.L_lib_7469 : ∀ (n : ℕ) (R : Type) [CommRing R] (adj : Fin n → Fin n → Prop),
  (∀ u, ¬ adj u u) → (∀ u v, adj u v → adj v u) →
  (∀ u v w, adj u v → adj v w → ¬ adj u w) →
  (∀ u w v y, u ≠ w → adj u v → adj v w → adj u y → adj y w → v = y) →
  ∀ (A : Fin n → Fin n → Fin n → R) (B : Fin n → Fin n → R),
    (∀ u v w, A u v w = A v u w) →
    (∀ u v w, (¬ adj u v ∨ w = u ∨ w = v) → A u v w = 0) →
    (∀ u v, B u v = B v u) →
    (∀ u v, ¬ adj u v → B u v = 0) →
    let P : MvPolynomial (Fin n) R :=
      (Finset.univ : Finset (Fin n)).sum (fun u =>
        ((Finset.univ : Finset (Fin n)).filter (fun v => u < v)).sum (fun v =>
          MvPolynomial.C (B u v) * (MvPolynomial.X u ^ 2 * MvPolynomial.X v + MvPolynomial.X u * MvPolynomial.X v ^ 2) +
          (Finset.univ : Finset (Fin n)).sum (fun w =>
            MvPolynomial.C (A u v w) * (MvPolynomial.X w * (MvPolynomial.X u ^ 2 + MvPolynomial.X u * MvPolynomial.X v + MvPolynomial.X v ^ 2 - 1)))))
    P.totalDegree ≤ 2 →
    (∀ u v w : Fin n, A u v w = 0) ∧ (∀ u v : Fin n, B u v = 0) := by
  intro n R _ adj hloop hsym htri hfour A B hAsym hA hBsym hB P hdeg
  exact open PEqualNP.Outside.L_lib_7469 in
    solve hloop hsym htri hfour hAsym hA hBsym hB hdeg
