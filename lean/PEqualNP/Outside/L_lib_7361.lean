import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7361_aux

open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma neg_eq_self_of_two {R : Type} [CommRing R] (h2 : (2 : R) = 0) (a : R) : -a = a := by
  have : a + a = 0 := by
    calc a + a = 2 * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact neg_eq_of_add_eq_zero_right this

lemma det_eq_zero_of_mulVec {S : Type} [CommRing S] [IsDomain S] (A : Matrix ι ι S) (v : ι → S)
    (i : ι) (hi : v i ≠ 0) (h : A *ᵥ v = 0) : A.det = 0 := by
  have h1 : (adjugate A * A) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  rw [adjugate_mul] at h1
  have h2 := congrFun h1 i
  simp [Matrix.smul_mulVec] at h2
  tauto

lemma col_rel {R : Type} [CommRing R] (h2 : (2 : R) = 0) (M : Matrix ι ι R) (x : ι → R)
    (hx : M *ᵥ x = 0) (v : ι → R) (r1 r2 : ι) :
    x r2 * (M.updateCol r1 v).det = x r1 * (M.updateCol r2 v).det := by
  by_cases hr : r1 = r2
  · subst hr; rfl
  have key := det_updateCol_sum (M.updateCol r1 v) r2 (fun i => if i = r1 then 0 else x i)
  have hcol : (fun k => ∑ i, ((if i = r1 then 0 else x i) • (M.updateCol r1 v) k i))
      = x r1 • (fun k => M k r1) := by
    funext k
    have hk := congrFun hx k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
    simp only [Matrix.updateCol_apply, Pi.smul_apply, smul_eq_mul]
    have : ∑ i, (if i = r1 then 0 else x i) * (if i = r1 then v k else M k i)
        = ∑ i, (if i = r1 then 0 else M k i * x i) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = r1 <;> simp [hi, mul_comm]
    rw [this]
    have h3 : ∑ i, (if i = r1 then 0 else M k i * x i) + M k r1 * x r1 = 0 := by
      have e1 : ∀ i, M k i * x i = (if i = r1 then 0 else M k i * x i) + (if i = r1 then M k i * x i else 0) := by
        intro i; by_cases hi : i = r1 <;> simp [hi]
      have e2 : ∑ i, M k i * x i = ∑ i, (if i = r1 then 0 else M k i * x i) + M k r1 * x r1 := by
        rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_add_distrib]
        simp
      rw [← e2]; exact hk
    have h4 := eq_neg_of_add_eq_zero_left h3
    rw [h4, neg_eq_self_of_two h2]
    ring
  rw [hcol, det_updateCol_smul] at key
  have hsw : (M.updateCol r1 v).updateCol r2 (fun k => M k r1)
      = (M.updateCol r2 v).submatrix id (Equiv.swap r1 r2) := by
    ext i j
    by_cases hj1 : j = r1
    · subst hj1; simp [Matrix.updateCol_apply, Equiv.swap_apply_left, hr]
    · by_cases hj2 : j = r2
      · subst hj2; simp [Matrix.updateCol_apply, Equiv.swap_apply_right, hr]
      · simp [Matrix.updateCol_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2, hj1, hj2]
  rw [hsw, det_permute', Equiv.Perm.sign_swap hr] at key
  have hs : ((-1 : ℤˣ) : ℤ) = -1 := by simp
  simp only [Units.smul_def, hs] at key
  simp [neg_eq_self_of_two h2] at key
  simp [ite_eq_right_iff, Ne.symm hr] at key
  exact key.symm

lemma adj_eq_col {R : Type} [CommRing R] (M : Matrix ι ι R) (r k : ι) :
    adjugate M r k = (M.updateCol r (Pi.single k 1)).det := by
  have := congrFun (cramer_eq_adjugate_mulVec M (Pi.single k 1)) r
  rw [cramer_apply] at this
  rw [this]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma adj_col_rel {R : Type} [CommRing R] (h2 : (2 : R) = 0) (M : Matrix ι ι R) (x : ι → R)
    (hx : M *ᵥ x = 0) (r1 r2 k : ι) :
    adjugate M r1 k * x r2 = adjugate M r2 k * x r1 := by
  rw [adj_eq_col, adj_eq_col, mul_comm, mul_comm _ (x r1)]
  exact col_rel h2 M x hx (Pi.single k 1) r1 r2

lemma adj_row_rel {R : Type} [CommRing R] (h2 : (2 : R) = 0) (M : Matrix ι ι R) (w : ι → R)
    (hw : Mᵀ *ᵥ w = 0) (k1 k2 r : ι) :
    adjugate M r k1 * w k2 = adjugate M r k2 * w k1 := by
  have := adj_col_rel h2 Mᵀ w hw k1 k2 r
  rw [← adjugate_transpose] at this
  simpa using this

lemma adj_rank_one {S : Type} [CommRing S] [IsDomain S] (h2 : (2 : S) = 0) (M : Matrix ι ι S)
    (x w : ι → S) (hx : M *ᵥ x = 0) (hw : Mᵀ *ᵥ w = 0) (r0 k0 : ι) (hxr : x r0 ≠ 0)
    (hwk : w k0 ≠ 0) (c : S) (hc : adjugate M r0 k0 = x r0 * w k0 * c) (r k : ι) :
    adjugate M r k = x r * w k * c := by
  have a1 := adj_col_rel h2 M x hx r r0 k
  have a2 := adj_row_rel h2 M w hw k k0 r0
  have hne : x r0 * w k0 ≠ 0 := mul_ne_zero hxr hwk
  apply mul_left_cancel₀ hne
  calc x r0 * w k0 * adjugate M r k = (adjugate M r k * x r0) * w k0 := by ring
    _ = (adjugate M r0 k * x r) * w k0 := by rw [a1]
    _ = (adjugate M r0 k * w k0) * x r := by ring
    _ = (adjugate M r0 k0 * w k) * x r := by rw [a2]
    _ = x r0 * w k0 * (x r * w k * c) := by rw [hc]; ring

lemma det_updateCol_eq {R : Type} [CommRing R] (M : Matrix ι ι R) (r : ι) (v : ι → R) :
    (M.updateCol r v).det = ∑ k, adjugate M r k * v k := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct]

def pj {S : Type} [CommRing S] (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of (fun k j : Fin (n + 1) =>
    (if j = src k then x (dst k) else (0 : S)) + (if j = dst k then x (src k) else (0 : S)))

def ee {S : Type} [CommRing S] (a b : S) : S := a * a + a * b + b * b

def aj {S : Type} [CommRing S] (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) (r : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  Matrix.of (fun k j : Fin (n + 1) =>
    if j = r then ee (x (src k)) (x (dst k))
    else (if j = src k then x (dst k) else (0 : S)) + (if j = dst k then x (src k) else (0 : S)))

lemma aj_eq {S : Type} [CommRing S] (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) (r : Fin (n + 1)) :
    aj n src dst x r = (pj n src dst x).updateCol r (fun k => ee (x (src k)) (x (dst k))) := by
  ext k j
  by_cases hj : j = r
  · subst hj; simp [aj]
  · simp [aj, pj, Matrix.updateCol_apply, hj]

abbrev PR (n : ℕ) := MvPolynomial (Fin (n + 1)) (ZMod 2)

lemma exists_hom {R : Type} [CommRing R] (h1 : (1 : R) ≠ 0) (h2 : (2 : R) = 0) (n : ℕ)
    (x : Fin (n + 1) → R) : ∃ φ : PR n →+* R, ∀ i, φ (MvPolynomial.X i) = x i := by
  haveI : CharP R 2 := CharTwo.of_one_ne_zero_of_two_eq_zero h1 h2
  exact ⟨MvPolynomial.eval₂Hom (ZMod.castHom (dvd_refl 2) R) x, fun i => by simp⟩

lemma two_P (n : ℕ) : (2 : PR n) = 0 := by
  have := CharP.cast_eq_zero (PR n) 2
  simpa using this

lemma pj_mulVec {S : Type} [CommRing S] (h2 : (2 : S) = 0) (n : ℕ)
    (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → S) :
    pj n src dst x *ᵥ x = 0 := by
  ext k
  simp only [Matrix.mulVec, dotProduct, pj, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply]
  linear_combination (x (src k) * x (dst k)) * h2

lemma pj_det_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0) (n : ℕ)
    (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R) :
    (pj n src dst x).det = 0 := by
  by_cases h1 : (1 : R) = 0
  · haveI : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  obtain ⟨φ, hφ⟩ := exists_hom h1 h2 n x
  have hP := det_eq_zero_of_mulVec (pj n src dst (MvPolynomial.X : Fin (n + 1) → PR n))
    MvPolynomial.X 0 (MvPolynomial.X_ne_zero 0) (pj_mulVec (two_P n) n src dst _)
  have hm : φ.mapMatrix (pj n src dst (MvPolynomial.X : Fin (n + 1) → PR n)) = pj n src dst x := by
    ext k j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pj, Matrix.of_apply, map_add, apply_ite φ, map_zero, hφ]
  have := RingHom.map_det φ (pj n src dst (MvPolynomial.X : Fin (n + 1) → PR n))
  rw [hP, map_zero, hm] at this
  exact this.symm

lemma aj_det_swap {R : Type} [CommRing R] (h2 : (2 : R) = 0) (n : ℕ)
    (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R) (r1 r2 : Fin (n + 1)) :
    x r2 * (aj n src dst x r1).det = x r1 * (aj n src dst x r2).det := by
  rw [aj_eq, aj_eq]
  exact col_rel h2 _ x (pj_mulVec h2 n src dst x) _ r1 r2

lemma aj_mulVec_K {S : Type} [CommRing S] (h2 : (2 : S) = 0) (n : ℕ)
    (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → S) (r : Fin (n + 1))
    (K : Finset (Fin (n + 1))) (hr : r ∉ K)
    (hK : ∀ k, src k ∈ K ↔ dst k ∈ K) :
    aj n src dst x r *ᵥ (fun j => if j ∈ K then x j else 0) = 0 := by
  ext k
  have h : ∀ j, aj n src dst x r k j * (if j ∈ K then x j else 0)
      = (if j = src k then (if src k ∈ K then x (dst k) * x (src k) else 0) else 0)
        + (if j = dst k then (if dst k ∈ K then x (src k) * x (dst k) else 0) else 0) := by
    intro j
    by_cases hj : j ∈ K
    · have hjr : j ≠ r := fun h => hr (h ▸ hj)
      simp only [aj, Matrix.of_apply, hjr, if_false, hj, if_true]
      by_cases a : j = src k <;> by_cases b : j = dst k
      · subst a; have hd : dst k ∈ K := b ▸ hj
        simp only [if_true, hj, hd, ← b]; ring
      · subst a; simp [hj, Ne.symm b, b]
      · subst b; simp [hj, a]
      · simp [a, b]
    · simp only [hj, if_false, mul_zero]
      by_cases a : j = src k <;> by_cases b : j = dst k
      · subst a; have hd : dst k ∉ K := b ▸ hj
        simp [hj, hd]
      · subst a; simp [hj, b]
      · subst b; simp [hj, a]
      · simp [a, b]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, h, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hs : src k ∈ K
  · have hd := (hK k).1 hs
    simp only [hs, hd, if_true]
    linear_combination (x (src k) * x (dst k)) * h2
  · have hd : dst k ∉ K := fun hd => hs ((hK k).2 hd)
    simp [hs, hd]

lemma aj_det_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0) (n : ℕ)
    (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R) (r : Fin (n + 1))
    (K : Finset (Fin (n + 1))) (hne : ∃ v, v ∈ K) (hr : r ∉ K)
    (hK : ∀ k, src k ∈ K ↔ dst k ∈ K) :
    (aj n src dst x r).det = 0 := by
  by_cases h1 : (1 : R) = 0
  · haveI : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  obtain ⟨φ, hφ⟩ := exists_hom h1 h2 n x
  obtain ⟨i, hi⟩ := hne
  have hP := det_eq_zero_of_mulVec (aj n src dst (MvPolynomial.X : Fin (n + 1) → PR n) r)
    (fun j => if j ∈ K then MvPolynomial.X j else 0) i (by simp [hi, MvPolynomial.X_ne_zero])
    (aj_mulVec_K (two_P n) n src dst _ r K hr hK)
  have hm : φ.mapMatrix (aj n src dst (MvPolynomial.X : Fin (n + 1) → PR n) r) = aj n src dst x r := by
    ext k j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, aj, ee, Matrix.of_apply, map_add, map_mul,
      apply_ite φ, map_zero, hφ]
  have := RingHom.map_det φ (aj n src dst (MvPolynomial.X : Fin (n + 1) → PR n) r)
  rw [hP, map_zero, hm] at this
  exact this.symm

section cycle

variable {n m : ℕ}

lemma shift_val (hm : m + 2 ≤ n + 1) (j : Fin (n + 1)) :
    ((Fin.cycleRange (⟨m + 1, by omega⟩ : Fin (n + 1))) j).val
      = if j.val ≤ m then j.val + 1 else if j.val = m + 1 then 0 else j.val := by
  by_cases h1 : j.val ≤ m
  · have : j < (⟨m + 1, by omega⟩ : Fin (n + 1)) := by rw [Fin.lt_def]; simp; omega
    rw [Fin.coe_cycleRange_of_lt this]; simp [h1]
  · by_cases h2 : j.val = m + 1
    · have : j = (⟨m + 1, by omega⟩ : Fin (n + 1)) := Fin.ext h2
      rw [this]; simp
    · have : (⟨m + 1, by omega⟩ : Fin (n + 1)) < j := by rw [Fin.lt_def]; simp; omega
      rw [Fin.cycleRange_of_gt this]; simp [h1, h2]

lemma bc_det {S : Type} [CommRing S] (h2 : (2 : S) = 0) (hm : m + 2 ≤ n + 1)
    (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → S) :
    ((pj n (fun k => k) dst x).updateCol (⟨0, by omega⟩ : Fin (n + 1))
        (Pi.single (⟨m + 1, by omega⟩ : Fin (n + 1)) 1)).det
      = ∏ k : Fin (n + 1), (if k.val ≤ m then x k else if k.val = m + 1 then 1 else x (dst k)) := by
  set π := Fin.cycleRange (⟨m + 1, by omega⟩ : Fin (n + 1)) with hπdef
  have hπ : ∀ j : Fin (n + 1), (π j).val = if j.val ≤ m then j.val + 1 else if j.val = m + 1 then 0 else j.val := shift_val hm
  set B := (pj n (fun k => k) dst x).updateCol (⟨0, by omega⟩ : Fin (n + 1))
        (Pi.single (⟨m + 1, by omega⟩ : Fin (n + 1)) 1) with hB
  have hperm : (B.submatrix id π).det = B.det := by
    rw [det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
    · rw [h]; simp
    · rw [h]; simp [neg_eq_self_of_two h2]
  have hπc : ∀ j : Fin (n + 1), (j.val ≤ m ∧ (π j).val = j.val + 1) ∨
      (j.val = m + 1 ∧ (π j).val = 0) ∨ (m + 2 ≤ j.val ∧ (π j).val = j.val) := by
    intro j
    have h := hπ j
    split_ifs at h <;> omega
  have hD : ∀ i : Fin (n + 1), (i.val ≤ m ∧ (dst i).val = i.val + 1) ∨
      (i.val = m + 1 ∧ (dst i).val = 0) ∨ (m + 2 ≤ i.val ∧ (dst i).val < i.val) := by
    intro i
    by_cases h1 : i.val ≤ m
    · left; refine ⟨h1, ?_⟩; rw [hc i (by omega), Nat.mod_eq_of_lt (by omega)]
    · by_cases h3 : i.val = m + 1
      · right; left; refine ⟨h3, ?_⟩
        rw [hc i (by omega)]
        have : i.val + 1 = m + 2 := by omega
        rw [this, Nat.mod_self]
      · right; right; exact ⟨by omega, ht i (by omega)⟩
  have hentry : ∀ i j : Fin (n + 1), B i (π j) =
      if (π j).val = 0 then (if i.val = m + 1 then 1 else 0)
      else (if (π j) = i then x (dst i) else 0) + (if (π j) = dst i then x i else 0) := by
    intro i j
    simp only [hB, Matrix.updateCol_apply, pj, Matrix.of_apply, Pi.single_apply, Fin.ext_iff]
  have htri : (B.submatrix id π).IsLowerTriangular := by
    intro i j hij
    simp only [Matrix.submatrix_apply, id]
    have hij' : i.val < j.val := by simpa using hij
    rw [hentry]
    have hpj := hπc j
    have hdi := hD i
    by_cases h0 : (π j).val = 0
    · rw [if_pos h0]
      have : i.val ≠ m + 1 := by omega
      simp [this]
    · rw [if_neg h0]
      have hne1 : ¬ ((π j) = i) := by
        intro h; rw [Fin.ext_iff] at h; omega
      have hne2 : ¬ ((π j) = dst i) := by
        intro h; rw [Fin.ext_iff] at h; omega
      simp [hne1, hne2]
  have hd := Matrix.det_of_isLowerTriangular _ htri
  rw [← hperm, hd]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Matrix.submatrix_apply, id]
  rw [hentry]
  have hpk := hπc k
  have hdk := hD k
  by_cases h1 : k.val ≤ m
  · have h0 : ¬ ((π k).val = 0) := by omega
    have hne : ¬ (π k = k) := by rw [Fin.ext_iff]; omega
    have heq : π k = dst k := by rw [Fin.ext_iff]; omega
    rw [if_neg h0, if_neg hne, if_pos heq, if_pos h1]; ring
  · by_cases h3 : k.val = m + 1
    · have h0 : (π k).val = 0 := by omega
      rw [if_pos h0, if_neg h1, if_pos h3, if_pos h3]
    · have h0 : ¬ ((π k).val = 0) := by omega
      have heq : π k = k := by rw [Fin.ext_iff]; omega
      have hne : ¬ (π k = dst k) := by rw [Fin.ext_iff]; omega
      have hne' : ¬ (k = dst k) := by rw [Fin.ext_iff]; omega
      rw [if_neg h0, if_pos heq, if_neg hne, if_neg h1, if_neg h3]; ring

lemma dst_cases (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val) (i : Fin (n + 1)) :
    (i.val ≤ m ∧ (dst i).val = i.val + 1) ∨
      (i.val = m + 1 ∧ (dst i).val = 0) ∨ (m + 2 ≤ i.val ∧ (dst i).val < i.val) := by
  by_cases h1 : i.val ≤ m
  · left; refine ⟨h1, ?_⟩; rw [hc i (by omega), Nat.mod_eq_of_lt (by omega)]
  · by_cases h3 : i.val = m + 1
    · right; left; refine ⟨h3, ?_⟩
      rw [hc i (by omega)]
      have : i.val + 1 = m + 2 := by omega
      rw [this, Nat.mod_self]
    · right; right; exact ⟨by omega, ht i (by omega)⟩

def wv {S : Type} [CommRing S] (n m : ℕ) (dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) (k : Fin (n + 1)) : S :=
  if k.val < m + 2 then
    ∏ i : Fin (n + 1), (if i.val < m + 2 ∧ i ≠ k ∧ i ≠ dst k then x i else 1)
  else 0

def Tv {S : Type} [CommRing S] (n m : ℕ) (dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) : S :=
  ∏ k : Fin (n + 1), (if m + 2 ≤ k.val then x (dst k) else 1)

lemma wv_mul {S : Type} [CommRing S] (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → S) (j : Fin (n + 1)) (hj : j.val < m + 2) :
    wv n m dst x j * x (dst j)
      = ∏ i : Fin (n + 1), (if i.val < m + 2 ∧ i ≠ j then x i else 1) := by
  have hd := dst_cases hm dst hc ht j
  have hdl : (dst j).val < m + 2 := by omega
  have hdj : dst j ≠ j := by intro h; rw [Fin.ext_iff] at h; omega
  rw [wv, if_pos hj]
  have : x (dst j) = ∏ i : Fin (n + 1), (if i = dst j then x i else 1) := by
    rw [Finset.prod_ite_eq' Finset.univ (dst j) x]; simp
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = dst j
  · subst h; simp [hdl, hdj]
  · simp [h]

lemma wv_mul' {S : Type} [CommRing S] (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → S) (p : Fin (n + 1)) (hp : p.val < m + 2) :
    x p * wv n m dst x p
      = ∏ i : Fin (n + 1), (if i.val < m + 2 ∧ i ≠ dst p then x i else 1) := by
  have hd := dst_cases hm dst hc ht p
  have hdl : (dst p).val < m + 2 := by omega
  have hdj : dst p ≠ p := by intro h; rw [Fin.ext_iff] at h; omega
  rw [wv, if_pos hp]
  have : x p = ∏ i : Fin (n + 1), (if i = p then x i else 1) := by
    rw [Finset.prod_ite_eq' Finset.univ p x]; simp
  rw [this, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = p
  · subst h; simp [hp, hdj.symm]
  · by_cases h' : i = dst p
    · subst h'; simp [hdj]
    · simp [h, h']

lemma pred_ex (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (j : Fin (n + 1)) (hj : j.val < m + 2) :
    ∃ p : Fin (n + 1), p.val < m + 2 ∧ dst p = j ∧
      ∀ k : Fin (n + 1), k.val < m + 2 → dst k = j → k = p := by
  refine ⟨⟨if j.val = 0 then m + 1 else j.val - 1, by split_ifs <;> omega⟩, ?_, ?_, ?_⟩
  · simp only; split_ifs <;> omega
  · have := dst_cases hm dst hc ht ⟨if j.val = 0 then m + 1 else j.val - 1, by split_ifs <;> omega⟩
    rw [Fin.ext_iff]
    simp only at this ⊢
    split_ifs at this ⊢ <;> omega
  · intro k hk h
    have := dst_cases hm dst hc ht k
    rw [Fin.ext_iff] at h ⊢
    simp only
    split_ifs <;> omega

lemma wv_left_kernel {S : Type} [CommRing S] (h2 : (2 : S) = 0) (hm : m + 2 ≤ n + 1)
    (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val) (x : Fin (n + 1) → S) :
    (pj n (fun k => k) dst x)ᵀ *ᵥ wv n m dst x = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pj, Matrix.of_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, zero_mul, Pi.zero_apply]
  rw [Finset.sum_ite_eq Finset.univ j]
  simp only [Finset.mem_univ, if_true]
  by_cases hj : j.val < m + 2
  · obtain ⟨p, hp, hpj, hu⟩ := pred_ex hm dst hc ht j hj
    have hsum : ∑ k : Fin (n + 1), (if j = dst k then x k * wv n m dst x k else 0)
        = x p * wv n m dst x p := by
      rw [Finset.sum_eq_single p]
      · rw [if_pos hpj.symm]
      · intro k _ hk
        by_cases hkj : j = dst k
        · rw [if_pos hkj]
          by_cases hkl : k.val < m + 2
          · exact absurd (hu k hkl hkj.symm) hk
          · simp [wv, hkl]
        · rw [if_neg hkj]
      · simp
    rw [hsum]
    have e1 := wv_mul hm dst hc ht x j hj
    have e2 := wv_mul' hm dst hc ht x p hp
    rw [hpj] at e2
    rw [mul_comm (x (dst j)) (wv n m dst x j), e1, e2]
    set Q := ∏ i : Fin (n + 1), (if i.val < m + 2 ∧ i ≠ j then x i else 1)
    linear_combination Q * h2
  · have hwj : wv n m dst x j = 0 := by simp [wv, hj]
    rw [hwj, mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hkj : j = dst k
    · rw [if_pos hkj]
      by_cases hkl : k.val < m + 2
      · have := dst_cases hm dst hc ht k
        rw [Fin.ext_iff] at hkj; omega
      · simp [wv, hkl]
    · rw [if_neg hkj]

lemma prod_decomp {S : Type} [CommRing S] (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → S) :
    ∏ k : Fin (n + 1), (if k.val ≤ m then x k else if k.val = m + 1 then 1 else x (dst k))
      = x ⟨0, by omega⟩ * wv n m dst x ⟨m + 1, by omega⟩ * Tv n m dst x := by
  have hd0 : (dst (⟨m + 1, by omega⟩ : Fin (n + 1))).val = 0 := by
    have := dst_cases hm dst hc ht (⟨m + 1, by omega⟩ : Fin (n + 1))
    simp only at this; omega
  have e0 : x ⟨0, by omega⟩ = ∏ k : Fin (n + 1), (if k = (⟨0, by omega⟩ : Fin (n + 1)) then x k else 1) := by
    rw [Finset.prod_ite_eq' Finset.univ _ x]; simp
  rw [e0, wv, if_pos (by simp), Tv, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  have hdk := dst_cases hm dst hc ht k
  simp only [Fin.ext_iff, ne_eq, hd0]
  split_ifs <;> first | (exfalso; omega) | ring | simp

lemma adj_formula {S : Type} [CommRing S] [IsDomain S] (h2 : (2 : S) = 0) (hm : m + 2 ≤ n + 1)
    (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → S) (hx : ∀ i, x i ≠ 0) (r k : Fin (n + 1)) :
    adjugate (pj n (fun k => k) dst x) r k = x r * wv n m dst x k * Tv n m dst x := by
  have hwk : wv n m dst x ⟨m + 1, by omega⟩ ≠ 0 := by
    rw [wv, if_pos (by simp)]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs
    · exact hx i
    · exact one_ne_zero
  apply adj_rank_one h2 _ x (wv n m dst x) (pj_mulVec h2 n _ dst x)
    (wv_left_kernel h2 hm dst hc ht x) ⟨0, by omega⟩ ⟨m + 1, by omega⟩ (hx _) hwk (Tv n m dst x)
  rw [adj_eq_col, bc_det h2 hm dst hc ht x, prod_decomp hm dst hc ht x]

lemma map_wv {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) (k : Fin (n + 1)) :
    φ (wv n m dst x k) = wv n m dst (fun i => φ (x i)) k := by
  simp only [wv, apply_ite φ, map_prod, map_one, map_zero]

lemma map_Tv {S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (dst : Fin (n + 1) → Fin (n + 1))
    (x : Fin (n + 1) → S) :
    φ (Tv n m dst x) = Tv n m dst (fun i => φ (x i)) := by
  simp only [Tv, apply_ite φ, map_prod, map_one]

lemma det_formula {R : Type} [CommRing R] (h2 : (2 : R) = 0) (hm : m + 2 ≤ n + 1)
    (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val)
    (x : Fin (n + 1) → R) (r : Fin (n + 1)) :
    (aj n (fun k => k) dst x r).det
      = x r * Tv n m dst x * ∑ k : Fin (n + 1), wv n m dst x k * ee (x k) (x (dst k)) := by
  by_cases h1 : (1 : R) = 0
  · haveI : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    exact Subsingleton.elim _ _
  obtain ⟨φ, hφ⟩ := exists_hom h1 h2 n x
  have hx : ∀ i, (MvPolynomial.X i : PR n) ≠ 0 := fun i => MvPolynomial.X_ne_zero i
  have hP : (aj n (fun k => k) dst (MvPolynomial.X : Fin (n + 1) → PR n) r).det
      = MvPolynomial.X r * Tv n m dst MvPolynomial.X *
        ∑ k : Fin (n + 1), wv n m dst MvPolynomial.X k *
          ee ((MvPolynomial.X : Fin (n + 1) → PR n) k) (MvPolynomial.X (dst k)) := by
    rw [aj_eq, det_updateCol_eq]
    simp only [adj_formula (two_P n) hm dst hc ht MvPolynomial.X hx]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hm' : φ.mapMatrix (aj n (fun k => k) dst (MvPolynomial.X : Fin (n + 1) → PR n) r)
      = aj n (fun k => k) dst x r := by
    ext k j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, aj, ee, Matrix.of_apply, map_add, map_mul,
      apply_ite φ, map_zero, hφ]
  have := RingHom.map_det φ (aj n (fun k => k) dst (MvPolynomial.X : Fin (n + 1) → PR n) r)
  rw [hm', hP] at this
  rw [← this]
  simp only [map_mul, map_sum, map_wv, map_Tv, hφ, ee, map_add]

lemma prod_castLE {S : Type} [CommMonoid S] (hm : m + 2 ≤ n + 1) (g : Fin (n + 1) → S)
    (hg : ∀ k : Fin (n + 1), m + 2 ≤ k.val → g k = 1) :
    ∏ k : Fin (n + 1), g k = ∏ k : Fin (m + 2), g (Fin.castLE hm k) := by
  have h := Finset.prod_map Finset.univ (Fin.castLEEmb hm) g
  have h' : ∏ k ∈ Finset.univ.map (Fin.castLEEmb hm), g k = ∏ k : Fin (n + 1), g k := by
    apply Finset.prod_subset (Finset.subset_univ _)
    intro k _ hk
    apply hg
    by_contra h
    apply hk
    rw [Finset.mem_map]
    exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; simp⟩
  rw [← h', h]
  rfl

lemma sum_castLE {S : Type} [AddCommMonoid S] (hm : m + 2 ≤ n + 1) (g : Fin (n + 1) → S)
    (hg : ∀ k : Fin (n + 1), m + 2 ≤ k.val → g k = 0) :
    ∑ k : Fin (n + 1), g k = ∑ k : Fin (m + 2), g (Fin.castLE hm k) := by
  have h := Finset.sum_map Finset.univ (Fin.castLEEmb hm) g
  have h' : ∑ k ∈ Finset.univ.map (Fin.castLEEmb hm), g k = ∑ k : Fin (n + 1), g k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    apply hg
    by_contra h
    apply hk
    rw [Finset.mem_map]
    exact ⟨⟨k.val, by omega⟩, Finset.mem_univ _, by ext; simp⟩
  rw [← h', h]
  rfl

lemma sum_conv {S : Type} [CommRing S] (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (x : Fin (n + 1) → S) :
    ∑ k : Fin (n + 1), wv n m dst x k * ee (x k) (x (dst k))
      = ∑ k : Fin (m + 2),
          (((Finset.univ : Finset (Fin (m + 2))).filter
              (fun j : Fin (m + 2) => j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2))).prod
            (fun j : Fin (m + 2) => x (Fin.castLE hm j))) *
          ee (x (Fin.castLE hm k)) (x (dst (Fin.castLE hm k))) := by
  rw [sum_castLE hm]
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    rw [wv, if_pos (by simp), prod_castLE hm]
    · rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro j _
      have hdk : (dst (Fin.castLE hm k)).val = (k.val + 1) % (m + 2) := by
        rw [hc _ (by simp)]; simp
      have hiff : ((Fin.castLE hm j).val < m + 2 ∧ Fin.castLE hm j ≠ Fin.castLE hm k ∧
          Fin.castLE hm j ≠ dst (Fin.castLE hm k)) ↔
          (j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2)) := by
        have : j.val < m + 2 := j.isLt
        have e2 : (Fin.castLE hm j ≠ dst (Fin.castLE hm k)) ↔ j.val ≠ (k.val + 1) % (m + 2) := by
          rw [← hdk, Ne, Ne, Fin.ext_iff]; simp
        have e1 : (Fin.castLE hm j ≠ Fin.castLE hm k) ↔ j.val ≠ k.val := by
          rw [Ne, Ne, Fin.ext_iff]; simp
        rw [e1, e2]
        simp [this]
      split_ifs <;> first | rfl | (exfalso; tauto)
    · intro k hk
      rw [if_neg]
      intro h; have := h.1; omega
  · intro k hk
    rw [wv, if_neg (by omega), zero_mul]

lemma Tv_pow {S : Type} [CommRing S] (dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → S) :
    Tv n m dst x = ∏ v : Fin (n + 1), x v ^
      (Finset.filter (fun a => dst a = v) (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val))).card := by
  have h1 : Tv n m dst x = ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val), x (dst k) := by
    rw [Tv, Finset.prod_filter]
  rw [h1, Finset.prod_comp]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro v _ hv
  have : (Finset.filter (fun a => dst a = v) (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha hav
    exact hv (Finset.mem_image.2 ⟨a, ha, hav⟩)
  rw [this, pow_zero]

lemma card_dst (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val) (v : Fin (n + 1)) :
    (Finset.univ.filter (fun k : Fin (n + 1) => dst k = v)).card
      = (Finset.filter (fun a => dst a = v) (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val))).card
        + (if v.val < m + 2 then 1 else 0) := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun k : Fin (n + 1) => dst k = v))
    (fun k : Fin (n + 1) => m + 2 ≤ k.val)
  rw [← h]
  have e1 : (Finset.univ.filter (fun k : Fin (n + 1) => dst k = v)).filter (fun k : Fin (n + 1) => m + 2 ≤ k.val)
      = (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val)).filter (fun a => dst a = v) := by
    ext k; simp [and_comm]
  rw [e1]
  congr 1
  by_cases hv : v.val < m + 2
  · obtain ⟨p, hp, hpv, hu⟩ := pred_ex hm dst hc ht v hv
    rw [if_pos hv, Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hk1, hk2⟩
      exact hu k (by omega) hk1
    · rintro rfl; exact ⟨hpv, by omega⟩
  · rw [if_neg hv, Finset.card_eq_zero]
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨hk1, hk2⟩
    have := dst_cases hm dst hc ht k
    rw [← hk1] at hv
    omega

lemma exp_eq (hm : m + 2 ≤ n + 1) (dst : Fin (n + 1) → Fin (n + 1))
    (hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2))
    (ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val) (v : Fin (n + 1)) :
    ((Finset.univ.filter (fun k : Fin (n + 1) => k = v)).card + (Finset.univ.filter (fun k : Fin (n + 1) => dst k = v)).card)
      = (Finset.filter (fun a => dst a = v) (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val))).card + 1
        + (if v.val < m + 2 then 1 else 0) := by
  rw [card_dst hm dst hc ht v]
  simp only [Finset.filter_eq', Finset.mem_univ, if_true, Finset.card_singleton]
  omega

end cycle

end PEqualNP.Outside.L_lib_7361_aux

open PEqualNP.Outside.L_lib_7361_aux in
theorem PEqualNP.Outside.L_lib_7361 : (∀ (R : Type) [CommRing R], (2 : R) = (0 : R) →
  let e (a b : R) : R := a * a + a * b + b * b
  let pureJac (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (fun k j : Fin (n + 1) =>
      (if j = src k then x (dst k) else (0 : R)) +
      (if j = dst k then x (src k) else (0 : R)))
  let augJac (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R)
      (r : Fin (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (fun k j : Fin (n + 1) =>
      if j = r then e (x (src k)) (x (dst k))
      else (if j = src k then x (dst k) else (0 : R)) +
           (if j = dst k then x (src k) else (0 : R)))
  (∀ (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R),
    Matrix.det (pureJac n src dst x) = (0 : R)) ∧
  (∀ (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R)
      (r1 r2 : Fin (n + 1)),
    x r2 * Matrix.det (augJac n src dst x r1) =
    x r1 * Matrix.det (augJac n src dst x r2)) ∧
  (∀ (n : ℕ) (src dst : Fin (n + 1) → Fin (n + 1)) (x : Fin (n + 1) → R)
      (r : Fin (n + 1)) (K : Finset (Fin (n + 1))),
    (∃ v : Fin (n + 1), v ∈ K) → r ∉ K →
    (∀ k : Fin (n + 1), src k ∈ K ↔ dst k ∈ K) →
    Matrix.det (augJac n src dst x r) = (0 : R)) ∧
  (∀ (n m : ℕ) (hm : m + 2 ≤ n + 1) (par : Fin (n + 1) → Fin (n + 1)),
    (∀ k : Fin (n + 1), m + 2 ≤ k.val → (par k).val < k.val) →
    ∀ (x : Fin (n + 1) → R) (r : Fin (n + 1)),
      let src (k : Fin (n + 1)) : Fin (n + 1) := k
      let dst (k : Fin (n + 1)) : Fin (n + 1) :=
        if k.val < m + 2 then
          ⟨(k.val + 1) % (m + 2),
           Nat.lt_of_lt_of_le (Nat.mod_lt (k.val + 1) (Nat.succ_pos (m + 1))) hm⟩
        else par k
      let deg (v : Fin (n + 1)) : ℕ :=
        ((Finset.univ : Finset (Fin (n + 1))).filter (fun k : Fin (n + 1) => src k = v)).card +
        ((Finset.univ : Finset (Fin (n + 1))).filter (fun k : Fin (n + 1) => dst k = v)).card
      let cycVert (k : Fin (m + 2)) : Fin (n + 1) :=
        ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm⟩
      let cycNext (k : Fin (m + 2)) : Fin (n + 1) :=
        ⟨(k.val + 1) % (m + 2),
         Nat.lt_of_lt_of_le (Nat.mod_lt (k.val + 1) (Nat.succ_pos (m + 1))) hm⟩
      Matrix.det (augJac n src dst x r) =
        x r *
        ((Finset.univ : Finset (Fin (n + 1))).prod (fun v : Fin (n + 1) =>
          x v ^ (if v.val < m + 2 then deg v - 2 else deg v - 1))) *
        ((Finset.univ : Finset (Fin (m + 2))).sum (fun k : Fin (m + 2) =>
          ((Finset.univ : Finset (Fin (m + 2))).filter (fun j : Fin (m + 2) =>
            j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2))).prod (fun j : Fin (m + 2) => x (cycVert j)) *
          e (x (cycVert k)) (x (cycNext k)))) ∧
      ((∀ v : Fin (n + 1), x v ^ (3 : ℕ) = (1 : R)) →
        Matrix.det (augJac n src dst x r) =
          x r *
          ((Finset.univ : Finset (Fin (n + 1))).prod (fun v : Fin (n + 1) => x v ^ (deg v - 1))) *
          ((Finset.univ : Finset (Fin (m + 2))).sum (fun k : Fin (m + 2) =>
            x (cycVert k) ^ (2 : ℕ) * x (cycNext k) ^ (2 : ℕ) * e (x (cycVert k)) (x (cycNext k))))))) := by
  intro R _ h2 e pureJac augJac
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n src dst x
    exact pj_det_zero h2 n src dst x
  · intro n src dst x r1 r2
    exact aj_det_swap h2 n src dst x r1 r2
  · intro n src dst x r K hne hr hK
    exact aj_det_zero h2 n src dst x r K hne hr hK
  · intro n m hm par hpar x r src dst deg cycVert cycNext
    have hc : ∀ k : Fin (n + 1), k.val < m + 2 → (dst k).val = (k.val + 1) % (m + 2) := by
      intro k hk
      show (if k.val < m + 2 then (⟨(k.val + 1) % (m + 2), _⟩ : Fin (n + 1)) else par k).val = _
      rw [if_pos hk]
    have ht : ∀ k : Fin (n + 1), m + 2 ≤ k.val → (dst k).val < k.val := by
      intro k hk
      show (if k.val < m + 2 then (⟨(k.val + 1) % (m + 2), _⟩ : Fin (n + 1)) else par k).val < _
      rw [if_neg (by omega)]
      exact hpar k hk
    have hdet : (augJac n src dst x r).det
        = x r * Tv n m dst x * ∑ k : Fin (n + 1), wv n m dst x k * ee (x k) (x (dst k)) :=
      det_formula h2 hm dst hc ht x r
    have hexp : ∀ v : Fin (n + 1), (if v.val < m + 2 then deg v - 2 else deg v - 1)
        = (Finset.filter (fun a => dst a = v) (Finset.univ.filter (fun k : Fin (n + 1) => m + 2 ≤ k.val))).card := by
      intro v
      have := exp_eq hm dst hc ht v
      have hdeg : deg v = (Finset.univ.filter (fun k : Fin (n + 1) => k = v)).card
          + (Finset.univ.filter (fun k : Fin (n + 1) => dst k = v)).card := rfl
      rw [hdeg]
      split_ifs at this ⊢ <;> omega
    have hTv : Tv n m dst x = ∏ v : Fin (n + 1), x v ^ (if v.val < m + 2 then deg v - 2 else deg v - 1) := by
      rw [Tv_pow]
      apply Finset.prod_congr rfl
      intro v _
      rw [hexp v]
    have hsum : ∑ k : Fin (n + 1), wv n m dst x k * ee (x k) (x (dst k))
        = ∑ k : Fin (m + 2),
          (∏ j with j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2), x (cycVert j)) *
            e (x (cycVert k)) (x (cycNext k)) := by
      rw [sum_conv hm dst hc x]
      apply Finset.sum_congr rfl
      intro k _
      have : cycNext k = dst (Fin.castLE hm k) := by
        rw [Fin.ext_iff]
        show (k.val + 1) % (m + 2) = _
        rw [hc _ (by simp)]; simp
      rw [this]
      rfl
    have h1 : (augJac n src dst x r).det
        = (x r * ∏ v, x v ^ (if v.val < m + 2 then deg v - 2 else deg v - 1)) *
          ∑ k : Fin (m + 2), (∏ j with j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2), x (cycVert j)) *
            e (x (cycVert k)) (x (cycNext k)) := by
      rw [hdet, hsum, hTv]
    refine ⟨h1, ?_⟩
    intro hcube
    set P : R := ∏ j : Fin (m + 2), x (cycVert j) with hP
    have hA : ∀ k : Fin (m + 2),
        (∏ j with j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2), x (cycVert j))
          = P * x (cycVert k) ^ 2 * x (cycNext k) ^ 2 := by
      intro k
      have hk' : (⟨(k.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) ≠ k := by
        rw [Ne, Fin.ext_iff]
        simp only
        by_cases h : k.val + 1 < m + 2
        · rw [Nat.mod_eq_of_lt h]; omega
        · have : k.val + 1 = m + 2 := by omega
          rw [this, Nat.mod_self]; omega
      set k' : Fin (m + 2) := ⟨(k.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩ with hk'def
      have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (m + 2)))
        (fun j : Fin (m + 2) => j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2))
        (fun j => x (cycVert j))
      have hpair : (Finset.univ.filter (fun j : Fin (m + 2) =>
          ¬ (j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2)))) = {k, k'} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, hk'def]
        omega
      rw [hpair, Finset.prod_pair hk'.symm] at hsplit
      have hk3 : x (cycVert k) ^ 3 = 1 := hcube _
      have hk4 : x (cycVert k') ^ 3 = 1 := hcube _
      have hcn : cycVert k' = cycNext k := rfl
      rw [hcn] at hsplit hk4
      have hk5 : x (cycNext k) ^ 3 = 1 := hk4
      rw [hP, ← hsplit]
      calc (∏ j with j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2), x (cycVert j))
          = (∏ j with j.val ≠ k.val ∧ j.val ≠ (k.val + 1) % (m + 2), x (cycVert j)) *
            (x (cycVert k) ^ 3 * x (cycNext k) ^ 3) := by rw [hk3, hk5]; ring
        _ = _ := by ring
    have hB : ∏ v : Fin (n + 1), x v ^ (deg v - 1)
        = (∏ v : Fin (n + 1), x v ^ (if v.val < m + 2 then deg v - 2 else deg v - 1)) * P := by
      have hPc : P = ∏ v : Fin (n + 1), (if v.val < m + 2 then x v else 1) := by
        rw [prod_castLE hm]
        · apply Finset.prod_congr rfl
          intro j _
          simp [cycVert, Fin.castLE]
        · intro k hk; rw [if_neg (by omega)]
      rw [hPc, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro v _
      have := exp_eq hm dst hc ht v
      have hdeg : deg v = (Finset.univ.filter (fun k : Fin (n + 1) => k = v)).card
          + (Finset.univ.filter (fun k : Fin (n + 1) => dst k = v)).card := rfl
      have hE := hexp v
      by_cases hv : v.val < m + 2
      · rw [if_pos hv, if_pos hv]
        have h2le : 2 ≤ deg v := by
          rw [hdeg]; simp only [if_pos hv] at this; omega
        have e1 : deg v - 1 = (deg v - 2) + 1 := by omega
        rw [e1, pow_succ]
      · rw [if_neg hv, if_neg hv]; ring
    rw [h1, hB]
    simp only [hA]
    have hs : ∑ k : Fin (m + 2), P * x (cycVert k) ^ 2 * x (cycNext k) ^ 2 * e (x (cycVert k)) (x (cycNext k))
        = P * ∑ k : Fin (m + 2), x (cycVert k) ^ 2 * x (cycNext k) ^ 2 * e (x (cycVert k)) (x (cycNext k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hs]
    ring
