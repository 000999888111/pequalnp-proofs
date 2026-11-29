import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61560

private lemma prod_coeff_zero_one {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (s.prod f).coeff 0 = 1 ∧ (s.prod f).coeff 1 = s.sum (fun i => (f i).coeff 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, (f i).coeff 0 = 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rcases ih hf_s with ⟨h0, h1⟩
    have hfa : (f a).coeff 0 = 1 := hf a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, hfa, h0, mul_one]
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hfa, h0, h1, add_comm]

private lemma prod_natDegree_le_card {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    (hf : ∀ i ∈ s, (f i).natDegree ≤ 1) :
    (s.prod f).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (Polynomial.natDegree_mul_le).trans ((add_le_add h1 h2).trans (by rw [add_comm]))

private lemma mul_coeff_top {p q : Polynomial ℚ} {m : ℕ} (hm : 1 ≤ m)
    (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ m - 1) :
    (p * q).coeff m = p.coeff 1 * q.coeff (m - 1) := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_eq_single 1 ?_ ?_
  · intro a ha hne
    rw [Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · subst ha0
      have hb : m - 1 < m := by omega
      have hqm : q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hb)
      simp only [Nat.sub_zero, hqm, mul_zero]
    · have ha2 : 1 < a := by omega
      have hpa : p.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp ha2)
      simp [hpa]
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr (by omega))

private lemma coeff_C_add_C_mul_X_pow (a b : ℚ) (k : ℕ) :
    ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff k = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlin : (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le b Polynomial.X).trans Polynomial.natDegree_X_le))
    have hp : ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree ≤ k := by
      calc
        ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).natDegree
            ≤ k * (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left k hlin
        _ = k := mul_one k
    have hpow : (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (k + 1) =
        (Polynomial.C a + Polynomial.C b * Polynomial.X) *
          (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k := by
      rw [pow_succ, mul_comm]
    rw [hpow, mul_coeff_top (Nat.succ_pos k) hlin hp]
    have hc1 : (Polynomial.C a + Polynomial.C b * Polynomial.X).coeff 1 = b := by
      simp [Polynomial.coeff_C_succ]
    rw [hc1]
    change b * ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ k).coeff k = b ^ (k + 1)
    rw [ih, pow_succ]
    ring

private lemma natDegree_two_eq_zero : (2 : Polynomial ℚ).natDegree = 0 := by
  rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2, Polynomial.natDegree_C]

private lemma natDegree_one_sub_X_le : (1 - Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))

private lemma natDegree_one_add_two_X_le : (1 + 2 * Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
  exact (Polynomial.natDegree_mul_le).trans (by
    rw [natDegree_two_eq_zero, zero_add]; exact Polynomial.natDegree_X_le)

private lemma natDegree_two_add_X_le : (2 + Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (by rw [natDegree_two_eq_zero]; exact Nat.zero_le _) Polynomial.natDegree_X_le)

private lemma natDegree_two_mul_one_sub_X_le :
    (2 * (1 - Polynomial.X) : Polynomial ℚ).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [natDegree_two_eq_zero, zero_add]
  exact natDegree_one_sub_X_le

private lemma fin3_add_right_cancel {a b c : Fin 3} (h : a + c = b + c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private noncomputable def scorePoly {n : ℕ} (G : SimpleGraph (Fin n)) : Polynomial ℚ :=
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
    (Finset.univ : Finset (Fin n)).prod (fun i =>
      if z i = 0 then 1 + 2 * Polynomial.X else 1 - Polynomial.X))

private lemma scorePoly_eval {n : ℕ} (G : SimpleGraph (Fin n)) (r : ℚ) :
    (scorePoly G).eval r =
      letI : ∀ P : Prop, Decidable P := Classical.propDecidable
      ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
        ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
        (Finset.univ : Finset (Fin n)).prod (fun i =>
          if z i = 0 then 1 + 2 * r else 1 - r)) := by
  classical
  simp only [scorePoly]
  rw [← Polynomial.coe_evalRingHom r, map_sum]
  refine Finset.sum_congr (by ext z; simp) (fun z _ => ?_)
  rw [map_prod (Polynomial.evalRingHom r)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

private lemma scorePoly_natDegree_le {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).natDegree ≤ n := by
  classical
  unfold scorePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun z _ => ?_)
  have hterm : ((Finset.univ : Finset (Fin n)).prod (fun i =>
      if z i = 0 then (1 + 2 * Polynomial.X : Polynomial ℚ) else 1 - Polynomial.X)).natDegree ≤
      (Finset.univ : Finset (Fin n)).card := by
    refine prod_natDegree_le_card Finset.univ
      (fun i => if z i = 0 then (1 + 2 * Polynomial.X : Polynomial ℚ) else 1 - Polynomial.X)
      (fun i _ => ?_)
    split_ifs
    · exact natDegree_one_add_two_X_le
    · exact natDegree_one_sub_X_le
  convert hterm.trans (by rw [Finset.card_fin])

private lemma scorePoly_coeff_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    (scorePoly G).coeff 1 = 0 := by
  classical
  let S := (Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
    ∀ i j, G.Adj i j → z i ≠ z j)
  let f : (Fin n → Fin 3) → ℚ := fun z =>
    (Finset.univ : Finset (Fin n)).sum (fun i => if z i = 0 then (2 : ℚ) else -1)
  have hcoeff : (scorePoly G).coeff 1 = S.sum f := by
    have hsp : scorePoly G = S.sum (fun z =>
        (Finset.univ : Finset (Fin n)).prod (fun i =>
          if z i = 0 then 1 + 2 * Polynomial.X else 1 - Polynomial.X)) := by
      unfold scorePoly
      refine Finset.sum_congr (by ext z; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and])
        (fun z _ => Finset.prod_congr rfl (fun i _ => by by_cases h : z i = 0 <;> simp [h]))
    rw [hsp, ← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Polynomial.lcoeff_apply]
    have h01 := prod_coeff_zero_one (Finset.univ : Finset (Fin n))
      (fun i => if z i = 0 then 1 + 2 * Polynomial.X else 1 - Polynomial.X) (fun i _ => by
        split_ifs <;> simp)
    rw [h01.2]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp [Polynomial.coeff_one]
  let shift : (Fin n → Fin 3) → (Fin n → Fin 3) := fun z i => z i + 1
  have hshift_mem : ∀ z ∈ S, shift z ∈ S := by
    intro z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    intro i j hij hEq
    exact hz i j hij (fin3_add_right_cancel hEq)
  have hshift_inj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, shift z₁ = shift z₂ → z₁ = z₂ := by
    intro z₁ _ z₂ _ hEq
    funext i
    exact fin3_add_right_cancel (congrFun hEq i)
  have hshift_surj : ∀ b ∈ S, ∃ a, ∃ (_ : a ∈ S), shift a = b := by
    intro z hz
    refine ⟨fun i => z i + 2, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      intro i j hij hEq
      exact hz i j hij (fin3_add_right_cancel hEq)
    · funext i
      dsimp only [shift]
      generalize z i = c
      fin_cases c <;> rfl
  have hsum1 : S.sum f = S.sum (fun z => f (shift z)) := by
    symm
    exact Finset.sum_bij (fun z _ => shift z) hshift_mem hshift_inj hshift_surj (fun _ _ => rfl)
  have hsum2 : S.sum f = S.sum (fun z => f (shift (shift z))) := by
    rw [hsum1]
    symm
    exact Finset.sum_bij (fun z _ => shift z) hshift_mem hshift_inj hshift_surj (fun _ _ => rfl)
  have hzero : S.sum (fun z => f z + f (shift z) + f (shift (shift z))) = 0 := by
    have hcongr : ∀ z ∈ S, f z + f (shift z) + f (shift (shift z)) = 0 := by
      intro z _
      dsimp only [f, shift]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hc : ∀ c : Fin 3,
          (if c = 0 then (2 : ℚ) else -1) +
          (if c + 1 = 0 then (2 : ℚ) else -1) +
          (if c + 1 + 1 = 0 then (2 : ℚ) else -1) = 0 := by
        intro c
        fin_cases c <;> simp <;> norm_num
      exact hc (z i)
    exact Finset.sum_eq_zero hcongr
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hzero
  linarith only [hcoeff, hsum1, hsum2, hzero]

private lemma scorePoly_bot (n : ℕ) :
    scorePoly (⊥ : SimpleGraph (Fin n)) = (3 : Polynomial ℚ) ^ n := by
  classical
  have hsum_eq : scorePoly (⊥ : SimpleGraph (Fin n)) =
      (Finset.univ : Finset (Fin n → Fin 3)).sum (fun z =>
        (Finset.univ : Finset (Fin n)).prod (fun i =>
          if z i = 0 then (1 + 2 * Polynomial.X : Polynomial ℚ) else 1 - Polynomial.X)) := by
    unfold scorePoly
    exact Finset.sum_congr (by ext z; simp) (fun z _ =>
      Finset.prod_congr rfl (fun i _ => by by_cases h : z i = 0 <;> simp [h]))
  rw [hsum_eq]
  have hpi : (Finset.univ : Finset (Fin n → Fin 3)) =
      Fintype.piFinset (fun _ : Fin n => (Finset.univ : Finset (Fin 3))) := by
    ext z; simp
  rw [hpi, ← Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Fin 3)))
    (fun _ c => if c = 0 then (1 + 2 * Polynomial.X : Polynomial ℚ) else 1 - Polynomial.X)]
  have h3 : (Finset.univ : Finset (Fin 3)).sum (fun c =>
      if c = 0 then (1 + 2 * Polynomial.X : Polynomial ℚ) else 1 - Polynomial.X) =
      (3 : Polynomial ℚ) := by
    rw [Fin.sum_univ_three]
    simp
    ring
  simp [h3]

private def starGraph (n m : ℕ) : SimpleGraph (Fin n) where
  Adj i j := (i.val = 0 ∧ 0 < j.val ∧ j.val < m) ∨ (j.val = 0 ∧ 0 < i.val ∧ i.val < m)
  symm := ⟨fun _ _ h => by rcases h with h | h; exacts [Or.inr h, Or.inl h]⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h0, hpos, _⟩ | ⟨h0, hpos, _⟩ <;> omega⟩

private lemma scorePoly_starGraph {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    scorePoly (starGraph n m) =
      (3 : Polynomial ℚ) ^ (n - m) *
        ((1 + 2 * Polynomial.X) * (2 * (1 - Polynomial.X)) ^ (m - 1) +
         2 * (1 - Polynomial.X) * (2 + Polynomial.X) ^ (m - 1)) := by
  classical
  have hn0 : 0 < n := by omega
  let center : Fin n := ⟨0, hn0⟩
  let allowed : Fin 3 → Fin n → Finset (Fin 3) := fun c i =>
    if i.val = 0 then {c} else if i.val < m then Finset.univ.erase c else Finset.univ
  have hmem : ∀ z : Fin n → Fin 3,
      (∀ i j, (starGraph n m).Adj i j → z i ≠ z j) ↔
        ∃ c : Fin 3, z ∈ Fintype.piFinset (allowed c) := by
    intro z
    constructor
    · intro hz
      refine ⟨z center, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      dsimp only [allowed]
      split_ifs with h0 hm
      · simp only [Finset.mem_singleton]
        congr 1
        ext
        exact h0
      · rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        have hpos : 0 < i.val := by omega
        exact (hz center i (Or.inl ⟨rfl, hpos, hm⟩)).symm
      · exact Finset.mem_univ _
    · rintro ⟨c, hzc⟩ i j hij
      rw [Fintype.mem_piFinset] at hzc
      have hzc0 : z center = c := by
        have := hzc center
        dsimp only [allowed] at this
        simpa [center] using this
      rcases hij with ⟨hi0, hjpos, hjm⟩ | ⟨hj0, hipos, him⟩
      · have hi : i = center := Fin.ext hi0
        have hj := hzc j
        dsimp only [allowed] at hj
        have hne0 : j.val ≠ 0 := by omega
        simp only [hne0, hjm, ↓reduceIte, Finset.mem_erase] at hj
        rw [hi, hzc0]
        exact hj.1.symm
      · have hj : j = center := Fin.ext hj0
        have hi := hzc i
        dsimp only [allowed] at hi
        have hne0 : i.val ≠ 0 := by omega
        simp only [hne0, him, ↓reduceIte, Finset.mem_erase] at hi
        rw [hj, hzc0]
        exact hi.1
  let F : Fin 3 → Polynomial ℚ := fun c =>
    if c = 0 then 1 + 2 * Polynomial.X else 1 - Polynomial.X
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3))
      (fun c => Fintype.piFinset (allowed c)) := by
    intro c₁ _ c₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Fintype.mem_piFinset] at hz₁ hz₂
    have h1 : z center = c₁ := by simpa [allowed, center] using hz₁ center
    have h2 : z center = c₂ := by simpa [allowed, center] using hz₂ center
    exact hne (h1.symm.trans h2)
  have hsum_biU : scorePoly (starGraph n m) =
      (Finset.univ : Finset (Fin 3)).sum (fun c =>
        (Fintype.piFinset (allowed c)).sum (fun z =>
          (Finset.univ : Finset (Fin n)).prod (fun i => F (z i)))) := by
    unfold scorePoly
    have hcongr : scorePoly (starGraph n m) =
        ((Finset.univ : Finset (Fin 3)).biUnion (fun c => Fintype.piFinset (allowed c))).sum
          (fun z => (Finset.univ : Finset (Fin n)).prod (fun i => F (z i))) := by
      unfold scorePoly
      refine Finset.sum_congr ?_ (fun z _ => Finset.prod_congr rfl (fun i _ => ?_))
      · ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        exact hmem z
      · dsimp only [F]
        by_cases h : z i = 0 <;> simp [h]
    exact hcongr.trans (Finset.sum_biUnion hdisj)
  have hprod_split : ∀ c : Fin 3,
      (Finset.univ : Finset (Fin n)).prod (fun i => (allowed c i).sum F) =
        F c * (if c = 0 then 2 * (1 - Polynomial.X) else 2 + Polynomial.X) ^ (m - 1) *
          (3 : Polynomial ℚ) ^ (n - m) := by
    intro c
    let s1 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < i.val ∧ i.val < m)
    let s2 : Finset (Fin n) := (Finset.univ : Finset (Fin n)).filter (fun i => m ≤ i.val)
    have hcard1 : s1.card = m - 1 := by
      have hbi : s1 = ((Finset.Ico 1 m).attach).image
          (fun k => (⟨k.1, by have := k.2; rw [Finset.mem_Ico] at this; omega⟩ : Fin n)) := by
        ext i
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
          exact ⟨h1, h2⟩
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => by
        ext; exact congrArg Fin.val h), Finset.card_attach, Nat.card_Ico]
    have hcard2 : s2.card = n - m := by
      have hbi : s2 = ((Finset.Ico m n).attach).image
          (fun k => (⟨k.1, by have := k.2; rw [Finset.mem_Ico] at this; omega⟩ : Fin n)) := by
        ext i
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        constructor
        · intro h1
          exact ⟨i.val, ⟨h1, i.isLt⟩, Fin.ext rfl⟩
        · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
          exact h1
      rw [hbi, Finset.card_image_of_injective _ (fun a b h => by
        ext; exact congrArg Fin.val h), Finset.card_attach, Nat.card_Ico]
    have hc1 : center ∉ s1 := by simp [s1, center]
    have hc2 : center ∉ s2 := by simp [s2, center]; omega
    have h12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega
    have huniv : (Finset.univ : Finset (Fin n)) = insert center (s1 ∪ s2) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, s1, s2, Finset.mem_filter,
        true_and, true_iff]
      by_cases h0 : i.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases hm : i.val < m
        · exact Or.inr (Or.inl ⟨by omega, hm⟩)
        · exact Or.inr (Or.inr (by omega))
    have hc12 : center ∉ s1 ∪ s2 := Finset.notMem_union.mpr ⟨hc1, hc2⟩
    rw [huniv, Finset.prod_insert hc12, Finset.prod_union h12]
    have hp0 : (allowed c center).sum F = F c := by
      simp [allowed, center]
    have hp1 : s1.prod (fun i => (allowed c i).sum F) =
        (if c = 0 then 2 * (1 - Polynomial.X) else 2 + Polynomial.X) ^ (m - 1) := by
      have hcongr : ∀ i ∈ s1, (allowed c i).sum F =
          (if c = 0 then 2 * (1 - Polynomial.X) else 2 + Polynomial.X) := by
        intro i hi
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne0 : i.val ≠ 0 := by omega
        dsimp only [allowed]
        simp only [hne0, hi.2, ↓reduceIte, Finset.sum_erase_eq_sub (Finset.mem_univ c)]
        have hall : (Finset.univ : Finset (Fin 3)).sum F = 3 := by
          rw [Fin.sum_univ_three]
          simp
          ring
        rw [hall]
        fin_cases c <;> dsimp only [F] <;> simp <;> ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard1]
    have hp2 : s2.prod (fun i => (allowed c i).sum F) = (3 : Polynomial ℚ) ^ (n - m) := by
      have hcongr : ∀ i ∈ s2, (allowed c i).sum F = 3 := by
        intro i hi
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hne0 : i.val ≠ 0 := by omega
        have hnm : ¬ i.val < m := by omega
        dsimp only [allowed]
        simp only [hne0, hnm, ↓reduceIte, Fin.sum_univ_three]
        simp [F]
        ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard2]
    rw [hp0, hp1, hp2]
    ring
  calc
    scorePoly (starGraph n m)
        = (Finset.univ : Finset (Fin 3)).sum (fun c =>
            (Fintype.piFinset (allowed c)).sum (fun z =>
              (Finset.univ : Finset (Fin n)).prod (fun i => F (z i)))) := hsum_biU
    _ = (Finset.univ : Finset (Fin 3)).sum (fun c =>
          (Finset.univ : Finset (Fin n)).prod (fun i => (allowed c i).sum F)) := by
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.prod_univ_sum]
    _ = (Finset.univ : Finset (Fin 3)).sum (fun c =>
          F c * (if c = 0 then 2 * (1 - Polynomial.X) else 2 + Polynomial.X) ^ (m - 1) *
            (3 : Polynomial ℚ) ^ (n - m)) :=
      Finset.sum_congr rfl (fun c _ => hprod_split c)
    _ = (3 : Polynomial ℚ) ^ (n - m) *
          ((1 + 2 * Polynomial.X) * (2 * (1 - Polynomial.X)) ^ (m - 1) +
           2 * (1 - Polynomial.X) * (2 + Polynomial.X) ^ (m - 1)) := by
      rw [Fin.sum_univ_three]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, F]
      ring

private lemma scorePoly_starGraph_natDegree_le {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (scorePoly (starGraph n m)).natDegree ≤ m := by
  rw [scorePoly_starGraph hm2 hmn]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h3 : ((3 : Polynomial ℚ) ^ (n - m)).natDegree = 0 := by
    have : (3 : Polynomial ℚ) ^ (n - m) = Polynomial.C ((3 : ℚ) ^ (n - m)) := by
      rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 3, ← map_pow]
    rw [this, Polynomial.natDegree_C]
  rw [h3, zero_add]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have hp := natDegree_one_add_two_X_le
    have hq : ((2 * (1 - Polynomial.X) : Polynomial ℚ) ^ (m - 1)).natDegree ≤ m - 1 := by
      calc
        ((2 * (1 - Polynomial.X) : Polynomial ℚ) ^ (m - 1)).natDegree
            ≤ (m - 1) * (2 * (1 - Polynomial.X) : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ (m - 1) * 1 := Nat.mul_le_mul_left (m - 1) natDegree_two_mul_one_sub_X_le
        _ = m - 1 := mul_one _
    have := add_le_add hp hq
    omega
  · refine (Polynomial.natDegree_mul_le).trans ?_
    have hp := natDegree_two_mul_one_sub_X_le
    have hq : ((2 + Polynomial.X : Polynomial ℚ) ^ (m - 1)).natDegree ≤ m - 1 := by
      calc
        ((2 + Polynomial.X : Polynomial ℚ) ^ (m - 1)).natDegree
            ≤ (m - 1) * (2 + Polynomial.X : Polynomial ℚ).natDegree :=
              Polynomial.natDegree_pow_le
        _ ≤ (m - 1) * 1 := Nat.mul_le_mul_left (m - 1) natDegree_two_add_X_le
        _ = m - 1 := mul_one _
    have := add_le_add hp hq
    omega

private lemma scorePoly_starGraph_coeff_ne_zero {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (scorePoly (starGraph n m)).coeff m ≠ 0 := by
  rw [scorePoly_starGraph hm2 hmn]
  have h3 : (3 : Polynomial ℚ) ^ (n - m) = Polynomial.C ((3 : ℚ) ^ (n - m)) := by
    rw [← map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 3, ← map_pow]
  rw [h3, Polynomial.coeff_C_mul]
  have h3ne : (3 : ℚ) ^ (n - m) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine mul_ne_zero h3ne ?_
  rw [Polynomial.coeff_add]
  have hm1 : 1 ≤ m := by omega
  have hp1 := natDegree_one_add_two_X_le
  have hq1 : ((2 * (1 - Polynomial.X) : Polynomial ℚ) ^ (m - 1)).natDegree ≤ m - 1 := by
    calc
      ((2 * (1 - Polynomial.X) : Polynomial ℚ) ^ (m - 1)).natDegree
          ≤ (m - 1) * (2 * (1 - Polynomial.X) : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_pow_le
      _ ≤ (m - 1) * 1 := Nat.mul_le_mul_left (m - 1) natDegree_two_mul_one_sub_X_le
      _ = m - 1 := mul_one _
  have hc1 : (((1 + 2 * Polynomial.X : Polynomial ℚ) *
      (2 * (1 - Polynomial.X) : Polynomial ℚ) ^ (m - 1))).coeff m =
      2 * (-2 : ℚ) ^ (m - 1) := by
    rw [mul_coeff_top hm1 hp1 hq1]
    have ha : (1 + 2 * Polynomial.X : Polynomial ℚ).coeff 1 = 2 := by
      simp [Polynomial.coeff_one]
    have hb_eq : (2 * (1 - Polynomial.X) : Polynomial ℚ) =
        Polynomial.C 2 + Polynomial.C (-2) * Polynomial.X := by
      have h2c : (2 : Polynomial ℚ) = Polynomial.C 2 :=
        (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm
      rw [h2c, Polynomial.C_neg]
      ring
    rw [ha, hb_eq, coeff_C_add_C_mul_X_pow]
  have hp2 := natDegree_two_mul_one_sub_X_le
  have hq2 : ((2 + Polynomial.X : Polynomial ℚ) ^ (m - 1)).natDegree ≤ m - 1 := by
    calc
      ((2 + Polynomial.X : Polynomial ℚ) ^ (m - 1)).natDegree
          ≤ (m - 1) * (2 + Polynomial.X : Polynomial ℚ).natDegree :=
            Polynomial.natDegree_pow_le
      _ ≤ (m - 1) * 1 := Nat.mul_le_mul_left (m - 1) natDegree_two_add_X_le
      _ = m - 1 := mul_one _
  have hc2 : (((2 * (1 - Polynomial.X) : Polynomial ℚ) *
      (2 + Polynomial.X : Polynomial ℚ) ^ (m - 1))).coeff m = -2 := by
    rw [mul_coeff_top hm1 hp2 hq2]
    have ha : (2 * (1 - Polynomial.X) : Polynomial ℚ).coeff 1 = -2 := by
      simp [Polynomial.coeff_one]
    have hb_eq : (2 + Polynomial.X : Polynomial ℚ) =
        Polynomial.C 2 + Polynomial.C 1 * Polynomial.X := by
      have h2c : (2 : Polynomial ℚ) = Polynomial.C 2 :=
        (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm
      rw [h2c, Polynomial.C_1, one_mul]
    rw [ha, hb_eq, coeff_C_add_C_mul_X_pow, one_pow, mul_one]
  rw [hc1, hc2]
  have hne : 2 * (-2 : ℚ) ^ (m - 1) + -2 ≠ 0 := by
    intro heq
    have hpow : (-2 : ℚ) ^ (m - 1) = 1 := by linarith
    have habs : |(-2 : ℚ) ^ (m - 1)| = (1 : ℚ) := by rw [hpow]; norm_num
    rw [abs_pow] at habs
    have h2 : (2 : ℚ) ^ (m - 1) = 1 := by simpa using habs
    have hge : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  exact hne

private def xVal {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : ℚ := (-(1 : ℚ) / 2) ^ (l i)

private def sVal {n : ℕ} (l : Fin n → ℕ) : ℚ :=
  (Finset.univ : Finset (Fin n)).sum (fun i => 1 / xVal l i)

private def wVal {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : ℚ :=
  ((Finset.univ : Finset (Fin n)).erase i).prod (fun j => xVal l j / (xVal l j - xVal l i)) /
    (sVal l * xVal l i)

private def normVal {n : ℕ} (l : Fin n → ℕ) : ℚ :=
  (Finset.univ : Finset (Fin n)).sum (fun i => |wVal l i|)

private lemma x_ne_zero (k : ℕ) : (-(1 : ℚ) / 2) ^ k ≠ 0 :=
  pow_ne_zero _ (by norm_num)

private lemma xVal_ne_zero {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : xVal l i ≠ 0 :=
  x_ne_zero (l i)

private lemma x_inj {n : ℕ} {l : Fin n → ℕ} (hl : Function.Injective l) :
    Function.Injective (xVal l) := by
  intro i j h
  have habs : |xVal l i| = |xVal l j| := congrArg abs h
  dsimp only [xVal] at habs
  rw [abs_pow, abs_pow] at habs
  have hhalf : |(-(1 : ℚ) / 2)| = (1 / 2 : ℚ) := by norm_num
  rw [hhalf] at habs
  have hpow : (2 : ℚ) ^ (l i) = (2 : ℚ) ^ (l j) := by
    have h1 : ((2 : ℚ) ^ (l i))⁻¹ = ((2 : ℚ) ^ (l j))⁻¹ := by
      simpa [one_div, inv_pow] using habs
    exact inv_injective h1
  have hmono : StrictMono (fun k : ℕ => (2 : ℚ) ^ k) :=
    pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)
  exact hl (hmono.injective hpow)

private lemma geom_half_sum (M : ℕ) :
    (Finset.range M).sum (fun k => (1 / 2 : ℚ) ^ k) = 2 - 2 * (1 / 2 : ℚ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma geom_quarter_sum (M : ℕ) :
    (Finset.range M).sum (fun k => (1 / 4 : ℚ) ^ k) = 4 / 3 - (4 / 3) * (1 / 4 : ℚ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_subset_half_lt {S : Finset ℕ} {m : ℕ} (hm : ∀ k ∈ S, m ≤ k) :
    S.sum (fun k => (1 / 2 : ℚ) ^ k) < 2 * (1 / 2 : ℚ) ^ m := by
  let M := S.sup id + 1
  have hsub : S ⊆ (Finset.range M).image (fun t => t + m) := by
    intro k hk
    rw [Finset.mem_image]
    have hkm := hm k hk
    have hkM : k < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
  have hle : S.sum (fun k => (1 / 2 : ℚ) ^ k) ≤
      ((Finset.range M).image (fun t => t + m)).sum (fun k => (1 / 2 : ℚ) ^ k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have himg : ((Finset.range M).image (fun t => t + m)).sum (fun k => (1 / 2 : ℚ) ^ k) =
      (1 / 2 : ℚ) ^ m * (Finset.range M).sum (fun t => (1 / 2 : ℚ) ^ t) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [pow_add]
    ring
  rw [himg, geom_half_sum] at hle
  have hpos : (0 : ℚ) < 2 * (1 / 2 : ℚ) ^ m * (1 / 2 : ℚ) ^ M := by positivity
  linarith

private lemma sum_subset_quarter_lt {S : Finset ℕ} {m : ℕ} (hm : ∀ k ∈ S, m ≤ k) :
    S.sum (fun k => (1 / 4 : ℚ) ^ k) < (4 / 3) * (1 / 4 : ℚ) ^ m := by
  let M := S.sup id + 1
  have hsub : S ⊆ (Finset.range M).image (fun t => t + m) := by
    intro k hk
    rw [Finset.mem_image]
    have hkm := hm k hk
    have hkM : k < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
    exact ⟨k - m, Finset.mem_range.mpr (by omega), by omega⟩
  have hle : S.sum (fun k => (1 / 4 : ℚ) ^ k) ≤
      ((Finset.range M).image (fun t => t + m)).sum (fun k => (1 / 4 : ℚ) ^ k) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have himg : ((Finset.range M).image (fun t => t + m)).sum (fun k => (1 / 4 : ℚ) ^ k) =
      (1 / 4 : ℚ) ^ m * (Finset.range M).sum (fun t => (1 / 4 : ℚ) ^ t) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [pow_add]
    ring
  rw [himg, geom_quarter_sum] at hle
  have hpos : (0 : ℚ) < (4 / 3) * (1 / 4 : ℚ) ^ m * (1 / 4 : ℚ) ^ M := by positivity
  linarith

private lemma one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - s.sum f ≤ s.prod (fun i => 1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    have ihs := ih hfs
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1a : 0 ≤ 1 - f a := by linarith
    have hs_nonneg : 0 ≤ s.sum f := Finset.sum_nonneg (fun i hi => (hfs i hi).1)
    have hmul : (1 - f a) * (1 - s.sum f) ≤ (1 - f a) * s.prod (fun i => 1 - f i) :=
      mul_le_mul_of_nonneg_left ihs h1a
    have hprod_nonneg : 0 ≤ f a * s.sum f := mul_nonneg hfa.1 hs_nonneg
    linarith

private lemma s_mul_x_max_bounds {n : ℕ} {l : Fin n → ℕ} (hl : Function.Injective l)
    (a : Fin n) (ha : ∀ j, j ≠ a → l j < l a) :
    (1 / 3 : ℚ) < sVal l * xVal l a ∧ sVal l * xVal l a < 2 := by
  have hmul : sVal l * xVal l a =
      1 + (Finset.univ.erase a).sum (fun j => (-(1 : ℚ) / 2) ^ (l a - l j)) := by
    dsimp only [sVal]
    rw [Finset.sum_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hxa : (1 / xVal l a) * xVal l a = 1 := one_div_mul_cancel (xVal_ne_zero l a)
    rw [hxa]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hja : j ≠ a := (Finset.mem_erase.mp hj).1
    have hlt : l j < l a := ha j hja
    have hsplit : xVal l a = xVal l j * (-(1 : ℚ) / 2) ^ (l a - l j) := by
      dsimp only [xVal]
      rw [← pow_add, Nat.add_sub_of_le hlt.le]
    rw [hsplit]
    have hxj : xVal l j ≠ 0 := xVal_ne_zero l j
    field_simp
  let S := (Finset.univ.erase a).image (fun j => l a - l j)
  have hinj : Set.InjOn (fun j => l a - l j) (Finset.univ.erase a : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 : l j₁ < l a := ha j₁ (Finset.mem_erase.mp hj₁).1
    have h2 : l j₂ < l a := ha j₂ (Finset.mem_erase.mp hj₂).1
    exact hl (by omega)
  have hS_eq : (Finset.univ.erase a).sum (fun j => (-(1 : ℚ) / 2) ^ (l a - l j)) =
      S.sum (fun h => (-(1 : ℚ) / 2) ^ h) := by
    symm
    exact Finset.sum_image hinj
  have hS_ge1 : ∀ h ∈ S, 1 ≤ h := by
    intro h hh
    rw [Finset.mem_image] at hh
    rcases hh with ⟨j, hj, rfl⟩
    have hlt := ha j (Finset.mem_erase.mp hj).1
    omega
  rw [hmul, hS_eq]
  refine ⟨?_, ?_⟩
  · have hsplit := Finset.sum_filter_add_sum_filter_not S (fun h => h % 2 = 0)
      (fun h => (-(1 : ℚ) / 2) ^ h)
    have heven : 0 ≤ (S.filter (fun h => h % 2 = 0)).sum (fun h => (-(1 : ℚ) / 2) ^ h) := by
      refine Finset.sum_nonneg (fun h hh => ?_)
      have hm2 : h % 2 = 0 := (Finset.mem_filter.mp hh).2
      rcases Nat.even_or_odd h with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]
        have hsq : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
        rw [hsq]
        positivity
      · omega
    let Sodd := S.filter (fun h => ¬ h % 2 = 0)
    let Todd := Sodd.image (fun h => h / 2)
    have hinj_odd : Set.InjOn (fun h => h / 2) (Sodd : Set ℕ) := by
      intro h₁ hh₁ h₂ hh₂ heq
      dsimp only at heq
      have hm1 : h₁ % 2 ≠ 0 := (Finset.mem_filter.mp hh₁).2
      have hm2 : h₂ % 2 ≠ 0 := (Finset.mem_filter.mp hh₂).2
      omega
    have hodd_eq : Sodd.sum (fun h => (-(1 : ℚ) / 2) ^ h) =
        - ((1 / 2 : ℚ) * Todd.sum (fun t => (1 / 4 : ℚ) ^ t)) := by
      have hcongr : Sodd.sum (fun h => (-(1 : ℚ) / 2) ^ h) =
          Sodd.sum (fun h => -((1 / 2 : ℚ) * (1 / 4 : ℚ) ^ (h / 2))) := by
        refine Finset.sum_congr rfl (fun h hh => ?_)
        have hm1 : h % 2 = 1 := by
          have := (Finset.mem_filter.mp hh).2
          omega
        have hk : h = 2 * (h / 2) + 1 := by omega
        conv_lhs => rw [hk]
        rw [pow_succ, pow_mul]
        have hsq : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
        rw [hsq]
        ring
      have himg : Todd.sum (fun t => (1 / 4 : ℚ) ^ t) =
          Sodd.sum (fun h => (1 / 4 : ℚ) ^ (h / 2)) := Finset.sum_image hinj_odd
      rw [hcongr, Finset.sum_neg_distrib, ← Finset.mul_sum, himg]
    have hTodd : Todd.sum (fun t => (1 / 4 : ℚ) ^ t) < 4 / 3 := by
      have := sum_subset_quarter_lt (S := Todd) (m := 0) (fun _ _ => Nat.zero_le _)
      simpa using this
    linarith only [hsplit, heven, hodd_eq, hTodd]
  · have hle_abs : S.sum (fun h => (-(1 : ℚ) / 2) ^ h) ≤ S.sum (fun h => (1 / 2 : ℚ) ^ h) := by
      refine Finset.sum_le_sum (fun h _ => ?_)
      have := le_abs_self ((-(1 : ℚ) / 2) ^ h)
      rwa [abs_pow, show |-(1 : ℚ) / 2| = (1 / 2 : ℚ) by norm_num] at this
    have hlt1 : S.sum (fun h => (1 / 2 : ℚ) ^ h) < 1 := by
      have := sum_subset_half_lt hS_ge1
      norm_num at this
      exact this
    linarith only [hle_abs, hlt1]

private lemma s_ne_zero {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l) :
    sVal l ≠ 0 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) l hne
  have ha' : ∀ j, j ≠ a → l j < l a := fun j hja =>
    lt_of_le_of_ne (ha j (Finset.mem_univ j)) (fun h => hja (hl h))
  have hb := (s_mul_x_max_bounds hl a ha').1
  intro hs0
  rw [hs0, zero_mul] at hb
  norm_num at hb

private lemma lagrange_eval_zero {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l)
    (f : Polynomial ℚ) (hf : f.natDegree < n) :
    f.eval 0 =
      (Finset.univ : Finset (Fin n)).sum (fun k => f.eval (xVal l k) * (sVal l * xVal l k * wVal l k)) := by
  let N : Fin n → Polynomial ℚ := fun k =>
    (Finset.univ.erase k).prod (fun j => Polynomial.C (xVal l j) - Polynomial.X)
  have hN_deg : ∀ k : Fin n, (N k).natDegree ≤ n - 1 := by
    intro k
    calc
      (N k).natDegree ≤ (Finset.univ.erase k : Finset (Fin n)).card := by
        refine prod_natDegree_le_card _ _ (fun j _ => ?_)
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      _ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  have hN_zero : ∀ k i : Fin n, i ≠ k → (N k).eval (xVal l i) = 0 := by
    intro k i hik
    simp only [N, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) ?_
    ring
  have hN_self : ∀ k : Fin n, (N k).eval (xVal l k) ≠ 0 := by
    intro k
    simp only [N, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    exact sub_ne_zero.mpr (fun heq => hjk (x_inj hl heq))
  let H : Polynomial ℚ := f - (Finset.univ : Finset (Fin n)).sum
    (fun k => Polynomial.C (f.eval (xVal l k) / (N k).eval (xVal l k)) * N k)
  have hH_deg : H.natDegree < n := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hf ?_)
    have hsum_deg : ((Finset.univ : Finset (Fin n)).sum
        (fun k => Polynomial.C (f.eval (xVal l k) / (N k).eval (xVal l k)) * N k)).natDegree ≤ n - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hc0 : (Polynomial.C (f.eval (xVal l k) / (N k).eval (xVal l k))).natDegree ≤ 0 := by
        rw [Polynomial.natDegree_C]
      exact (add_le_add hc0 (hN_deg k)).trans (by omega)
    omega
  have hH_eval : ∀ i : Fin n, H.eval (xVal l i) = 0 := by
    intro i
    have hev : H.eval (xVal l i) = f.eval (xVal l i) - (Finset.univ : Finset (Fin n)).sum
        (fun k => f.eval (xVal l k) / (N k).eval (xVal l k) * (N k).eval (xVal l i)) := by
      simp only [H, Polynomial.eval_sub]
      congr 1
      rw [← Polynomial.coe_evalRingHom (xVal l i), map_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp
    have hsum : (Finset.univ : Finset (Fin n)).sum
        (fun k => f.eval (xVal l k) / (N k).eval (xVal l k) * (N k).eval (xVal l i)) =
        f.eval (xVal l i) := by
      rw [Finset.sum_eq_single i]
      · exact div_mul_cancel₀ _ (hN_self i)
      · intro k _ hki
        rw [hN_zero k i hki.symm, mul_zero]
      · intro hi
        exfalso; exact hi (Finset.mem_univ i)
    rw [hev, hsum, sub_self]
  have hH_zero : H = 0 := by
    by_contra hne
    have hsub : (Finset.univ : Finset (Fin n)).image (xVal l) ⊆ H.roots.toFinset := by
      intro r hr
      rw [Finset.mem_image] at hr
      rcases hr with ⟨i, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hH_eval i
    have hcard : n ≤ H.natDegree := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
        _ = ((Finset.univ : Finset (Fin n)).image (xVal l)).card :=
          (Finset.card_image_of_injective _ (x_inj hl)).symm
        _ ≤ H.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ H.roots.card := Multiset.toFinset_card_le _
        _ ≤ H.natDegree := Polynomial.card_roots' H
    omega
  have h0 : H.eval 0 = 0 := by rw [hH_zero, Polynomial.eval_zero]
  have h0' : f.eval 0 - (Finset.univ : Finset (Fin n)).sum
      (fun k => f.eval (xVal l k) / (N k).eval (xVal l k) * (N k).eval 0) = H.eval 0 := by
    simp only [H, Polynomial.eval_sub]
    congr 1
    rw [← Polynomial.coe_evalRingHom 0, map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp
  rw [h0] at h0'
  have hsub0 : f.eval 0 = (Finset.univ : Finset (Fin n)).sum
      (fun k => f.eval (xVal l k) / (N k).eval (xVal l k) * (N k).eval 0) := sub_eq_zero.mp h0'
  rw [hsub0]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hs0 : sVal l ≠ 0 := s_ne_zero hn hl
  have hxk0 : xVal l k ≠ 0 := xVal_ne_zero l k
  have hw_eq : sVal l * xVal l k * wVal l k = (N k).eval 0 / (N k).eval (xVal l k) := by
    dsimp only [wVal, N]
    rw [mul_div_cancel₀ _ (mul_ne_zero hs0 hxk0)]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
      sub_zero]
    rw [Finset.prod_div_distrib]
  rw [hw_eq]
  ring

private lemma sum_w_eq_one {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l) :
    (Finset.univ : Finset (Fin n)).sum (wVal l) = 1 := by
  let g : Polynomial ℚ := (Finset.univ : Finset (Fin n)).prod
    (fun j => 1 - Polynomial.C (1 / xVal l j) * Polynomial.X)
  have hg_deg : g.natDegree ≤ n := by
    calc
      g.natDegree ≤ (Finset.univ : Finset (Fin n)).card := by
        refine prod_natDegree_le_card _ _ (fun j _ => ?_)
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le (1 / xVal l j) Polynomial.X).trans Polynomial.natDegree_X_le))
      _ = n := Finset.card_fin n
  have hg01 : g.coeff 0 = 1 ∧ g.coeff 1 = -sVal l := by
    have h := prod_coeff_zero_one (Finset.univ : Finset (Fin n))
      (fun j => 1 - Polynomial.C (1 / xVal l j) * Polynomial.X) (fun j _ => by simp)
    refine ⟨h.1, ?_⟩
    rw [h.2]
    have hcongr : (Finset.univ : Finset (Fin n)).sum
        (fun j => (1 - Polynomial.C (1 / xVal l j) * Polynomial.X).coeff 1) =
        (Finset.univ : Finset (Fin n)).sum (fun j => -(1 / xVal l j)) :=
      Finset.sum_congr rfl (fun j _ => by simp [Polynomial.coeff_one])
    rw [hcongr, Finset.sum_neg_distrib]
    rfl
  have hg_eval : ∀ k : Fin n, g.eval (xVal l k) = 0 := by
    intro k
    simp only [g, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    rw [one_div_mul_cancel (xVal_ne_zero l k), sub_self]
  let f : Polynomial ℚ := (1 - g).divX
  have hf_deg : f.natDegree < n := by
    have h1g : (1 - g).natDegree ≤ n := (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hg_deg)
    have hd : f.natDegree = (1 - g).natDegree - 1 := Polynomial.natDegree_divX_eq_natDegree_tsub_one
    omega
  have hf_mul : Polynomial.X * f = 1 - g := by
    have h := Polynomial.X_mul_divX_add (1 - g)
    have hc0 : (1 - g).coeff 0 = 0 := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one]
      simp only [↓reduceIte, hg01.1, sub_self]
    rw [hc0, Polynomial.C_0, add_zero] at h
    exact h
  have hf_eval0 : f.eval 0 = sVal l := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simp only [f, Polynomial.coeff_divX, Polynomial.coeff_sub, Polynomial.coeff_one]
    norm_num
    linarith [hg01.2]
  have hf_eval : ∀ k : Fin n, f.eval (xVal l k) = 1 / xVal l k := by
    intro k
    have hmul := congrArg (Polynomial.eval (xVal l k)) hf_mul
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, hg_eval k, sub_zero] at hmul
    exact eq_one_div_of_mul_eq_one_right hmul
  have hlag := lagrange_eval_zero hn hl f hf_deg
  rw [hf_eval0] at hlag
  have hsum : (Finset.univ : Finset (Fin n)).sum
      (fun k => f.eval (xVal l k) * (sVal l * xVal l k * wVal l k)) =
      sVal l * (Finset.univ : Finset (Fin n)).sum (wVal l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hf_eval k]
    have hxk : xVal l k ≠ 0 := xVal_ne_zero l k
    field_simp
  rw [hsum] at hlag
  have hs0 : sVal l ≠ 0 := s_ne_zero hn hl
  exact mul_left_cancel₀ hs0 (by simpa [mul_one] using hlag.symm)

private lemma sum_w_mul_x_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ}
    (hl : Function.Injective l) {m : ℕ} (hm2 : 2 ≤ m) (hmn : m ≤ n) :
    (Finset.univ : Finset (Fin n)).sum (fun k => wVal l k * (xVal l k) ^ m) = 0 := by
  let f : Polynomial ℚ := Polynomial.X ^ (m - 1)
  have hf_deg : f.natDegree < n := by
    have : f.natDegree ≤ m - 1 := Polynomial.natDegree_X_pow_le (m - 1)
    omega
  have hf0 : f.eval 0 = 0 := by
    have hm1 : m - 1 ≠ 0 := by omega
    simp [f, zero_pow hm1]
  have hlag := lagrange_eval_zero hn hl f hf_deg
  rw [hf0] at hlag
  have hsum : (Finset.univ : Finset (Fin n)).sum
      (fun k => f.eval (xVal l k) * (sVal l * xVal l k * wVal l k)) =
      sVal l * (Finset.univ : Finset (Fin n)).sum (fun k => wVal l k * (xVal l k) ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [f, Polynomial.eval_pow, Polynomial.eval_X]
    have hpow : (xVal l k) ^ (m - 1) * xVal l k = (xVal l k) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      (xVal l k) ^ (m - 1) * (sVal l * xVal l k * wVal l k) =
          sVal l * (wVal l k * ((xVal l k) ^ (m - 1) * xVal l k)) := by ring
      _ = sVal l * (wVal l k * (xVal l k) ^ m) := by rw [hpow]
  rw [hsum] at hlag
  have hs0 : sVal l ≠ 0 := s_ne_zero hn hl
  exact mul_left_cancel₀ hs0 (by simpa using hlag.symm)

private lemma w_eval_scorePoly {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l)
    (G : SimpleGraph (Fin n)) :
    (Finset.univ : Finset (Fin n)).sum (fun i => wVal l i * (scorePoly G).eval (xVal l i)) =
      (scorePoly G).eval 0 := by
  let P := scorePoly G
  have hP_deg : P.natDegree ≤ n := scorePoly_natDegree_le G
  have hP_c1 : P.coeff 1 = 0 := scorePoly_coeff_one G
  have hP_expand : ∀ r : ℚ, P.eval r =
      (Finset.range (n + 1)).sum (fun m => P.coeff m * r ^ m) := by
    intro r
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg)]
  calc
    (Finset.univ : Finset (Fin n)).sum (fun i => wVal l i * P.eval (xVal l i))
        = (Finset.univ : Finset (Fin n)).sum (fun i =>
            wVal l i * (Finset.range (n + 1)).sum (fun m => P.coeff m * (xVal l i) ^ m)) := by
          refine Finset.sum_congr rfl (fun i _ => by rw [hP_expand])
    _ = (Finset.range (n + 1)).sum (fun m =>
          P.coeff m * (Finset.univ : Finset (Fin n)).sum (fun i => wVal l i * (xVal l i) ^ m)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ = P.coeff 0 * (Finset.univ : Finset (Fin n)).sum (wVal l) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m hm hm0
          rw [Finset.mem_range] at hm
          by_cases hm1 : m = 1
          · simp [hm1, hP_c1]
          · have hm2 : 2 ≤ m := by omega
            rw [sum_w_mul_x_pow_eq_zero hn hl hm2 (by omega), mul_zero]
        · intro h0
          exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos n))
    _ = P.eval 0 := by
        rw [sum_w_eq_one hn hl, mul_one, Polynomial.coeff_zero_eq_eval_zero]

private lemma u_eq_w_of_scorePoly {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l)
    (u : Fin n → ℚ)
    (hu : ∀ G : SimpleGraph (Fin n),
      (Finset.univ : Finset (Fin n)).sum (fun i => u i * (scorePoly G).eval (xVal l i)) =
        (scorePoly G).eval 0) :
    u = wVal l := by
  let d : Fin n → ℚ := fun i => u i - wVal l i
  have hd_score : ∀ G : SimpleGraph (Fin n),
      (Finset.univ : Finset (Fin n)).sum (fun i => d i * (scorePoly G).eval (xVal l i)) = 0 := by
    intro G
    calc
      (Finset.univ : Finset (Fin n)).sum (fun i => d i * (scorePoly G).eval (xVal l i))
          = (Finset.univ : Finset (Fin n)).sum (fun i => u i * (scorePoly G).eval (xVal l i)) -
            (Finset.univ : Finset (Fin n)).sum (fun i => wVal l i * (scorePoly G).eval (xVal l i)) := by
          simp only [d, sub_mul, Finset.sum_sub_distrib]
      _ = (scorePoly G).eval 0 - (scorePoly G).eval 0 := by
          rw [hu G, w_eval_scorePoly hn hl G]
      _ = 0 := sub_self _
  have hd0 : (Finset.univ : Finset (Fin n)).sum d = 0 := by
    have hbot := hd_score (⊥ : SimpleGraph (Fin n))
    rw [scorePoly_bot] at hbot
    simp only [Polynomial.eval_pow, Polynomial.eval_ofNat] at hbot
    rw [← Finset.sum_mul] at hbot
    exact mul_right_cancel₀ (pow_ne_zero n (by norm_num : (3 : ℚ) ≠ 0)) (by simpa using hbot)
  have hd_pow : ∀ m : ℕ, m ≤ n → m ≠ 1 →
      (Finset.univ : Finset (Fin n)).sum (fun i => d i * (xVal l i) ^ m) = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn hm1
      by_cases hm0 : m = 0
      · subst hm0; simpa using hd0
      · have hm2 : 2 ≤ m := by omega
        have hstar := hd_score (starGraph n m)
        have hdeg := scorePoly_starGraph_natDegree_le hm2 hmn
        have hc1 := scorePoly_coeff_one (starGraph n m)
        have hctop := scorePoly_starGraph_coeff_ne_zero hm2 hmn
        have hexp : (Finset.univ : Finset (Fin n)).sum
            (fun i => d i * (scorePoly (starGraph n m)).eval (xVal l i)) =
            (Finset.range (m + 1)).sum (fun k =>
              (scorePoly (starGraph n m)).coeff k *
                (Finset.univ : Finset (Fin n)).sum (fun i => d i * (xVal l i) ^ k)) := by
          simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => by ring))
        rw [hexp] at hstar
        have hsingle : (Finset.range (m + 1)).sum (fun k =>
            (scorePoly (starGraph n m)).coeff k *
              (Finset.univ : Finset (Fin n)).sum (fun i => d i * (xVal l i) ^ k)) =
            (scorePoly (starGraph n m)).coeff m *
              (Finset.univ : Finset (Fin n)).sum (fun i => d i * (xVal l i) ^ m) := by
          rw [Finset.sum_eq_single m]
          · intro k hk hkm
            rw [Finset.mem_range] at hk
            have hkl : k < m := by omega
            by_cases hk1 : k = 1
            · simp [hk1, hc1]
            · rw [ih k hkl (by omega) hk1, mul_zero]
          · intro hm_mem
            exfalso; exact hm_mem (Finset.mem_range.mpr (Nat.lt_succ_self m))
        rw [hsingle] at hstar
        exact mul_left_cancel₀ hctop (by simpa using hstar)
  let g : Polynomial ℚ := (Finset.univ : Finset (Fin n)).prod
    (fun j => 1 - Polynomial.C (1 / xVal l j) * Polynomial.X)
  have hg_deg : g.natDegree ≤ n := by
    calc
      g.natDegree ≤ (Finset.univ : Finset (Fin n)).card := by
        refine prod_natDegree_le_card _ _ (fun j _ => ?_)
        exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le (1 / xVal l j) Polynomial.X).trans Polynomial.natDegree_X_le))
      _ = n := Finset.card_fin n
  have hg1 : g.coeff 1 = -sVal l := by
    have h := prod_coeff_zero_one (Finset.univ : Finset (Fin n))
      (fun j => 1 - Polynomial.C (1 / xVal l j) * Polynomial.X) (fun j _ => by simp)
    rw [h.2]
    have hcongr : (Finset.univ : Finset (Fin n)).sum
        (fun j => (1 - Polynomial.C (1 / xVal l j) * Polynomial.X).coeff 1) =
        (Finset.univ : Finset (Fin n)).sum (fun j => -(1 / xVal l j)) :=
      Finset.sum_congr rfl (fun j _ => by simp [Polynomial.coeff_one])
    rw [hcongr, Finset.sum_neg_distrib]
    rfl
  have hg_eval : ∀ i : Fin n, g.eval (xVal l i) = 0 := by
    intro i
    simp only [g, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [one_div_mul_cancel (xVal_ne_zero l i), sub_self]
  ext k
  have hk_eq : d k = 0 := by
    let Nk : Polynomial ℚ := (Finset.univ.erase k).prod (fun j => Polynomial.C (xVal l j) - Polynomial.X)
    have hNk_deg : Nk.natDegree ≤ n := by
      calc
        Nk.natDegree ≤ (Finset.univ.erase k : Finset (Fin n)).card := by
          refine prod_natDegree_le_card _ _ (fun j _ => ?_)
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        _ ≤ n := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
          omega
    have hNk_zero : ∀ i : Fin n, i ≠ k → Nk.eval (xVal l i) = 0 := by
      intro i hik
      simp only [Nk, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) ?_
      ring
    have hNk_self : Nk.eval (xVal l k) ≠ 0 := by
      simp only [Nk, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact sub_ne_zero.mpr (fun heq => (Finset.mem_erase.mp hj).1 (x_inj hl heq))
    let Pk : Polynomial ℚ := Polynomial.C (sVal l) * Nk + Polynomial.C (Nk.coeff 1) * g
    have hPk_deg : Pk.natDegree ≤ n := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_C, zero_add]
          exact hNk_deg)
      · exact (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_C, zero_add]
          exact hg_deg)
    have hPk_c1 : Pk.coeff 1 = 0 := by
      simp only [Pk, Polynomial.coeff_add, Polynomial.coeff_C_mul, hg1]
      ring
    have hPk_sum0 : (Finset.univ : Finset (Fin n)).sum (fun i => d i * Pk.eval (xVal l i)) = 0 := by
      calc
        (Finset.univ : Finset (Fin n)).sum (fun i => d i * Pk.eval (xVal l i))
            = (Finset.range (n + 1)).sum (fun m =>
                Pk.coeff m * (Finset.univ : Finset (Fin n)).sum (fun i => d i * (xVal l i) ^ m)) := by
              simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPk_deg), Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun i _ => by ring))
        _ = 0 := by
            refine Finset.sum_eq_zero (fun m hm => ?_)
            rw [Finset.mem_range] at hm
            by_cases hm1 : m = 1
            · simp [hm1, hPk_c1]
            · rw [hd_pow m (by omega) hm1, mul_zero]
    have hPk_single : (Finset.univ : Finset (Fin n)).sum (fun i => d i * Pk.eval (xVal l i)) =
        d k * (sVal l * Nk.eval (xVal l k)) := by
      rw [Finset.sum_eq_single k]
      · simp [Pk, hg_eval k]
      · intro i _ hik
        simp [Pk, hNk_zero i hik, hg_eval i]
      · intro hkmem
        exfalso; exact hkmem (Finset.mem_univ k)
    rw [hPk_single] at hPk_sum0
    have hsNk : sVal l * Nk.eval (xVal l k) ≠ 0 := mul_ne_zero (s_ne_zero hn hl) hNk_self
    exact (mul_eq_zero.mp hPk_sum0).resolve_right hsNk
  exact sub_eq_zero.mp hk_eq

private lemma abs_one_sub_neg_two_pow_ge (m : ℕ) (hm : 1 ≤ m) :
    (3 / 4 : ℚ) * (2 : ℚ) ^ m ≤ |1 - (-2 : ℚ) ^ m| := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · norm_num
  · have htri : (2 : ℚ) ^ m - 1 ≤ |1 - (-2 : ℚ) ^ m| := by
      have h1 : |(-2 : ℚ) ^ m| - |(1 : ℚ)| ≤ |(-2 : ℚ) ^ m - 1| := abs_sub_abs_le_abs_sub _ _
      rw [abs_sub_comm] at h1
      rw [abs_pow] at h1
      norm_num at h1
      linarith
    have hpow : (4 : ℚ) ≤ (2 : ℚ) ^ m := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hm2
      norm_num at this
      exact this
    linarith

private lemma prod_other_factors_le {n : ℕ} {l : Fin n → ℕ} (hl : Function.Injective l)
    (a i : Fin n) :
    ((Finset.univ.erase a).erase i).prod (fun j => |xVal l j / (xVal l j - xVal l i)|) ≤ 3 / 2 := by
  let T := (Finset.univ.erase a).erase i
  let E := T.filter (fun j => l j < l i ∧ (l i - l j) % 2 = 0)
  have hfactor : ∀ j ∈ T,
      |xVal l j / (xVal l j - xVal l i)| ≤
        if j ∈ E then (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹ else 1 := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hneq : l j ≠ l i := fun h => hji (hl h)
    have hsub_eq : xVal l j / (xVal l j - xVal l i) = (1 - xVal l i / xVal l j)⁻¹ := by
      have hxj : xVal l j ≠ 0 := xVal_ne_zero l j
      have hsub : xVal l j - xVal l i ≠ 0 := sub_ne_zero.mpr (fun h => hji (x_inj hl h))
      field_simp
    rw [hsub_eq, abs_inv]
    by_cases hlt : l i < l j
    · have hnotE : j ∉ E := by simp [E]; intro h; omega
      simp only [hnotE, ↓reduceIte]
      have hm1 : 1 ≤ l j - l i := by omega
      have hdiv : xVal l i / xVal l j = (-2 : ℚ) ^ (l j - l i) := by
        have hxj_eq : xVal l j = xVal l i * (-(1 : ℚ) / 2) ^ (l j - l i) := by
          dsimp only [xVal]
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hxj_eq]
        have hxi : xVal l i ≠ 0 := xVal_ne_zero l i
        have hp : (-(1 : ℚ) / 2) ^ (l j - l i) ≠ 0 := x_ne_zero _
        field_simp
        rw [← mul_pow]
        norm_num
      rw [hdiv]
      have hge1 : (1 : ℚ) ≤ |1 - (-2 : ℚ) ^ (l j - l i)| := by
        have h := abs_one_sub_neg_two_pow_ge (l j - l i) hm1
        have h2 : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (l j - l i) := pow_le_pow_right₀ (by norm_num) hm1
        linarith
      exact inv_le_one_of_one_le₀ hge1
    · have hlt2 : l j < l i := by omega
      have hdiv : xVal l i / xVal l j = (-(1 : ℚ) / 2) ^ (l i - l j) := by
        have hxi_eq : xVal l i = xVal l j * (-(1 : ℚ) / 2) ^ (l i - l j) := by
          dsimp only [xVal]
          rw [← pow_add, Nat.add_sub_of_le hlt2.le]
        rw [hxi_eq, mul_div_cancel_left₀ _ (xVal_ne_zero l j)]
      rw [hdiv]
      by_cases heven : (l i - l j) % 2 = 0
      · have hmemE : j ∈ E := Finset.mem_filter.mpr ⟨hj, hlt2, heven⟩
        simp only [hmemE, ↓reduceIte]
        have hk : l i - l j = 2 * ((l i - l j) / 2) := by omega
        have hpow_eq : (-(1 : ℚ) / 2) ^ (l i - l j) = (1 / 4 : ℚ) ^ ((l i - l j) / 2) := by
          conv_lhs => rw [hk, pow_mul]
          norm_num
        rw [hpow_eq]
        have hpos : 0 < 1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2) := by
          have hle : (1 / 4 : ℚ) ^ ((l i - l j) / 2) ≤ (1 / 4 : ℚ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          linarith
        rw [abs_of_pos hpos]
      · have hnotE : j ∉ E := by simp [E, heven]
        simp only [hnotE, ↓reduceIte]
        have hk : l i - l j = 2 * ((l i - l j) / 2) + 1 := by omega
        have hneg : (-(1 : ℚ) / 2) ^ (l i - l j) ≤ 0 := by
          rw [hk, pow_succ, pow_mul]
          have hsq : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
          rw [hsq]
          have : 0 ≤ (1 / 4 : ℚ) ^ ((l i - l j) / 2) := by positivity
          linarith
        have hge1 : 1 ≤ |1 - (-(1 : ℚ) / 2) ^ (l i - l j)| := by
          have : 1 ≤ 1 - (-(1 : ℚ) / 2) ^ (l i - l j) := by linarith
          exact le_trans this (le_abs_self _)
        exact inv_le_one_of_one_le₀ hge1
  have hprod_le : T.prod (fun j => |xVal l j / (xVal l j - xVal l i)|) ≤
      T.prod (fun j => if j ∈ E then (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹ else 1) :=
    Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hfactor
  have hprod_eq : T.prod (fun j => if j ∈ E then (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹ else 1) =
      (E.prod (fun j => 1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2)))⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => j ∈ E)]
    have h1 : (T.filter (fun j => j ∈ E)).prod
        (fun j => if j ∈ E then (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹ else 1) =
        E.prod (fun j => (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹) := by
      have hf : T.filter (fun j => j ∈ E) = E := by ext j; simp [E]
      rw [hf]
      refine Finset.prod_congr rfl (fun j hj => by simp [hj])
    have h2 : (T.filter (fun j => j ∉ E)).prod
        (fun j => if j ∈ E then (1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2))⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one (fun j hj => ?_)
      have hnot := (Finset.mem_filter.mp hj).2
      simp [hnot]
    rw [h1, h2, mul_one, Finset.prod_inv_distrib]
  let H := E.image (fun j => (l i - l j) / 2)
  have hinj_E : Set.InjOn (fun j => (l i - l j) / 2) (E : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp hj₁).2
    have h2 := (Finset.mem_filter.mp hj₂).2
    have hlt1 : l j₁ < l i := h1.1
    have hmod1 : (l i - l j₁) % 2 = 0 := h1.2
    have hlt2 : l j₂ < l i := h2.1
    have hmod2 : (l i - l j₂) % 2 = 0 := h2.2
    exact hl (by omega)
  have hH_prod : E.prod (fun j => 1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2)) =
      H.prod (fun h => 1 - (1 / 4 : ℚ) ^ h) := by
    symm
    exact Finset.prod_image hinj_E
  have hH_ge1 : ∀ h ∈ H, 1 ≤ h := by
    intro h hh
    rw [Finset.mem_image] at hh
    rcases hh with ⟨j, hj, rfl⟩
    have h1 := (Finset.mem_filter.mp hj).2
    have hlt : l j < l i := h1.1
    have hmod : (l i - l j) % 2 = 0 := h1.2
    omega
  have hH2_ge : (11 / 12 : ℚ) ≤ (H.erase 1).prod (fun h => 1 - (1 / 4 : ℚ) ^ h) := by
    have hweier := one_sub_sum_le_prod (H.erase 1) (fun h => (1 / 4 : ℚ) ^ h) (fun h hh => by
      have hh1 : 1 ≤ h := hH_ge1 h (Finset.mem_erase.mp hh).2
      refine ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩)
    have hsum_lt : (H.erase 1).sum (fun h => (1 / 4 : ℚ) ^ h) < 1 / 12 := by
      have hge2 : ∀ h ∈ H.erase 1, 2 ≤ h := fun h hh => by
        have hne1 : h ≠ 1 := (Finset.mem_erase.mp hh).1
        have hge1 := hH_ge1 h (Finset.mem_erase.mp hh).2
        omega
      have := sum_subset_quarter_lt hge2
      norm_num at this
      exact this
    linarith
  have hH_ge : (2 / 3 : ℚ) ≤ H.prod (fun h => 1 - (1 / 4 : ℚ) ^ h) := by
    by_cases h1 : 1 ∈ H
    · rw [← Finset.mul_prod_erase H _ h1]
      have h1v : 1 - (1 / 4 : ℚ) ^ 1 = 3 / 4 := by norm_num
      rw [h1v]
      linarith
    · have her : H.erase 1 = H := Finset.erase_eq_of_notMem h1
      rw [← her]
      linarith
  have hinv_le : (H.prod (fun h => 1 - (1 / 4 : ℚ) ^ h))⁻¹ ≤ 3 / 2 := by
    have hle : (2 / 3 : ℚ)⁻¹ ≥ (H.prod (fun h => 1 - (1 / 4 : ℚ) ^ h))⁻¹ :=
      inv_anti₀ (by norm_num) hH_ge
    linarith
  calc
    T.prod (fun j => |xVal l j / (xVal l j - xVal l i)|)
        ≤ (E.prod (fun j => 1 - (1 / 4 : ℚ) ^ ((l i - l j) / 2)))⁻¹ := hprod_eq ▸ hprod_le
    _ = (H.prod (fun h => 1 - (1 / 4 : ℚ) ^ h))⁻¹ := by rw [hH_prod]
    _ ≤ 3 / 2 := hinv_le

private lemma prod_other_runnerup_ge {n : ℕ} {l : Fin n → ℕ} (hl : Function.Injective l)
    (a b : Fin n) (hb : ∀ j, j ≠ a → l j ≤ l b) :
    ((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) > 0 ∧
      (1 / 3 : ℚ) ≤ ((Finset.univ.erase a).erase b).prod (fun j => |xVal l j / (xVal l j - xVal l b)|) := by
  let T := (Finset.univ.erase a).erase b
  have hpos_each : ∀ j ∈ T, 0 < xVal l j / (xVal l j - xVal l b) := by
    intro j hj
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hj_lt : l j < l b := lt_of_le_of_ne (hb j hja) (fun h => hjb (hl h))
    have hsub : xVal l j / (xVal l j - xVal l b) = (1 - xVal l b / xVal l j)⁻¹ := by
      have hxj : xVal l j ≠ 0 := xVal_ne_zero l j
      have hne : xVal l j - xVal l b ≠ 0 := sub_ne_zero.mpr (fun h => hjb (x_inj hl h))
      field_simp
    have hdiv : xVal l b / xVal l j = (-(1 : ℚ) / 2) ^ (l b - l j) := by
      have hxb_eq : xVal l b = xVal l j * (-(1 : ℚ) / 2) ^ (l b - l j) := by
        dsimp only [xVal]
        rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
      rw [hxb_eq, mul_div_cancel_left₀ _ (xVal_ne_zero l j)]
    rw [hsub, hdiv, inv_pos]
    have habs : |(-(1 : ℚ) / 2) ^ (l b - l j)| ≤ 1 / 2 := by
      rw [abs_pow, show |-(1 : ℚ) / 2| = (1 / 2 : ℚ) by norm_num]
      exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [le_abs_self ((-(1 : ℚ) / 2) ^ (l b - l j))]
  refine ⟨Finset.prod_pos hpos_each, ?_⟩
  let O := T.filter (fun j => (l b - l j) % 2 = 1)
  have hge_each : ∀ j ∈ T,
      (if j ∈ O then (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹ else 1) ≤ |xVal l j / (xVal l j - xVal l b)| := by
    intro j hj
    have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
    have hj_lt : l j < l b := lt_of_le_of_ne (hb j hja) (fun h => hjb (hl h))
    have hsub : xVal l j / (xVal l j - xVal l b) = (1 - xVal l b / xVal l j)⁻¹ := by
      have hxj : xVal l j ≠ 0 := xVal_ne_zero l j
      have hne : xVal l j - xVal l b ≠ 0 := sub_ne_zero.mpr (fun h => hjb (x_inj hl h))
      field_simp
    have hdiv : xVal l b / xVal l j = (-(1 : ℚ) / 2) ^ (l b - l j) := by
      have hxb_eq : xVal l b = xVal l j * (-(1 : ℚ) / 2) ^ (l b - l j) := by
        dsimp only [xVal]
        rw [← pow_add, Nat.add_sub_of_le hj_lt.le]
      rw [hxb_eq, mul_div_cancel_left₀ _ (xVal_ne_zero l j)]
    rw [hsub, hdiv, abs_inv]
    by_cases hodd : (l b - l j) % 2 = 1
    · have hmemO : j ∈ O := Finset.mem_filter.mpr ⟨hj, hodd⟩
      simp only [hmemO, ↓reduceIte]
      have hk : l b - l j = 2 * ((l b - l j) / 2) + 1 := by omega
      have hneg : (-(1 : ℚ) / 2) ^ (l b - l j) = -((1 / 2 : ℚ) ^ (l b - l j)) := by
        conv_lhs => rw [hk, pow_succ, pow_mul]
        conv_rhs => rw [hk, pow_succ, pow_mul]
        have h1 : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
        have h2 : (1 / 2 : ℚ) ^ 2 = (1 / 4 : ℚ) := by norm_num
        rw [h1, h2]
        ring
      rw [hneg, sub_neg_eq_add, abs_of_pos (by positivity)]
    · have hnotO : j ∉ O := by simp [O, hodd]
      simp only [hnotO, ↓reduceIte]
      have hk : l b - l j = 2 * ((l b - l j) / 2) := by omega
      have hpos1 : 0 < 1 - (-(1 : ℚ) / 2) ^ (l b - l j) := by
        have habs : (-(1 : ℚ) / 2) ^ (l b - l j) ≤ (1 / 4 : ℚ) ^ 1 := by
          conv_lhs => rw [hk, pow_mul]
          have h1 : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
          rw [h1]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        linarith
      rw [abs_of_pos hpos1]
      have hnonneg : 0 ≤ (-(1 : ℚ) / 2) ^ (l b - l j) := by
        conv_rhs => rw [hk, pow_mul]
        have h1 : (-(1 : ℚ) / 2) ^ 2 = (1 / 4 : ℚ) := by norm_num
        rw [h1]
        positivity
      exact (one_le_inv₀ hpos1).mpr (by linarith)
  have hprod_ge : T.prod (fun j => if j ∈ O then (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹ else 1) ≤
      T.prod (fun j => |xVal l j / (xVal l j - xVal l b)|) := by
    refine Finset.prod_le_prod₀ (fun j hj => ?_) hge_each
    by_cases h : j ∈ O
    · simp only [h, ↓reduceIte]; positivity
    · simp only [h, ↓reduceIte]; norm_num
  have hprod_eq : T.prod (fun j => if j ∈ O then (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹ else 1) =
      (O.prod (fun j => 1 + (1 / 2 : ℚ) ^ (l b - l j)))⁻¹ := by
    rw [← Finset.prod_filter_mul_prod_filter_not T (fun j => j ∈ O)]
    have h1 : (T.filter (fun j => j ∈ O)).prod
        (fun j => if j ∈ O then (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹ else 1) =
        O.prod (fun j => (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹) := by
      have hf : T.filter (fun j => j ∈ O) = O := by ext j; simp [O]
      rw [hf]
      refine Finset.prod_congr rfl (fun j hj => by simp [hj])
    have h2 : (T.filter (fun j => j ∉ O)).prod
        (fun j => if j ∈ O then (1 + (1 / 2 : ℚ) ^ (l b - l j))⁻¹ else 1) = 1 := by
      refine Finset.prod_eq_one (fun j hj => ?_)
      simp [(Finset.mem_filter.mp hj).2]
    rw [h1, h2, mul_one, Finset.prod_inv_distrib]
  let K := O.image (fun j => (l b - l j) / 2)
  have hinj_O : Set.InjOn (fun j => (l b - l j) / 2) (O : Set (Fin n)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    dsimp only at heq
    have hm1 := Finset.mem_filter.mp hj₁
    have hm2 := Finset.mem_filter.mp hj₂
    have hodd1 : (l b - l j₁) % 2 = 1 := hm1.2
    have hodd2 : (l b - l j₂) % 2 = 1 := hm2.2
    have hja1 : j₁ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hm1.1).2).1
    have hjb1 : j₁ ≠ b := (Finset.mem_erase.mp hm1.1).1
    have hja2 : j₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hm2.1).2).1
    have hjb2 : j₂ ≠ b := (Finset.mem_erase.mp hm2.1).1
    have hlt1 : l j₁ < l b := lt_of_le_of_ne (hb j₁ hja1) (fun h => hjb1 (hl h))
    have hlt2 : l j₂ < l b := lt_of_le_of_ne (hb j₂ hja2) (fun h => hjb2 (hl h))
    exact hl (by omega)
  have hK_prod : O.prod (fun j => 1 + (1 / 2 : ℚ) ^ (l b - l j)) =
      K.prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) := by
    have hcongr : O.prod (fun j => 1 + (1 / 2 : ℚ) ^ (l b - l j)) =
        O.prod (fun j => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ ((l b - l j) / 2)) := by
      refine Finset.prod_congr rfl (fun j hj => ?_)
      have hodd := (Finset.mem_filter.mp hj).2
      have hk : l b - l j = 2 * ((l b - l j) / 2) + 1 := by omega
      nth_rw 1 [hk]
      rw [pow_succ, pow_mul]
      have hsq : (1 / 2 : ℚ) ^ 2 = (1 / 4 : ℚ) := by norm_num
      rw [hsq]
      ring
    rw [hcongr]
    symm
    exact Finset.prod_image hinj_O
  have hK1_le : (K.erase 0).prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) ≤ 6 / 5 := by
    have hle_inv : (K.erase 0).prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) ≤
        ((K.erase 0).prod (fun t => 1 - (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun t ht => ?_)
      have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1
      have hu_lt : (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t ≤ 1 / 8 := by
        have : (1 / 4 : ℚ) ^ t ≤ (1 / 4 : ℚ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
        linarith
      have hpos : 0 < 1 - (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t := by linarith
      rw [← one_div, le_div_iff₀ hpos]
      have hsq : 0 ≤ ((1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) ^ 2 := by positivity
      linarith
    have hweier : (5 / 6 : ℚ) ≤ (K.erase 0).prod (fun t => 1 - (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) := by
      have hw := one_sub_sum_le_prod (K.erase 0) (fun t => (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t)
        (fun t ht => by
          have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1
          have : (1 / 4 : ℚ) ^ t ≤ 1 / 4 := by
            simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1 / 4) (by norm_num) ht1
          refine ⟨by positivity, by linarith⟩)
      have hsum : (K.erase 0).sum (fun t => (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) < 1 / 6 := by
        rw [← Finset.mul_sum]
        have hlt := sum_subset_quarter_lt (S := K.erase 0) (m := 1)
          (fun t ht => Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp ht).1)
        linarith
      linarith
    have hinv : ((K.erase 0).prod (fun t => 1 - (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t))⁻¹ ≤ 6 / 5 := by
      have := inv_anti₀ (by norm_num : (0 : ℚ) < 5 / 6) hweier
      linarith
    exact hle_inv.trans hinv
  have hK_le : K.prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) ≤ 3 := by
    by_cases h0 : 0 ∈ K
    · rw [← Finset.mul_prod_erase K _ h0]
      have h0v : 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ 0 = 3 / 2 := by norm_num
      rw [h0v]
      linarith
    · have her : K.erase 0 = K := Finset.erase_eq_of_notMem h0
      rw [← her]
      linarith
  have hK_pos : 0 < K.prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t) :=
    Finset.prod_pos (fun _ _ => by positivity)
  have hinv_ge : (1 / 3 : ℚ) ≤ (K.prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t))⁻¹ := by
    have := inv_anti₀ hK_pos hK_le
    linarith
  calc
    (1 / 3 : ℚ) ≤ (K.prod (fun t => 1 + (1 / 2 : ℚ) * (1 / 4 : ℚ) ^ t))⁻¹ := hinv_ge
    _ = (O.prod (fun j => 1 + (1 / 2 : ℚ) ^ (l b - l j)))⁻¹ := by rw [hK_prod]
    _ ≤ T.prod (fun j => |xVal l j / (xVal l j - xVal l b)|) := hprod_eq ▸ hprod_ge

private lemma norm_bounds {n : ℕ} (hn : 2 ≤ n) {l : Fin n → ℕ} (hl : Function.Injective l)
    (a b : Fin n) (hba : l b < l a) (hb : ∀ j, j ≠ a → l j ≤ l b) :
    let d := 1 / (2 : ℚ) ^ (l a - l b)
    1 + 2 * d ^ 2 / 9 ≤ normVal l ∧ normVal l ≤ 1 + 24 * d ^ 2 := by
  intro d
  have ha_max : ∀ j, j ≠ a → l j < l a := fun j hja => lt_of_le_of_lt (hb j hja) hba
  have hsx := s_mul_x_max_bounds hl a ha_max
  have hw_sum : (Finset.univ : Finset (Fin n)).sum (wVal l) = 1 := sum_w_eq_one hn hl
  have hba_ne : b ≠ a := fun h => by subst h; omega
  have hupper_each : ∀ i ∈ Finset.univ.erase a, |wVal l i| ≤ 6 * (1 / 4 : ℚ) ^ (l a - l i) := by
    intro i hi
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    have hlt : l i < l a := ha_max i hia
    have hm1 : 1 ≤ l a - l i := by omega
    have hsplit_prod : (Finset.univ.erase i).prod (fun j => xVal l j / (xVal l j - xVal l i)) =
        (xVal l a / (xVal l a - xVal l i)) *
          ((Finset.univ.erase a).erase i).prod (fun j => xVal l j / (xVal l j - xVal l i)) := by
      have ha_mem : a ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hia.symm, Finset.mem_univ a⟩
      have her_comm : (Finset.univ.erase i).erase a = (Finset.univ.erase a).erase i := by
        ext j; simp [Finset.mem_erase, and_comm]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ ha_mem, her_comm]
    have h1 : |xVal l a / (xVal l a - xVal l i)| ≤ (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l a - l i) := by
      have hsub : xVal l a / (xVal l a - xVal l i) = (1 - xVal l i / xVal l a)⁻¹ := by
        have hxa : xVal l a ≠ 0 := xVal_ne_zero l a
        have hne : xVal l a - xVal l i ≠ 0 := sub_ne_zero.mpr (fun h => hia.symm (x_inj hl h))
        field_simp
      have hdiv : xVal l i / xVal l a = (-2 : ℚ) ^ (l a - l i) := by
        have hxa_eq : xVal l a = xVal l i * (-(1 : ℚ) / 2) ^ (l a - l i) := by
          dsimp only [xVal]
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hxa_eq]
        have hxi : xVal l i ≠ 0 := xVal_ne_zero l i
        have hp : (-(1 : ℚ) / 2) ^ (l a - l i) ≠ 0 := x_ne_zero _
        field_simp
        rw [← mul_pow]
        norm_num
      rw [hsub, hdiv, abs_inv]
      have hge := abs_one_sub_neg_two_pow_ge (l a - l i) hm1
      have hle := inv_anti₀ (by positivity : (0 : ℚ) < (3 / 4 : ℚ) * (2 : ℚ) ^ (l a - l i)) hge
      have heq : ((3 / 4 : ℚ) * (2 : ℚ) ^ (l a - l i))⁻¹ =
          (4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l a - l i) := by
        rw [mul_inv, ← inv_pow]
        norm_num
      linarith only [hle, heq]
    have h2 : |((Finset.univ.erase a).erase i).prod (fun j => xVal l j / (xVal l j - xVal l i))| ≤ 3 / 2 := by
      rw [Finset.abs_prod]
      exact prod_other_factors_le hl a i
    have h3 : |sVal l * xVal l i|⁻¹ ≤ 3 * (1 / 2 : ℚ) ^ (l a - l i) := by
      have hxi_eq : xVal l i = xVal l a * (-2 : ℚ) ^ (l a - l i) := by
        have hxa_eq : xVal l a = xVal l i * (-(1 : ℚ) / 2) ^ (l a - l i) := by
          dsimp only [xVal]
          rw [← pow_add, Nat.add_sub_of_le hlt.le]
        rw [hxa_eq, mul_assoc, ← mul_pow]
        norm_num
      rw [hxi_eq, ← mul_assoc, abs_mul, abs_pow, show |(-2 : ℚ)| = 2 by norm_num, mul_inv]
      have hsxa_inv : |sVal l * xVal l a|⁻¹ ≤ 3 := by
        rw [abs_of_pos (by linarith only [hsx.1])]
        exact (inv_anti₀ (by norm_num : (0 : ℚ) < 1 / 3) hsx.1.le).trans (by norm_num)
      have h2pow : ((2 : ℚ) ^ (l a - l i))⁻¹ = (1 / 2 : ℚ) ^ (l a - l i) := by
        rw [← inv_pow]
        norm_num
      rw [h2pow]
      exact mul_le_mul_of_nonneg_right hsxa_inv (by positivity)
    have hwi_eq : |wVal l i| = |xVal l a / (xVal l a - xVal l i)| *
        |((Finset.univ.erase a).erase i).prod (fun j => xVal l j / (xVal l j - xVal l i))| *
          |sVal l * xVal l i|⁻¹ := by
      dsimp only [wVal]
      rw [hsplit_prod, div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
    have h12 : |xVal l a / (xVal l a - xVal l i)| *
        |((Finset.univ.erase a).erase i).prod (fun j => xVal l j / (xVal l j - xVal l i))| ≤
        ((4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l a - l i)) * (3 / 2) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    have hpow4 : (1 / 2 : ℚ) ^ (l a - l i) * (1 / 2 : ℚ) ^ (l a - l i) = (1 / 4 : ℚ) ^ (l a - l i) := by
      rw [← mul_pow]
      norm_num
    have heq6 : ((4 / 3 : ℚ) * (1 / 2 : ℚ) ^ (l a - l i)) * (3 / 2) *
        (3 * (1 / 2 : ℚ) ^ (l a - l i)) = 6 * (1 / 4 : ℚ) ^ (l a - l i) := by
      rw [← hpow4]
      ring
    linarith only [hwi_eq, h123, heq6]
  have hsum_er_le : (Finset.univ.erase a).sum (fun i => |wVal l i|) ≤ 12 * d ^ 2 := by
    let S := (Finset.univ.erase a).image (fun i => l a - l i)
    have hinj : Set.InjOn (fun i => l a - l i) (Finset.univ.erase a : Set (Fin n)) := by
      intro i₁ hi₁ i₂ hi₂ heq
      dsimp only at heq
      have h1 : l i₁ < l a := ha_max i₁ (Finset.mem_erase.mp hi₁).1
      have h2 : l i₂ < l a := ha_max i₂ (Finset.mem_erase.mp hi₂).1
      exact hl (by omega)
    have hS_ge : ∀ k ∈ S, l a - l b ≤ k := by
      intro k hk
      rw [Finset.mem_image] at hk
      rcases hk with ⟨i, hi, rfl⟩
      have hle := hb i (Finset.mem_erase.mp hi).1
      omega
    have hsum1 : (Finset.univ.erase a).sum (fun i => |wVal l i|) ≤
        6 * (Finset.univ.erase a).sum (fun i => (1 / 4 : ℚ) ^ (l a - l i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hupper_each
    have hsum2 : (Finset.univ.erase a).sum (fun i => (1 / 4 : ℚ) ^ (l a - l i)) =
        S.sum (fun k => (1 / 4 : ℚ) ^ k) := by
      symm
      exact Finset.sum_image hinj
    have hsum3 : S.sum (fun k => (1 / 4 : ℚ) ^ k) < (4 / 3) * (1 / 4 : ℚ) ^ (l a - l b) :=
      sum_subset_quarter_lt hS_ge
    have hd2 : d ^ 2 = (1 / 4 : ℚ) ^ (l a - l b) := by
      dsimp only [d]
      rw [one_div, inv_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num
      rw [← inv_pow, one_div]
    have hd_nonneg : 0 ≤ d ^ 2 := by positivity
    linarith only [hsum1, hsum2, hsum3, hd2, hd_nonneg]
  have hwa_le : |wVal l a| ≤ 1 + (Finset.univ.erase a).sum (fun i => |wVal l i|) := by
    have hwa : wVal l a = 1 - (Finset.univ.erase a).sum (wVal l) := by
      have hsplit := Finset.add_sum_erase Finset.univ (wVal l) (Finset.mem_univ a)
      linarith only [hw_sum, hsplit]
    rw [hwa]
    have htri : |1 - (Finset.univ.erase a).sum (wVal l)| ≤ 1 + |(Finset.univ.erase a).sum (wVal l)| := by
      have h := abs_sub (1 : ℚ) ((Finset.univ.erase a).sum (wVal l))
      rwa [abs_one] at h
    have habs_sum := Finset.abs_sum_le_sum_abs (wVal l) (Finset.univ.erase a)
    linarith only [htri, habs_sum]
  have hupper : normVal l ≤ 1 + 24 * d ^ 2 := by
    have hnorm_split : normVal l = |wVal l a| + (Finset.univ.erase a).sum (fun i => |wVal l i|) := by
      dsimp only [normVal]
      rw [← Finset.add_sum_erase Finset.univ (fun i => |wVal l i|) (Finset.mem_univ a)]
    linarith only [hnorm_split, hwa_le, hsum_er_le]
  have hxb_eq : xVal l b = xVal l a * (-2 : ℚ) ^ (l a - l b) := by
    have hxa_eq : xVal l a = xVal l b * (-(1 : ℚ) / 2) ^ (l a - l b) := by
      dsimp only [xVal]
      rw [← pow_add, Nat.add_sub_of_le hba.le]
    rw [hxa_eq, mul_assoc, ← mul_pow]
    norm_num
  have hsub_xb : xVal l a / (xVal l a - xVal l b) = (1 - (-2 : ℚ) ^ (l a - l b))⁻¹ := by
    have hxa : xVal l a ≠ 0 := xVal_ne_zero l a
    calc
      xVal l a / (xVal l a - xVal l b)
          = xVal l a / (xVal l a * (1 - (-2 : ℚ) ^ (l a - l b))) := by
            rw [hxb_eq]; ring
      _ = (1 - (-2 : ℚ) ^ (l a - l b))⁻¹ := by
            rw [div_mul_eq_div_div, div_self hxa, one_div]
  have hwb_neg : wVal l b < 0 := by
    have hsplit_prod : (Finset.univ.erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) =
        (xVal l a / (xVal l a - xVal l b)) *
          ((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) := by
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hba_ne.symm, Finset.mem_univ a⟩
      have her_comm : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
        ext j; simp [Finset.mem_erase, and_comm]
      rw [← Finset.mul_prod_erase (Finset.univ.erase b) _ ha_mem, her_comm]
    have hother_pos : 0 < ((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) :=
      (prod_other_runnerup_ge hl a b hb).1
    have hfirst_neg : (xVal l a / (xVal l a - xVal l b)) / (sVal l * xVal l b) < 0 := by
      have hfirst_eq : (xVal l a / (xVal l a - xVal l b)) / (sVal l * xVal l b) =
          ((sVal l * xVal l a) * ((1 - (-2 : ℚ) ^ (l a - l b)) * (-2 : ℚ) ^ (l a - l b)))⁻¹ := by
        rw [hsub_xb, hxb_eq, div_eq_mul_inv, ← mul_inv]
        congr 1
        ring
      rw [hfirst_eq, inv_lt_zero]
      have hneg_denom : (1 - (-2 : ℚ) ^ (l a - l b)) * (-2 : ℚ) ^ (l a - l b) < 0 := by
        rcases Nat.even_or_odd (l a - l b) with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk1 : 1 ≤ k := by omega
          have hpow : (-2 : ℚ) ^ (l a - l b) = (4 : ℚ) ^ k := by
            rw [hk, ← two_mul, pow_mul]; norm_num
          have h4 : (4 : ℚ) ≤ (4 : ℚ) ^ k := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hk1
          rw [hpow]
          nlinarith
        · have hpow : (-2 : ℚ) ^ (l a - l b) = -((2 : ℚ) ^ (l a - l b)) := by
            conv_lhs => rw [hk, pow_succ, pow_mul]
            conv_rhs => rw [hk, pow_succ, pow_mul]
            have h1 : (-2 : ℚ) ^ 2 = (4 : ℚ) := by norm_num
            have h2 : (2 : ℚ) ^ 2 = (4 : ℚ) := by norm_num
            rw [h1, h2]
            ring
          rw [hpow]
          have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (l a - l b) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 1 ≤ l a - l b)
          nlinarith
      exact mul_neg_of_pos_of_neg (by linarith only [hsx.1]) hneg_denom
    have hwb_eq : wVal l b = ((xVal l a / (xVal l a - xVal l b)) / (sVal l * xVal l b)) *
        ((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) := by
      dsimp only [wVal]
      rw [hsplit_prod, mul_div_right_comm]
    rw [hwb_eq]
    exact mul_neg_of_neg_of_pos hfirst_neg hother_pos
  have hwb_abs : d ^ 2 / 9 ≤ |wVal l b| := by
    have hsplit_prod : (Finset.univ.erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) =
        (xVal l a / (xVal l a - xVal l b)) *
          ((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b)) := by
      have ha_mem : a ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hba_ne.symm, Finset.mem_univ a⟩
      have her_comm : (Finset.univ.erase b).erase a = (Finset.univ.erase a).erase b := by
        ext j; simp [Finset.mem_erase, and_comm]
      rw [← Finset.mul_prod_erase (Finset.univ.erase b) _ ha_mem, her_comm]
    have h1 : (2 / 3 : ℚ) * d ≤ |xVal l a / (xVal l a - xVal l b)| := by
      rw [hsub_xb, abs_inv]
      have hle_denom : |1 - (-2 : ℚ) ^ (l a - l b)| ≤ (3 / 2 : ℚ) * (2 : ℚ) ^ (l a - l b) := by
        have htri : |1 - (-2 : ℚ) ^ (l a - l b)| ≤ 1 + (2 : ℚ) ^ (l a - l b) := by
          calc
            |1 - (-2 : ℚ) ^ (l a - l b)| ≤ |1| + |(-2 : ℚ) ^ (l a - l b)| := abs_sub 1 _
            _ = 1 + (2 : ℚ) ^ (l a - l b) := by
              rw [abs_pow]; norm_num
        have h2 : (2 : ℚ) ≤ (2 : ℚ) ^ (l a - l b) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 1 ≤ l a - l b)
        linarith only [htri, h2]
      have hpos_denom : 0 < |1 - (-2 : ℚ) ^ (l a - l b)| := by
        have hne : 1 - (-2 : ℚ) ^ (l a - l b) ≠ 0 := by
          intro heq
          have hpow : (-2 : ℚ) ^ (l a - l b) = 1 := by linarith
          have habs : |(-2 : ℚ) ^ (l a - l b)| = 1 := by rw [hpow]; norm_num
          rw [abs_pow] at habs
          have h2 : (2 : ℚ) ^ (l a - l b) = 1 := by simpa using habs
          have hge : (2 : ℚ) ^ 1 ≤ (2 : ℚ) ^ (l a - l b) := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith
        exact abs_pos.mpr hne
      have hinv := inv_anti₀ hpos_denom hle_denom
      have heq : ((3 / 2 : ℚ) * (2 : ℚ) ^ (l a - l b))⁻¹ = (2 / 3 : ℚ) * d := by
        dsimp only [d]
        rw [mul_inv, one_div]
        norm_num
      linarith only [hinv, heq]
    have h2 : (1 / 3 : ℚ) ≤ |((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b))| := by
      rw [Finset.abs_prod]
      exact (prod_other_runnerup_ge hl a b hb).2
    have h3 : d / 2 ≤ |sVal l * xVal l b|⁻¹ := by
      rw [hxb_eq, ← mul_assoc, abs_mul, abs_pow, show |(-2 : ℚ)| = 2 by norm_num, mul_inv]
      have hsxa_inv : (1 / 2 : ℚ) ≤ |sVal l * xVal l a|⁻¹ := by
        rw [abs_of_pos (by linarith only [hsx.1])]
        exact (by norm_num : (1 / 2 : ℚ) ≤ (2 : ℚ)⁻¹).trans
          (inv_anti₀ (by linarith only [hsx.1] : (0 : ℚ) < sVal l * xVal l a) hsx.2.le)
      have h2pow : ((2 : ℚ) ^ (l a - l b))⁻¹ = d := by
        dsimp only [d]
        rw [one_div]
      rw [h2pow]
      have hd_nonneg : 0 ≤ d := by positivity
      have hmul := mul_le_mul_of_nonneg_right hsxa_inv hd_nonneg
      linarith only [hmul]
    have hwb_eq : |wVal l b| = |xVal l a / (xVal l a - xVal l b)| *
        |((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b))| *
          |sVal l * xVal l b|⁻¹ := by
      dsimp only [wVal]
      rw [hsplit_prod, div_eq_mul_inv, abs_mul, abs_mul, abs_inv]
    have hd_nonneg : 0 ≤ d := by positivity
    have h12 : (2 / 3 : ℚ) * d * (1 / 3) ≤
        |xVal l a / (xVal l a - xVal l b)| *
          |((Finset.univ.erase a).erase b).prod (fun j => xVal l j / (xVal l j - xVal l b))| :=
      mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
    have h123 := mul_le_mul h12 h3 (by positivity) (by positivity)
    have heq9 : ((2 / 3 : ℚ) * d * (1 / 3)) * (d / 2) = d ^ 2 / 9 := by ring
    linarith only [hwb_eq, h123, heq9]
  have hlower : 1 + 2 * d ^ 2 / 9 ≤ normVal l := by
    have hdiff : normVal l = 1 + (Finset.univ : Finset (Fin n)).sum (fun i => |wVal l i| - wVal l i) := by
      dsimp only [normVal]
      rw [Finset.sum_sub_distrib, hw_sum]
      ring
    have hterm : |wVal l b| - wVal l b ≤
        (Finset.univ : Finset (Fin n)).sum (fun i => |wVal l i| - wVal l i) :=
      Finset.single_le_sum (fun i _ => sub_nonneg.mpr (le_abs_self (wVal l i))) (Finset.mem_univ b)
    have hwb_eq : |wVal l b| - wVal l b = 2 * |wVal l b| := by
      rw [abs_of_neg hwb_neg]
      ring
    linarith only [hdiff, hterm, hwb_eq, hwb_abs]
  exact ⟨hlower, hupper⟩

end PEqualNP.Outside.L_meta_61560

theorem PEqualNP.Outside.L_meta_61560 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, 2 ≤ n →
  let score := fun (G : SimpleGraph (Fin n)) (r : ℚ) =>
    ((Finset.univ : Finset (Fin n → Fin 3)).filter (fun z =>
      ∀ i j, G.Adj i j → z i ≠ z j)).sum (fun z =>
      (Finset.univ : Finset (Fin n)).prod (fun i =>
        if z i = 0 then 1+2*r else 1-r))
  ∀ l : Fin n → Nat, Function.Injective l →
    let x := fun i => (-(1:ℚ)/2)^(l i)
    let s := (Finset.univ : Finset (Fin n)).sum (fun i => 1 / x i)
    let w := fun i => ((Finset.univ : Finset (Fin n)).erase i).prod
      (fun j => x j / (x j - x i)) / (s * x i)
    let norm := (Finset.univ : Finset (Fin n)).sum (fun i => |w i|)
    (∀ a b : Fin n, l b < l a → (∀ j, j ≠ a → l j ≤ l b) →
      let d := 1/(2:ℚ)^(l a - l b)
      1+2*d^2/9 ≤ norm ∧ norm ≤ 1+24*d^2) ∧
    (∀ u : Fin n → ℚ, (∀ G : SimpleGraph (Fin n),
      (Finset.univ : Finset (Fin n)).sum (fun i => u i * score G (x i)) =
        score G 0) ↔ u = w) ∧
    ∀ (G : SimpleGraph (Fin n)) (z : Fin n → ℚ) (e : ℚ), 0 ≤ e →
      (∀ i, |z i - score G (x i)| ≤ e) →
      |(Finset.univ : Finset (Fin n)).sum (fun i => w i * z i) - score G 0| ≤ 7*e) := by
  intro n hn score l hl x s w norm
  have hx : x = PEqualNP.Outside.L_meta_61560.xVal l := rfl
  have hs : s = PEqualNP.Outside.L_meta_61560.sVal l := rfl
  have hw : w = PEqualNP.Outside.L_meta_61560.wVal l := by
    funext i
    dsimp only [w, PEqualNP.Outside.L_meta_61560.wVal, PEqualNP.Outside.L_meta_61560.sVal,
      PEqualNP.Outside.L_meta_61560.xVal]
    refine congrArg₂ (· / ·) (Finset.prod_congr ?_ (fun _ _ => rfl)) rfl
    ext j
    simp [Finset.mem_erase]
  have hnorm_def : norm = PEqualNP.Outside.L_meta_61560.normVal l := by
    dsimp only [norm, PEqualNP.Outside.L_meta_61560.normVal]
    rw [hw]
  have hscore : ∀ G r, score G r = (PEqualNP.Outside.L_meta_61560.scorePoly G).eval r :=
    fun G r => (PEqualNP.Outside.L_meta_61560.scorePoly_eval G r).symm
  refine ⟨?_, ?_, ?_⟩
  · intro a b hba hb d
    rw [hnorm_def]
    exact PEqualNP.Outside.L_meta_61560.norm_bounds hn hl a b hba hb
  · intro u
    constructor
    · intro hu
      rw [hw]
      apply PEqualNP.Outside.L_meta_61560.u_eq_w_of_scorePoly hn hl u
      intro G
      have hG := hu G
      simpa only [hscore, hx] using hG
    · intro hu G
      subst hu
      simp only [hscore, hx, hw]
      exact PEqualNP.Outside.L_meta_61560.w_eval_scorePoly hn hl G
  · intro G z e he hz
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) l hne
    have her : (Finset.univ.erase a : Finset (Fin n)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
      omega
    obtain ⟨b, hbmem, hb⟩ := Finset.exists_max_image (Finset.univ.erase a : Finset (Fin n)) l her
    have hba_ne : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hba : l b < l a := lt_of_le_of_ne (ha b (Finset.mem_univ b)) (fun h => hba_ne (hl h))
    have hb_all : ∀ j, j ≠ a → l j ≤ l b := fun j hja =>
      hb j (Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩)
    have hnorm := (PEqualNP.Outside.L_meta_61560.norm_bounds hn hl a b hba hb_all).2
    rw [← hnorm_def] at hnorm
    have hd_le : 1 / (2 : ℚ) ^ (l a - l b) ≤ 1 / 2 := by
      have hpow : (2 : ℚ) ≤ (2 : ℚ) ^ (l a - l b) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 1 ≤ l a - l b)
      have := inv_anti₀ (by norm_num : (0 : ℚ) < 2) hpow
      simpa [one_div] using this
    have hd2_le : (1 / (2 : ℚ) ^ (l a - l b)) ^ 2 ≤ 1 / 4 := by
      have hsq : (1 / (2 : ℚ) ^ (l a - l b)) ^ 2 ≤ (1 / 2 : ℚ) ^ 2 := by
        nlinarith [show 0 ≤ 1 / (2 : ℚ) ^ (l a - l b) by positivity]
      linarith
    have hnorm7 : norm ≤ 7 := by linarith only [hnorm, hd2_le]
    have hw_score : (Finset.univ : Finset (Fin n)).sum (fun i => w i * score G (x i)) = score G 0 := by
      simp only [hscore, hx, hw]
      exact PEqualNP.Outside.L_meta_61560.w_eval_scorePoly hn hl G
    have hdiff : (Finset.univ : Finset (Fin n)).sum (fun i => w i * z i) - score G 0 =
        (Finset.univ : Finset (Fin n)).sum (fun i => w i * (z i - score G (x i))) := by
      rw [← hw_score, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hdiff]
    calc
      |(Finset.univ : Finset (Fin n)).sum (fun i => w i * (z i - score G (x i)))|
          ≤ (Finset.univ : Finset (Fin n)).sum (fun i => |w i * (z i - score G (x i))|) :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ (Finset.univ : Finset (Fin n)).sum (fun i => |w i| * e) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ = norm * e := by rw [← Finset.sum_mul]
      _ ≤ 7 * e := mul_le_mul_of_nonneg_right hnorm7 he
