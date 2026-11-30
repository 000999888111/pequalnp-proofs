import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_709_aux

noncomputable section

open MvPolynomial PEqualNP.ProofComplexity

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  revert x; decide

private lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  revert x; decide

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma mv_add_self {σ : Type} (p : MvPolynomial σ (ZMod 2)) : p + p = 0 := by
  ext m
  simp [zmod2_add_self]

private lemma pc_sum {σ ι : Type} {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2))
    (hf : ∀ i ∈ s, PCDerivable F B (f i)) :
    PCDerivable F B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using PCDerivable.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PCDerivable.add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma pc_C_mul {σ : Type} {F : Set (MvPolynomial σ (ZMod 2))} {B : ℕ}
    (c : ZMod 2) {p : MvPolynomial σ (ZMod 2)} (hp : PCDerivable F B p) :
    PCDerivable F B (C c * p) := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · simp [PCDerivable.zero]
  · simp [hp]

private lemma totalDegree_X_le {σ : Type} (v : σ) :
    (X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 1 := by
  rw [totalDegree_X]

private lemma totalDegree_one_add_X_le {σ : Type} (v : σ) :
    (1 + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 1 := by
  calc (1 + X v : MvPolynomial σ (ZMod 2)).totalDegree
      ≤ max (1 : MvPolynomial σ (ZMod 2)).totalDegree (X v : MvPolynomial σ (ZMod 2)).totalDegree :=
        totalDegree_add _ _
    _ ≤ 1 := by simp [totalDegree_X]

private lemma totalDegree_clausePoly_le {σ : Type} (C0 : Clause σ) :
    (clausePoly C0).totalDegree ≤ C0.card := by
  classical
  unfold clausePoly
  induction C0 using Finset.induction_on with
  | empty =>
    simp
  | insert l s hl ih =>
    rw [Finset.prod_insert hl, Finset.card_insert_of_notMem hl]
    have hfac : (if l.2 = true then (1 : MvPolynomial σ (ZMod 2)) + X l.1 else X l.1).totalDegree ≤ 1 := by
      split_ifs
      · exact totalDegree_one_add_X_le l.1
      · exact totalDegree_X_le l.1
    calc ((if l.2 = true then 1 + X l.1 else X l.1) * ∏ x ∈ s, if x.2 = true then 1 + X x.1 else X x.1).totalDegree
        ≤ (if l.2 = true then (1 : MvPolynomial σ (ZMod 2)) + X l.1 else X l.1).totalDegree +
          (∏ x ∈ s, if x.2 = true then (1 : MvPolynomial σ (ZMod 2)) + X x.1 else X x.1).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + s.card := Nat.add_le_add hfac ih
      _ = s.card + 1 := Nat.add_comm _ _

private lemma totalDegree_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ (ZMod 2)) (k : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ k) :
    (∑ i ∈ s, f i).totalDegree ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))))

private lemma totalDegree_bool_ax_le {σ : Type} (v : σ) :
    (X v * X v + X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
  have h1 : (X v * X v : MvPolynomial σ (ZMod 2)).totalDegree ≤ 2 := by
    calc (X v * X v : MvPolynomial σ (ZMod 2)).totalDegree
        ≤ (X v : MvPolynomial σ (ZMod 2)).totalDegree + (X v : MvPolynomial σ (ZMod 2)).totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le v) (totalDegree_X_le v)
      _ = 2 := rfl
  exact (totalDegree_add _ _).trans (max_le h1 ((totalDegree_X_le v).trans (by omega)))

private lemma card_lt_pairs {α : Type} [LinearOrder α] (S : Finset α) :
    ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = Nat.choose S.card 2 := by
  classical
  have h2 : 2 * ((S ×ˢ S).filter (fun p => p.1 < p.2)).card = S.card * (S.card - 1) := by
    have hdiag : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) =
        (S ×ˢ S).filter (fun p => p.1 < p.2) ∪ (S ×ˢ S).filter (fun p => p.2 < p.1) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hp, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, h⟩
      · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
        · exact ⟨hp, ne_of_lt h⟩
        · exact ⟨hp, ne_of_gt h⟩
    have hdisj : Disjoint ((S ×ˢ S).filter (fun p => p.1 < p.2))
        ((S ×ˢ S).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact lt_asymm (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have hswap : ((S ×ˢ S).filter (fun p => p.2 < p.1)).card =
        ((S ×ˢ S).filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hlt⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp', hlt⟩
        rcases Finset.mem_product.mp hp' with ⟨h1, h2⟩
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
    have hoff : ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card + S.card = S.card * S.card := by
      have heq : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun x => (x, x)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨h1, _⟩, heq⟩; exact ⟨p.1, h1, Prod.ext rfl heq⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
      have hcard_eq : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
        rw [heq, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
      have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p : α × α => p.1 = p.2)
      rw [Finset.card_product, hcard_eq] at htot
      have hne_eq : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) = (S ×ˢ S).filter (fun p => ¬ p.1 = p.2) := rfl
      rw [hne_eq]
      omega
    rw [hdiag, Finset.card_union_of_disjoint hdisj, hswap] at hoff
    have hmul : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega
  rw [Nat.choose_two_right]
  omega

private def litP {n : ℕ} (k : Fin 2) (A : Finset (Fin n)) (e : Fin n) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  if e ∈ A then X (e, k) else 1 + X (e, k)

private def prodLit {n : ℕ} (k : Fin 2) (S A : Finset (Fin n)) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  ∏ e ∈ S, litP k A e

private lemma sum_prodLit_eq_one {n : ℕ} (k : Fin 2) (S : Finset (Fin n)) :
    ∑ A ∈ S.powerset, prodLit k S A = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [prodLit]
  | insert e S he ih =>
    have hpart : (insert e S).powerset = S.powerset ∪ S.powerset.image (insert e) :=
      Finset.powerset_insert S e
    have hdisj : Disjoint S.powerset (S.powerset.image (insert e)) := by
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      rw [Finset.mem_powerset] at hA1
      rw [Finset.mem_image] at hA2
      rcases hA2 with ⟨A', _, rfl⟩
      exact he (hA1 (Finset.mem_insert_self e A'))
    have hinj : Set.InjOn (insert e) (S.powerset : Set (Finset (Fin n))) := by
      intro A1 hA1 A2 hA2 heq
      have h1 : e ∉ A1 := fun hm => he (Finset.mem_powerset.mp hA1 hm)
      have h2 : e ∉ A2 := fun hm => he (Finset.mem_powerset.mp hA2 hm)
      have := congrArg (fun T => Finset.erase T e) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
    have hsum1 : ∑ A ∈ S.powerset, prodLit k (insert e S) A =
        (1 + X (e, k)) * ∑ A ∈ S.powerset, prodLit k S A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have heA : e ∉ A := fun hm => he (Finset.mem_powerset.mp hA hm)
      simp [prodLit, Finset.prod_insert he, litP, heA]
    have hsum2 : ∑ A ∈ S.powerset, prodLit k (insert e S) (insert e A) =
        X (e, k) * ∑ A ∈ S.powerset, prodLit k S A := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      have hprod : ∏ x ∈ S, litP k (insert e A) x = ∏ x ∈ S, litP k A x := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hxe : x ≠ e := fun h => he (h ▸ hx)
        simp [litP, hxe]
      change ∏ x ∈ insert e S, litP k (insert e A) x = X (e, k) * ∏ x ∈ S, litP k A x
      rw [Finset.prod_insert he, hprod]
      simp [litP]
    rw [hsum1, hsum2, ih, mul_one, mul_one]
    calc (1 : MvPolynomial (Fin n × Fin 2) (ZMod 2)) + X (e, k) + X (e, k)
        = 1 + (X (e, k) + X (e, k)) := by rw [add_assoc]
      _ = 1 := by rw [mv_add_self, add_zero]

private lemma sum_prodLit_subset {n : ℕ} (k : Fin 2) (S U : Finset (Fin n)) (hU : U ⊆ S) :
    ∑ A ∈ S.powerset, (if U ⊆ A then prodLit k S A else 0) = ∏ e ∈ U, X (e, k) := by
  classical
  rw [← Finset.sum_filter]
  have hbij : (S.powerset.filter fun A => U ⊆ A) = (S \ U).powerset.image (fun B => U ∪ B) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hAS, hUA⟩
      refine ⟨A \ U, Finset.sdiff_subset_sdiff hAS Finset.Subset.rfl, Finset.union_sdiff_of_subset hUA⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨Finset.union_subset hU (hB.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  have hinj : Set.InjOn (fun B => U ∪ B) ((S \ U).powerset : Set (Finset (Fin n))) := by
    intro B1 hB1 B2 hB2 heq
    have hd1 : Disjoint U B1 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB1)
    have hd2 : Disjoint U B2 := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hB2)
    have := congrArg (fun T => T \ U) heq
    simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
  rw [hbij, Finset.sum_image hinj]
  have hsplit : ∀ B ∈ (S \ U).powerset,
      prodLit k S (U ∪ B) = (∏ e ∈ U, X (e, k)) * prodLit k (S \ U) B := by
    intro B _
    have hdisj : Disjoint U (S \ U) := Finset.disjoint_sdiff
    have hunion : U ∪ (S \ U) = S := Finset.union_sdiff_of_subset hU
    conv_lhs => unfold prodLit; rw [← hunion, Finset.prod_union hdisj]
    unfold prodLit
    congr 1
    · refine Finset.prod_congr rfl fun e he => ?_
      simp [litP, he]
    · refine Finset.prod_congr rfl fun e he => ?_
      have heU : e ∉ U := (Finset.mem_sdiff.mp he).2
      simp [litP, heU]
  rw [Finset.sum_congr rfl hsplit, ← Finset.mul_sum, sum_prodLit_eq_one, mul_one]

private lemma nat_mod4_bits (k : ℕ) :
    (k : ZMod 4) = ((k % 2 : ℕ) : ZMod 4) + 2 * ((Nat.choose k 2 % 2 : ℕ) : ZMod 4) := by
  have hc : Nat.choose k 2 = k * (k - 1) / 2 := Nat.choose_two_right k
  rw [hc]
  have hq : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
  set q := k / 4
  set r := k % 4
  have hr : r < 4 := Nat.mod_lt k (by decide)
  have h1 : k % 2 = r % 2 := by omega
  have h2 : (k * (k - 1) / 2) % 2 = (r * (r - 1) / 2) % 2 := by
    have hk : k = 4 * q + r := hq
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have : r = 0 := by omega
      simp [hk0, this]
    · rw [hk]
      interval_cases r
      · have hqpos : 1 ≤ q := by omega
        cases q with
        | zero => omega
        | succ q' =>
          have hsub : 4 * (q' + 1) + 0 - 1 = 4 * q' + 3 := by omega
          rw [hsub]
          have heq : (4 * (q' + 1) + 0) * (4 * q' + 3) = 2 * (2 * ((q' + 1) * (4 * q' + 3))) := by ring
          rw [heq]; omega
      · have hsub : 4 * q + 1 - 1 = 4 * q := by omega
        rw [hsub]
        have heq : (4 * q + 1) * (4 * q) = 2 * (2 * (q * (4 * q + 1))) := by ring
        rw [heq]; omega
      · have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
        rw [hsub]
        have heq : (4 * q + 2) * (4 * q + 1) = 2 * (2 * (q * (4 * q + 3)) + 1) := by ring
        rw [heq]; omega
      · have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
        rw [hsub]
        have heq : (4 * q + 3) * (4 * q + 2) = 2 * (2 * (q * (4 * q + 5) + 1) + 1) := by ring
        rw [heq]; omega
  rw [h1, h2]
  have hkm : (k : ZMod 4) = (r : ZMod 4) := by
    conv_lhs => rw [hq]
    push_cast
    have h4 : (4 : ZMod 4) = 0 := rfl
    rw [h4, zero_mul, zero_add]
  rw [hkm]
  interval_cases r <;> decide

private def bit0 (z : ZMod 4) : ZMod 2 := (z.val % 2 : ℕ)

private def bit1 (z : ZMod 4) : ZMod 2 := (z.val / 2 : ℕ)

private lemma zmod4_eq_bits (z : ZMod 4) :
    z = ((z.val % 2 : ℕ) : ZMod 4) + 2 * ((z.val / 2 : ℕ) : ZMod 4) := by
  revert z; decide

private lemma zmod4_two_mul_cast (k : ℕ) :
    (2 : ZMod 4) * (k : ZMod 4) = 2 * ((k % 2 : ℕ) : ZMod 4) := by
  have hq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_lhs => rw [hq]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination ((k / 2 : ℕ) : ZMod 4) * h4

private lemma zmod4_bits_unique (a0 a1 b0 b1 : ℕ) (ha0 : a0 < 2) (ha1 : a1 < 2)
    (hb0 : b0 < 2) (hb1 : b1 < 2)
    (heq : (a0 : ZMod 4) + 2 * (a1 : ZMod 4) = (b0 : ZMod 4) + 2 * (b1 : ZMod 4)) :
    a0 = b0 ∧ a1 = b1 := by
  interval_cases a0 <;> interval_cases a1 <;> interval_cases b0 <;> interval_cases b1 <;>
    exact (by revert heq; decide)

private lemma zmod2_cast_mod2 (k : ℕ) : ((k % 2 : ℕ) : ZMod 2) = (k : ZMod 2) := by
  have hq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  conv_rhs => rw [hq]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul, zero_add]

private lemma zmod4_sum_bits {m : ℕ} (t : Fin m → ZMod 4) (ht : ∑ v : Fin m, t v = 2) :
    (∑ v : Fin m, bit0 (t v) = 0) ∧
    ((Nat.choose (Finset.univ.filter fun v : Fin m => bit0 (t v) = 1).card 2 : ZMod 2) +
      ∑ v : Fin m, bit1 (t v) = 1) := by
  classical
  set S0 := Finset.univ.filter fun v : Fin m => bit0 (t v) = 1
  set K0 := S0.card
  set K1 := ∑ v : Fin m, (t v).val / 2
  have hbit0_nat : ∀ v : Fin m, (t v).val % 2 = if v ∈ S0 then 1 else 0 := by
    intro v
    by_cases hv : v ∈ S0
    · simp only [hv, ↓reduceIte]
      have hb : bit0 (t v) = 1 := (Finset.mem_filter.mp hv).2
      unfold bit0 at hb
      have hm : (t v).val % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (t v).val % 2
      · simp at hb
      · rfl
    · simp only [hv, ↓reduceIte]
      have hb : bit0 (t v) ≠ 1 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
      unfold bit0 at hb
      have hm : (t v).val % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases h : (t v).val % 2
      · rfl
      · simp at hb
  have hsum_t : (K0 : ZMod 4) + 2 * (K1 : ZMod 4) = 2 := by
    have h1 : ∑ v : Fin m, t v =
        ∑ v : Fin m, (((t v).val % 2 : ℕ) : ZMod 4) + 2 * ∑ v : Fin m, (((t v).val / 2 : ℕ) : ZMod 4) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => zmod4_eq_bits (t v)
    rw [ht] at h1
    have hK0 : (K0 : ZMod 4) = ∑ v : Fin m, (((t v).val % 2 : ℕ) : ZMod 4) := by
      calc (K0 : ZMod 4) = ∑ v : Fin m, (if v ∈ S0 then (1 : ZMod 4) else 0) := by
            simp [K0]
        _ = ∑ v : Fin m, (((t v).val % 2 : ℕ) : ZMod 4) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [hbit0_nat v]
            split_ifs <;> simp
    have hK1 : (K1 : ZMod 4) = ∑ v : Fin m, (((t v).val / 2 : ℕ) : ZMod 4) := by
      simp [K1]
    rw [hK0, hK1]
    exact h1.symm
  rw [nat_mod4_bits K0, add_assoc, ← mul_add, ← Nat.cast_add, zmod4_two_mul_cast] at hsum_t
  have h2eq : (2 : ZMod 4) = ((0 : ℕ) : ZMod 4) + 2 * ((1 : ℕ) : ZMod 4) := by decide
  rw [h2eq] at hsum_t
  obtain ⟨h0, h1⟩ := zmod4_bits_unique (K0 % 2) ((Nat.choose K0 2 % 2 + K1) % 2) 0 1
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by decide) (by decide) hsum_t
  constructor
  · have hb0 : ∑ v : Fin m, bit0 (t v) = (K0 : ZMod 2) := by
      calc ∑ v : Fin m, bit0 (t v)
          = ∑ v : Fin m, (if v ∈ S0 then (1 : ZMod 2) else 0) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            unfold bit0
            rw [hbit0_nat v]
            split_ifs <;> simp
        _ = (K0 : ZMod 2) := by simp [K0]
    rw [hb0, ← zmod2_cast_mod2, h0]
    rfl
  · have hb1 : ∑ v : Fin m, bit1 (t v) = (K1 : ZMod 2) := by
      simp [K1, bit1]
    rw [hb1]
    have hc : (Nat.choose K0 2 : ZMod 2) + (K1 : ZMod 2) =
        (((Nat.choose K0 2 % 2 + K1) % 2 : ℕ) : ZMod 2) := by
      rw [zmod2_cast_mod2, Nat.cast_add, zmod2_cast_mod2]
    rw [hc, h1]
    rfl

private def inc {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v

private def outE {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m) : Finset (Fin n) :=
  (inc ends v).filter fun e => (ends e).1 = v

private def clauseSet {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) :
    Set (Clause (Fin n × Fin 2)) :=
  {C : Clause (Fin n × Fin 2) | ∃ (v : Fin m) (A B : Finset (Fin n)),
    (∀ e ∈ A, (ends e).1 = v ∨ (ends e).2 = v) ∧ (∀ e ∈ B, (ends e).1 = v ∨ (ends e).2 = v) ∧
    (∑ e, ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
           (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) ≠ t v ∧
    C = ((Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).image
          fun e => ((e, (0 : Fin 2)), decide (e ∉ A))) ∪
        ((Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).image
          fun e => ((e, (1 : Fin 2)), decide (e ∉ B)))}

private def sys {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) :
    Set (MvPolynomial (Fin n × Fin 2) (ZMod 2)) :=
  cnfSystem (clauseSet ends t)

private def indClause {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m)
    (A B : Finset (Fin n)) : Clause (Fin n × Fin 2) :=
  ((inc ends v).image fun e => ((e, (0 : Fin 2)), decide (e ∉ A))) ∪
  ((inc ends v).image fun e => ((e, (1 : Fin 2)), decide (e ∉ B)))

private def indPoly {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m)
    (A B : Finset (Fin n)) : MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  prodLit (0 : Fin 2) (inc ends v) A * prodLit (1 : Fin 2) (inc ends v) B

private lemma clausePoly_indClause {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m)
    (A B : Finset (Fin n)) :
    clausePoly (indClause ends v A B) = indPoly ends v A B := by
  classical
  unfold clausePoly indClause indPoly prodLit
  have hdisj : Disjoint
      ((inc ends v).image fun e => ((e, (0 : Fin 2)), decide (e ∉ A)))
      ((inc ends v).image fun e => ((e, (1 : Fin 2)), decide (e ∉ B))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨e1, _, rfl⟩
    rcases hx2 with ⟨e2, _, h⟩
    have h01 : ((e2, (1 : Fin 2)) : Fin n × Fin 2).2 = ((e1, (0 : Fin 2)) : Fin n × Fin 2).2 :=
      congrArg (fun z => z.1.2) h
    exact (by decide : (1 : Fin 2) ≠ 0) h01
  rw [Finset.prod_union hdisj]
  have hinj0 : Set.InjOn (fun e : Fin n => ((e, (0 : Fin 2)), decide (e ∉ A))) (inc ends v) := by
    intro e1 _ e2 _ h
    exact congrArg (fun z => z.1.1) h
  have hinj1 : Set.InjOn (fun e : Fin n => ((e, (1 : Fin 2)), decide (e ∉ B))) (inc ends v) := by
    intro e1 _ e2 _ h
    exact congrArg (fun z => z.1.1) h
  rw [Finset.prod_image hinj0, Finset.prod_image hinj1]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ A <;> simp [litP, he]
  · refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : e ∈ B <;> simp [litP, he]

private lemma indClause_card_le {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (v : Fin m) (A B : Finset (Fin n)) :
    (indClause ends v A B).card ≤ 2 * d := by
  classical
  unfold indClause
  have h1 : ((inc ends v).image fun e => ((e, (0 : Fin 2)), decide (e ∉ A))).card ≤ (inc ends v).card :=
    Finset.card_image_le
  have h2 : ((inc ends v).image fun e => ((e, (1 : Fin 2)), decide (e ∉ B))).card ≤ (inc ends v).card :=
    Finset.card_image_le
  have h3 := hdeg v
  have hu := Finset.card_union_le
    ((inc ends v).image fun e => ((e, (0 : Fin 2)), decide (e ∉ A)))
    ((inc ends v).image fun e => ((e, (1 : Fin 2)), decide (e ∉ B)))
  change (inc ends v).card ≤ d at h3
  omega

private def sPoly {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  ∑ e ∈ inc ends v, X (e, (0 : Fin 2))

private def LPoly {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) (v : Fin m) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  sPoly ends v + C (bit0 (t v))

private def e2Poly {m n : ℕ} (ends : Fin n → Fin m × Fin m) (v : Fin m) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  ∑ p ∈ (inc ends v ×ˢ inc ends v).filter (fun p => p.1 < p.2),
    X (p.1, (0 : Fin 2)) * X (p.2, (0 : Fin 2))

private def RPoly {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) (v : Fin m) :
    MvPolynomial (Fin n × Fin 2) (ZMod 2) :=
  e2Poly ends v + (∑ e ∈ inc ends v, X (e, (1 : Fin 2))) +
    (∑ e ∈ outE ends v, X (e, (0 : Fin 2))) + C (bit1 (t v))

private lemma signed_sum_eq {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2)
    (v : Fin m) (A B : Finset (Fin n)) (hA : A ⊆ inc ends v) (hB : B ⊆ inc ends v) :
    (∑ e : Fin n,
      ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
       (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) =
    ((A.card % 2 : ℕ) : ZMod 4) +
      2 * (((Nat.choose A.card 2 % 2 + (A.filter fun e => (ends e).1 = v).card + B.card) % 2 : ℕ) : ZMod 4) := by
  classical
  have hsplit_e : ∀ e : Fin n,
      ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
       (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0)) =
      (if e ∈ A then (1 : ZMod 4) else 0) +
      2 * (if e ∈ A ∧ (ends e).1 = v then (1 : ZMod 4) else 0) +
      2 * (if e ∈ B then (1 : ZMod 4) else 0) := by
    intro e
    have hne := hloopless e
    by_cases h1 : (ends e).1 = v
    · have h2 : (ends e).2 ≠ v := fun h => hne (h1.trans h.symm)
      by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp [h1, h2, heA, heB] <;> decide
    · by_cases h2 : (ends e).2 = v
      · by_cases heA : e ∈ A <;> by_cases heB : e ∈ B <;> simp [h1, h2, heA, heB]
      · have hnotA : e ∉ A := fun hm => by
          have := Finset.mem_filter.mp (hA hm)
          exact this.2.elim h1 h2
        have hnotB : e ∉ B := fun hm => by
          have := Finset.mem_filter.mp (hB hm)
          exact this.2.elim h1 h2
        simp [h1, h2, hnotA, hnotB]
  rw [Finset.sum_congr rfl (fun e _ => hsplit_e e), Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hSA : ∑ e : Fin n, (if e ∈ A then (1 : ZMod 4) else 0) = (A.card : ZMod 4) := by simp
  have hSOut : ∑ e : Fin n, (if e ∈ A ∧ (ends e).1 = v then (1 : ZMod 4) else 0) =
      ((A.filter fun e => (ends e).1 = v).card : ZMod 4) := by
    have hfilt : (Finset.univ.filter fun e : Fin n => e ∈ A ∧ (ends e).1 = v) =
        A.filter fun e => (ends e).1 = v := by
      ext e; simp
    rw [Finset.sum_boole, hfilt]
  have hSB : ∑ e : Fin n, (if e ∈ B then (1 : ZMod 4) else 0) = (B.card : ZMod 4) := by simp
  rw [hSA, hSOut, hSB, nat_mod4_bits A.card]
  rw [add_assoc, add_assoc, ← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add, zmod4_two_mul_cast]
  rw [Nat.add_assoc]

private lemma local_valid_bits {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4)
    (v : Fin m) (A B : Finset (Fin n)) (hA : A ⊆ inc ends v) (hB : B ⊆ inc ends v)
    (heq : (∑ e : Fin n,
      ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
       (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) = t v) :
    ((A.card : ZMod 2) + bit0 (t v) = 0) ∧
    ((Nat.choose A.card 2 : ZMod 2) + (B.card : ZMod 2) +
      ((A.filter fun e => (ends e).1 = v).card : ZMod 2) + bit1 (t v) = 0) := by
  rw [signed_sum_eq ends hloopless v A B hA hB, zmod4_eq_bits (t v)] at heq
  have hlt1 : (t v).val / 2 < 2 := by
    have := (t v).val_lt
    omega
  obtain ⟨hb0, hb1⟩ := zmod4_bits_unique (A.card % 2)
    ((Nat.choose A.card 2 % 2 + (A.filter fun e => (ends e).1 = v).card + B.card) % 2)
    ((t v).val % 2) ((t v).val / 2)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hlt1 heq
  constructor
  · unfold bit0
    rw [← zmod2_cast_mod2 A.card, hb0, zmod2_add_self]
  · unfold bit1
    have hsum2 : (Nat.choose A.card 2 : ZMod 2) + (B.card : ZMod 2) +
        ((A.filter fun e => (ends e).1 = v).card : ZMod 2) =
        (((Nat.choose A.card 2 % 2 + (A.filter fun e => (ends e).1 = v).card + B.card) % 2 : ℕ) : ZMod 2) := by
      rw [zmod2_cast_mod2, Nat.cast_add, Nat.cast_add, zmod2_cast_mod2]
      ring
    rw [hsum2, hb1, zmod2_add_self]

private lemma indPoly_derivable_of_ne {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (t : Fin m → ZMod 4)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (v : Fin m) (A B : Finset (Fin n))
    (hA : A ∈ (inc ends v).powerset) (hB : B ∈ (inc ends v).powerset)
    (hne : (∑ e : Fin n,
      ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
       (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) ≠ t v) :
    PCDerivable (sys ends t) (2 * d + 1) (indPoly ends v A B) := by
  rw [← clausePoly_indClause ends v A B]
  apply PCDerivable.ax
  · right
    refine ⟨indClause ends v A B, ?_, rfl⟩
    refine ⟨v, A, B, ?_, ?_, hne, rfl⟩
    · intro e he
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hA he)).2
    · intro e he
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hB he)).2
  · exact (totalDegree_clausePoly_le _).trans ((indClause_card_le ends hdeg v A B).trans (by omega))

private lemma LPoly_expand {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) (v : Fin m) :
    LPoly ends t v =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C ((A.card : ZMod 2) + bit0 (t v)) * indPoly ends v A B := by
  classical
  have h1 : ∀ e ∈ inc ends v,
      X (e, (0 : Fin 2)) =
        ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
          (if e ∈ A then indPoly ends v A B else 0) := by
    intro e he
    have hsub := sum_prodLit_subset (0 : Fin 2) (inc ends v) {e} (Finset.singleton_subset_iff.mpr he)
    simp only [Finset.prod_singleton, Finset.singleton_subset_iff] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases heA : e ∈ A
    · simp only [heA, ↓reduceIte, indPoly, ← Finset.mul_sum, sum_prodLit_eq_one, mul_one]
    · simp [heA]
  have hconst : C (bit0 (t v)) =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C (bit0 (t v)) * indPoly ends v A B := by
    calc (C (bit0 (t v)) : MvPolynomial (Fin n × Fin 2) (ZMod 2))
        = C (bit0 (t v)) * ((∑ A ∈ (inc ends v).powerset, prodLit (0 : Fin 2) (inc ends v) A) *
            (∑ B ∈ (inc ends v).powerset, prodLit (1 : Fin 2) (inc ends v) B)) := by
          rw [sum_prodLit_eq_one, sum_prodLit_eq_one, mul_one, mul_one]
      _ = ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
            C (bit0 (t v)) * indPoly ends v A B := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp [indPoly]
  unfold LPoly sPoly
  rw [Finset.sum_congr rfl h1, hconst]
  rw [Finset.sum_comm]
  have hsw : (∑ A ∈ (inc ends v).powerset, ∑ e ∈ inc ends v, ∑ B ∈ (inc ends v).powerset,
        if e ∈ A then indPoly ends v A B else 0) =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C (A.card : ZMod 2) * indPoly ends v A B := by
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hfilt : (inc ends v).filter (fun e => e ∈ A) = A := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hA h, h⟩⟩
    calc ∑ e ∈ inc ends v, (if e ∈ A then indPoly ends v A B else 0)
        = ∑ _e ∈ (inc ends v).filter (fun e => e ∈ A), indPoly ends v A B := by
          rw [Finset.sum_filter]
      _ = (A.card : ℕ) • indPoly ends v A B := by rw [hfilt, Finset.sum_const]
      _ = C (A.card : ZMod 2) * indPoly ends v A B := by
          rw [nsmul_eq_mul, C_eq_natCast]
  rw [hsw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_add, add_mul]

private lemma LPoly_derivable {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (v : Fin m) :
    PCDerivable (sys ends t) (2 * d + 1) (LPoly ends t v) := by
  rw [LPoly_expand ends t v]
  refine pc_sum _ _ fun A hA => pc_sum _ _ fun B hB => ?_
  by_cases hvalid :
      (∑ e : Fin n,
        ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
         (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) = t v
  · have h0 := (local_valid_bits ends hloopless t v A B
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) hvalid).1
    rw [h0, map_zero, zero_mul]
    exact PCDerivable.zero
  · exact pc_C_mul _ (indPoly_derivable_of_ne ends t hdeg v A B hA hB hvalid)

private lemma RPoly_expand {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) (v : Fin m) :
    RPoly ends t v =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C ((Nat.choose A.card 2 : ZMod 2) + (B.card : ZMod 2) +
          ((A.filter fun e => (ends e).1 = v).card : ZMod 2) + bit1 (t v)) * indPoly ends v A B := by
  classical
  have hpair : ∀ p ∈ (inc ends v ×ˢ inc ends v).filter (fun p => p.1 < p.2),
      X (p.1, (0 : Fin 2)) * X (p.2, (0 : Fin 2)) =
        ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
          (if p.1 ∈ A ∧ p.2 ∈ A then indPoly ends v A B else 0) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
    rcases Finset.mem_product.mp hmem with ⟨hp1, hp2⟩
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have hU : ({p.1, p.2} : Finset (Fin n)) ⊆ inc ends v := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hp1
      · rw [Finset.mem_singleton.mp hx2]; exact hp2
    have hsub := sum_prodLit_subset (0 : Fin 2) (inc ends v) {p.1, p.2} hU
    rw [Finset.prod_pair hne] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hiff : ({p.1, p.2} : Finset (Fin n)) ⊆ A ↔ p.1 ∈ A ∧ p.2 ∈ A := by
      simp [Finset.insert_subset_iff]
    by_cases h12 : p.1 ∈ A ∧ p.2 ∈ A
    · have h12' : ({p.1, p.2} : Finset (Fin n)) ⊆ A := hiff.mpr h12
      rw [ite_eq_left h12']
      simp only [ite_eq_left h12, indPoly, ← Finset.mul_sum, sum_prodLit_eq_one, mul_one]
    · have h12' : ¬ ({p.1, p.2} : Finset (Fin n)) ⊆ A := fun h => h12 (hiff.mp h)
      rw [ite_eq_right h12']
      simp [ite_eq_right h12]
  have hb1 : ∀ e ∈ inc ends v,
      X (e, (1 : Fin 2)) =
        ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
          (if e ∈ B then indPoly ends v A B else 0) := by
    intro e he
    have hsub := sum_prodLit_subset (1 : Fin 2) (inc ends v) {e} (Finset.singleton_subset_iff.mpr he)
    simp only [Finset.prod_singleton, Finset.singleton_subset_iff] at hsub
    calc (X (e, (1 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2))
        = (∑ A ∈ (inc ends v).powerset, prodLit (0 : Fin 2) (inc ends v) A) *
          (∑ B ∈ (inc ends v).powerset, if e ∈ B then prodLit (1 : Fin 2) (inc ends v) B else 0) := by
          rw [sum_prodLit_eq_one, hsub, one_mul]
      _ = ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
            (if e ∈ B then indPoly ends v A B else 0) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases heB : e ∈ B <;> simp [heB, indPoly]
  have hout : ∀ e ∈ outE ends v,
      X (e, (0 : Fin 2)) =
        ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
          (if e ∈ A then indPoly ends v A B else 0) := by
    intro e he
    have heinc : e ∈ inc ends v := (Finset.mem_filter.mp he).1
    have hsub := sum_prodLit_subset (0 : Fin 2) (inc ends v) {e} (Finset.singleton_subset_iff.mpr heinc)
    simp only [Finset.prod_singleton, Finset.singleton_subset_iff] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun A _ => ?_
    by_cases heA : e ∈ A
    · simp only [heA, ↓reduceIte, indPoly, ← Finset.mul_sum, sum_prodLit_eq_one, mul_one]
    · simp [heA]
  have hconst : C (bit1 (t v)) =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C (bit1 (t v)) * indPoly ends v A B := by
    calc (C (bit1 (t v)) : MvPolynomial (Fin n × Fin 2) (ZMod 2))
        = C (bit1 (t v)) * ((∑ A ∈ (inc ends v).powerset, prodLit (0 : Fin 2) (inc ends v) A) *
            (∑ B ∈ (inc ends v).powerset, prodLit (1 : Fin 2) (inc ends v) B)) := by
          rw [sum_prodLit_eq_one, sum_prodLit_eq_one, mul_one, mul_one]
      _ = ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
            C (bit1 (t v)) * indPoly ends v A B := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp [indPoly]
  have hT1 : e2Poly ends v =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C (Nat.choose A.card 2 : ZMod 2) * indPoly ends v A B := by
    unfold e2Poly
    rw [Finset.sum_congr rfl hpair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hfilt : ((inc ends v ×ˢ inc ends v).filter (fun p => p.1 < p.2)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A) =
        (A ×ˢ A).filter (fun p => p.1 < p.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨_, hlt⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, hlt⟩
      · rintro ⟨⟨h1, h2⟩, hlt⟩
        exact ⟨⟨⟨Finset.mem_powerset.mp hA h1, Finset.mem_powerset.mp hA h2⟩, hlt⟩, h1, h2⟩
    calc ∑ p ∈ (inc ends v ×ˢ inc ends v).filter (fun p => p.1 < p.2),
          (if p.1 ∈ A ∧ p.2 ∈ A then indPoly ends v A B else 0)
        = ∑ _p ∈ ((inc ends v ×ˢ inc ends v).filter (fun p => p.1 < p.2)).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A),
            indPoly ends v A B := by rw [← Finset.sum_filter]
      _ = (Nat.choose A.card 2) • indPoly ends v A B := by
          rw [hfilt, Finset.sum_const, card_lt_pairs A]
      _ = C (Nat.choose A.card 2 : ZMod 2) * indPoly ends v A B := by
          rw [nsmul_eq_mul, C_eq_natCast]
  have hT2 : (∑ e ∈ inc ends v, X (e, (1 : Fin 2))) =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C (B.card : ZMod 2) * indPoly ends v A B := by
    rw [Finset.sum_congr rfl hb1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B hB => ?_
    have hfilt : (inc ends v).filter (fun e => e ∈ B) = B := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hB h, h⟩⟩
    calc ∑ e ∈ inc ends v, (if e ∈ B then indPoly ends v A B else 0)
        = ∑ _e ∈ (inc ends v).filter (fun e => e ∈ B), indPoly ends v A B := by rw [← Finset.sum_filter]
      _ = B.card • indPoly ends v A B := by rw [hfilt, Finset.sum_const]
      _ = C (B.card : ZMod 2) * indPoly ends v A B := by rw [nsmul_eq_mul, C_eq_natCast]
  have hT3 : (∑ e ∈ outE ends v, X (e, (0 : Fin 2))) =
      ∑ A ∈ (inc ends v).powerset, ∑ B ∈ (inc ends v).powerset,
        C ((A.filter fun e => (ends e).1 = v).card : ZMod 2) * indPoly ends v A B := by
    rw [Finset.sum_congr rfl hout, Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    have hfilt : (outE ends v).filter (fun e => e ∈ A) = A.filter (fun e => (ends e).1 = v) := by
      ext e
      simp only [outE, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨Finset.mem_powerset.mp hA h2, h1⟩, h2⟩
    calc ∑ e ∈ outE ends v, (if e ∈ A then indPoly ends v A B else 0)
        = ∑ _e ∈ (outE ends v).filter (fun e => e ∈ A), indPoly ends v A B := by rw [← Finset.sum_filter]
      _ = (A.filter fun e => (ends e).1 = v).card • indPoly ends v A B := by rw [hfilt, Finset.sum_const]
      _ = C ((A.filter fun e => (ends e).1 = v).card : ZMod 2) * indPoly ends v A B := by
          rw [nsmul_eq_mul, C_eq_natCast]
  unfold RPoly
  rw [hT1, hT2, hT3, hconst]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [map_add]
  ring

private lemma RPoly_derivable {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (v : Fin m) :
    PCDerivable (sys ends t) (2 * d + 1) (RPoly ends t v) := by
  rw [RPoly_expand ends t v]
  refine pc_sum _ _ fun A hA => pc_sum _ _ fun B hB => ?_
  by_cases hvalid :
      (∑ e : Fin n,
        ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
         (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) = t v
  · have h1 := (local_valid_bits ends hloopless t v A B
      (Finset.mem_powerset.mp hA) (Finset.mem_powerset.mp hB) hvalid).2
    rw [h1, map_zero, zero_mul]
    exact PCDerivable.zero
  · exact pc_C_mul _ (indPoly_derivable_of_ne ends t hdeg v A B hA hB hvalid)

private lemma LPoly_deg_le_one {m n : ℕ} (ends : Fin n → Fin m × Fin m) (t : Fin m → ZMod 4) (v : Fin m) :
    (LPoly ends t v).totalDegree ≤ 1 := by
  unfold LPoly sPoly
  apply (totalDegree_add _ _).trans
  refine max_le ?_ (by simp)
  exact totalDegree_sum_le _ _ 1 fun e _ => totalDegree_X_le (e, (0 : Fin 2))

private lemma one_le_d_of_edge {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (e : Fin n) : 1 ≤ d := by
  have he : e ∈ inc ends (ends e).1 := by
    simp [inc]
  have h1 : 1 ≤ (inc ends (ends e).1).card := Finset.card_pos.mpr ⟨e, he⟩
  have h2 := hdeg (ends e).1
  change (inc ends (ends e).1).card ≤ d at h2
  omega

private lemma LPoly_mul_derivable {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (v w : Fin m) :
    PCDerivable (sys ends t) (2 * d + 1) (LPoly ends t v * LPoly ends t w) := by
  have hLw := LPoly_derivable ends hloopless t hdeg w
  unfold LPoly sPoly
  rw [add_mul, Finset.sum_mul]
  refine PCDerivable.add (pc_sum _ _ fun e _ => ?_) (pc_C_mul _ hLw)
  apply PCDerivable.mulX (e, (0 : Fin 2)) hLw
  have hd : 1 ≤ d := one_le_d_of_edge ends hdeg e
  calc (X (e, (0 : Fin 2)) * LPoly ends t w).totalDegree
      ≤ (X (e, (0 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)).totalDegree +
        (LPoly ends t w).totalDegree := totalDegree_mul _ _
    _ ≤ 1 + 1 := Nat.add_le_add (totalDegree_X_le _) (LPoly_deg_le_one ends t w)
    _ ≤ 2 * d + 1 := by omega

private lemma sum_sPoly_eq_zero {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) : ∑ v : Fin m, sPoly ends v = 0 := by
  classical
  unfold sPoly
  have hrew : ∀ v : Fin m,
      ∑ e ∈ inc ends v, (X (e, (0 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) =
      ∑ e : Fin n, if (ends e).1 = v ∨ (ends e).2 = v then X (e, (0 : Fin 2)) else 0 := by
    intro v
    simp [inc, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun v _ => hrew v), Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hfilt : (Finset.univ.filter fun v : Fin m => (ends e).1 = v ∨ (ends e).2 = v) =
      {(ends e).1, (ends e).2} := by
    ext v
    simp [eq_comm]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair (hloopless e), mv_add_self]

private lemma sum_b_eq_zero {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) :
    ∑ v : Fin m, ∑ e ∈ inc ends v, (X (e, (1 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) = 0 := by
  classical
  have hrew : ∀ v : Fin m,
      ∑ e ∈ inc ends v, (X (e, (1 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) =
      ∑ e : Fin n, if (ends e).1 = v ∨ (ends e).2 = v then X (e, (1 : Fin 2)) else 0 := by
    intro v
    simp [inc, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun v _ => hrew v), Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hfilt : (Finset.univ.filter fun v : Fin m => (ends e).1 = v ∨ (ends e).2 = v) =
      {(ends e).1, (ends e).2} := by
    ext v
    simp [eq_comm]
  rw [← Finset.sum_filter, hfilt, Finset.sum_pair (hloopless e), mv_add_self]

private lemma sum_outE_eq {m n : ℕ} (ends : Fin n → Fin m × Fin m) :
    ∑ v : Fin m, ∑ e ∈ outE ends v, (X (e, (0 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) =
    ∑ e : Fin n, X (e, (0 : Fin 2)) := by
  classical
  have hrew : ∀ v : Fin m,
      ∑ e ∈ outE ends v, (X (e, (0 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) =
      ∑ e : Fin n, if (ends e).1 = v then X (e, (0 : Fin 2)) else 0 := by
    intro v
    have hfilt : outE ends v = Finset.univ.filter (fun e : Fin n => (ends e).1 = v) := by
      ext e
      simp only [outE, inc, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
    rw [hfilt, Finset.sum_filter]
  rw [Finset.sum_congr rfl (fun v _ => hrew v), Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp

private lemma sum_quad_sPoly {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) :
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      sPoly ends p.1 * sPoly ends p.2) +
    (∑ e : Fin n, (X (e, (0 : Fin 2)) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) * X (e, (0 : Fin 2))) +
    (∑ v : Fin m, e2Poly ends v) = 0 := by
  classical
  let aX : Fin n → MvPolynomial (Fin n × Fin 2) (ZMod 2) := fun e => X (e, (0 : Fin 2))
  let T1 := ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    sPoly ends p.1 * sPoly ends p.2
  let T2 := ∑ v : Fin m, e2Poly ends v
  have hT1 : T1 = ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      ∑ q : Fin n × Fin n,
        if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold sPoly
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    have hfilt : inc ends p.1 ×ˢ inc ends p.2 =
        (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2) := by
      ext q; simp
    rw [hfilt, Finset.sum_filter]
  rw [show (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      sPoly ends p.1 * sPoly ends p.2) = T1 from rfl, hT1, Finset.sum_comm]
  have hsplit_q :
      (∑ q : Fin n × Fin n,
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0) =
      (∑ e : Fin n, aX e * aX e) +
      (∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
          if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0) := by
    have hpart : (Finset.univ : Finset (Fin n × Fin n)) =
        (Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2) ∪
        ((Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) ∪
         (Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1)) := by
      ext q
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy q.1 q.2 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hd1 : Disjoint (Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2)
        ((Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2) ∪
         (Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have heq := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
    have hd2 : Disjoint (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2)
        (Finset.univ.filter fun q : Fin n × Fin n => q.2 < q.1) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd1, Finset.sum_union hd2]
    congr 1
    · have hdiag_set : (Finset.univ.filter fun q : Fin n × Fin n => q.1 = q.2) =
          Finset.univ.image (fun e : Fin n => (e, e)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨q.1, Prod.ext rfl h⟩, fun ⟨e, h⟩ => by rw [← h]⟩
      rw [hdiag_set, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      refine Finset.sum_congr rfl fun e _ => ?_
      have huniq : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
          (fun p => p.1 < p.2)).filter (fun p => e ∈ inc ends p.1 ∧ e ∈ inc ends p.2) =
          {(min (ends e).1 (ends e).2, max (ends e).1 (ends e).2)} := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_singleton, inc]
        have hne := hloopless e
        constructor
        · rintro ⟨hlt, h1, h2⟩
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact absurd (h1.symm.trans h2) (ne_of_lt hlt)
          · have hlt' : (ends e).1 < (ends e).2 := by rw [h1, h2]; exact hlt
            exact Prod.ext (by rw [min_eq_left (le_of_lt hlt')]; exact h1.symm)
              (by rw [max_eq_right (le_of_lt hlt')]; exact h2.symm)
          · have hlt' : (ends e).2 < (ends e).1 := by rw [h1, h2]; exact hlt
            exact Prod.ext (by rw [min_eq_right (le_of_lt hlt')]; exact h1.symm)
              (by rw [max_eq_left (le_of_lt hlt')]; exact h2.symm)
          · exact absurd (h1.symm.trans h2) (ne_of_lt hlt)
        · rintro rfl
          rcases lt_or_gt_of_ne hne with h | h
          · simp [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h), h]
          · simp [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h), h]
      rw [← Finset.sum_filter, huniq, Finset.sum_singleton]
    · have hswap_q :
          (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.2 < q.1),
            ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
              if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0) =
          ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
            ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
              if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0 := by
        refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
        · intro q hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
        · intro q1 _ q2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
        · intro q _
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩
          · intro p1 _ p2 _ h
            exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
          · intro p hp
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (Finset.mem_filter.mp hp).2⟩, rfl⟩
          · intro p _
            simp only [and_comm, mul_comm]
      rw [hswap_q, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hne_split : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)) =
          ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)) ∪
          ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj_p : Disjoint
          ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2))
          ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) := by
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hne_split, Finset.sum_union hdisj_p]
  have hT2 : T2 =
      ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
          if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0 := by
    have h1 : T2 = ∑ v : Fin m, ∑ q ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2),
        if q.1 ∈ inc ends v ∧ q.2 ∈ inc ends v then aX q.1 * aX q.2 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold e2Poly
      have hfilt : (inc ends v ×ˢ inc ends v).filter (fun q => q.1 < q.2) =
          ((Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 < q.2)).filter
            (fun q => q.1 ∈ inc ends v ∧ q.2 ∈ inc ends v) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hfilt, Finset.sum_filter]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hdiag : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) =
        Finset.univ.image (fun v : Fin m => (v, v)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨v, h⟩ => by rw [← h]⟩
    rw [hdiag, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
  rw [hsplit_q, show (∑ v : Fin m, e2Poly ends v) = T2 from rfl, hT2]
  have hcancel_diag :
      ((∑ e : Fin n, aX e * aX e) +
        ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
          ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
            if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0) +
      (∑ e : Fin n, aX e * aX e) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2),
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
          if q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2 then aX q.1 * aX q.2 else 0 := by
    rw [add_comm (∑ e : Fin n, aX e * aX e), add_assoc, mv_add_self, add_zero]
  rw [hcancel_diag, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hall : (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)) =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)) ∪
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  have hdisj_all : Disjoint
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2))
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.sum_union hdisj_all, ← hall, ← Finset.sum_filter]
  have hcard4 : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
      (fun p => q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2)).card = 4 := by
    have hprod : (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter
        (fun p => q.1 ∈ inc ends p.1 ∧ q.2 ∈ inc ends p.2) =
        ({(ends q.1).1, (ends q.1).2} : Finset (Fin m)) ×ˢ ({(ends q.2).1, (ends q.2).2} : Finset (Fin m)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, inc]
      tauto
    rw [hprod, Finset.card_product, Finset.card_pair (hloopless q.1), Finset.card_pair (hloopless q.2)]
  rw [Finset.sum_const, hcard4, nsmul_eq_mul]
  have h4 : ((4 : ℕ) : MvPolynomial (Fin n × Fin 2) (ZMod 2)) = 0 := by
    rw [← C_eq_natCast]
    have h4z : ((4 : ℕ) : ZMod 2) = 0 := rfl
    rw [h4z, map_zero]
  rw [h4, zero_mul]

private lemma sum_t0_pairs {m : ℕ} (t : Fin m → ZMod 4) :
    ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      bit0 (t p.1) * bit0 (t p.2) =
    (Nat.choose (Finset.univ.filter fun v : Fin m => bit0 (t v) = 1).card 2 : ZMod 2) := by
  classical
  set S0 := Finset.univ.filter fun v : Fin m => bit0 (t v) = 1
  have hterm : ∀ p : Fin m × Fin m,
      bit0 (t p.1) * bit0 (t p.2) = if p.1 ∈ S0 ∧ p.2 ∈ S0 then (1 : ZMod 2) else 0 := by
    intro p
    have h01 : ∀ v : Fin m, v ∉ S0 → bit0 (t v) = 0 := by
      intro v hv
      have hne : bit0 (t v) ≠ 1 := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rcases zmod2_eq_zero_or_one (bit0 (t v)) with h | h
      · exact h
      · exact absurd h hne
    by_cases hp1 : p.1 ∈ S0 <;> by_cases hp2 : p.2 ∈ S0
    · have e1 : bit0 (t p.1) = 1 := (Finset.mem_filter.mp hp1).2
      have e2 : bit0 (t p.2) = 1 := (Finset.mem_filter.mp hp2).2
      simp [hp1, hp2, e1, e2]
    · simp [hp1, hp2, h01 p.2 hp2]
    · simp [hp1, hp2, h01 p.1 hp1]
    · simp [hp1, hp2, h01 p.1 hp1]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), ← Finset.sum_filter]
  have hfilt : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).filter
      (fun p => p.1 ∈ S0 ∧ p.2 ∈ S0) = (S0 ×ˢ S0).filter (fun p => p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, card_lt_pairs S0]

private lemma sum_cross_eq_zero {m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4) (hsum : ∑ v, t v = 2) :
    (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      (C (bit0 (t p.1)) * sPoly ends p.2 + C (bit0 (t p.2)) * sPoly ends p.1)) +
    (∑ v : Fin m, C (bit0 (t v)) * LPoly ends t v) = 0 := by
  classical
  have h1 :
      (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (C (bit0 (t p.1)) * sPoly ends p.2 + C (bit0 (t p.2)) * sPoly ends p.1)) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
        C (bit0 (t p.1)) * sPoly ends p.2 := by
    rw [Finset.sum_add_distrib]
    have hswap :
        (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          C (bit0 (t p.2)) * sPoly ends p.1) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
          C (bit0 (t p.1)) * sPoly ends p.2 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          (Finset.mem_filter.mp hp).2⟩, rfl⟩
      · intro p _; rfl
    have hne : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)) =
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)) ∪
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2))
        ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [hswap, ← Finset.sum_union hdisj, ← hne]
  have hL : (∑ v : Fin m, C (bit0 (t v)) * LPoly ends t v) =
      (∑ v : Fin m, C (bit0 (t v)) * sPoly ends v) + C (∑ v : Fin m, bit0 (t v)) := by
    have hstep : ∀ v : Fin m, C (bit0 (t v)) * LPoly ends t v =
        C (bit0 (t v)) * sPoly ends v + C (bit0 (t v)) := by
      intro v
      unfold LPoly
      rw [mul_add, ← map_mul, zmod2_mul_self]
    rw [Finset.sum_congr rfl (fun v _ => hstep v), Finset.sum_add_distrib, map_sum]
  have hsum0 : ∑ v : Fin m, bit0 (t v) = 0 := (zmod4_sum_bits t hsum).1
  rw [h1, hL, hsum0, map_zero, add_zero]
  have hdiag : (∑ v : Fin m, C (bit0 (t v)) * sPoly ends v) =
      ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
        C (bit0 (t p.1)) * sPoly ends p.2 := by
    have hset : ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) =
        Finset.univ.image (fun v : Fin m => (v, v)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨p.1, Prod.ext rfl h⟩, fun ⟨v, h⟩ => by rw [← h]⟩
    rw [hset, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
  rw [hdiag]
  have hall : (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)) =
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2)) ∪
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    tauto
  have hdisj : Disjoint
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2))
      ((Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [← Finset.sum_union hdisj, ← hall, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum, sum_sPoly_eq_zero ends hloopless, mul_zero]

theorem mainRefutable {d m n : ℕ} (ends : Fin n → Fin m × Fin m)
    (hloopless : ∀ e, (ends e).1 ≠ (ends e).2) (t : Fin m → ZMod 4)
    (hdeg : ∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d)
    (hsum : ∑ v, t v = 2) : PCRefutable (sys ends t) (2 * d + 1) := by
  classical
  let aX : Fin n → MvPolynomial (Fin n × Fin 2) (ZMod 2) := fun e => X (e, (0 : Fin 2))
  let P_quad := ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    LPoly ends t p.1 * LPoly ends t p.2
  let P_lin := ∑ v : Fin m, C (bit0 (t v)) * LPoly ends t v
  let P_bool := ∑ e : Fin n, (aX e * aX e + aX e)
  let P_R := ∑ v : Fin m, RPoly ends t v
  have h1 : PCDerivable (sys ends t) (2 * d + 1) P_quad :=
    pc_sum _ _ fun p _ => LPoly_mul_derivable ends hloopless t hdeg p.1 p.2
  have h2 : PCDerivable (sys ends t) (2 * d + 1) P_lin :=
    pc_sum _ _ fun v _ => pc_C_mul _ (LPoly_derivable ends hloopless t hdeg v)
  have h3 : PCDerivable (sys ends t) (2 * d + 1) P_bool := by
    refine pc_sum _ _ fun e _ => PCDerivable.ax (Or.inl ⟨(e, (0 : Fin 2)), rfl⟩) ?_
    have hd : 1 ≤ d := one_le_d_of_edge ends hdeg e
    exact (totalDegree_bool_ax_le (e, (0 : Fin 2))).trans (by omega)
  have h4 : PCDerivable (sys ends t) (2 * d + 1) P_R :=
    pc_sum _ _ fun v _ => RPoly_derivable ends hloopless t hdeg v
  have htot : PCDerivable (sys ends t) (2 * d + 1) (P_quad + P_lin + P_bool + P_R) :=
    PCDerivable.add (PCDerivable.add (PCDerivable.add h1 h2) h3) h4
  have hid : P_quad + P_lin + P_bool + P_R = 1 := by
    set S_quad := ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      sPoly ends p.1 * sPoly ends p.2
    set S_cross := ∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      (C (bit0 (t p.1)) * sPoly ends p.2 + C (bit0 (t p.2)) * sPoly ends p.1)
    set S_c0 := C (∑ p ∈ (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
      bit0 (t p.1) * bit0 (t p.2))
    set S_a2 := ∑ e : Fin n, aX e * aX e
    set S_a1 := ∑ e : Fin n, aX e
    set S_e2 := ∑ v : Fin m, e2Poly ends v
    set S_c1 := C (∑ v : Fin m, bit1 (t v))
    have hPq : P_quad = S_quad + S_cross + S_c0 := by
      have hexp : ∀ p : Fin m × Fin m,
          LPoly ends t p.1 * LPoly ends t p.2 =
          sPoly ends p.1 * sPoly ends p.2 +
          (C (bit0 (t p.1)) * sPoly ends p.2 + C (bit0 (t p.2)) * sPoly ends p.1) +
          C (bit0 (t p.1) * bit0 (t p.2)) := by
        intro p
        unfold LPoly
        rw [map_mul]
        ring
      dsimp only [P_quad, S_quad, S_cross, S_c0]
      rw [Finset.sum_congr rfl (fun p _ => hexp p), Finset.sum_add_distrib, Finset.sum_add_distrib, map_sum]
    have hPb : P_bool = S_a2 + S_a1 := by
      dsimp only [P_bool, S_a2, S_a1]
      exact Finset.sum_add_distrib
    have hPR : P_R = S_e2 + S_a1 + S_c1 := by
      dsimp only [P_R, S_e2, S_a1, S_c1]
      unfold RPoly
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [sum_b_eq_zero ends hloopless, add_zero, sum_outE_eq ends, map_sum]
    have hA : S_quad + S_a2 + S_e2 = 0 := sum_quad_sPoly ends hloopless
    have hB : S_cross + P_lin = 0 := sum_cross_eq_zero ends hloopless t hsum
    have hC : S_c0 + S_c1 = (1 : MvPolynomial (Fin n × Fin 2) (ZMod 2)) := by
      dsimp only [S_c0, S_c1]
      rw [← map_add, sum_t0_pairs t, (zmod4_sum_bits t hsum).2, map_one]
    have hD : S_a1 + S_a1 = 0 := mv_add_self S_a1
    rw [hPq, hPb, hPR]
    calc (S_quad + S_cross + S_c0) + P_lin + (S_a2 + S_a1) + (S_e2 + S_a1 + S_c1)
        = (S_quad + S_a2 + S_e2) + (S_cross + P_lin) + (S_a1 + S_a1) + (S_c0 + S_c1) := by ring
      _ = 0 + 0 + 0 + 1 := by rw [hA, hB, hD, hC]
      _ = 1 := by simp
  rwa [hid] at htot

end

end PEqualNP.Outside.L_pcx_709_aux

theorem PEqualNP.Outside.L_pcx_709 : ∀ (d m n : ℕ) (ends : Fin n → Fin m × Fin m), (∀ e, (ends e).1 ≠ (ends e).2) →
  ∀ (t : Fin m → ZMod 4),
  (∀ v, (Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card ≤ d) →
  (∑ v, t v = 2) →
  PEqualNP.ProofComplexity.PCRefutable
    (PEqualNP.ProofComplexity.cnfSystem
      {C : PEqualNP.ProofComplexity.Clause (Fin n × Fin 2) | ∃ (v : Fin m) (A B : Finset (Fin n)),
        (∀ e ∈ A, (ends e).1 = v ∨ (ends e).2 = v) ∧ (∀ e ∈ B, (ends e).1 = v ∨ (ends e).2 = v) ∧
        (∑ e, ((if (ends e).2 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0) -
               (if (ends e).1 = v then ((if e ∈ A then 1 else 0) + 2 * (if e ∈ B then 1 else 0) : ZMod 4) else 0))) ≠ t v ∧
        C = ((Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).image
              fun e => ((e, (0 : Fin 2)), decide (e ∉ A))) ∪
            ((Finset.univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).image
              fun e => ((e, (1 : Fin 2)), decide (e ∉ B)))})
    (2 * d + 1) :=
  fun _ _ _ ends hloopless t hdeg hsum =>
    PEqualNP.Outside.L_pcx_709_aux.mainRefutable ends hloopless t hdeg hsum
