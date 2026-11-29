import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_672_aux

private def phiInt (z : Fin 3) : ℤ := if z = 0 then 2 else -1

private def phi (z : Fin 3) : ℚ := (phiInt z : ℚ)

private lemma phiInt_three_term : ∀ u a b c : Fin 3,
    phiInt (u + a) * phiInt (b - c) + phiInt (u + b) * phiInt (a - c) -
      phiInt (u + c) * phiInt (a - b) = 2 * phiInt (u + a + b - c) := by
  decide

private lemma phi_three_term (u a b c : Fin 3) :
    phi (u + a) * phi (b - c) + phi (u + b) * phi (a - c) -
      phi (u + c) * phi (a - b) = 2 * phi (u + a + b - c) := by
  have h := congrArg (Int.cast (R := ℚ)) (phiInt_three_term u a b c)
  simpa [phi] using h

private lemma phiInt_mul_eq : ∀ a b : Fin 3,
    phiInt a * phiInt b = phiInt (a - b) + phiInt (a + b) := by
  decide

private lemma phi_mul_eq (a b : Fin 3) :
    phi a * phi b = phi (a - b) + phi (a + b) := by
  have h := congrArg (Int.cast (R := ℚ)) (phiInt_mul_eq a b)
  simpa [phi] using h

private lemma phiInt_orbit_sum : ∀ a d : Fin 3, d ≠ 0 →
    phiInt a + phiInt (a + d) + phiInt (a + 2 * d) = 0 := by
  decide

private lemma phi_orbit_sum (a d : Fin 3) (hd : d ≠ 0) :
    phi a + phi (a + d) + phi (a + 2 * d) = 0 := by
  have h := congrArg (Int.cast (R := ℚ)) (phiInt_orbit_sum a d hd)
  simpa [phi] using h

private lemma phiInt_30_id : ∀ x y z : Fin 3,
    phiInt (x + y + z) =
      2 - 6 * (if z ≠ x then 1 else 0) - 6 * (if z ≠ y then 1 else 0) +
      3 * (if x ≠ y then 1 else 0) + 9 * (if z ≠ x ∧ z ≠ y then 1 else 0) := by
  decide

private lemma phi_neg (a : Fin 3) : phi (-a) = phi a := by
  have h : ∀ z : Fin 3, phiInt (-z) = phiInt z := by decide
  exact congrArg (Int.cast (R := ℚ)) (h a)

private lemma phi_zero : phi 0 = 2 := by
  norm_num [phi, phiInt]

private lemma phi_ne_zero (z : Fin 3) (hz : z ≠ 0) : phi z = -1 := by
  simp [phi, phiInt, hz]

private lemma fin3_ne_zero_iff (c : Fin 3) : c ≠ 0 ↔ c = 1 ∨ c = 2 := by
  revert c; decide

private lemma fin3_val_cases (c : Fin 3) :
    c.val = (if c = 1 then 1 else 0) + 2 * (if c = 2 then 1 else 0) := by
  revert c; decide

private lemma fin3_neg_eq_one (c : Fin 3) : -c = 1 ↔ c = 2 := by
  revert c; decide

private lemma fin3_neg_eq_two (c : Fin 3) : -c = 2 ↔ c = 1 := by
  revert c; decide

private lemma fin3_add_two_mul (a b : Fin 3) : a + 2 * b = a - b := by
  revert a b; decide

private def ValidProbe {V : Type*} [DecidableEq V] (r : ℕ) (A : Finset (V × Finset V)) : Prop :=
  (∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) ∧
  (∀ u ∈ A, ∀ v ∈ A, u ≠ v → Disjoint (insert u.1 u.2) (insert v.1 v.2)) ∧
  (A.filter (fun u => u.2.card = 2)).card ≤ r

private noncomputable def probeFn {V : Type*} (A : Finset (V × Finset V)) (x : V → Fin 3) : ℚ :=
  @ite _ (∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) (Classical.propDecidable _) 1 0

private def supportOf {V : Type*} [DecidableEq V] (A : Finset (V × Finset V)) : Finset V :=
  A.biUnion (fun u => insert u.1 u.2)

private noncomputable def spanOn {V : Type*} [DecidableEq V] (S : Finset V) (r : ℕ) :
    Submodule ℚ ((V → Fin 3) → ℚ) :=
  Submodule.span ℚ {f | ∃ A, ValidProbe r A ∧ supportOf A ⊆ S ∧ f = probeFn A}

private lemma spanOn_mono {V : Type*} [DecidableEq V] {S₁ S₂ : Finset V} {r₁ r₂ : ℕ}
    (hS : S₁ ⊆ S₂) (hr : r₁ ≤ r₂) : spanOn S₁ r₁ ≤ spanOn S₂ r₂ := by
  apply Submodule.span_mono
  rintro f ⟨A, ⟨h1, h2, h3⟩, hsub, rfl⟩
  exact ⟨A, ⟨h1, h2, le_trans h3 hr⟩, Finset.Subset.trans hsub hS, rfl⟩

private lemma probeFn_pos {V : Type*} {A : Finset (V × Finset V)} {x : V → Fin 3}
    (h : ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) : probeFn A x = 1 := by
  unfold probeFn
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) 1 0).mpr (fun hn => (hn h).elim)

private lemma probeFn_neg {V : Type*} {A : Finset (V × Finset V)} {x : V → Fin 3}
    (h : ¬ ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v) : probeFn A x = 0 := by
  unfold probeFn
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) 1 0).mpr (fun hp => (h hp).elim)

private lemma probeFn_empty {V : Type*} :
    probeFn (∅ : Finset (V × Finset V)) = fun _ => 1 := by
  ext x
  exact probeFn_pos (by simp)

private lemma validProbe_empty {V : Type*} [DecidableEq V] (r : ℕ) :
    ValidProbe r (∅ : Finset (V × Finset V)) := by
  refine ⟨by simp, by simp, by simp⟩

private lemma one_mem_spanOn {V : Type*} [DecidableEq V] (S : Finset V) (r : ℕ) :
    (fun _ : V → Fin 3 => (1 : ℚ)) ∈ spanOn S r := by
  rw [← probeFn_empty]
  exact Submodule.subset_span ⟨∅, validProbe_empty r, by simp [supportOf], rfl⟩

private lemma probeFn_pair {V : Type*} [DecidableEq V] (u v : V) (x : V → Fin 3) :
    probeFn {(u, {v})} x = if x u ≠ x v then 1 else 0 := by
  by_cases h : x u ≠ x v
  · rw [probeFn_pos, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    intro p hp w hw
    rw [Finset.mem_singleton] at hp; subst hp
    rw [Finset.mem_singleton] at hw; subst hw
    exact h
  · rw [probeFn_neg, ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
    intro hp
    exact h (hp (u, {v}) (Finset.mem_singleton_self _) v (Finset.mem_singleton_self _))

private lemma probeFn_triple {V : Type*} [DecidableEq V] (c a b : V) (x : V → Fin 3) :
    probeFn {(c, {a, b})} x = if x c ≠ x a ∧ x c ≠ x b then 1 else 0 := by
  by_cases h : x c ≠ x a ∧ x c ≠ x b
  · rw [probeFn_pos, ite_eq_left_iff.mpr (fun hn => (hn h).elim)]
    intro p hp w hw
    rw [Finset.mem_singleton] at hp; subst hp
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact h.1
    · rw [Finset.mem_singleton] at hw'; subst hw'; exact h.2
  · rw [probeFn_neg, ite_eq_right_iff.mpr (fun hp => (h hp).elim)]
    intro hp
    exact h ⟨hp (c, {a, b}) (Finset.mem_singleton_self _) a (Finset.mem_insert_self a {b}),
             hp (c, {a, b}) (Finset.mem_singleton_self _) b (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))⟩

private lemma probeFn_union {V : Type*} [DecidableEq V] {A₁ A₂ : Finset (V × Finset V)} :
    probeFn (A₁ ∪ A₂) = fun x => probeFn A₁ x * probeFn A₂ x := by
  ext x
  by_cases h1 : ∀ u ∈ A₁, ∀ v ∈ u.2, x u.1 ≠ x v <;>
    by_cases h2 : ∀ u ∈ A₂, ∀ v ∈ u.2, x u.1 ≠ x v
  · have h12 : ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := by
      intro u hu v hv
      rcases Finset.mem_union.mp hu with hu | hu
      · exact h1 u hu v hv
      · exact h2 u hu v hv
    rw [probeFn_pos h12, probeFn_pos h1, probeFn_pos h2, mul_one]
  · have h12 : ¬ ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun h =>
      h2 (fun u hu => h u (Finset.mem_union_right A₁ hu))
    rw [probeFn_neg h12, probeFn_pos h1, probeFn_neg h2, mul_zero]
  · have h12 : ¬ ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun h =>
      h1 (fun u hu => h u (Finset.mem_union_left A₂ hu))
    rw [probeFn_neg h12, probeFn_neg h1, probeFn_pos h2, zero_mul]
  · have h12 : ¬ ∀ u ∈ A₁ ∪ A₂, ∀ v ∈ u.2, x u.1 ≠ x v := fun h =>
      h1 (fun u hu => h u (Finset.mem_union_left A₂ hu))
    rw [probeFn_neg h12, probeFn_neg h1, probeFn_neg h2, zero_mul]

private lemma validProbe_union {V : Type*} [DecidableEq V] {A₁ A₂ : Finset (V × Finset V)}
    {r₁ r₂ : ℕ} (h1 : ValidProbe r₁ A₁) (h2 : ValidProbe r₂ A₂)
    (hdisj : Disjoint (supportOf A₁) (supportOf A₂)) :
    ValidProbe (r₁ + r₂) (A₁ ∪ A₂) := by
  rcases h1 with ⟨ha1, hb1, hc1⟩
  rcases h2 with ⟨ha2, hb2, hc2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact ha1 u hu
    · exact ha2 u hu
  · intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;>
      rcases Finset.mem_union.mp hv with hv | hv
    · exact hb1 u hu v hv huv
    · have s1 : insert u.1 u.2 ⊆ supportOf A₁ := Finset.subset_biUnion_of_mem (fun w => insert w.1 w.2) hu
      have s2 : insert v.1 v.2 ⊆ supportOf A₂ := Finset.subset_biUnion_of_mem (fun w => insert w.1 w.2) hv
      exact hdisj.mono s1 s2
    · have s1 : insert v.1 v.2 ⊆ supportOf A₁ := Finset.subset_biUnion_of_mem (fun w => insert w.1 w.2) hv
      have s2 : insert u.1 u.2 ⊆ supportOf A₂ := Finset.subset_biUnion_of_mem (fun w => insert w.1 w.2) hu
      exact (hdisj.mono s1 s2).symm
    · exact hb2 u hu v hv huv
  · rw [Finset.filter_union]
    exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add hc1 hc2)

private lemma spanOn_mul {V : Type*} [DecidableEq V] {S₁ S₂ : Finset V} {r₁ r₂ : ℕ}
    (hdisj : Disjoint S₁ S₂) {f₁ f₂ : (V → Fin 3) → ℚ}
    (hf₁ : f₁ ∈ spanOn S₁ r₁) (hf₂ : f₂ ∈ spanOn S₂ r₂) :
    (fun x => f₁ x * f₂ x) ∈ spanOn (S₁ ∪ S₂) (r₁ + r₂) := by
  induction hf₁ using Submodule.span_induction with
  | mem g₁ hg₁ =>
    rcases hg₁ with ⟨A₁, hA₁, hs₁, rfl⟩
    induction hf₂ using Submodule.span_induction with
    | mem g₂ hg₂ =>
      rcases hg₂ with ⟨A₂, hA₂, hs₂, rfl⟩
      rw [← probeFn_union]
      refine Submodule.subset_span ⟨A₁ ∪ A₂, ?_, ?_, rfl⟩
      · exact validProbe_union hA₁ hA₂ (hdisj.mono hs₁ hs₂)
      · simp only [supportOf, Finset.union_biUnion]
        exact Finset.union_subset_union hs₁ hs₂
    | zero =>
      have eq0 : (fun x => probeFn A₁ x * (0 : (V → Fin 3) → ℚ) x) = 0 := by ext x; simp
      rw [eq0]
      exact Submodule.zero_mem _
    | add g₂ g₂' _ _ ih1 ih2 =>
      have eq1 : (fun x => probeFn A₁ x * (g₂ + g₂') x) =
          (fun x => probeFn A₁ x * g₂ x) + (fun x => probeFn A₁ x * g₂' x) := by
        ext x; simp [mul_add]
      rw [eq1]
      exact Submodule.add_mem _ ih1 ih2
    | smul c g₂ _ ih =>
      have eq1 : (fun x => probeFn A₁ x * (c • g₂) x) = c • (fun x => probeFn A₁ x * g₂ x) := by
        ext x; simp [smul_eq_mul]; ring
      rw [eq1]
      exact Submodule.smul_mem _ c ih
  | zero =>
    have eq0 : (fun x => (0 : (V → Fin 3) → ℚ) x * f₂ x) = 0 := by ext x; simp
    rw [eq0]
    exact Submodule.zero_mem _
  | add g₁ g₁' _ _ ih1 ih2 =>
    have eq1 : (fun x => (g₁ + g₁') x * f₂ x) =
        (fun x => g₁ x * f₂ x) + (fun x => g₁' x * f₂ x) := by
      ext x; simp [add_mul]
    rw [eq1]
    exact Submodule.add_mem _ ih1 ih2
  | smul c g₁ _ ih =>
    have eq1 : (fun x => (c • g₁) x * f₂ x) = c • (fun x => g₁ x * f₂ x) := by
      ext x; simp [smul_eq_mul]; ring
    rw [eq1]
    exact Submodule.smul_mem _ c ih

private lemma spanOn_prod {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (I : Finset ι) (S : ι → Finset V) (r : ι → ℕ) (f : ι → (V → Fin 3) → ℚ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (S i) (S j))
    (hf : ∀ i ∈ I, f i ∈ spanOn (S i) (r i)) :
    (fun x => ∏ i ∈ I, f i x) ∈ spanOn (I.biUnion S) (∑ i ∈ I, r i) := by
  induction I using Finset.induction_on with
  | empty =>
    simpa using one_mem_spanOn (∅ : Finset V) 0
  | @insert a J ha ih =>
    have hJdisj : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (S i) (S j) :=
      fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hJ : (fun x => ∏ i ∈ J, f i x) ∈ spanOn (J.biUnion S) (∑ i ∈ J, r i) :=
      ih hJdisj (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hdisj_a : Disjoint (S a) (J.biUnion S) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj a (Finset.mem_insert_self a J) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    have hmul := spanOn_mul hdisj_a (hf a (Finset.mem_insert_self a J)) hJ
    simpa [Finset.prod_insert ha, Finset.biUnion_insert, Finset.sum_insert ha] using hmul

private def Phi {V : Type*} [Fintype V] (χ : V → Fin 3) (x : V → Fin 3) : ℚ :=
  phi (∑ v : V, χ v * x v)

private def chiSupp {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) : Finset V :=
  Finset.univ.filter (fun v => χ v ≠ 0)

private def S1 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) : Finset V :=
  Finset.univ.filter (fun v => χ v = 1)

private def S2 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) : Finset V :=
  Finset.univ.filter (fun v => χ v = 2)

private def chargeBudget {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) : ℕ :=
  (if (S2 χ).card ≤ (S1 χ).card then (S1 χ).card - (S2 χ).card else (S2 χ).card - (S1 χ).card) / 3

private lemma Phi_neg {V : Type*} [Fintype V] (χ : V → Fin 3) : Phi (-χ) = Phi χ := by
  ext x
  simp only [Phi, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact phi_neg _

private lemma Phi_three_term {V : Type*} [Fintype V] (u A B C : V → Fin 3) :
    Phi (u + A + B - C) = fun x =>
      (1 / 2 : ℚ) * (Phi (u + A) x * Phi (B - C) x + Phi (u + B) x * Phi (A - C) x -
        Phi (u + C) x * Phi (A - B) x) := by
  ext x
  simp only [Phi, Pi.add_apply, Pi.sub_apply, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [phi_three_term]
  ring

private lemma chiSupp_eq_union {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    chiSupp χ = S1 χ ∪ S2 χ := by
  ext v
  simp only [chiSupp, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  exact fin3_ne_zero_iff (χ v)

private lemma S1_subset_chiSupp {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    S1 χ ⊆ chiSupp χ := by
  rw [chiSupp_eq_union]
  exact Finset.subset_union_left

private lemma S2_subset_chiSupp {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    S2 χ ⊆ chiSupp χ := by
  rw [chiSupp_eq_union]
  exact Finset.subset_union_right

private lemma S1_disjoint_S2 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    Disjoint (S1 χ) (S2 χ) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1] at h2
  contradiction

private lemma chiSupp_card_eq {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    (chiSupp χ).card = (S1 χ).card + (S2 χ).card := by
  rw [chiSupp_eq_union, Finset.card_union_of_disjoint (S1_disjoint_S2 χ)]

private lemma chargeBudget_le {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    chargeBudget χ ≤ (chiSupp χ).card / 3 := by
  rw [chargeBudget, chiSupp_card_eq]
  split_ifs <;> omega

private lemma fin3_sum_val_mod {V : Type*} (s : Finset V) (f : V → Fin 3) :
    (∑ v ∈ s, f v).val = (∑ v ∈ s, (f v).val) % 3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Fin.val_add, ih]
    simp [Nat.add_mod]

private lemma sum_val_eq_S1_S2 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    ∑ v : V, (χ v).val = (S1 χ).card + 2 * (S2 χ).card := by
  have h1 : ∀ v : V, (χ v).val =
      (if χ v = 1 then 1 else 0) + 2 * (if χ v = 2 then 1 else 0) :=
    fun v => fin3_val_cases (χ v)
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, S1, S2]
  simp

private lemma sum_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    (∑ v : V, χ v = 0) ↔ ((S1 χ).card + 2 * (S2 χ).card) % 3 = 0 := by
  rw [Fin.ext_iff, fin3_sum_val_mod, sum_val_eq_S1_S2]
  simp

private lemma S1_neg {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    S1 (-χ) = S2 χ := by
  ext v
  simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
  exact fin3_neg_eq_one (χ v)

private lemma S2_neg {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    S2 (-χ) = S1 χ := by
  ext v
  simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Pi.neg_apply]
  exact fin3_neg_eq_two (χ v)

private lemma chiSupp_neg {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    chiSupp (-χ) = chiSupp χ := by
  rw [chiSupp_eq_union, S1_neg, S2_neg, Finset.union_comm, ← chiSupp_eq_union]

private lemma chargeBudget_neg {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) :
    chargeBudget (-χ) = chargeBudget χ := by
  simp only [chargeBudget, S1_neg, S2_neg]
  split_ifs <;> omega

private lemma S1_add_disjoint {V : Type*} [Fintype V] [DecidableEq V] {f g : V → Fin 3}
    (hd : Disjoint (chiSupp f) (chiSupp g)) :
    S1 (f + g) = S1 f ∪ S1 g ∧ Disjoint (S1 f) (S1 g) := by
  have hd' := Finset.disjoint_left.mp hd
  constructor
  · ext v
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
    have hfg : f v = 0 ∨ g v = 0 := by
      by_contra h
      push Not at h
      exact hd' (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h.2⟩)
    rcases hfg with hf | hg
    · rw [hf, zero_add]; constructor <;> intro h <;> simp_all
    · rw [hg, add_zero]; constructor <;> intro h <;> simp_all
  · exact hd.mono (S1_subset_chiSupp f) (S1_subset_chiSupp g)

private lemma S2_add_disjoint {V : Type*} [Fintype V] [DecidableEq V] {f g : V → Fin 3}
    (hd : Disjoint (chiSupp f) (chiSupp g)) :
    S2 (f + g) = S2 f ∪ S2 g ∧ Disjoint (S2 f) (S2 g) := by
  have hd' := Finset.disjoint_left.mp hd
  constructor
  · ext v
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Pi.add_apply]
    have hfg : f v = 0 ∨ g v = 0 := by
      by_contra h
      push Not at h
      exact hd' (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h.1⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h.2⟩)
    rcases hfg with hf | hg
    · rw [hf, zero_add]; constructor <;> intro h <;> simp_all
    · rw [hg, add_zero]; constructor <;> intro h <;> simp_all
  · exact hd.mono (S2_subset_chiSupp f) (S2_subset_chiSupp g)

private lemma chiSupp_add_subset {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3) :
    chiSupp (f + g) ⊆ chiSupp f ∪ chiSupp g := by
  intro v hv
  simp only [chiSupp, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply,
    Finset.mem_union] at hv ⊢
  by_contra h
  push Not at h
  rw [h.1, h.2, add_zero] at hv
  exact hv rfl

private lemma chiSupp_sub_subset {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3) :
    chiSupp (f - g) ⊆ chiSupp f ∪ chiSupp g := by
  rw [sub_eq_add_neg, ← chiSupp_neg g]
  exact chiSupp_add_subset f (-g)

private lemma sum_chi_mul_eq_sum_supp {V : Type*} [Fintype V] [DecidableEq V]
    (χ x : V → Fin 3) :
    ∑ v : V, χ v * x v = ∑ v ∈ chiSupp χ, χ v * x v := by
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v _ hv
  simp only [chiSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
  rw [hv, zero_mul]

private lemma exists_two_of_card_ge {V : Type*} {A : Finset V} (h : 2 ≤ A.card) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ a ≠ b := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  exact ⟨a, b, ha, hb, hab⟩

private lemma exists_three_of_card_ge {V : Type*} [DecidableEq V] {A : Finset V} (h : 3 ≤ A.card) :
    ∃ a b c, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have h2 : 2 ≤ (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, c, hb, hc, hbc⟩ := exists_two_of_card_ge h2
  exact ⟨a, b, c, ha, (Finset.mem_erase.mp hb).2, (Finset.mem_erase.mp hc).2,
    (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc).1.symm, hbc⟩

private lemma exists_five_of_card_ge {V : Type*} [DecidableEq V] {A : Finset V} (h : 5 ≤ A.card) :
    ∃ a b c d e, a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A ∧ e ∈ A ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have h4 : 4 ≤ (A.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a).card)
  have hb := (Finset.mem_erase.mp hb').2
  have hab : a ≠ b := (Finset.mem_erase.mp hb').1.symm
  have h3 : 3 ≤ ((A.erase a).erase b).card := by rw [Finset.card_erase_of_mem hb']; omega
  obtain ⟨c, d, e, hc', hd', he', hcd, hce, hde⟩ := exists_three_of_card_ge h3
  have hc := (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).2
  have hd := (Finset.mem_erase.mp (Finset.mem_erase.mp hd').2).2
  have he := (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).2
  exact ⟨a, b, c, d, e, ha, hb, hc, hd, he, hab,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hc').2).1.symm,
    (Finset.mem_erase.mp (Finset.mem_erase.mp hd').2).1.symm,
    (Finset.mem_erase.mp (Finset.mem_erase.mp he').2).1.symm,
    (Finset.mem_erase.mp hc').1.symm,
    (Finset.mem_erase.mp hd').1.symm,
    (Finset.mem_erase.mp he').1.symm,
    hcd, hce, hde⟩

private lemma phi_mem_spanOn_00 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3)
    (h1 : (S1 χ).card = 0) (h2 : (S2 χ).card = 0) :
    Phi χ ∈ spanOn (chiSupp χ) 0 := by
  have hsupp : chiSupp χ = ∅ := by
    rw [chiSupp_eq_union, Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2, Finset.union_empty]
  have hPhi : Phi χ = (2 : ℚ) • (fun _ : V → Fin 3 => (1 : ℚ)) := by
    ext x
    simp [Phi, sum_chi_mul_eq_sum_supp, hsupp, phi_zero]
  rw [hPhi]
  exact Submodule.smul_mem _ 2 (one_mem_spanOn _ 0)

private lemma phi_mem_spanOn_11 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3)
    (h1 : (S1 χ).card = 1) (h2 : (S2 χ).card = 1) :
    Phi χ ∈ spanOn (chiSupp χ) 0 := by
  obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp h1
  obtain ⟨m1, hm1⟩ := Finset.card_eq_one.mp h2
  have hp1m1 : p1 ≠ m1 := by
    intro heq
    have hd := Finset.disjoint_left.mp (S1_disjoint_S2 χ)
    apply hd (hp1 ▸ Finset.mem_singleton_self p1)
    rw [heq, hm1]
    exact Finset.mem_singleton_self m1
  have hsupp : chiSupp χ = {p1, m1} := by
    rw [chiSupp_eq_union, hp1, hm1]
    rfl
  have hp1_mem : p1 ∈ S1 χ := by rw [hp1]; exact Finset.mem_singleton_self p1
  have hm1_mem : m1 ∈ S2 χ := by rw [hm1]; exact Finset.mem_singleton_self m1
  have hxp1 : χ p1 = 1 := (Finset.mem_filter.mp hp1_mem).2
  have hxm1 : χ m1 = 2 := (Finset.mem_filter.mp hm1_mem).2
  let A : Finset (V × Finset V) := {(p1, {m1})}
  have hvalid : ValidProbe 0 A := by
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simp only [A, Finset.mem_singleton] at hu
      subst hu
      exact ⟨by simpa using hp1m1, by simp, by simp⟩
    · intro u hu v hv huv
      simp only [A, Finset.mem_singleton] at hu hv
      subst hu; subst hv
      exact (huv rfl).elim
    · have hf : A.filter (fun u => u.2.card = 2) = ∅ := by
        ext u
        simp only [A, Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl; simp
      simp [hf]
  have hsub : supportOf A ⊆ chiSupp χ := by
    rw [hsupp]
    intro v hv
    obtain ⟨u, hu, hvu⟩ := Finset.mem_biUnion.mp hv
    rw [Finset.mem_singleton] at hu; subst hu
    exact hvu
  have hA_mem : probeFn A ∈ spanOn (chiSupp χ) 0 :=
    Submodule.subset_span ⟨A, hvalid, hsub, rfl⟩
  have hPhi : Phi χ = (2 : ℚ) • (fun _ : V → Fin 3 => (1 : ℚ)) - (3 : ℚ) • probeFn A := by
    ext x
    have hsum : ∑ v : V, χ v * x v = x p1 - x m1 := by
      rw [sum_chi_mul_eq_sum_supp, hsupp, Finset.sum_pair hp1m1, hxp1, hxm1, one_mul]
      exact fin3_add_two_mul (x p1) (x m1)
    simp only [Phi, hsum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      show probeFn A x = if x p1 ≠ x m1 then 1 else 0 from probeFn_pair p1 m1 x]
    by_cases h : x p1 = x m1
    · simp [h, phi_zero]
    · have hz : x p1 - x m1 ≠ 0 := sub_ne_zero.mpr h
      simp [h, hz, phi_ne_zero]
      norm_num
  rw [hPhi]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ 2 (one_mem_spanOn _ 0)) (Submodule.smul_mem _ 3 hA_mem)

private lemma phi_mem_spanOn_30 {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3)
    (h1 : (S1 χ).card = 3) (h2 : (S2 χ).card = 0) :
    Phi χ ∈ spanOn (chiSupp χ) 1 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := exists_three_of_card_ge (by omega : 3 ≤ (S1 χ).card)
  have hS1 : S1 χ = {a, b, c} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    · have hnot : a ∉ ({b, c} : Finset V) := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hab rfl
        · exact hac (Finset.mem_singleton.mp h')
      rw [h1, Finset.card_insert_of_notMem hnot, Finset.card_pair hbc]
  have hS2 : S2 χ = ∅ := Finset.card_eq_zero.mp h2
  have hsupp : chiSupp χ = {a, b, c} := by
    rw [chiSupp_eq_union, hS1, hS2, Finset.union_empty]
  have hxa : χ a = 1 := (Finset.mem_filter.mp ha).2
  have hxb : χ b = 1 := (Finset.mem_filter.mp hb).2
  have hxc : χ c = 1 := (Finset.mem_filter.mp hc).2
  let A_ca : Finset (V × Finset V) := {(c, {a})}
  let A_cb : Finset (V × Finset V) := {(c, {b})}
  let A_ab : Finset (V × Finset V) := {(a, {b})}
  let A_cab : Finset (V × Finset V) := {(c, {a, b})}
  have mk_pair : ∀ u v : V, u ≠ v → u ∈ chiSupp χ → v ∈ chiSupp χ →
      probeFn {(u, {v})} ∈ spanOn (chiSupp χ) 1 := by
    intro u v huv hu hv
    refine Submodule.subset_span ⟨{(u, {v})}, ?_, ?_, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_singleton] at hp; subst hp
        exact ⟨by simpa using huv, by simp, by simp⟩
      · intro p hp q hq hpq
        rw [Finset.mem_singleton] at hp hq; subst hp; subst hq
        exact (hpq rfl).elim
      · have hf : ({(u, {v})} : Finset (V × Finset V)).filter (fun p => p.2.card = 2) = ∅ := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro rfl; simp
        simp [hf]
    · intro w hw
      obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
      rw [Finset.mem_singleton] at hp; subst hp
      rcases Finset.mem_insert.mp hwp with rfl | hw'
      · exact hu
      · rw [Finset.mem_singleton] at hw'; subst hw'; exact hv
  have hc_mem : c ∈ chiSupp χ := S1_subset_chiSupp χ hc
  have ha_mem : a ∈ chiSupp χ := S1_subset_chiSupp χ ha
  have hb_mem : b ∈ chiSupp χ := S1_subset_chiSupp χ hb
  have m_ca : probeFn A_ca ∈ spanOn (chiSupp χ) 1 := mk_pair c a hac.symm hc_mem ha_mem
  have m_cb : probeFn A_cb ∈ spanOn (chiSupp χ) 1 := mk_pair c b hbc.symm hc_mem hb_mem
  have m_ab : probeFn A_ab ∈ spanOn (chiSupp χ) 1 := mk_pair a b hab ha_mem hb_mem
  have m_cab : probeFn A_cab ∈ spanOn (chiSupp χ) 1 := by
    refine Submodule.subset_span ⟨A_cab, ?_, ?_, rfl⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rw [Finset.mem_singleton] at hp; subst hp
        refine ⟨by simp [hac.symm, hbc.symm], ?_, ?_⟩
        · rw [Finset.card_pair hab]; omega
        · rw [Finset.card_pair hab]
      · intro p hp q hq hpq
        rw [Finset.mem_singleton] at hp hq; subst hp; subst hq
        exact (hpq rfl).elim
      · exact le_trans (Finset.card_filter_le _ _) (by simp [A_cab])
    · intro w hw
      obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
      rw [Finset.mem_singleton] at hp; subst hp
      rcases Finset.mem_insert.mp hwp with rfl | hw'
      · exact hc_mem
      · rcases Finset.mem_insert.mp hw' with rfl | hw''
        · exact ha_mem
        · rw [Finset.mem_singleton] at hw''; subst hw''; exact hb_mem
  have hPhi : Phi χ =
      (2 : ℚ) • (fun _ : V → Fin 3 => (1 : ℚ)) - (6 : ℚ) • probeFn A_ca -
        (6 : ℚ) • probeFn A_cb + (3 : ℚ) • probeFn A_ab + (9 : ℚ) • probeFn A_cab := by
    ext x
    have hsum : ∑ v : V, χ v * x v = x a + x b + x c := by
      rw [sum_chi_mul_eq_sum_supp, hsupp]
      have hnot : a ∉ ({b, c} : Finset V) := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact hab rfl
        · exact hac (Finset.mem_singleton.mp h')
      rw [Finset.sum_insert hnot, Finset.sum_insert (Finset.notMem_singleton.mpr hbc)]
      rw [Finset.sum_singleton, hxa, hxb, hxc, one_mul, one_mul, one_mul]
      abel
    simp only [Phi, hsum, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one,
      show probeFn A_ca x = if x c ≠ x a then 1 else 0 from probeFn_pair c a x,
      show probeFn A_cb x = if x c ≠ x b then 1 else 0 from probeFn_pair c b x,
      show probeFn A_ab x = if x a ≠ x b then 1 else 0 from probeFn_pair a b x,
      show probeFn A_cab x = if x c ≠ x a ∧ x c ≠ x b then 1 else 0 from probeFn_triple c a b x]
    have hq := congrArg (Int.cast (R := ℚ)) (phiInt_30_id (x a) (x b) (x c))
    simpa [phi] using hq
  rw [hPhi]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_) ?_
  · exact Submodule.smul_mem _ 2 (one_mem_spanOn _ 1)
  · exact Submodule.smul_mem _ 6 m_ca
  · exact Submodule.smul_mem _ 6 m_cb
  · exact Submodule.smul_mem _ 3 m_ab
  · exact Submodule.smul_mem _ 9 m_cab

private lemma three_term_spanOn {V : Type*} [Fintype V] [DecidableEq V]
    (χ u A B C : V → Fin 3) {q r1 r2 r3 r4 r5 r6 : ℕ}
    (hχ : χ = u + A + B - C)
    (hd1 : Disjoint (chiSupp (u + A)) (chiSupp (B - C)))
    (hd2 : Disjoint (chiSupp (u + B)) (chiSupp (A - C)))
    (hd3 : Disjoint (chiSupp (u + C)) (chiSupp (A - B)))
    (hs1 : chiSupp (u + A) ∪ chiSupp (B - C) ⊆ chiSupp χ)
    (hs2 : chiSupp (u + B) ∪ chiSupp (A - C) ⊆ chiSupp χ)
    (hs3 : chiSupp (u + C) ∪ chiSupp (A - B) ⊆ chiSupp χ)
    (hr1 : r1 + r2 ≤ q) (hr2 : r3 + r4 ≤ q) (hr3 : r5 + r6 ≤ q)
    (m1 : Phi (u + A) ∈ spanOn (chiSupp (u + A)) r1)
    (m2 : Phi (B - C) ∈ spanOn (chiSupp (B - C)) r2)
    (m3 : Phi (u + B) ∈ spanOn (chiSupp (u + B)) r3)
    (m4 : Phi (A - C) ∈ spanOn (chiSupp (A - C)) r4)
    (m5 : Phi (u + C) ∈ spanOn (chiSupp (u + C)) r5)
    (m6 : Phi (A - B) ∈ spanOn (chiSupp (A - B)) r6) :
    Phi χ ∈ spanOn (chiSupp χ) q := by
  have hphi : Phi χ = fun x => (1 / 2 : ℚ) * (Phi (u + A) x * Phi (B - C) x +
      Phi (u + B) x * Phi (A - C) x - Phi (u + C) x * Phi (A - B) x) := by
    rw [hχ, Phi_three_term]
  have t1 : (fun x => Phi (u + A) x * Phi (B - C) x) ∈ spanOn (chiSupp χ) q :=
    spanOn_mono hs1 hr1 (spanOn_mul hd1 m1 m2)
  have t2 : (fun x => Phi (u + B) x * Phi (A - C) x) ∈ spanOn (chiSupp χ) q :=
    spanOn_mono hs2 hr2 (spanOn_mul hd2 m3 m4)
  have t3 : (fun x => Phi (u + C) x * Phi (A - B) x) ∈ spanOn (chiSupp χ) q :=
    spanOn_mono hs3 hr3 (spanOn_mul hd3 m5 m6)
  have eq1 : Phi χ = (1 / 2 : ℚ) • ((fun x => Phi (u + A) x * Phi (B - C) x) +
      (fun x => Phi (u + B) x * Phi (A - C) x) -
      (fun x => Phi (u + C) x * Phi (A - B) x)) := by
    rw [hphi]
    ext x
    simp [smul_eq_mul]
  rw [eq1]
  exact Submodule.smul_mem _ (1 / 2 : ℚ) (Submodule.sub_mem _ (Submodule.add_mem _ t1 t2) t3)

private lemma S1_ite_two_eq_empty {V : Type*} [Fintype V] [DecidableEq V] (p : V → Prop) [DecidablePred p] :
    S1 (fun v => if p v then (2 : Fin 3) else 0) = ∅ := by
  ext v; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  split_ifs <;> decide

private lemma S2_ite_one_eq_empty {V : Type*} [Fintype V] [DecidableEq V] (p : V → Prop) [DecidablePred p] :
    S2 (fun v => if p v then (1 : Fin 3) else 0) = ∅ := by
  ext v; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  split_ifs <;> decide

private lemma S1_ite_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    S1 (fun v => if v = v₀ then (1 : Fin 3) else 0) = {v₀} := by
  ext v; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

private lemma S2_ite_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V) :
    S2 (fun v => if v = v₀ then (2 : Fin 3) else 0) = {v₀} := by
  ext v; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  split_ifs with h <;> simp [h]

private lemma S1_zero_on {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) (T : Finset V) :
    S1 (fun v => if v ∈ T then 0 else χ v) = S1 χ \ T := by
  ext v
  simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

private lemma S2_zero_on {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3) (T : Finset V) :
    S2 (fun v => if v ∈ T then 0 else χ v) = S2 χ \ T := by
  ext v
  simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  split_ifs with hv
  · simp [hv]
  · simp [hv]

private lemma step_add_ih {V : Type*} [Fintype V] [DecidableEq V] (N : ℕ)
    (ih : ∀ m' < N, ∀ ψ : V → Fin 3, (chiSupp ψ).card ≤ m' → ∑ v, ψ v = 0 →
      (S2 ψ).card ≤ (S1 ψ).card → Phi ψ ∈ spanOn (chiSupp ψ) (chargeBudget ψ))
    (X Y : V → Fin 3) (b : ℕ) (hXY : Disjoint (chiSupp X) (chiSupp Y))
    (hle' : (S2 X).card + (S2 Y).card ≤ (S1 X).card + (S1 Y).card)
    (hdiff : (S1 X).card + (S1 Y).card - ((S2 X).card + (S2 Y).card) = 3 * b)
    (hlt : (S1 X).card + (S1 Y).card + (S2 X).card + (S2 Y).card < N) :
    Phi (X + Y) ∈ spanOn (chiSupp (X + Y)) b := by
  have hs1 := S1_add_disjoint hXY
  have hs2 := S2_add_disjoint hXY
  have c1 : (S1 (X + Y)).card = (S1 X).card + (S1 Y).card := by
    rw [hs1.1, Finset.card_union_of_disjoint hs1.2]
  have c2 : (S2 (X + Y)).card = (S2 X).card + (S2 Y).card := by
    rw [hs2.1, Finset.card_union_of_disjoint hs2.2]
  have hmem := ih ((chiSupp (X + Y)).card) (by rw [chiSupp_card_eq]; omega) (X + Y) le_rfl
    ((sum_eq_zero_iff (X + Y)).mpr (by rw [c1, c2]; omega)) (by rw [c1, c2]; exact hle')
  have hcb : chargeBudget (X + Y) = b := by
    simp only [chargeBudget, c1, c2, hle', ↓reduceIte, hdiff]
    omega
  rwa [hcb] at hmem

private lemma step_sub_ih {V : Type*} [Fintype V] [DecidableEq V] (N : ℕ)
    (ih : ∀ m' < N, ∀ ψ : V → Fin 3, (chiSupp ψ).card ≤ m' → ∑ v, ψ v = 0 →
      (S2 ψ).card ≤ (S1 ψ).card → Phi ψ ∈ spanOn (chiSupp ψ) (chargeBudget ψ))
    (X Y : V → Fin 3) (b : ℕ) (hXY : Disjoint (chiSupp X) (chiSupp Y))
    (hle' : (S2 X).card + (S1 Y).card ≤ (S1 X).card + (S2 Y).card)
    (hdiff : (S1 X).card + (S2 Y).card - ((S2 X).card + (S1 Y).card) = 3 * b)
    (hlt : (S1 X).card + (S2 Y).card + (S2 X).card + (S1 Y).card < N) :
    Phi (X - Y) ∈ spanOn (chiSupp (X - Y)) b := by
  have h := step_add_ih N ih X (-Y) b (by rwa [chiSupp_neg])
    (by rw [S1_neg, S2_neg]; exact hle') (by rw [S1_neg, S2_neg]; exact hdiff)
    (by rw [S1_neg, S2_neg]; omega)
  rwa [← sub_eq_add_neg] at h

private lemma case_m2_q0 {V : Type*} [Fintype V] [DecidableEq V] (N : ℕ) (χ : V → Fin 3)
    (ih : ∀ m' < N, ∀ ψ : V → Fin 3, (chiSupp ψ).card ≤ m' → ∑ v, ψ v = 0 →
      (S2 ψ).card ≤ (S1 ψ).card → Phi ψ ∈ spanOn (chiSupp ψ) (chargeBudget ψ))
    (hcardN : (S1 χ).card + (S2 χ).card ≤ N)
    (hm2 : 2 ≤ (S2 χ).card) (hn1 : (S1 χ).card = (S2 χ).card) :
    Phi χ ∈ spanOn (chiSupp χ) 0 := by
  let m := (S2 χ).card
  obtain ⟨p2, hp2⟩ := Finset.card_pos.mp (by omega : 0 < (S1 χ).card)
  obtain ⟨m1, m2, hm1', hm2', hm12⟩ := exists_two_of_card_ge hm2
  have hp2m1 : p2 ≠ m1 := fun h => Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp2 (h ▸ hm1')
  have hp2m2 : p2 ≠ m2 := fun h => Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp2 (h ▸ hm2')
  have hxp2 : χ p2 = 1 := (Finset.mem_filter.mp hp2).2
  have hxm1 : χ m1 = 2 := (Finset.mem_filter.mp hm1').2
  have hxm2 : χ m2 = 2 := (Finset.mem_filter.mp hm2').2
  let T : Finset V := {p2, m1, m2}
  let u : V → Fin 3 := fun v => if v ∈ T then 0 else χ v
  let A : V → Fin 3 := fun v => if v = m1 then 2 else 0
  let B : V → Fin 3 := fun v => if v = m2 then 2 else 0
  let C : V → Fin 3 := fun v => if v = p2 then 2 else 0
  have hT_sub : T ⊆ chiSupp χ := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact S1_subset_chiSupp χ hp2
    · rcases Finset.mem_insert.mp hv' with rfl | hv''
      · exact S2_subset_chiSupp χ hm1'
      · rw [Finset.mem_singleton] at hv''; subst hv''; exact S2_subset_chiSupp χ hm2'
  have hχ_eq : χ = u + A + B - C := by
    ext v
    by_cases hvT : v ∈ T
    · rcases Finset.mem_insert.mp hvT with rfl | hv'
      · simp [u, A, B, C, T, hxp2, hp2m1, hp2m2]; decide
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · simp [u, A, B, C, T, hxm1, hm12, hp2m1.symm]
        · rw [Finset.mem_singleton] at hv''; subst hv''
          simp [u, A, B, C, T, hxm2, hm12.symm, hp2m2.symm]
    · have hv_p2 : v ≠ p2 := fun h => hvT (h ▸ Finset.mem_insert_self p2 _)
      have hv_m1 : v ≠ m1 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self m1 _))
      have hv_m2 : v ≠ m2 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self m2)))
      simp [u, A, B, C, hvT, hv_p2, hv_m1, hv_m2]
  have hu1_c : (S1 u).card = m - 1 := by
    have hsub1 : S1 χ ∩ T = {p2} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_singleton, T, Finset.mem_insert]
      constructor
      · rintro ⟨hv1, rfl | rfl | rfl⟩
        · rfl
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hv1 hm1').elim
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hv1 hm2').elim
      · rintro rfl; exact ⟨hp2, Or.inl rfl⟩
    have hsum1 := Finset.card_sdiff_add_card_inter (S1 χ) T
    rw [← S1_zero_on χ T, hsub1, Finset.card_singleton] at hsum1
    change (S1 u).card + 1 = (S1 χ).card at hsum1
    omega
  have hu2_c : (S2 u).card = m - 2 := by
    have hsub2 : S2 χ ∩ T = {m1, m2} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, T]
      constructor
      · rintro ⟨hv2, rfl | rfl | rfl⟩
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp2 hv2).elim
        · left; rfl
        · right; rfl
      · rintro (rfl | rfl)
        · exact ⟨hm1', Or.inr (Or.inl rfl)⟩
        · exact ⟨hm2', Or.inr (Or.inr rfl)⟩
    have hsum2 := Finset.card_sdiff_add_card_inter (S2 χ) T
    rw [← S2_zero_on χ T, hsub2, Finset.card_pair hm12] at hsum2
    change (S2 u).card + 2 = (S2 χ).card at hsum2
    omega
  have hu_supp : chiSupp u ⊆ chiSupp χ \ T := by
    intro v hv; simp only [chiSupp, u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hv ⊢
    split_ifs at hv with ht
    · exact (hv rfl).elim
    · exact ⟨hv, ht⟩
  have hd_uT : Disjoint (chiSupp u) T := Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp (hu_supp hv)).2)
  have hA_supp : chiSupp A ⊆ {m1} := fun v hv => by simp [chiSupp, A] at hv; simp [hv]
  have hB_supp : chiSupp B ⊆ {m2} := fun v hv => by simp [chiSupp, B] at hv; simp [hv]
  have hC_supp : chiSupp C ⊆ {p2} := fun v hv => by simp [chiSupp, C] at hv; simp [hv]
  have hA_T : chiSupp A ⊆ T := hA_supp.trans (by simp [T])
  have hB_T : chiSupp B ⊆ T := hB_supp.trans (by simp [T])
  have hC_T : chiSupp C ⊆ T := hC_supp.trans (by simp [T])
  have huA_d : Disjoint (chiSupp u) (chiSupp A) := hd_uT.mono_right hA_T
  have huB_d : Disjoint (chiSupp u) (chiSupp B) := hd_uT.mono_right hB_T
  have huC_d : Disjoint (chiSupp u) (chiSupp C) := hd_uT.mono_right hC_T
  have hBC_d : Disjoint (chiSupp B) (chiSupp (-C)) := by
    rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hp2m2.symm).mono hB_supp hC_supp
  have hAC_d : Disjoint (chiSupp A) (chiSupp (-C)) := by
    rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hp2m1.symm).mono hA_supp hC_supp
  have hAB_d : Disjoint (chiSupp A) (chiSupp (-B)) := by
    rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hm12).mono hA_supp hB_supp
  have hA_1 : (S1 A).card = 0 := by rw [S1_ite_two_eq_empty, Finset.card_empty]
  have hA_2 : (S2 A).card = 1 := by rw [S2_ite_singleton, Finset.card_singleton]
  have hB_1 : (S1 B).card = 0 := by rw [S1_ite_two_eq_empty, Finset.card_empty]
  have hB_2 : (S2 B).card = 1 := by rw [S2_ite_singleton, Finset.card_singleton]
  have hC_1 : (S1 C).card = 0 := by rw [S1_ite_two_eq_empty, Finset.card_empty]
  have hC_2 : (S2 C).card = 1 := by rw [S2_ite_singleton, Finset.card_singleton]
  clear_value T u A B C
  have m1_mem := step_add_ih N ih u A 0 huA_d (by omega) (by omega) (by omega)
  have m2_mem := step_sub_ih N ih B C 0 (by simpa [chiSupp_neg] using hBC_d) (by omega) (by omega) (by omega)
  have m3_mem := step_add_ih N ih u B 0 huB_d (by omega) (by omega) (by omega)
  have m4_mem := step_sub_ih N ih A C 0 (by simpa [chiSupp_neg] using hAC_d) (by omega) (by omega) (by omega)
  have m5_mem := step_add_ih N ih u C 0 huC_d (by omega) (by omega) (by omega)
  have m6_mem := step_sub_ih N ih A B 0 (by simpa [chiSupp_neg] using hAB_d) (by omega) (by omega) (by omega)
  have hd1 : Disjoint (chiSupp (u + A)) (chiSupp (B - C)) :=
    Disjoint.mono (chiSupp_add_subset u A) (chiSupp_sub_subset B C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huB_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hm12).mono hA_supp hB_supp,
          (Finset.disjoint_singleton.mpr hp2m1.symm).mono hA_supp hC_supp⟩⟩)
  have hd2 : Disjoint (chiSupp (u + B)) (chiSupp (A - C)) :=
    Disjoint.mono (chiSupp_add_subset u B) (chiSupp_sub_subset A C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hm12.symm).mono hB_supp hA_supp,
          (Finset.disjoint_singleton.mpr hp2m2.symm).mono hB_supp hC_supp⟩⟩)
  have hd3 : Disjoint (chiSupp (u + C)) (chiSupp (A - B)) :=
    Disjoint.mono (chiSupp_add_subset u C) (chiSupp_sub_subset A B)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huB_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hp2m1).mono hC_supp hA_supp,
          (Finset.disjoint_singleton.mpr hp2m2).mono hC_supp hB_supp⟩⟩)
  have hs1 : chiSupp (u + A) ∪ chiSupp (B - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u A).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hA_T.trans hT_sub)))
      ((chiSupp_sub_subset B C).trans (Finset.union_subset (hB_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs2 : chiSupp (u + B) ∪ chiSupp (A - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u B).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hB_T.trans hT_sub)))
      ((chiSupp_sub_subset A C).trans (Finset.union_subset (hA_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs3 : chiSupp (u + C) ∪ chiSupp (A - B) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u C).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hC_T.trans hT_sub)))
      ((chiSupp_sub_subset A B).trans (Finset.union_subset (hA_T.trans hT_sub) (hB_T.trans hT_sub)))
  exact three_term_spanOn χ u A B C hχ_eq hd1 hd2 hd3 hs1 hs2 hs3 le_rfl le_rfl le_rfl
    m1_mem m2_mem m3_mem m4_mem m5_mem m6_mem

private lemma case_m0_q2 {V : Type*} [Fintype V] [DecidableEq V] (N q : ℕ) (χ : V → Fin 3)
    (ih : ∀ m' < N, ∀ ψ : V → Fin 3, (chiSupp ψ).card ≤ m' → ∑ v, ψ v = 0 →
      (S2 ψ).card ≤ (S1 ψ).card → Phi ψ ∈ spanOn (chiSupp ψ) (chargeBudget ψ))
    (hcardN : (S1 χ).card + (S2 χ).card ≤ N)
    (hq2 : 2 ≤ q) (hm0 : (S2 χ).card = 0) (hn1 : (S1 χ).card = 3 * q) :
    Phi χ ∈ spanOn (chiSupp χ) q := by
  have hn1_5 : 5 ≤ (S1 χ).card := by omega
  obtain ⟨p1, p2, p3, p4, p5, hp1, hp2, hp3, hp4, hp5,
    h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := exists_five_of_card_ge hn1_5
  have hxp1 : χ p1 = 1 := (Finset.mem_filter.mp hp1).2
  have hxp2 : χ p2 = 1 := (Finset.mem_filter.mp hp2).2
  have hxp3 : χ p3 = 1 := (Finset.mem_filter.mp hp3).2
  have hxp4 : χ p4 = 1 := (Finset.mem_filter.mp hp4).2
  have hxp5 : χ p5 = 1 := (Finset.mem_filter.mp hp5).2
  let T : Finset V := {p1, p2, p3, p4, p5}
  let u : V → Fin 3 := fun v => if v ∈ T then 0 else χ v
  let A : V → Fin 3 := fun v => if v = p1 ∨ v = p2 then 1 else 0
  let B : V → Fin 3 := fun v => if v = p3 ∨ v = p4 then 1 else 0
  let C : V → Fin 3 := fun v => if v = p5 then 2 else 0
  have hT_sub : T ⊆ chiSupp χ := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact S1_subset_chiSupp χ hp1
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact S1_subset_chiSupp χ hp2
      · rcases Finset.mem_insert.mp hv2 with rfl | hv3
        · exact S1_subset_chiSupp χ hp3
        · rcases Finset.mem_insert.mp hv3 with rfl | hv4
          · exact S1_subset_chiSupp χ hp4
          · rw [Finset.mem_singleton] at hv4; subst hv4; exact S1_subset_chiSupp χ hp5
  have hχ_eq : χ = u + A + B - C := by
    ext v
    by_cases hvT : v ∈ T
    · rcases Finset.mem_insert.mp hvT with rfl | hv1
      · simp [u, A, B, C, T, hxp1, h13, h14, h15]
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · simp [u, A, B, C, T, hxp2, h23, h24, h25]
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · simp [u, A, B, C, T, hxp3, h13.symm, h23.symm, h35]
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · simp [u, A, B, C, T, hxp4, h14.symm, h24.symm, h45]
            · rw [Finset.mem_singleton] at hv4; subst hv4
              simp [u, A, B, C, T, hxp5, h15.symm, h25.symm, h35.symm, h45.symm]; decide
    · have hn1' : v ≠ p1 := fun h => hvT (h ▸ Finset.mem_insert_self _ _)
      have hn2' : v ≠ p2 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hn3' : v ≠ p3 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hn4' : v ≠ p4 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hn5' : v ≠ p5 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
      simp [u, A, B, C, hvT, hn1', hn2', hn3', hn4', hn5']
  have hT5 : T.card = 5 := by
    simp only [T]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15])]
    rw [Finset.card_insert_of_notMem (by simp [h23, h24, h25])]
    rw [Finset.card_insert_of_notMem (by simp [h34, h35])]
    rw [Finset.card_pair h45]
  have hu1_c : (S1 u).card = 3 * q - 5 := by
    have hsub1 : S1 χ ∩ T = T := Finset.inter_eq_right.mpr (by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv1
      · exact hp1
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · exact hp2
        · rcases Finset.mem_insert.mp hv2 with rfl | hv3
          · exact hp3
          · rcases Finset.mem_insert.mp hv3 with rfl | hv4
            · exact hp4
            · rw [Finset.mem_singleton] at hv4; subst hv4; exact hp5)
    have hsum1 := Finset.card_sdiff_add_card_inter (S1 χ) T
    rw [← S1_zero_on χ T, hsub1, hT5] at hsum1
    change (S1 u).card + 5 = (S1 χ).card at hsum1
    omega
  have hu2_c : (S2 u).card = 0 := by
    rw [show u = fun v => if v ∈ T then 0 else χ v from rfl, S2_zero_on χ T]
    rw [Finset.card_eq_zero.mp hm0, Finset.empty_sdiff, Finset.card_empty]
  have hu_supp : chiSupp u ⊆ chiSupp χ \ T := by
    intro v hv; simp only [chiSupp, u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hv ⊢
    split_ifs at hv with ht
    · exact (hv rfl).elim
    · exact ⟨hv, ht⟩
  have hd_uT : Disjoint (chiSupp u) T := Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp (hu_supp hv)).2)
  have hA_supp : chiSupp A ⊆ {p1, p2} := by
    intro v hv; simp only [chiSupp, A, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h; simp [h] at hv
  have hB_supp : chiSupp B ⊆ {p3, p4} := by
    intro v hv; simp only [chiSupp, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra h; simp [h] at hv
  have hC_supp : chiSupp C ⊆ {p5} := fun v hv => by simp [chiSupp, C] at hv; simp [hv]
  have hA_T : chiSupp A ⊆ T := hA_supp.trans (by intro v hv; simp [T]; simp at hv; tauto)
  have hB_T : chiSupp B ⊆ T := hB_supp.trans (by intro v hv; simp [T]; simp at hv; tauto)
  have hC_T : chiSupp C ⊆ T := hC_supp.trans (by intro v hv; simp [T]; simp at hv; tauto)
  have huA_d : Disjoint (chiSupp u) (chiSupp A) := hd_uT.mono_right hA_T
  have huB_d : Disjoint (chiSupp u) (chiSupp B) := hd_uT.mono_right hB_T
  have huC_d : Disjoint (chiSupp u) (chiSupp C) := hd_uT.mono_right hC_T
  have hAB_12 : Disjoint ({p1, p2} : Finset V) {p3, p4} := by simp [Finset.disjoint_left, h13, h14, h23, h24]
  have hAC_12 : Disjoint ({p1, p2} : Finset V) {p5} := by simp [Finset.disjoint_left, h15, h25]
  have hBC_12 : Disjoint ({p3, p4} : Finset V) {p5} := by simp [Finset.disjoint_left, h35, h45]
  have hBC_d : Disjoint (chiSupp B) (chiSupp (-C)) := by rw [chiSupp_neg]; exact hBC_12.mono hB_supp hC_supp
  have hAC_d : Disjoint (chiSupp A) (chiSupp (-C)) := by rw [chiSupp_neg]; exact hAC_12.mono hA_supp hC_supp
  have hAB_d : Disjoint (chiSupp A) (chiSupp (-B)) := by rw [chiSupp_neg]; exact hAB_12.mono hA_supp hB_supp
  have hA_1 : (S1 A).card = 2 := by
    have : S1 A = {p1, p2} := by
      ext v; simp only [S1, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : v = p1 <;> by_cases h2' : v = p2 <;> simp [h1, h2']
    rw [this, Finset.card_pair h12]
  have hA_2 : (S2 A).card = 0 := by rw [S2_ite_one_eq_empty, Finset.card_empty]
  have hB_1 : (S1 B).card = 2 := by
    have : S1 B = {p3, p4} := by
      ext v; simp only [S1, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      by_cases h3' : v = p3 <;> by_cases h4' : v = p4 <;> simp [h3', h4']
    rw [this, Finset.card_pair h34]
  have hB_2 : (S2 B).card = 0 := by rw [S2_ite_one_eq_empty, Finset.card_empty]
  have hC_1 : (S1 C).card = 0 := by rw [S1_ite_two_eq_empty, Finset.card_empty]
  have hC_2 : (S2 C).card = 1 := by rw [S2_ite_singleton, Finset.card_singleton]
  clear_value T u A B C
  have m1_mem := step_add_ih N ih u A (q - 1) huA_d (by omega) (by omega) (by omega)
  have m2_mem := step_sub_ih N ih B C 1 (by simpa [chiSupp_neg] using hBC_d) (by omega) (by omega) (by omega)
  have m3_mem := step_add_ih N ih u B (q - 1) huB_d (by omega) (by omega) (by omega)
  have m4_mem := step_sub_ih N ih A C 1 (by simpa [chiSupp_neg] using hAC_d) (by omega) (by omega) (by omega)
  have m5_mem := step_add_ih N ih u C (q - 2) huC_d (by omega) (by omega) (by omega)
  have m6_mem := step_sub_ih N ih A B 0 (by simpa [chiSupp_neg] using hAB_d) (by omega) (by omega) (by omega)
  have hd1 : Disjoint (chiSupp (u + A)) (chiSupp (B - C)) :=
    Disjoint.mono (chiSupp_add_subset u A) (chiSupp_sub_subset B C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huB_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨hAB_12.mono hA_supp hB_supp, hAC_12.mono hA_supp hC_supp⟩⟩)
  have hd2 : Disjoint (chiSupp (u + B)) (chiSupp (A - C)) :=
    Disjoint.mono (chiSupp_add_subset u B) (chiSupp_sub_subset A C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨hAB_12.symm.mono hB_supp hA_supp, hBC_12.mono hB_supp hC_supp⟩⟩)
  have hd3 : Disjoint (chiSupp (u + C)) (chiSupp (A - B)) :=
    Disjoint.mono (chiSupp_add_subset u C) (chiSupp_sub_subset A B)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huB_d⟩,
        Finset.disjoint_union_right.mpr ⟨hAC_12.symm.mono hC_supp hA_supp, hBC_12.symm.mono hC_supp hB_supp⟩⟩)
  have hs1 : chiSupp (u + A) ∪ chiSupp (B - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u A).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hA_T.trans hT_sub)))
      ((chiSupp_sub_subset B C).trans (Finset.union_subset (hB_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs2 : chiSupp (u + B) ∪ chiSupp (A - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u B).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hB_T.trans hT_sub)))
      ((chiSupp_sub_subset A C).trans (Finset.union_subset (hA_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs3 : chiSupp (u + C) ∪ chiSupp (A - B) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u C).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hC_T.trans hT_sub)))
      ((chiSupp_sub_subset A B).trans (Finset.union_subset (hA_T.trans hT_sub) (hB_T.trans hT_sub)))
  exact three_term_spanOn χ u A B C hχ_eq hd1 hd2 hd3 hs1 hs2 hs3 (by omega) (by omega) (by omega)
    m1_mem m2_mem m3_mem m4_mem m5_mem m6_mem

private lemma case_m1_q1 {V : Type*} [Fintype V] [DecidableEq V] (N q : ℕ) (χ : V → Fin 3)
    (ih : ∀ m' < N, ∀ ψ : V → Fin 3, (chiSupp ψ).card ≤ m' → ∑ v, ψ v = 0 →
      (S2 ψ).card ≤ (S1 ψ).card → Phi ψ ∈ spanOn (chiSupp ψ) (chargeBudget ψ))
    (hcardN : (S1 χ).card + (S2 χ).card ≤ N)
    (hqpos : 0 < q) (hmpos : 0 < (S2 χ).card) (hn1 : (S1 χ).card = (S2 χ).card + 3 * q) :
    Phi χ ∈ spanOn (chiSupp χ) q := by
  let m := (S2 χ).card
  obtain ⟨p1, p2, hp1, hp2, hp12⟩ := exists_two_of_card_ge (by omega : 2 ≤ (S1 χ).card)
  obtain ⟨m1, hm1⟩ := Finset.card_pos.mp hmpos
  have hp1m1 : p1 ≠ m1 := fun h => Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp1 (h ▸ hm1)
  have hp2m1 : p2 ≠ m1 := fun h => Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp2 (h ▸ hm1)
  have hxp1 : χ p1 = 1 := (Finset.mem_filter.mp hp1).2
  have hxp2 : χ p2 = 1 := (Finset.mem_filter.mp hp2).2
  have hxm1 : χ m1 = 2 := (Finset.mem_filter.mp hm1).2
  let T : Finset V := {p1, p2, m1}
  let u : V → Fin 3 := fun v => if v ∈ T then 0 else χ v
  let A : V → Fin 3 := fun v => if v = p1 then 1 else 0
  let B : V → Fin 3 := fun v => if v = p2 then 1 else 0
  let C : V → Fin 3 := fun v => if v = m1 then 1 else 0
  have hT_sub : T ⊆ chiSupp χ := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact S1_subset_chiSupp χ hp1
    · rcases Finset.mem_insert.mp hv1 with rfl | hv2
      · exact S1_subset_chiSupp χ hp2
      · rw [Finset.mem_singleton] at hv2; subst hv2; exact S2_subset_chiSupp χ hm1
  have hχ_eq : χ = u + A + B - C := by
    ext v
    by_cases hvT : v ∈ T
    · rcases Finset.mem_insert.mp hvT with rfl | hv1
      · simp [u, A, B, C, T, hxp1, hp12, hp1m1]
      · rcases Finset.mem_insert.mp hv1 with rfl | hv2
        · simp [u, A, B, C, T, hxp2, hp12.symm, hp2m1]
        · rw [Finset.mem_singleton] at hv2; subst hv2
          simp [u, A, B, C, T, hxm1, hp1m1.symm, hp2m1.symm]
    · have hn1' : v ≠ p1 := fun h => hvT (h ▸ Finset.mem_insert_self _ _)
      have hn2' : v ≠ p2 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hn3' : v ≠ m1 := fun h => hvT (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      simp [u, A, B, C, hvT, hn1', hn2', hn3']
  have hu1_c : (S1 u).card = m + 3 * q - 2 := by
    have hsub1 : S1 χ ∩ T = {p1, p2} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, T]
      constructor
      · rintro ⟨hv1, rfl | rfl | rfl⟩
        · left; rfl
        · right; rfl
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hv1 hm1).elim
      · rintro (rfl | rfl)
        · exact ⟨hp1, Or.inl rfl⟩
        · exact ⟨hp2, Or.inr (Or.inl rfl)⟩
    have hsum1 := Finset.card_sdiff_add_card_inter (S1 χ) T
    rw [← S1_zero_on χ T, hsub1, Finset.card_pair hp12] at hsum1
    change (S1 u).card + 2 = (S1 χ).card at hsum1
    omega
  have hu2_c : (S2 u).card = m - 1 := by
    have hsub2 : S2 χ ∩ T = {m1} := by
      ext v; simp only [Finset.mem_inter, Finset.mem_singleton, T, Finset.mem_insert]
      constructor
      · rintro ⟨hv2, rfl | rfl | rfl⟩
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp1 hv2).elim
        · exact (Finset.disjoint_left.mp (S1_disjoint_S2 χ) hp2 hv2).elim
        · rfl
      · rintro rfl; exact ⟨hm1, Or.inr (Or.inr rfl)⟩
    have hsum2 := Finset.card_sdiff_add_card_inter (S2 χ) T
    rw [← S2_zero_on χ T, hsub2, Finset.card_singleton] at hsum2
    change (S2 u).card + 1 = (S2 χ).card at hsum2
    omega
  have hu_supp : chiSupp u ⊆ chiSupp χ \ T := by
    intro v hv; simp only [chiSupp, u, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hv ⊢
    split_ifs at hv with ht
    · exact (hv rfl).elim
    · exact ⟨hv, ht⟩
  have hd_uT : Disjoint (chiSupp u) T := Finset.disjoint_left.mpr (fun v hv => (Finset.mem_sdiff.mp (hu_supp hv)).2)
  have hA_supp : chiSupp A ⊆ {p1} := fun v hv => by simp [chiSupp, A] at hv; simp [hv]
  have hB_supp : chiSupp B ⊆ {p2} := fun v hv => by simp [chiSupp, B] at hv; simp [hv]
  have hC_supp : chiSupp C ⊆ {m1} := fun v hv => by simp [chiSupp, C] at hv; simp [hv]
  have hA_T : chiSupp A ⊆ T := hA_supp.trans (by simp [T])
  have hB_T : chiSupp B ⊆ T := hB_supp.trans (by simp [T])
  have hC_T : chiSupp C ⊆ T := hC_supp.trans (by simp [T])
  have huA_d : Disjoint (chiSupp u) (chiSupp A) := hd_uT.mono_right hA_T
  have huB_d : Disjoint (chiSupp u) (chiSupp B) := hd_uT.mono_right hB_T
  have huC_d : Disjoint (chiSupp u) (chiSupp C) := hd_uT.mono_right hC_T
  have hBC_d : Disjoint (chiSupp B) (chiSupp (-C)) := by rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hp2m1).mono hB_supp hC_supp
  have hAC_d : Disjoint (chiSupp A) (chiSupp (-C)) := by rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hp1m1).mono hA_supp hC_supp
  have hAB_d : Disjoint (chiSupp A) (chiSupp (-B)) := by rw [chiSupp_neg]; exact (Finset.disjoint_singleton.mpr hp12).mono hA_supp hB_supp
  have hA_1 : (S1 A).card = 1 := by rw [S1_ite_singleton, Finset.card_singleton]
  have hA_2 : (S2 A).card = 0 := by rw [S2_ite_one_eq_empty, Finset.card_empty]
  have hB_1 : (S1 B).card = 1 := by rw [S1_ite_singleton, Finset.card_singleton]
  have hB_2 : (S2 B).card = 0 := by rw [S2_ite_one_eq_empty, Finset.card_empty]
  have hC_1 : (S1 C).card = 1 := by rw [S1_ite_singleton, Finset.card_singleton]
  have hC_2 : (S2 C).card = 0 := by rw [S2_ite_one_eq_empty, Finset.card_empty]
  clear_value T u A B C
  have m1_mem := step_add_ih N ih u A q huA_d (by omega) (by omega) (by omega)
  have m2_mem := step_sub_ih N ih B C 0 (by simpa [chiSupp_neg] using hBC_d) (by omega) (by omega) (by omega)
  have m3_mem := step_add_ih N ih u B q huB_d (by omega) (by omega) (by omega)
  have m4_mem := step_sub_ih N ih A C 0 (by simpa [chiSupp_neg] using hAC_d) (by omega) (by omega) (by omega)
  have m5_mem := step_add_ih N ih u C q huC_d (by omega) (by omega) (by omega)
  have m6_mem := step_sub_ih N ih A B 0 (by simpa [chiSupp_neg] using hAB_d) (by omega) (by omega) (by omega)
  have hd1 : Disjoint (chiSupp (u + A)) (chiSupp (B - C)) :=
    Disjoint.mono (chiSupp_add_subset u A) (chiSupp_sub_subset B C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huB_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hp12).mono hA_supp hB_supp,
          (Finset.disjoint_singleton.mpr hp1m1).mono hA_supp hC_supp⟩⟩)
  have hd2 : Disjoint (chiSupp (u + B)) (chiSupp (A - C)) :=
    Disjoint.mono (chiSupp_add_subset u B) (chiSupp_sub_subset A C)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huC_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hp12.symm).mono hB_supp hA_supp,
          (Finset.disjoint_singleton.mpr hp2m1).mono hB_supp hC_supp⟩⟩)
  have hd3 : Disjoint (chiSupp (u + C)) (chiSupp (A - B)) :=
    Disjoint.mono (chiSupp_add_subset u C) (chiSupp_sub_subset A B)
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨huA_d, huB_d⟩,
        Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_singleton.mpr hp1m1.symm).mono hC_supp hA_supp,
          (Finset.disjoint_singleton.mpr hp2m1.symm).mono hC_supp hB_supp⟩⟩)
  have hs1 : chiSupp (u + A) ∪ chiSupp (B - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u A).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hA_T.trans hT_sub)))
      ((chiSupp_sub_subset B C).trans (Finset.union_subset (hB_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs2 : chiSupp (u + B) ∪ chiSupp (A - C) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u B).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hB_T.trans hT_sub)))
      ((chiSupp_sub_subset A C).trans (Finset.union_subset (hA_T.trans hT_sub) (hC_T.trans hT_sub)))
  have hs3 : chiSupp (u + C) ∪ chiSupp (A - B) ⊆ chiSupp χ :=
    Finset.union_subset ((chiSupp_add_subset u C).trans (Finset.union_subset (hu_supp.trans Finset.sdiff_subset) (hC_T.trans hT_sub)))
      ((chiSupp_sub_subset A B).trans (Finset.union_subset (hA_T.trans hT_sub) (hB_T.trans hT_sub)))
  exact three_term_spanOn χ u A B C hχ_eq hd1 hd2 hd3 hs1 hs2 hs3 (by omega) (by omega) (by omega)
    m1_mem m2_mem m3_mem m4_mem m5_mem m6_mem

private lemma phi_mem_spanOn_aux {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (N : ℕ) (χ : V → Fin 3),
      (chiSupp χ).card ≤ N →
      ∑ v : V, χ v = 0 →
      (S2 χ).card ≤ (S1 χ).card →
      Phi χ ∈ spanOn (chiSupp χ) (chargeBudget χ) := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro χ hN hsum hle
    have hmod : ((S1 χ).card - (S2 χ).card) % 3 = 0 := by
      have hm := (sum_eq_zero_iff χ).mp hsum
      omega
    have hq_eq : chargeBudget χ = ((S1 χ).card - (S2 χ).card) / 3 := by
      simp [chargeBudget, hle]
    let m := (S2 χ).card
    let q := ((S1 χ).card - (S2 χ).card) / 3
    have hn1 : (S1 χ).card = m + 3 * q := by dsimp [m, q]; omega
    have hcardN : (S1 χ).card + (S2 χ).card ≤ N := by rw [← chiSupp_card_eq]; exact hN
    rw [hq_eq]; change Phi χ ∈ spanOn (chiSupp χ) q
    rcases Nat.eq_zero_or_pos q with hq0 | hqpos
    · rw [hq0]
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · exact phi_mem_spanOn_00 χ (by omega) hm0
      · by_cases hm1 : m = 1
        · exact phi_mem_spanOn_11 χ (by omega) hm1
        · exact case_m2_q0 N χ ih hcardN (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · by_cases hq1 : q = 1
        · rw [hq1]; exact phi_mem_spanOn_30 χ (by omega) hm0
        · exact case_m0_q2 N q χ ih hcardN (by omega) hm0 (by omega)
      · exact case_m1_q1 N q χ ih hcardN hqpos hmpos hn1

private lemma phi_mem_spanOn {V : Type*} [Fintype V] [DecidableEq V] (χ : V → Fin 3)
    (hsum : ∑ v : V, χ v = 0) :
    Phi χ ∈ spanOn (chiSupp χ) (chargeBudget χ) := by
  by_cases hle : (S2 χ).card ≤ (S1 χ).card
  · exact phi_mem_spanOn_aux (chiSupp χ).card χ le_rfl hsum hle
  · have hle' : (S2 (-χ)).card ≤ (S1 (-χ)).card := by rw [S1_neg, S2_neg]; omega
    have hsum' : ∑ v : V, (-χ) v = 0 := by simp [Finset.sum_neg_distrib, hsum]
    have hmem := phi_mem_spanOn_aux (chiSupp (-χ)).card (-χ) le_rfl hsum' hle'
    rwa [Phi_neg, chiSupp_neg, chargeBudget_neg] at hmem

private def isConst {W : Type*} (z : W → Fin 3) : Prop := ∃ c : Fin 3, ∀ v, z v = c

private lemma sum_phi_zero_charge {W : Type*} [Fintype W] [DecidableEq W] (z : W → Fin 3) :
    ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * z v) =
      @ite _ (isConst z) (Classical.propDecidable _)
        (2 * (Fintype.card {χ : W → Fin 3 // ∑ v, χ v = 0} : ℚ)) 0 := by
  classical
  by_cases hc : isConst z
  · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ 0).mpr (fun hn => (hn hc).elim)]
    obtain ⟨c, hzc⟩ := hc
    have hterm : ∀ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * z v) = 2 := by
      intro ⟨χ, hχ⟩
      simp_rw [hzc]
      rw [← Finset.sum_mul, hχ, zero_mul, phi_zero]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ 0).mpr (fun hp => (hc hp).elim)]
    have hne : ∃ u w : W, z u ≠ z w := by
      by_contra h
      push Not at h
      apply hc
      by_cases hw : IsEmpty W
      · exact ⟨0, fun v => (hw.false v).elim⟩
      · rw [not_isEmpty_iff] at hw
        obtain ⟨u⟩ := hw
        exact ⟨z u, fun v => h v u⟩
    obtain ⟨u, w, huz⟩ := hne
    let step : W → Fin 3 := fun v => (if v = u then 1 else 0) + (if v = w then 2 else 0)
    have hstep_sum : ∑ v : W, step v = 0 := by
      simp only [step, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      decide
    let e : {χ : W → Fin 3 // ∑ v, χ v = 0} ≃ {χ : W → Fin 3 // ∑ v, χ v = 0} :=
      { toFun := fun χ => ⟨χ.1 + step, by simp [Finset.sum_add_distrib, χ.2, hstep_sum]⟩
        invFun := fun χ => ⟨χ.1 - step, by simp [Finset.sum_sub_distrib, χ.2, hstep_sum]⟩
        left_inv := fun χ => by ext v; simp
        right_inv := fun χ => by ext v; simp }
    let d : Fin 3 := z u - z w
    have hd : d ≠ 0 := sub_ne_zero.mpr huz
    have hstep_dot : ∀ χ : W → Fin 3, ∑ v : W, (χ + step) v * z v = (∑ v : W, χ v * z v) + d := by
      intro χ
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      congr 1
      simp only [step, add_mul, ite_mul, zero_mul, one_mul, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, d]
      exact fin3_add_two_mul (z u) (z w)
    let S := ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * z v)
    have hS1 : S = ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi ((∑ v, χ.1 v * z v) + d) := by
      dsimp [S]
      exact (Fintype.sum_equiv e (fun χ => phi ((∑ v, χ.1 v * z v) + d))
        (fun χ => phi (∑ v, χ.1 v * z v)) (fun χ => by
          change phi ((∑ v, χ.1 v * z v) + d) = phi (∑ v, (χ.1 + step) v * z v)
          rw [hstep_dot])).symm
    have hS2 : S = ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi ((∑ v, χ.1 v * z v) + 2 * d) := by
      dsimp [S]
      exact (Fintype.sum_equiv (e.trans e) (fun χ => phi ((∑ v, χ.1 v * z v) + 2 * d))
        (fun χ => phi (∑ v, χ.1 v * z v)) (fun χ => by
          change phi ((∑ v, χ.1 v * z v) + 2 * d) = phi (∑ v, ((χ.1 + step) + step) v * z v)
          have h2d : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
          rw [hstep_dot, hstep_dot, add_assoc, h2d d])).symm
    have h3 : (3 : ℚ) * S = 0 := by
      calc (3 : ℚ) * S = S + S + S := by ring
        _ = (∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * z v)) +
            (∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi ((∑ v, χ.1 v * z v) + d)) +
            (∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi ((∑ v, χ.1 v * z v) + 2 * d)) := by
            dsimp [S] at hS1 hS2 ⊢
            rw [← hS1, ← hS2]
        _ = ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0},
              (phi (∑ v, χ.1 v * z v) + phi ((∑ v, χ.1 v * z v) + d) +
                phi ((∑ v, χ.1 v * z v) + 2 * d)) := by
            simp only [← Finset.sum_add_distrib]
        _ = 0 := Finset.sum_eq_zero (fun χ _ => phi_orbit_sum _ d hd)
    linarith

private lemma card_zero_charge {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] :
    3 * Fintype.card {χ : W → Fin 3 // ∑ v, χ v = 0} = 3 ^ Fintype.card W := by
  let v₀ : W := Classical.arbitrary W
  let e : {χ : W → Fin 3 // ∑ v, χ v = 0} ≃ ({v : W // v ≠ v₀} → Fin 3) :=
    { toFun := fun χ v => χ.1 v.1
      invFun := fun η => ⟨fun v => if h : v = v₀ then -(∑ w : {w : W // w ≠ v₀}, η w) else η ⟨v, h⟩, by
        have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun v => if h : v = v₀ then -(∑ w : {w : W // w ≠ v₀}, η w) else η ⟨v, h⟩) v₀
        rw [hsplit]
        simp only [↓reduceDIte]
        have hsub : (∑ x : {w : W // w ≠ v₀}, if h : x.1 = v₀ then -(∑ w : {w : W // w ≠ v₀}, η w) else η ⟨x.1, h⟩) =
            ∑ w : {w : W // w ≠ v₀}, η w := by
          refine Finset.sum_congr rfl (fun w _ => ?_)
          simp [w.2]
        rw [hsub, neg_add_cancel]⟩
      left_inv := fun ⟨χ, hχ⟩ => by
        refine Subtype.ext (funext fun v => ?_)
        by_cases h : v = v₀
        · subst h
          simp only [↓reduceDIte]
          have hsplit := Fintype.sum_eq_add_sum_subtype_ne χ v₀
          rw [hsplit] at hχ
          exact (eq_neg_of_add_eq_zero_left hχ).symm
        · simp [h]
      right_inv := fun η => by
        ext ⟨v, hv⟩
        simp [hv] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hsub : Fintype.card {v : W // v ≠ v₀} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl (fun v : W => v = v₀), Fintype.card_subtype_eq v₀]
  rw [hsub]
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos
  conv_rhs => rw [show Fintype.card W = (Fintype.card W - 1) + 1 by omega, pow_succ']

private lemma fourier_reconstruct {W : Type*} [Fintype W] [DecidableEq W]
    (g : (W → Fin 3) → ℚ)
    (hshift : ∀ y : W → Fin 3, g (fun v => y v + 1) = g y)
    (hneg : ∀ y : W → Fin 3, g (fun v => -y v) = g y)
    (x : W → Fin 3) :
    (4 * 3 ^ Fintype.card W : ℚ) * g x =
      ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0},
        (∑ y : W → Fin 3, g y * phi (∑ v, χ.1 v * y v)) * phi (∑ v, χ.1 v * x v) := by
  classical
  have hshift_c : ∀ c : Fin 3, ∀ y : W → Fin 3, g (fun v => y v + c) = g y := by
    intro c
    fin_cases c
    · intro y; simp
    · exact hshift
    · intro y
      have h1 := hshift (fun v => y v + 1)
      have h2 := hshift y
      have h11 : (1 : Fin 3) + 1 = 2 := rfl
      have heq : (fun v => y v + 1 + 1) = (fun v => y v + 2) := by
        ext v; rw [add_assoc, h11]
      rw [heq] at h1
      exact h1.trans h2
  have hswap :
      ∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0},
        (∑ y : W → Fin 3, g y * phi (∑ v, χ.1 v * y v)) * phi (∑ v, χ.1 v * x v) =
      ∑ y : W → Fin 3, g y *
        ((∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * (x - y) v)) +
         (∑ χ : {χ : W → Fin 3 // ∑ v, χ v = 0}, phi (∑ v, χ.1 v * (x + y) v))) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    have hmul := phi_mul_eq (∑ v, χ.1 v * x v) (∑ v, χ.1 v * y v)
    have hsub : (∑ v, χ.1 v * x v) - (∑ v, χ.1 v * y v) = ∑ v, χ.1 v * (x - y) v := by
      simp [mul_sub, Finset.sum_sub_distrib]
    have hadd : (∑ v, χ.1 v * x v) + (∑ v, χ.1 v * y v) = ∑ v, χ.1 v * (x + y) v := by
      simp [mul_add, Finset.sum_add_distrib]
    rw [mul_assoc, mul_comm (phi (∑ v, χ.1 v * y v)), hmul, hsub, hadd]
  rw [hswap]
  simp_rw [sum_phi_zero_charge]
  by_cases hemp : IsEmpty W
  · have hc0 : Fintype.card W = 0 := Fintype.card_eq_zero
    have huniv : (Finset.univ : Finset (W → Fin 3)) = {x} := by
      ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext v; exact (hemp.false v).elim
    have hcard_chi : Fintype.card {χ : W → Fin 3 // ∑ v, χ v = 0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨fun v => (hemp.false v).elim, by simp⟩, fun ⟨χ, _⟩ => ?_⟩
      ext v; exact (hemp.false v).elim
    have hc1 : isConst (x - x) := ⟨0, fun v => (hemp.false v).elim⟩
    have hc2 : isConst (x + x) := ⟨0, fun v => (hemp.false v).elim⟩
    rw [huniv, Finset.sum_singleton, hc0, hcard_chi]
    have ht1 : (@ite _ (isConst (x - x)) (Classical.propDecidable _) (2 * (1 : ℚ)) 0) = 2 := by
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) (2 * (1 : ℚ)) 0).mpr (fun hn => (hn hc1).elim)]
      ring
    have ht2 : (@ite _ (isConst (x + x)) (Classical.propDecidable _) (2 * (1 : ℚ)) 0) = 2 := by
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) (2 * (1 : ℚ)) 0).mpr (fun hn => (hn hc2).elim)]
      ring
    rw [Nat.cast_one, ht1, ht2]
    ring
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨v₀⟩ := hemp
    have : Nonempty W := ⟨v₀⟩
    let M : ℚ := (Fintype.card {χ : W → Fin 3 // ∑ v, χ v = 0} : ℚ)
    have h3M : (3 : ℚ) * M = (3 ^ Fintype.card W : ℚ) := by
      have hnat := congrArg (Nat.cast (R := ℚ)) (card_zero_charge (W := W))
      simpa [M] using hnat
    have hpart1 : ∑ y : W → Fin 3, g y *
        (@ite _ (isConst (x - y)) (Classical.propDecidable _) (2 * M) 0) =
        (2 * 3 ^ Fintype.card W : ℚ) * g x := by
      have hsub_iff : ∀ y : W → Fin 3, isConst (x - y) ↔ ∃ c : Fin 3, y = fun v => x v - c := by
        intro y
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨c, funext fun v => ?_⟩
          have hv := hc v
          simp only [Pi.sub_apply] at hv
          rw [← hv]; abel
        · rintro ⟨c, rfl⟩
          exact ⟨c, fun v => by simp⟩
      have hrewrite : (∑ y : W → Fin 3, g y *
          (@ite _ (isConst (x - y)) (Classical.propDecidable _) (2 * M) 0)) =
          ∑ y ∈ (Finset.univ : Finset (Fin 3)).image (fun c : Fin 3 => fun v => x v - c),
            g y * (2 * M) := by
        have hm : ∀ y : W → Fin 3,
            g y * (@ite _ (isConst (x - y)) (Classical.propDecidable _) (2 * M) 0) =
            @ite _ (isConst (x - y)) (Classical.propDecidable _) (g y * (2 * M)) 0 := by
          intro y
          by_cases h : isConst (x - y)
          · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) (2 * M) 0).mpr (fun hn => (hn h).elim),
              (@ite_eq_left_iff _ _ (Classical.propDecidable _) (g y * (2 * M)) 0).mpr (fun hn => (hn h).elim)]
          · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) (2 * M) 0).mpr (fun hp => (h hp).elim),
              (@ite_eq_right_iff _ _ (Classical.propDecidable _) (g y * (2 * M)) 0).mpr (fun hp => (h hp).elim),
              mul_zero]
        simp_rw [hm, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hsub_iff]
        constructor
        · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
        · rintro ⟨c, h⟩; exact ⟨c, h.symm⟩
      rw [hrewrite, Finset.sum_image]
      · have hconst : ∀ c : Fin 3, g (fun v => x v - c) * (2 * M) = g x * (2 * M) := by
          intro c
          have heq : (fun v => x v - c) = (fun v => x v + (-c)) := by ext v; rw [sub_eq_add_neg]
          rw [heq, hshift_c (-c) x]
        simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        calc ((3 : ℕ) : ℚ) * (g x * (2 * M)) = 2 * ((3 : ℚ) * M) * g x := by norm_num; ring
          _ = (2 * 3 ^ Fintype.card W : ℚ) * g x := by rw [h3M]
      · intro a _ b _ hab
        have hv0 := congrFun hab v₀
        exact sub_right_injective hv0
    have hpart2 : ∑ y : W → Fin 3, g y *
        (@ite _ (isConst (x + y)) (Classical.propDecidable _) (2 * M) 0) =
        (2 * 3 ^ Fintype.card W : ℚ) * g x := by
      have hadd_iff : ∀ y : W → Fin 3, isConst (x + y) ↔ ∃ c : Fin 3, y = fun v => c - x v := by
        intro y
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨c, funext fun v => ?_⟩
          have hv := hc v
          simp only [Pi.add_apply] at hv
          rw [← hv]; abel
        · rintro ⟨c, rfl⟩
          exact ⟨c, fun v => by simp⟩
      have hrewrite : (∑ y : W → Fin 3, g y *
          (@ite _ (isConst (x + y)) (Classical.propDecidable _) (2 * M) 0)) =
          ∑ y ∈ (Finset.univ : Finset (Fin 3)).image (fun c : Fin 3 => fun v => c - x v),
            g y * (2 * M) := by
        have hm : ∀ y : W → Fin 3,
            g y * (@ite _ (isConst (x + y)) (Classical.propDecidable _) (2 * M) 0) =
            @ite _ (isConst (x + y)) (Classical.propDecidable _) (g y * (2 * M)) 0 := by
          intro y
          by_cases h : isConst (x + y)
          · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) (2 * M) 0).mpr (fun hn => (hn h).elim),
              (@ite_eq_left_iff _ _ (Classical.propDecidable _) (g y * (2 * M)) 0).mpr (fun hn => (hn h).elim)]
          · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) (2 * M) 0).mpr (fun hp => (h hp).elim),
              (@ite_eq_right_iff _ _ (Classical.propDecidable _) (g y * (2 * M)) 0).mpr (fun hp => (h hp).elim),
              mul_zero]
        simp_rw [hm, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hadd_iff]
        constructor
        · rintro ⟨c, rfl⟩; exact ⟨c, rfl⟩
        · rintro ⟨c, h⟩; exact ⟨c, h.symm⟩
      rw [hrewrite, Finset.sum_image]
      · have hconst : ∀ c : Fin 3, g (fun v => c - x v) * (2 * M) = g x * (2 * M) := by
          intro c
          have heq : (fun v => c - x v) = (fun v => (-x v) + c) := by ext v; rw [sub_eq_add_neg, add_comm]
          rw [heq, hshift_c c (fun v => -x v), hneg x]
        simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        calc ((3 : ℕ) : ℚ) * (g x * (2 * M)) = 2 * ((3 : ℚ) * M) * g x := by norm_num; ring
          _ = (2 * 3 ^ Fintype.card W : ℚ) * g x := by rw [h3M]
      · intro a _ b _ hab
        have hv0 := congrFun hab v₀
        exact sub_left_injective hv0
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hpart1, hpart2]
    ring

private lemma inv_block_mem_spanOn {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (block : V → Fin k) (i : Fin k)
    (g : ({v : V // block v = i} → Fin 3) → ℚ)
    (hinv : ∀ σ : Equiv.Perm (Fin 3), ∀ y, g (fun v => σ (y v)) = g y) :
    (fun x : V → Fin 3 => g (fun v => x v.val)) ∈
      spanOn (Finset.univ.filter (fun v => block v = i))
        (Fintype.card {v : V // block v = i} / 3) := by
  let U := {v : V // block v = i}
  let S := Finset.univ.filter (fun v : V => block v = i)
  have hScard : S.card = Fintype.card U := (Fintype.card_subtype (fun v => block v = i)).symm
  have hshift : ∀ y : U → Fin 3, g (fun v => y v + 1) = g y :=
    fun y => hinv (Equiv.addRight (1 : Fin 3)) y
  have hneg : ∀ y : U → Fin 3, g (fun v => -y v) = g y :=
    fun y => hinv (Equiv.neg (Fin 3)) y
  let denom : ℚ := (4 * 3 ^ Fintype.card U : ℚ)
  have hdenom : denom ≠ 0 := by positivity
  have hfun : (fun x : V → Fin 3 => g (fun v => x v.val)) =
      denom⁻¹ • ∑ χ : {χ : U → Fin 3 // ∑ v, χ v = 0},
        (∑ y : U → Fin 3, g y * phi (∑ v, χ.1 v * y v)) •
          (fun x : V → Fin 3 => phi (∑ v : U, χ.1 v * x v.val)) := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hrec := fourier_reconstruct g hshift hneg (fun v => x v.val)
    rw [← hrec]
    field_simp [denom]
    dsimp [denom]
    ring
  rw [hfun]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun χ _ => Submodule.smul_mem _ _ ?_))
  let chiLift : V → Fin 3 := fun v => if h : block v = i then χ.1 ⟨v, h⟩ else 0
  have hsupp : chiSupp chiLift ⊆ S := by
    intro v hv
    simp only [chiSupp, chiLift, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra h
    simp [h] at hv
  let eU : U ≃ {v : V // v ∈ S} :=
    { toFun := fun ⟨v, hv⟩ => ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, (Finset.mem_filter.mp hv).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hsum_zero : ∑ v : V, chiLift v = 0 := by
    have hsub : ∑ v : V, chiLift v = ∑ v ∈ S, chiLift v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [chiLift, hv]
    rw [hsub, ← Finset.sum_coe_sort S]
    have heq : (∑ v : {v : V // v ∈ S}, chiLift v.1) = ∑ v : U, χ.1 v := by
      refine (Fintype.sum_equiv eU (fun v => χ.1 v) (fun v => chiLift v.1) (fun ⟨v, hv⟩ => ?_)).symm
      simp [eU, chiLift, hv]
    rw [heq, χ.2]
  have hPhi : (fun x : V → Fin 3 => phi (∑ v : U, χ.1 v * x v.val)) = Phi chiLift := by
    ext x
    simp only [Phi]
    congr 1
    have hsub : ∑ v : V, chiLift v * x v = ∑ v ∈ S, chiLift v * x v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro v _ hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      simp [chiLift, hv]
    rw [hsub, ← Finset.sum_coe_sort S]
    symm
    exact (Fintype.sum_equiv eU (fun v => χ.1 v * x v.val) (fun v => chiLift v.1 * x v.1) (fun ⟨v, hv⟩ => by
      simp [eU, chiLift, hv])).symm
  rw [hPhi]
  have hbud : chargeBudget chiLift ≤ Fintype.card U / 3 := by
    calc chargeBudget chiLift ≤ (chiSupp chiLift).card / 3 := chargeBudget_le chiLift
      _ ≤ S.card / 3 := Nat.div_le_div_right (Finset.card_le_card hsupp)
      _ = Fintype.card U / 3 := by rw [hScard]
  exact spanOn_mono hsupp hbud (phi_mem_spanOn chiLift hsum_zero)

private noncomputable def omega : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

private lemma omega_sum : 1 + omega + omega ^ 2 = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp [omega, sq, Complex.mul_re]; nlinarith [hsq]
  · simp [omega, sq, Complex.mul_im]; nlinarith [hsq]

private lemma omega_cube : omega ^ 3 = 1 := by
  have h : omega ^ 3 - 1 = (omega - 1) * (1 + omega + omega ^ 2) := by ring
  rw [omega_sum, mul_zero] at h
  exact sub_eq_zero.mp h

private lemma omega_pow_mod (n : ℕ) : omega ^ (n % 3) = omega ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 3]
  rw [pow_add, pow_mul, omega_cube, one_pow, one_mul]

private lemma omega_pow_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 3) :
    omega ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, omega ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Fin.val_add, omega_pow_mod, pow_add, ih]

private lemma two_re_omega_pow (c : Fin 3) :
    2 * (omega ^ c.val).re = (phi c : ℝ) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases c
  · simp [omega, phi, phiInt]
  · simp [omega, phi, phiInt]
  · simp [omega, sq, Complex.mul_re, phi, phiInt]; nlinarith [hsq]

private lemma star_block_eval (W : Type*) [Fintype W] [DecidableEq W] (S : Finset W) (q : ℕ)
    (hS : S.card = 3 * q) :
    ∑ y : W → Fin 3,
      ((@Finset.filter (Fin 3) (fun a : Fin 3 => ∀ v : W, y v ≠ a)
        (fun _ => Classical.propDecidable _) Finset.univ).card : ℂ) *
        omega ^ (∑ v : W, (if v ∈ S then (1 : Fin 3) else 0) * y v).val =
      (3 : ℂ) * (-1 : ℂ) ^ q * (2 : ℂ) ^ (Fintype.card W - 3 * q) := by
  have hcard : ∀ y : W → Fin 3,
      ((@Finset.filter (Fin 3) (fun a : Fin 3 => ∀ v : W, y v ≠ a)
        (fun _ => Classical.propDecidable _) Finset.univ).card : ℂ) =
        ∑ a : Fin 3, ∏ v : W, if y v ≠ a then (1 : ℂ) else 0 := by
    intro y
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with hy
    · symm; exact Finset.prod_eq_one (fun v _ => by simp [hy v])
    · push Not at hy
      obtain ⟨v₀, hv₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [hv₀])).symm
  simp_rw [hcard, omega_pow_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin 3,
      ∑ y : W → Fin 3, (∏ v : W, if y v ≠ a then (1 : ℂ) else 0) *
        (∏ v : W, omega ^ ((if v ∈ S then (1 : Fin 3) else 0) * y v).val) =
      (-1 : ℂ) ^ q * (2 : ℂ) ^ (Fintype.card W - 3 * q) := by
    intro a
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun v c => (if c ≠ a then (1 : ℂ) else 0) * omega ^ ((if v ∈ S then (1 : Fin 3) else 0) * c).val)]
    have hpt : ∀ v : W,
        (∑ c : Fin 3, (if c ≠ a then (1 : ℂ) else 0) * omega ^ ((if v ∈ S then (1 : Fin 3) else 0) * c).val) =
          if v ∈ S then -omega ^ a.val else 2 := by
      intro v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceIte, one_mul]
        have hsum3 : (∑ c : Fin 3, (if c ≠ a then (1 : ℂ) else 0) * omega ^ c.val) =
            (1 + omega + omega ^ 2) - omega ^ a.val := by
          fin_cases a <;> simp [Fin.sum_univ_three] <;> ring
        rw [hsum3, omega_sum, zero_sub]
      · simp only [hv, ↓reduceIte, zero_mul, Fin.val_zero, pow_zero, mul_one]
        fin_cases a <;> simp [Fin.sum_univ_three] <;> norm_num
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const]
    have hS_cnt : (Finset.univ.filter (fun v : W => v ∈ S)).card = 3 * q := by
      convert hS
      ext v; simp
    have hSc : (Finset.univ.filter (fun v : W => v ∉ S)).card = Fintype.card W - 3 * q := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset W)) (p := fun v => v ∈ S)
      simp only [Finset.card_univ] at this
      omega
    rw [hS_cnt, hSc]
    have hpow : (-omega ^ a.val) ^ (3 * q) = (-1 : ℂ) ^ q := by
      rw [pow_mul, neg_pow]
      have h3 : ((-1 : ℂ) ^ 3) = -1 := by norm_num
      have hw : (omega ^ a.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, omega_cube, one_pow]
      rw [h3, hw, mul_one]
    rw [hpow]
  simp_rw [hinner, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma probe_orthog_of_lt {t r : ℕ} (S : Finset (Fin t)) (hS : 3 * r < S.card)
    (A : Finset (Fin t × Finset (Fin t))) (hA : ValidProbe r A) :
    ∑ x : Fin t → Fin 3,
      probeFn A x * Phi (fun v => if v ∈ S then 1 else 0) x = 0 := by
  let χs : Fin t → Fin 3 := fun v => if v ∈ S then 1 else 0
  have hex : ∃ C : Finset (Fin t),
      (∀ x : Fin t → Fin 3,
        probeFn A (fun v => if v ∈ C then x v + 1 else x v) = probeFn A x) ∧
      (∑ v ∈ C, χs v) ≠ 0 := by
    by_cases huncov : ∃ v₀ ∈ S, ∀ u ∈ A, v₀ ∉ insert u.1 u.2
    · obtain ⟨v₀, hv₀S, hv₀⟩ := huncov
      refine ⟨{v₀}, fun x => ?_, ?_⟩
      · by_cases h : ∀ u ∈ A, ∀ w ∈ u.2, x u.1 ≠ x w
        · rw [probeFn_pos, probeFn_pos h]
          intro u hu w hw
          have h1 : u.1 ≠ v₀ := fun h' => hv₀ u hu (h' ▸ Finset.mem_insert_self _ _)
          have h2 : w ≠ v₀ := fun h' => hv₀ u hu (h' ▸ Finset.mem_insert_of_mem hw)
          simp only [Finset.mem_singleton, h1, h2, ↓reduceIte]
          exact h u hu w hw
        · rw [probeFn_neg, probeFn_neg h]
          intro hp
          apply h
          intro u hu w hw
          have h1 : u.1 ≠ v₀ := fun h' => hv₀ u hu (h' ▸ Finset.mem_insert_self _ _)
          have h2 : w ≠ v₀ := fun h' => hv₀ u hu (h' ▸ Finset.mem_insert_of_mem hw)
          have := hp u hu w hw
          simp only [Finset.mem_singleton, h1, h2, ↓reduceIte] at this
          exact this
      · simp [χs, hv₀S]
    · push Not at huncov
      have hex_bad : ∃ u ∈ A, ¬ Disjoint (insert u.1 u.2) S ∧
          (u.2.card = 1 ∨ (u.2.card = 2 ∧ ¬ (insert u.1 u.2 ⊆ S))) := by
        by_contra hnone
        push Not at hnone
        let Afull := (A.filter (fun u => u.2.card = 2)).filter (fun u => insert u.1 u.2 ⊆ S)
        have hS_sub : S ⊆ Afull.biUnion (fun u => insert u.1 u.2) := by
          intro v₀ hv₀
          obtain ⟨u, huA, hvu⟩ := huncov v₀ hv₀
          have hnd : ¬ Disjoint (insert u.1 u.2) S := by
            rw [Finset.not_disjoint_iff]
            exact ⟨v₀, hvu, hv₀⟩
          have hcard := hA.1 u huA
          have h12 : u.2.card = 1 ∨ u.2.card = 2 := by omega
          have hnot1 : u.2.card ≠ 1 := (hnone u huA hnd).1
          have h2 : u.2.card = 2 := by omega
          have hsub : insert u.1 u.2 ⊆ S := (hnone u huA hnd).2 h2
          exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huA, h2⟩, hsub⟩, hvu⟩
        have hcard_le : S.card ≤ (Afull.biUnion (fun u => insert u.1 u.2)).card :=
          Finset.card_le_card hS_sub
        have hbi_le : (Afull.biUnion (fun u => insert u.1 u.2)).card ≤ ∑ u ∈ Afull, (insert u.1 u.2).card :=
          Finset.card_biUnion_le
        have hsum3 : ∑ u ∈ Afull, (insert u.1 u.2).card = 3 * Afull.card := by
          have hpt : ∀ u ∈ Afull, (insert u.1 u.2).card = 3 := by
            intro u hu
            have huA : u ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
            have hu2 : u.2.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
            rw [Finset.card_insert_of_notMem (hA.1 u huA).1, hu2]
          rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, mul_comm]
        have hfull_le : Afull.card ≤ r :=
          le_trans (Finset.card_filter_le _ _) hA.2.2
        have hS_bound : S.card ≤ 3 * Afull.card := le_trans hcard_le (le_trans hbi_le hsum3.le)
        omega
      obtain ⟨u₀, hu₀, hnd₀, hcase⟩ := hex_bad
      refine ⟨insert u₀.1 u₀.2, fun x => ?_, ?_⟩
      · have shift_probe : ∀ (y : Fin t → Fin 3),
            (∀ u ∈ A, ∀ w ∈ u.2, (if u.1 ∈ insert u₀.1 u₀.2 then y u.1 + 1 else y u.1) ≠
              (if w ∈ insert u₀.1 u₀.2 then y w + 1 else y w)) ↔
            ∀ u ∈ A, ∀ w ∈ u.2, y u.1 ≠ y w := by
          intro y
          refine forall₂_congr (fun u hu => forall₂_congr (fun w hw => ?_))
          by_cases hu_eq : u = u₀
          · subst hu_eq
            have h1 : u.1 ∈ insert u.1 u.2 := Finset.mem_insert_self _ _
            have h2 : w ∈ insert u.1 u.2 := Finset.mem_insert_of_mem hw
            simp [h1, h2]
          · have hdisj := hA.2.1 u hu u₀ hu₀ hu_eq
            have h1 : u.1 ∉ insert u₀.1 u₀.2 :=
              Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
            have h2 : w ∉ insert u₀.1 u₀.2 :=
              Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw)
            simp [h1, h2]
        by_cases h : ∀ u ∈ A, ∀ w ∈ u.2, x u.1 ≠ x w
        · rw [probeFn_pos ((shift_probe x).mpr h), probeFn_pos h]
        · rw [probeFn_neg (fun hp => h ((shift_probe x).mp hp)), probeFn_neg h]
      · have hsum_c : ∑ v ∈ insert u₀.1 u₀.2, χs v =
            Fin.ofNat 3 ((insert u₀.1 u₀.2).filter (fun v => v ∈ S)).card := by
          rw [Fin.ext_iff, fin3_sum_val_mod]
          have hval : ∑ v ∈ insert u₀.1 u₀.2, (χs v).val =
              ((insert u₀.1 u₀.2).filter (fun v => v ∈ S)).card := by
            have h1 : ∀ v : Fin t, (χs v).val = if v ∈ S then 1 else 0 := by
              intro v; by_cases hv : v ∈ S <;> simp [χs, hv]
            simp_rw [h1, Finset.sum_boole]
            simp
          rw [hval, Fin.val_ofNat]
        rw [hsum_c]
        have hpos : 0 < ((insert u₀.1 u₀.2).filter (fun v => v ∈ S)).card := by
          rw [Finset.not_disjoint_iff] at hnd₀
          obtain ⟨v₀, hv₀C, hv₀S⟩ := hnd₀
          exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨hv₀C, hv₀S⟩⟩
        have hlt3 : ((insert u₀.1 u₀.2).filter (fun v => v ∈ S)).card < 3 := by
          rcases hcase with hc1 | ⟨hc2, hns⟩
          · have hcard2 : (insert u₀.1 u₀.2).card = 2 := by
              rw [Finset.card_insert_of_notMem (hA.1 u₀ hu₀).1, hc1]
            exact lt_of_le_of_lt (Finset.card_filter_le _ _) (by omega)
          · have hcard3 : (insert u₀.1 u₀.2).card = 3 := by
              rw [Finset.card_insert_of_notMem (hA.1 u₀ hu₀).1, hc2]
            have hstrict : (insert u₀.1 u₀.2).filter (fun v => v ∈ S) ⊂ insert u₀.1 u₀.2 := by
              rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
              rw [Finset.not_subset] at hns
              obtain ⟨w, hwC, hwS⟩ := hns
              exact ⟨w, hwC, by simp [hwS]⟩
            exact lt_of_lt_of_le (Finset.card_lt_card hstrict) (le_of_eq hcard3)
        intro hzero
        have hv := congrArg Fin.val hzero
        simp at hv
        omega
  obtain ⟨C, hC_probe, hC_sum⟩ := hex
  let shift : (Fin t → Fin 3) ≃ (Fin t → Fin 3) :=
    { toFun := fun x v => if v ∈ C then x v + 1 else x v
      invFun := fun x v => if v ∈ C then x v - 1 else x v
      left_inv := fun x => by ext v; by_cases hv : v ∈ C <;> simp [hv]
      right_inv := fun x => by ext v; by_cases hv : v ∈ C <;> simp [hv] }
  let d : Fin 3 := ∑ v ∈ C, χs v
  have hdot : ∀ x : Fin t → Fin 3,
      (∑ v : Fin t, χs v * shift x v) = (∑ v : Fin t, χs v * x v) + d := by
    intro x
    have hsplit : ∀ v : Fin t, χs v * shift x v =
        χs v * x v + (if v ∈ C then χs v else 0) := by
      intro v
      by_cases hv : v ∈ C <;> simp [shift, hv, mul_add]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    rfl
  let Lval := ∑ x : Fin t → Fin 3, probeFn A x * Phi χs x
  have h1 : Lval = ∑ x : Fin t → Fin 3, probeFn A x * phi ((∑ v, χs v * x v) + d) := by
    dsimp [Lval]
    exact (Fintype.sum_equiv shift (fun x => probeFn A x * phi ((∑ v, χs v * x v) + d))
      (fun x => probeFn A x * Phi χs x) (fun x => by
        dsimp only [Phi]
        have hp : probeFn A (shift x) = probeFn A x := hC_probe x
        rw [hp, hdot x])).symm
  have h2 : Lval = ∑ x : Fin t → Fin 3, probeFn A x * phi ((∑ v, χs v * x v) + 2 * d) := by
    dsimp [Lval]
    exact (Fintype.sum_equiv (shift.trans shift) (fun x => probeFn A x * phi ((∑ v, χs v * x v) + 2 * d))
      (fun x => probeFn A x * Phi χs x) (fun x => by
        simp only [Equiv.trans_apply, Phi]
        have hp1 : probeFn A (shift x) = probeFn A x := hC_probe x
        have hp2 : probeFn A (shift (shift x)) = probeFn A x := by rw [← hp1]; exact hC_probe (shift x)
        have h2d : ∀ a : Fin 3, (2 : Fin 3) * a = a + a := by decide
        rw [hp2, hdot (shift x), hdot x, add_assoc, h2d d])).symm
  have h3 : (3 : ℚ) * Lval = 0 := by
    calc (3 : ℚ) * Lval = Lval + Lval + Lval := by ring
      _ = (∑ x : Fin t → Fin 3, probeFn A x * Phi χs x) +
          (∑ x : Fin t → Fin 3, probeFn A x * phi ((∑ v, χs v * x v) + d)) +
          (∑ x : Fin t → Fin 3, probeFn A x * phi ((∑ v, χs v * x v) + 2 * d)) := by
          dsimp [Lval] at h1 h2 ⊢
          rw [← h1, ← h2]
      _ = ∑ x : Fin t → Fin 3, probeFn A x *
            (phi (∑ v, χs v * x v) + phi ((∑ v, χs v * x v) + d) +
              phi ((∑ v, χs v * x v) + 2 * d)) := by
          simp only [Phi, ← Finset.sum_add_distrib, mul_add]
      _ = 0 := Finset.sum_eq_zero (fun x _ => by rw [phi_orbit_sum _ d hC_sum, mul_zero])
  linarith

private lemma star_orthog_ne_zero {t k : ℕ} (block : Fin t → Fin k)
    (Si : Fin k → Finset (Fin t))
    (hSi_sub : ∀ i, Si i ⊆ Finset.univ.filter (fun v => block v = i))
    (hSi_card : ∀ i, (Si i).card = 3 * (Fintype.card {v : Fin t // block v = i} / 3)) :
    let S := Finset.univ.biUnion Si
    let χs : Fin t → Fin 3 := fun v => if v ∈ S then 1 else 0
    ∑ x : Fin t → Fin 3,
      ((Finset.univ.prod (fun i : Fin k =>
        (@Finset.filter (Fin 3) (fun a : Fin 3 => ∀ v : {v : Fin t // block v = i}, x v.val ≠ a)
          (fun _ => Classical.propDecidable _) Finset.univ).card) : ℕ) : ℚ) * Phi χs x ≠ 0 := by
  intro S χs
  let U := fun i : Fin k => {v : Fin t // block v = i}
  let starBlock := fun (i : Fin k) (y : U i → Fin 3) =>
    (@Finset.filter (Fin 3) (fun a : Fin 3 => ∀ v : U i, y v ≠ a)
      (fun _ => Classical.propDecidable _) Finset.univ).card
  let starFn := fun x : Fin t → Fin 3 =>
    ((Finset.univ.prod (fun i : Fin k => starBlock i (fun v => x v.val)) : ℕ) : ℚ)
  let e : ((i : Fin k) → (U i → Fin 3)) ≃ (Fin t → Fin 3) :=
    { toFun := fun y v => y (block v) ⟨v, rfl⟩
      invFun := fun x i v => x v.val
      left_inv := fun y => by ext i ⟨v, hv⟩; subst hv; rfl
      right_inv := fun x => by ext v; rfl }
  have hS_block : ∀ i : Fin k, ∀ v : U i, v.val ∈ S ↔ v.val ∈ Si i := by
    intro i v
    simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hvj⟩
      have hbi : block v.val = j := (Finset.mem_filter.mp (hSi_sub j hvj)).2
      have hveq : j = i := hbi.symm.trans v.2
      subst hveq; exact hvj
    · intro hvi
      exact ⟨i, hvi⟩
  let SiU : ∀ i : Fin k, Finset (U i) := fun i => Finset.univ.filter (fun v : U i => v.val ∈ Si i)
  have hSiU_card : ∀ i : Fin k, (SiU i).card = 3 * (Fintype.card (U i) / 3) := by
    intro i
    rw [← hSi_card i]
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      simp only [SiU, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact hv
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro v hv
      have hbi : block v = i := (Finset.mem_filter.mp (hSi_sub i hv)).2
      exact ⟨⟨v, hbi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  let Z : ℂ := ∑ x : Fin t → Fin 3, (starFn x : ℂ) * omega ^ (∑ v : Fin t, χs v * x v).val
  have hZ_eq : Z = ∏ i : Fin k,
      ∑ y : U i → Fin 3, (starBlock i y : ℂ) *
        omega ^ (∑ v : U i, (if v ∈ SiU i then (1 : Fin 3) else 0) * y v).val := by
    dsimp [Z]
    rw [← Fintype.sum_equiv e _ _ (fun y => rfl)]
    have hterm : ∀ y : (i : Fin k) → (U i → Fin 3),
        (starFn (e y) : ℂ) * omega ^ (∑ v : Fin t, χs v * e y v).val =
        ∏ i : Fin k, (starBlock i (y i) : ℂ) *
          omega ^ (∑ v : U i, (if v ∈ SiU i then (1 : Fin 3) else 0) * y i v).val := by
      intro y
      have hstar_y : (starFn (e y) : ℂ) = ∏ i : Fin k, (starBlock i (y i) : ℂ) := by
        have hey : ∀ i : Fin k, (fun v : U i => e y v.val) = y i :=
          fun i => funext fun ⟨v, hv⟩ => by dsimp [e]; subst hv; rfl
        simp only [starFn, hey]
        push_cast
        rfl
      have hsum_y : ∑ v : Fin t, χs v * e y v =
          ∑ i : Fin k, ∑ v : U i, (if v ∈ SiU i then (1 : Fin 3) else 0) * y i v := by
        let eσ : Fin t ≃ (i : Fin k) × U i :=
          { toFun := fun v => ⟨block v, ⟨v, rfl⟩⟩
            invFun := fun p => p.2.val
            left_inv := fun v => rfl
            right_inv := fun ⟨i, ⟨v, hv⟩⟩ => by subst hv; rfl }
        have hfib := Fintype.sum_sigma (fun p : (i : Fin k) × U i =>
          (if p.2.val ∈ S then (1 : Fin 3) else 0) * y p.1 p.2)
        have heq_sigma : ∑ v : Fin t, χs v * e y v =
            ∑ p : (i : Fin k) × U i, (if p.2.val ∈ S then (1 : Fin 3) else 0) * y p.1 p.2 :=
          Fintype.sum_equiv eσ (fun v => χs v * e y v)
            (fun p => (if p.2.val ∈ S then (1 : Fin 3) else 0) * y p.1 p.2) (fun v => rfl)
        rw [heq_sigma, hfib]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))
        simp only [SiU, Finset.mem_filter, Finset.mem_univ, true_and]
        congr 2
        by_cases hvS : v.val ∈ S
        · have hvSi := (hS_block i v).mp hvS; simp [hvS, hvSi]
        · have hvSi : v.val ∉ Si i := fun hm => hvS ((hS_block i v).mpr hm); simp [hvS, hvSi]
      rw [hstar_y, hsum_y, omega_pow_sum, Finset.prod_mul_distrib]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun i yi => (starBlock i yi : ℂ) * omega ^ (∑ v : U i, (if v ∈ SiU i then (1 : Fin 3) else 0) * yi v).val)]
  have hZ_val : Z = ∏ i : Fin k,
      ((3 : ℂ) * (-1 : ℂ) ^ (Fintype.card (U i) / 3) *
        (2 : ℂ) ^ (Fintype.card (U i) - 3 * (Fintype.card (U i) / 3))) := by
    rw [hZ_eq]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    exact star_block_eval (U i) (SiU i) (Fintype.card (U i) / 3) (hSiU_card i)
  let Rprod : ℝ := ∏ i : Fin k,
      ((3 : ℝ) * (-1 : ℝ) ^ (Fintype.card (U i) / 3) *
        (2 : ℝ) ^ (Fintype.card (U i) - 3 * (Fintype.card (U i) / 3)))
  have hZ_real : Z = (Rprod : ℂ) := by
    rw [hZ_val]
    simp only [Rprod]
    push_cast
    rfl
  have hRprod_ne : Rprod ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ (by norm_num)
  have h2Zre : 2 * Z.re = ((∑ x : Fin t → Fin 3, starFn x * Phi χs x : ℚ) : ℝ) := by
    have hre : Z.re = ∑ x : Fin t → Fin 3, (starFn x : ℝ) * (omega ^ (∑ v, χs v * x v).val).re := by
      simp only [Z, Complex.re_sum, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, zero_mul, sub_zero]
    rw [hre, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [show 2 * ((starFn x : ℝ) * (omega ^ (∑ v, χs v * x v).val).re) =
        (starFn x : ℝ) * (2 * (omega ^ (∑ v, χs v * x v).val).re) by ring]
    rw [two_re_omega_pow]
    rfl
  have hZre_eq : Z.re = Rprod := by rw [hZ_real, Complex.ofReal_re]
  intro hzero
  have hreal_zero : ((∑ x : Fin t → Fin 3, starFn x * Phi χs x : ℚ) : ℝ) = 0 := by
    have : ∑ x : Fin t → Fin 3, starFn x * Phi χs x = 0 := by
      convert hzero using 2
    rw [this]; norm_num
  rw [← h2Zre, hZre_eq] at hreal_zero
  exact hRprod_ne (by linarith)

end PEqualNP.Outside.L_pcx_672_aux

open PEqualNP.Outside.L_pcx_672_aux

theorem PEqualNP.Outside.L_pcx_672 : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ t r : ℕ,
  let V := Fin t
  let Word := V → Fin 3
  let probes : Set (Word → ℚ) := {f | ∃ A : Finset (V × Finset V),
    (∀ u ∈ A, u.1 ∉ u.2 ∧ 1 ≤ u.2.card ∧ u.2.card ≤ 2) ∧
    (∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      Disjoint (insert u.1 u.2) (insert v.1 v.2)) ∧
    (A.filter (fun u => u.2.card = 2)).card ≤ r ∧
    f = fun x => if ∀ u ∈ A, ∀ v ∈ u.2, x u.1 ≠ x v then 1 else 0}
  let P := Submodule.span ℚ probes
  ∀ (k : ℕ) (block : V → Fin k),
    let U := fun i : Fin k => {v : V // block v = i}
    let cost := Finset.univ.sum (fun i => Fintype.card (U i) / 3)
    let star := fun (x : Word) =>
      ((Finset.univ.prod (fun i : Fin k =>
        (Finset.univ.filter (fun a : Fin 3 => ∀ v : U i, x v.val ≠ a)).card) : ℕ) : ℚ)
    let allGraphs := ∀ (h : Fin k → ℕ)
      (G : (i : Fin k) → SimpleGraph (U i ⊕ Fin (h i))),
      (fun x : Word =>
        ((Finset.univ.prod (fun i : Fin k =>
          (Finset.univ.filter (fun y : Fin (h i) → Fin 3 =>
            let c : U i ⊕ Fin (h i) → Fin 3 := Sum.elim (fun v => x v.val) y
            ∀ v w, (G i).Adj v w → c v ≠ c w)).card) : ℕ) : ℚ)) ∈ P
    (allGraphs ↔ cost ≤ r) ∧ (star ∈ P ↔ cost ≤ r)) := by
  intro t r V Word probes P k block U cost star allGraphs
  have hP_eq : P = spanOn (Finset.univ : Finset (Fin t)) r := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro f ⟨A, h1, h2, h3, rfl⟩
      refine ⟨A, ⟨h1, by convert h2, by convert h3⟩, Finset.subset_univ _, ?_⟩
      ext x
      unfold probeFn
      split_ifs <;> simp_all
    · apply Submodule.span_mono
      rintro f ⟨A, ⟨h1, h2, h3⟩, _, rfl⟩
      refine ⟨A, h1, by convert h2, by convert h3, ?_⟩
      ext x
      unfold probeFn
      split_ifs <;> simp_all
  have hsuff : cost ≤ r → allGraphs := by
    intro hle h G
    rw [hP_eq]
    let B : Fin k → Finset (Fin t) := fun i => Finset.univ.filter (fun v => block v = i)
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
        i ≠ j → Disjoint (B i) (B j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (hvi.symm.trans hvj)
    let gi : (i : Fin k) → (U i → Fin 3) → ℚ := fun i y =>
      ((@Finset.filter (Fin (h i) → Fin 3) (fun z =>
        let c : U i ⊕ Fin (h i) → Fin 3 := Sum.elim y z
        ∀ v w, (G i).Adj v w → c v ≠ c w) (fun _ => Classical.propDecidable _) Finset.univ).card : ℚ)
    have hgi_inv : ∀ i : Fin k, ∀ σ : Equiv.Perm (Fin 3), ∀ y, gi i (fun v => σ (y v)) = gi i y := by
      intro i σ y
      dsimp [gi]
      congr 1
      refine Finset.card_bij (fun z _ => fun j => σ.symm (z j)) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro v w hadj
        have hvw := hz v w hadj
        rcases v with v | v <;> rcases w with w | w <;> simp only [Sum.elim_inl, Sum.elim_inr] at hvw ⊢
        · exact fun heq => hvw (congrArg σ heq)
        · exact fun heq => hvw (by simpa using congrArg σ heq)
        · exact fun heq => hvw (by simpa using congrArg σ heq)
        · exact fun heq => hvw (by simpa using congrArg σ heq)
      · intro z₁ _ z₂ _ hz
        funext j
        exact σ.symm.injective (congrFun hz j)
      · intro z hz
        refine ⟨fun j => σ (z j), ?_, funext fun j => by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        intro v w hadj
        have hvw := hz v w hadj
        rcases v with v | v <;> rcases w with w | w <;> simp only [Sum.elim_inl, Sum.elim_inr] at hvw ⊢
        · exact fun heq => hvw (σ.injective heq)
        · exact fun heq => hvw (σ.injective heq)
        · exact fun heq => hvw (σ.injective heq)
        · exact fun heq => hvw (σ.injective heq)
    have hprod := spanOn_prod Finset.univ B (fun i => Fintype.card (U i) / 3)
      (fun i x => gi i (fun v => x v.val)) hdisj (fun i _ => inv_block_mem_spanOn block i (gi i) (hgi_inv i))
    have hle' : (∑ i ∈ (Finset.univ : Finset (Fin k)), Fintype.card (U i) / 3) ≤ r := by
      refine Eq.mp (congrArg (· ≤ r) ?_) hle
      dsimp [cost]
      exact Finset.sum_congr rfl fun i _ => by congr 1; congr 1; exact Subsingleton.elim _ _
    have hmono := spanOn_mono (S₁ := (Finset.univ : Finset (Fin k)).biUnion B) (S₂ := (Finset.univ : Finset (Fin t)))
      (Finset.subset_univ _) hle' hprod
    refine Eq.mpr (congrArg (· ∈ spanOn (Finset.univ : Finset (Fin t)) r) ?_) hmono
    ext x
    push_cast
    refine Finset.prod_congr rfl (fun i _ => ?_)
    dsimp [gi]
    exact congrArg (Nat.cast (R := ℚ)) (congrArg Finset.card (by ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  have hstar_of_all : allGraphs → star ∈ P := by
    intro hall
    let h1 : Fin k → ℕ := fun _ => 1
    let G1 : (i : Fin k) → SimpleGraph (U i ⊕ Fin (h1 i)) := fun i =>
      { Adj := fun a b => (a.isLeft ∧ b.isRight) ∨ (a.isRight ∧ b.isLeft)
        symm := ⟨fun a b hab => by tauto⟩
        loopless := ⟨fun a ha => by cases a <;> simp at ha⟩ }
    have hg := hall h1 G1
    refine Eq.mp (congrArg (· ∈ P) ?_) hg
    ext x
    dsimp only [star]
    refine congrArg (Nat.cast (R := ℚ)) (Finset.prod_congr rfl (fun i _ => ?_))
    refine Finset.card_bij (fun y _ => y 0) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      intro v
      exact hy (Sum.inl v) (Sum.inr 0) (by simp [G1])
    · intro y₁ _ y₂ _ hy
      funext j
      rw [Subsingleton.elim j 0]
      exact hy
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine ⟨fun _ => a, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro v w hvw
      rcases v with v | v <;> rcases w with w | w <;> simp [G1] at hvw
      · exact ha v
      · exact (ha w).symm
  have hnec : star ∈ P → cost ≤ r := by
    intro hstar
    by_contra hlt
    push Not at hlt
    have hB_card : ∀ i : Fin k, 3 * (Fintype.card (U i) / 3) ≤
        (Finset.univ.filter (fun v : Fin t => block v = i)).card := by
      intro i
      have hc : Fintype.card (U i) = (Finset.univ.filter (fun v : Fin t => block v = i)).card := by
        rw [Fintype.card_subtype]
      omega
    have hex_Si : ∀ i : Fin k, ∃ Si ⊆ Finset.univ.filter (fun v : Fin t => block v = i),
        Si.card = 3 * (Fintype.card (U i) / 3) :=
      fun i => Finset.exists_subset_card_eq (hB_card i)
    choose Si hSi_sub hSi_card using hex_Si
    let S := Finset.univ.biUnion Si
    have hSi_disj : ∀ i j : Fin k, i ≠ j → Disjoint (Si i) (Si j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have hi := (Finset.mem_filter.mp (hSi_sub i hvi)).2
      have hj := (Finset.mem_filter.mp (hSi_sub j hvj)).2
      exact hij (hi.symm.trans hj)
    have hS_card : S.card = 3 * cost := by
      dsimp [S, cost]
      rw [Finset.card_biUnion (fun i _ j _ hij => hSi_disj i j hij)]
      simp_rw [hSi_card, ← Finset.mul_sum]
      exact congrArg (3 * ·) (Finset.sum_congr rfl fun i _ => by congr 1; congr 1; exact Subsingleton.elim _ _)
    let χs : Fin t → Fin 3 := fun v => if v ∈ S then 1 else 0
    have hL_probes : ∀ f ∈ probes, ∑ x : Word, f x * Phi χs x = 0 := by
      rintro f ⟨A, h1, h2, h3, rfl⟩
      exact probe_orthog_of_lt (r := r) S (by omega) A ⟨h1, by convert h2, by convert h3⟩
    have hL_span : ∀ f ∈ P, ∑ x : Word, f x * Phi χs x = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem g hg => exact hL_probes g hg
      | zero => simp
      | add g₁ g₂ _ _ ih1 ih2 => simp [add_mul, Finset.sum_add_distrib, ih1, ih2]
      | smul c g _ ih => simp [smul_eq_mul, mul_assoc, ← Finset.mul_sum, ih]
    exact star_orthog_ne_zero block Si hSi_sub hSi_card (hL_span star hstar)
  exact ⟨⟨fun h => hnec (hstar_of_all h), hsuff⟩, ⟨hnec, fun h => hstar_of_all (hsuff h)⟩⟩
