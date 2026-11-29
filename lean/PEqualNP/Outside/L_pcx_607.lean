import Mathlib
import PEqualNP.Defs
namespace PEqualNP.Outside.L_pcx_607_aux

private def evenPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := r + k
  invFun r := r - k
  left_inv r := by simp
  right_inv r := by simp

private def oddPerm (k : Fin 3) : Equiv.Perm (Fin 3) where
  toFun r := k - r
  invFun r := k - r
  left_inv r := by simp
  right_inv r := by simp

private lemma evenPerm_injective : Function.Injective evenPerm := by
  intro a b h
  have h0 : evenPerm a 0 = evenPerm b 0 := congrArg (fun f => f 0) h
  simpa [evenPerm] using h0

private lemma oddPerm_injective : Function.Injective oddPerm := by
  intro a b h
  have h0 : oddPerm a 0 = oddPerm b 0 := congrArg (fun f => f 0) h
  simpa [oddPerm] using h0

private lemma evenPerm_sign (k : Fin 3) : (Equiv.Perm.sign (evenPerm k) : ℤ) = 1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : evenPerm ⟨0, hk⟩ = 1 := by ext r; fin_cases r <;> rfl
    rw [h]; simp
  · have h : evenPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : evenPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 := by
      ext r; fin_cases r <;> rfl
    rw [h, map_mul, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

private lemma oddPerm_sign (k : Fin 3) : (Equiv.Perm.sign (oddPerm k) : ℤ) = -1 := by
  rcases k with ⟨k, hk⟩
  interval_cases k
  · have h : oddPerm ⟨0, hk⟩ = Equiv.swap (1 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  · have h : oddPerm ⟨1, hk⟩ = Equiv.swap (0 : Fin 3) 1 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have h : oddPerm ⟨2, hk⟩ = Equiv.swap (0 : Fin 3) 2 := by ext r; fin_cases r <;> rfl
    rw [h, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2)]
    norm_num

private lemma evenPerm_ne_oddPerm (a b : Fin 3) : evenPerm a ≠ oddPerm b := by
  intro h
  have h1 := evenPerm_sign a
  have h2 := oddPerm_sign b
  rw [h] at h1
  linarith

private lemma perm3_eq_even_or_odd (σ : Equiv.Perm (Fin 3)) :
    (∃ k : Fin 3, σ = evenPerm k) ∨ (∃ k : Fin 3, σ = oddPerm k) := by
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have hcard : (S_even ∪ S_odd).card = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ evenPerm_injective,
        Finset.card_image_of_injective _ oddPerm_injective,
        Finset.card_univ, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    decide
  have huniv : S_even ∪ S_odd = Finset.univ := Finset.eq_univ_of_card _ hcard
  have hmem : σ ∈ S_even ∪ S_odd := by rw [huniv]; exact Finset.mem_univ σ
  rcases Finset.mem_union.mp hmem with h1 | h2
  · left
    rcases Finset.mem_image.mp h1 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩
  · right
    rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

private def oddSignStd (σ : Equiv.Perm (Fin 3)) : Bool :=
  decide ((Equiv.Perm.sign σ : ℤ) = -1)

private lemma filter_oddSign_false_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = false) =
      Finset.univ.image evenPerm := by
  ext σ
  simp only [oddSignStd, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not,
             Finset.mem_image]
  constructor
  · intro hne
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, rfl⟩
    · exfalso; exact hne (oddPerm_sign k)
  · rintro ⟨k, rfl⟩
    rw [evenPerm_sign k]
    norm_num

private lemma filter_oddSign_true_eq :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = true) =
      Finset.univ.image oddPerm := by
  ext σ
  simp only [oddSignStd, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
             Finset.mem_image]
  constructor
  · intro heq
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exfalso; rw [evenPerm_sign k] at heq; norm_num at heq
    · exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact oddPerm_sign k

private lemma card_filter_oddSign (b : Bool) :
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => oddSignStd σ = b)).card = 3 := by
  cases b
  · rw [filter_oddSign_false_eq, Finset.card_image_of_injective _ evenPerm_injective]
    simp
  · rw [filter_oddSign_true_eq, Finset.card_image_of_injective _ oddPerm_injective]
    simp

private lemma neg_one_pow_eq_one_sub_two_mod (n : ℕ) :
    (-1 : ℤ) ^ n = 1 - 2 * ((n % 2 : ℕ) : ℤ) := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hm : (k + k) % 2 = 0 := by omega
    rw [hm]
    have h2 : k + k = 2 * k := by omega
    rw [h2, pow_mul]
    norm_num
  · have hm : (2 * k + 1) % 2 = 1 := by omega
    rw [hm, pow_add, pow_mul]
    norm_num

private lemma neg_one_pow_eq_ite_mod (n : ℕ) :
    (-1 : ℤ) ^ n = if n % 2 = 1 then (-1 : ℤ) else 1 := by
  rw [neg_one_pow_eq_one_sub_two_mod]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
  interval_cases h : n % 2 <;> norm_num

private lemma ite_decide_mod_two (n : ℕ) :
    (if decide (n % 2 = 1) = true then (-1 : ℤ) else 1) = (-1 : ℤ) ^ n := by
  rw [neg_one_pow_eq_ite_mod]
  by_cases h : n % 2 = 1 <;> simp [h]

private lemma four_dvd_sub_sum_neg_one_pow (c d : Fin 3 → ℕ)
    (h : ∑ k : Fin 3, c k = ∑ k : Fin 3, d k) :
    (4 : ℤ) ∣ (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) := by
  have hrewrite :
      (∑ k : Fin 3, (-1 : ℤ) ^ (c k)) - (∑ k : Fin 3, (-1 : ℤ) ^ (d k)) =
      2 * ((∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ))) := by
    simp_rw [neg_one_pow_eq_one_sub_two_mod, Finset.sum_sub_distrib, Finset.sum_const,
             Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    ring
  rw [hrewrite]
  have hdiff_even : (2 : ℤ) ∣
      (∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ)) := by
    refine ⟨(∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) - (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)), ?_⟩
    have hc : ∑ k : Fin 3, (c k : ℤ) =
        2 * (∑ k : Fin 3, ((c k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((c k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (c k) 2
      omega
    have hd : ∑ k : Fin 3, (d k : ℤ) =
        2 * (∑ k : Fin 3, ((d k / 2 : ℕ) : ℤ)) + ∑ k : Fin 3, ((d k % 2 : ℕ) : ℤ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hdiv := Nat.div_add_mod (d k) 2
      omega
    have heq : ∑ k : Fin 3, (c k : ℤ) = ∑ k : Fin 3, (d k : ℤ) := by
      exact_mod_cast h
    linarith
  rcases hdiff_even with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [hq]
  ring

private lemma sum_card_filter_evenPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => evenPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if evenPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if evenPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (evenPerm k p.1 = p.2) ↔ k = p.2 - p.1 := by
      intro k
      simp only [evenPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

private lemma sum_card_filter_oddPerm (M : Finset (Fin 3 × Fin 3)) :
    ∑ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card = M.card := by
  have h1 : ∀ k : Fin 3, (M.filter (fun p => oddPerm k p.1 = p.2)).card =
      ∑ p ∈ M, if oddPerm k p.1 = p.2 then 1 else 0 := fun k => by
    rw [Finset.card_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p ∈ M, (∑ k : Fin 3, if oddPerm k p.1 = p.2 then 1 else 0) = 1 := by
    intro p _
    have huniq : ∀ k : Fin 3, (oddPerm k p.1 = p.2) ↔ k = p.2 + p.1 := by
      intro k
      simp only [oddPerm, Equiv.coe_fn_mk]
      constructor
      · intro h; rw [← h]; simp
      · intro h; rw [h]; simp
    simp_rw [huniq]
    simp
  rw [Finset.sum_congr rfl h2]
  simp

private lemma four_dvd_full_coord_sum {d : ℕ} (J : Finset (Fin d))
    (N : Fin d → Finset (Fin 3 × Fin 3)) :
    (4 : ℤ) ∣ ∑ σ : Equiv.Perm (Fin 3),
      (if oddSignStd σ = true then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card) := by
  let f : Equiv.Perm (Fin 3) → ℤ := fun σ =>
    (if oddSignStd σ = true then (-1 : ℤ) else 1) *
      (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => σ p.1 = p.2)).card)
  let S_even : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image evenPerm
  let S_odd : Finset (Equiv.Perm (Fin 3)) := Finset.univ.image oddPerm
  have hdisj : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨b, _, hab⟩
    exact evenPerm_ne_oddPerm a b hab.symm
  have huniv : S_even ∪ S_odd = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, S_even, S_odd, Finset.mem_image,
               true_and]
    rcases perm3_eq_even_or_odd σ with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left; exact ⟨k, rfl⟩
    · right; exact ⟨k, rfl⟩
  have hsplit : ∑ σ : Equiv.Perm (Fin 3), f σ =
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card)) -
      (∑ k : Fin 3, (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
    rw [← huniv, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => evenPerm_injective h),
        Finset.sum_image (fun a _ b _ h => oddPerm_injective h)]
    have hev : ∀ k : Fin 3, f (evenPerm k) =
        (-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card) := by
      intro k
      simp only [f, oddSignStd, decide_eq_true_eq, evenPerm_sign k]
      norm_num
    have hod : ∀ k : Fin 3, f (oddPerm k) =
        -((-1 : ℤ) ^ (∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card)) := by
      intro k
      simp only [f, oddSignStd, decide_eq_true_eq, oddPerm_sign k, ↓reduceIte]
      ring
    simp_rw [hev, hod, Finset.sum_neg_distrib]
    ring
  rw [hsplit]
  apply four_dvd_sub_sum_neg_one_pow
  calc
    ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card
        = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => evenPerm k p.1 = p.2)).card := Finset.sum_comm
    _ = ∑ j ∈ J, (N j).card := Finset.sum_congr rfl fun j _ => sum_card_filter_evenPerm (N j)
    _ = ∑ j ∈ J, ∑ k : Fin 3, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card :=
        Finset.sum_congr rfl fun j _ => (sum_card_filter_oddPerm (N j)).symm
    _ = ∑ k : Fin 3, ∑ j ∈ J, ((N j).filter (fun p => oddPerm k p.1 = p.2)).card := Finset.sum_comm

private lemma two_dvd_neg_one_pow_sub (a b : ℕ) :
    (2 : ℤ) ∣ (-1 : ℤ) ^ a - (-1 : ℤ) ^ b := by
  rw [neg_one_pow_eq_one_sub_two_mod a, neg_one_pow_eq_one_sub_two_mod b]
  refine ⟨((b % 2 : ℕ) : ℤ) - ((a % 2 : ℕ) : ℤ), ?_⟩
  ring

private def runAux {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) : (k : ℕ) → k < d → Bool
  | k, hk => read (ask ⟨k, hk⟩ (fun j => runAux ask read π j.val (Nat.lt_trans j.isLt hk))) π

private def runTree {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) : Fin d → Bool :=
  fun i => runAux ask read π i.val i.isLt

private lemma runTree_spec {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) (i : Fin d) :
    runTree ask read π i =
      read (ask i (fun j : Fin i.val => runTree ask read π ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π := by
  cases i with
  | mk k hk =>
    simp only [runTree]
    rw [runAux]

private lemma runTree_unique {t d : ℕ}
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (read : Finset (Fin t × (Fin 3 × Fin 3)) → (Fin t → Equiv.Perm (Fin 3)) → Bool)
    (π : Fin t → Equiv.Perm (Fin 3)) (a : Fin d → Bool)
    (ha : ∀ i : Fin d, a i =
      read (ask i (fun j : Fin i.val => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π) :
    a = runTree ask read π := by
  funext i
  cases i with
  | mk k hk =>
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rw [ha ⟨k, hk⟩, runTree_spec]
      congr 2
      funext j
      exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α) (g : α → ℤ) :
    ∏ i ∈ s, (1 + g i) = ∑ J ∈ s.powerset, ∏ j ∈ J, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have h1 : ∑ J ∈ s.powerset, ∏ j ∈ insert a J, g j =
            g a * ∑ J ∈ s.powerset, ∏ j ∈ J, g j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun J hJ => ?_
          have hna : a ∉ J := fun h => ha (Finset.mem_powerset.mp hJ h)
          rw [Finset.prod_insert hna]
        rw [h1]; ring
      · intro x hx y hy hxy
        have hnx : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
        have hny : a ∉ y := fun h => ha (Finset.mem_powerset.mp hy h)
        ext z
        by_cases hz : z = a
        · subst hz; simp [hnx, hny]
        · have := Finset.ext_iff.mp hxy z
          simp only [Finset.mem_insert, hz, false_or] at this
          exact this
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hx1 (Finset.mem_insert_self a y))

private lemma card_filter_slice_sum {t : ℕ}
    (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3)) :
    (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, (((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ M)).filter
        (fun p => π i p.1 = p.2)).card := by
  have h1 : (M.filter (fun e => π e.1 e.2.1 = e.2.2)).card =
      ∑ i : Fin t, ((M.filter (fun e => π e.1 e.2.1 = e.2.2)).filter (fun e => e.1 = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext e
      simp
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Finset.mem_filter] at he1 he2
      exact hij (he1.2.symm.trans he2.2)
  rw [h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨⟨heM, hpe⟩, rfl⟩
    exact ⟨heM, hpe⟩
  · intro e1 he1 e2 he2 heq
    simp only [Finset.mem_filter] at he1 he2
    exact Prod.ext (he1.2.trans he2.2.symm) heq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨(i, p), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hp.1, hp.2⟩, rfl⟩

private lemma prod_dvd_prod_of_dvd {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ)
    (h : ∀ i ∈ s, a i ∣ b i) : (∏ i ∈ s, a i) ∣ (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact mul_dvd_mul (h x (Finset.mem_insert_self x s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma natAbs_sum_le_sum_natAbs {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma natAbs_sum_le_card_filter {α : Type*} [DecidableEq α] (s : Finset α)
    (w : α → ℤ) (P Q : α → Bool) (hw : ∀ x ∈ s, (w x).natAbs = 1) :
    ((∑ x ∈ s, if P x = true then w x else 0) -
     (∑ x ∈ s, if Q x = true then w x else 0)).natAbs ≤
      (s.filter (fun x => Q x ≠ P x)).card := by
  rw [← Finset.sum_sub_distrib]
  refine (natAbs_sum_le_sum_natAbs s _).trans ?_
  rw [Finset.card_filter]
  refine Finset.sum_le_sum fun x hx => ?_
  cases hP : P x <;> cases hQ : Q x <;> simp [hw x hx]

private lemma exists_min_le_sum {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ) :
    ∃ k : ι, Fintype.card ι * f k ≤ ∑ j : ι, f j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset ι) f Finset.univ_nonempty
  refine ⟨k, ?_⟩
  have h1 : Fintype.card ι * f k = ∑ _j : ι, f k := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [h1]
  exact Finset.sum_le_sum fun j _ => hk j (Finset.mem_univ j)

private lemma main_proof (t d : ℕ) (H : Fin t → Finset (Fin 3 × Fin 3))
    (vote : (Fin t → Bool) → Bool)
    (ask : (i : Fin d) → (Fin i.val → Bool) → Finset (Fin t × (Fin 3 × Fin 3)))
    (out : (Fin d → Bool) → Bool) :
    let E := Fin t × (Fin 3 × Fin 3)
    let S := Fin t → Equiv.Perm (Fin 3)
    let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
    let count := fun (i : Fin t) (b : Bool) =>
      ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSignStd σ = b)).card
    let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
    let copies := ∏ i ∈ (Finset.univ : Finset (Fin t)) \ full, min (count i false) (count i true)
    let alt := ∑ s ∈ (Finset.univ : Finset (Fin t → Bool)).filter (fun s => vote s = true),
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
    let read := fun (M : Finset E) (π : S) =>
      decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
    let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
      a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
    let errors := ((Finset.univ : Finset S).filter (fun π =>
      (∀ i, legal i (π i)) ∧ ∃ a : Fin d → Bool,
        (∀ i, a i = read (ask i (past a i)) π) ∧ out a ≠ vote (fun i => oddSignStd (π i)))).card
    ∃ z : ℤ, copies * ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z).natAbs ≤ errors := by
  intro E S legal count full copies alt read past errors
  by_cases hcop : copies = 0
  · refine ⟨0, ?_⟩
    rw [hcop, zero_mul]
    exact Nat.zero_le _
  let m : Fin t → ℕ := fun i => min (count i false) (count i true)
  let L : Fin t → Bool → Finset (Equiv.Perm (Fin 3)) := fun i b =>
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSignStd σ = b)
  let eL : (i : Fin t) → (b : Bool) → {σ // σ ∈ L i b} ≃ Fin (count i b) := fun i b =>
    (L i b).equivFin
  let pick : (i : Fin t) → (b : Bool) → Fin (m i) → Equiv.Perm (Fin 3) := fun i b k =>
    match b with
    | false => ((eL i false).symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.min_le_left _ _)⟩).val
    | true => ((eL i true).symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.min_le_right _ _)⟩).val
  have hpick_mem : ∀ i b k, pick i b k ∈ L i b := by
    intro i b k
    cases b <;> exact Subtype.coe_prop _
  have hpick_legal : ∀ i b k, legal i (pick i b k) := fun i b k =>
    (Finset.mem_filter.mp (hpick_mem i b k)).2.1
  have hpick_sign : ∀ i b k, oddSignStd (pick i b k) = b := fun i b k =>
    (Finset.mem_filter.mp (hpick_mem i b k)).2.2
  have hpick_inj : ∀ i b, Function.Injective (pick i b) := by
    intro i b k1 k2 h
    cases b
    · have h1 := Subtype.ext h
      have h2 := (eL i false).symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    · have h1 := Subtype.ext h
      have h2 := (eL i true).symm.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)
  have hpick_ne : ∀ i k1 k2, pick i false k1 ≠ pick i true k2 := by
    intro i k1 k2 h
    have h1 := hpick_sign i false k1
    have h2 := hpick_sign i true k2
    rw [h] at h1
    rw [h1] at h2
    exact Bool.false_ne_true h2
  let NonFull := {i : Fin t // i ∉ full}
  let K := (i : NonFull) → Fin (m i.val)
  have hcardK : Fintype.card K = copies := by
    simp only [K, Fintype.card_pi, Fintype.card_fin]
    have hnf : (Finset.univ : Finset (Fin t)) \ full =
        Finset.univ.image (fun x : NonFull => x.val) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, NonFull]
      constructor
      · intro hi; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩; exact hj
    rw [show copies = ∏ i ∈ (Finset.univ : Finset (Fin t)) \ full, m i from rfl, hnf,
        Finset.prod_image (fun a _ b _ h => Subtype.ext h)]
  have hK_nonempty : Nonempty K := by
    rw [← Fintype.card_pos_iff, hcardK]
    exact Nat.pos_of_ne_zero hcop
  let coordBox : K → (i : Fin t) → Finset (Equiv.Perm (Fin 3)) := fun k i =>
    if h : i ∈ full then Finset.univ else {pick i false (k ⟨i, h⟩), pick i true (k ⟨i, h⟩)}
  let box : K → Finset S := fun k => Fintype.piFinset (coordBox k)
  have hbox_legal : ∀ k : K, ∀ π ∈ box k, ∀ i : Fin t, legal i (π i) := by
    intro k π hπ i
    have hi := Fintype.mem_piFinset.mp hπ i
    simp only [coordBox] at hi
    split_ifs at hi with hfull
    · have hHi : H i = Finset.univ := (Finset.mem_filter.mp hfull).2
      intro r
      rw [hHi]
      exact Finset.mem_univ _
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · rw [h]; exact hpick_legal i false _
      · rw [h]; exact hpick_legal i true _
  have hbox_disj : ∀ k1 k2 : K, k1 ≠ k2 → Disjoint (box k1) (box k2) := by
    intro k1 k2 hne
    rw [Finset.disjoint_left]
    intro π h1 h2
    have hex : ∃ x : NonFull, k1 x ≠ k2 x := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨⟨i, hi⟩, hik⟩
    have hm1 := Fintype.mem_piFinset.mp h1 i
    have hm2 := Fintype.mem_piFinset.mp h2 i
    simp only [coordBox, hi, ↓reduceDIte, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1e | h1o <;> rcases hm2 with h2e | h2o
    · exact hik (hpick_inj i false (h1e.symm.trans h2e))
    · exact hpick_ne i _ _ (h1e.symm.trans h2o)
    · exact hpick_ne i _ _ (h2e.symm.trans h1o)
    · exact hik (hpick_inj i true (h1o.symm.trans h2o))
  let w : S → ℤ := fun π =>
    ∏ i : Fin t, if oddSignStd (π i) = true then (-1 : ℤ) else 1
  have hw_eq : ∀ π : S, w π =
      (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => oddSignStd (π i) = true)).card := by
    intro π
    simp only [w]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin t => oddSignStd (π i) = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin t => oddSignStd (π i) = true),
        (if oddSignStd (π i) = true then (-1 : ℤ) else 1) =
        (-1 : ℤ) ^ (Finset.univ.filter (fun i : Fin t => oddSignStd (π i) = true)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin t => ¬oddSignStd (π i) = true),
        (if oddSignStd (π i) = true then (-1 : ℤ) else 1) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      simp only [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h1, h2, mul_one]
  have hw_abs : ∀ π : S, (w π).natAbs = 1 := by
    intro π
    rw [hw_eq]
    simp
  have hvote_sum : ∀ k : K,
      (∑ π ∈ box k, if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        (3 : ℤ) ^ full.card * alt := by
    intro k
    have hfib : (∑ π ∈ box k, if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        ∑ s : Fin t → Bool, ∑ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          if vote (fun i => oddSignStd (π i)) = true then w π else 0 := by
      symm
      exact Finset.sum_fiberwise (box k) (fun π => fun i => oddSignStd (π i)) _
    rw [hfib]
    have hterm : ∀ s : Fin t → Bool,
        (∑ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
        if vote s = true then
          (3 : ℤ) ^ full.card *
            (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
        else 0 := by
      intro s
      have hcongr : ∀ π ∈ (box k).filter (fun π => (fun i => oddSignStd (π i)) = s),
          (if vote (fun i => oddSignStd (π i)) = true then w π else 0) =
          (if vote s = true then
            (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
          else 0) := by
        intro π hπ
        have hs : (fun i => oddSignStd (π i)) = s := (Finset.mem_filter.mp hπ).2
        have hs' : ∀ i, oddSignStd (π i) = s i := congrFun hs
        rw [hw_eq, hs]
        simp_rw [hs']
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const]
      have hset : (box k).filter (fun π => (fun i => oddSignStd (π i)) = s) =
          Fintype.piFinset (fun i => (coordBox k i).filter (fun σ => oddSignStd σ = s i)) := by
        ext π
        dsimp only [box]
        rw [Finset.mem_filter, Fintype.mem_piFinset, Fintype.mem_piFinset]
        constructor
        · rintro ⟨h1, h2⟩ i
          exact Finset.mem_filter.mpr ⟨h1 i, congrFun h2 i⟩
        · intro h
          exact ⟨fun i => (Finset.mem_filter.mp (h i)).1,
                 funext fun i => (Finset.mem_filter.mp (h i)).2⟩
      have hcard_fib : ((box k).filter (fun π => (fun i => oddSignStd (π i)) = s)).card =
          3 ^ full.card := by
        rw [hset, Fintype.card_piFinset]
        have hcf : ∀ i : Fin t,
            ((coordBox k i).filter (fun σ => oddSignStd σ = s i)).card =
              if i ∈ full then 3 else 1 := by
          intro i
          simp only [coordBox]
          split_ifs with hf
          · exact card_filter_oddSign (s i)
          · have hflt : ({pick i false (k ⟨i, hf⟩), pick i true (k ⟨i, hf⟩)} : Finset _).filter
                (fun σ => oddSignStd σ = s i) = {pick i (s i) (k ⟨i, hf⟩)} := by
              ext σ
              simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              cases hsi : s i
              · constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · rfl
                  · exfalso; rw [hpick_sign i true (k ⟨i, hf⟩)] at hs; cases hs
                · rintro rfl; exact ⟨Or.inl rfl, hpick_sign i false _⟩
              · constructor
                · rintro ⟨rfl | rfl, hs⟩
                  · exfalso; rw [hpick_sign i false (k ⟨i, hf⟩)] at hs; exact Bool.false_ne_true hs
                  · rfl
                · rintro rfl; exact ⟨Or.inr rfl, hpick_sign i true _⟩
            rw [hflt, Finset.card_singleton]
        simp_rw [hcf]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 2
        ext i
        simp
      rw [hcard_fib, nsmul_eq_mul]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hleaf_dvd : ∀ (k : K) (a : Fin d → Bool),
      (2 : ℤ) ^ (t + full.card - d) ∣
        ∑ π ∈ (box k).filter (fun π => runTree ask read π = a), w π := by
    intro k a
    by_cases hd : d ≤ t + full.card
    · have h2d_ne : (2 : ℤ) ^ d ≠ 0 := by positivity
      rw [← Int.mul_dvd_mul_iff_left h2d_ne, ← pow_add, Nat.add_sub_of_le hd]
      have hmul : (2 : ℤ) ^ d *
          (∑ π ∈ (box k).filter (fun π => runTree ask read π = a), w π) =
          ∑ π ∈ box k, w π *
            (if a = runTree ask read π then (2 : ℤ) ^ d else 0) := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases h : runTree ask read π = a
        · simp [h]
          ring
        · have h' : a ≠ runTree ask read π := Ne.symm h
          simp [h, h']
      rw [hmul]
      have hind : ∀ π : S,
          (if a = runTree ask read π then (2 : ℤ) ^ d else 0) =
          ∑ J ∈ (Finset.univ : Finset (Fin d)).powerset,
            (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card) := by
        intro π
        have hbi : (if a = runTree ask read π then (2 : ℤ) ^ d else 0) =
            ∏ j : Fin d, (1 + (if a j then (-1 : ℤ) else 1) *
              (if read (ask j (past a j)) π then (-1 : ℤ) else 1)) := by
          by_cases h : a = runTree ask read π
          · simp only [h, ↓reduceIte]
            have hfac : ∀ j : Fin d,
                (1 : ℤ) + (if runTree ask read π j then (-1 : ℤ) else 1) *
                  (if read (ask j (past (runTree ask read π) j)) π then (-1 : ℤ) else 1) = 2 := by
              intro j
              have hspec := runTree_spec ask read π j
              rw [hspec]
              cases read (ask j (past (runTree ask read π) j)) π <;> norm_num
            simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          · simp only [h, ↓reduceIte]
            have hex : ∃ j : Fin d, a j ≠ read (ask j (past a j)) π := by
              by_contra hall
              push Not at hall
              exact h (runTree_unique ask read π a hall)
            rcases hex with ⟨j, hj⟩
            symm
            apply Finset.prod_eq_zero (Finset.mem_univ j)
            cases ha : a j <;> cases hr : read (ask j (past a j)) π <;> simp_all
        rw [hbi, prod_one_add_eq_sum_powerset]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        have hread : ∀ j ∈ J,
            (if read (ask j (past a j)) π then (-1 : ℤ) else 1) =
              ∏ i : Fin t, (-1 : ℤ) ^
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card := by
          intro j _
          have hr : (if read (ask j (past a j)) π then (-1 : ℤ) else 1) =
              (-1 : ℤ) ^ (((ask j (past a j)).filter (fun e => π e.1 e.2.1 = e.2.2)).card) := by
            exact ite_decide_mod_two _
          rw [hr, card_filter_slice_sum, Finset.prod_pow_eq_pow_sum]
        rw [Finset.prod_congr rfl hread, Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Finset.prod_pow_eq_pow_sum]
      simp_rw [hind, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.dvd_sum
      intro J _
      have hfactor :
          (∑ π ∈ box k, w π * ((∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
            ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
              (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                (fun p => (i, p) ∈ ask j (past a j))).filter
                (fun p => π i p.1 = p.2)).card))) =
          (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
            ∏ i : Fin t, ∑ σ ∈ coordBox k i,
              (if oddSignStd σ = true then (-1 : ℤ) else 1) *
                (-1 : ℤ) ^ (∑ j ∈ J,
                  (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                    (fun p => (i, p) ∈ ask j (past a j))).filter
                    (fun p => σ p.1 = p.2)).card) := by
        have hpull : ∀ π ∈ box k,
            w π * ((∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t, (-1 : ℤ) ^ (∑ j ∈ J,
                (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p => (i, p) ∈ ask j (past a j))).filter
                  (fun p => π i p.1 = p.2)).card)) =
            (∏ j ∈ J, if a j then (-1 : ℤ) else 1) *
              ∏ i : Fin t,
                (if oddSignStd (π i) = true then (-1 : ℤ) else 1) *
                  (-1 : ℤ) ^ (∑ j ∈ J,
                    (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                      (fun p => (i, p) ∈ ask j (past a j))).filter
                      (fun p => π i p.1 = p.2)).card) := by
          intro π _
          rw [Finset.prod_mul_distrib]
          simp only [w]
          ring
        rw [Finset.sum_congr rfl hpull, ← Finset.mul_sum]
        congr 1
        symm
        exact Finset.prod_univ_sum (t := coordBox k) (f := fun i σ =>
          (if oddSignStd σ = true then (-1 : ℤ) else 1) *
            (-1 : ℤ) ^ (∑ j ∈ J,
              (((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                (fun p => (i, p) ∈ ask j (past a j))).filter
                (fun p => σ p.1 = p.2)).card))
      rw [hfactor]
      apply dvd_mul_of_dvd_right
      have hpow : (2 : ℤ) ^ (t + full.card) =
          ∏ i : Fin t, if i ∈ full then (4 : ℤ) else 2 := by
        have h1 : ∀ i : Fin t, (if i ∈ full then (4 : ℤ) else 2) =
            (2 : ℤ) ^ (if i ∈ full then 2 else 1) := by
          intro i; split_ifs <;> norm_num
        simp_rw [h1, Finset.prod_pow_eq_pow_sum]
        congr 1
        have hsum : ∑ i : Fin t, (if i ∈ full then 2 else 1) =
            ∑ i : Fin t, ((if i ∈ full then 1 else 0) + 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> omega
        rw [hsum, Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        have hflt : (Finset.univ.filter (fun i : Fin t => i ∈ full)) = full := by
          ext i; simp
        rw [hflt]
        simp only [Nat.cast_id]
        omega
      rw [hpow]
      apply prod_dvd_prod_of_dvd
      intro i _
      simp only [coordBox]
      split_ifs with hf
      · exact four_dvd_full_coord_sum J
          (fun j => (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => (i, p) ∈ ask j (past a j)))
      · rw [Finset.sum_pair (hpick_ne i _ _)]
        rw [hpick_sign i false _, hpick_sign i true _]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
        simpa [sub_eq_add_neg] using two_dvd_neg_one_pow_sub _ _
    · have hzero : t + full.card - d = 0 := by omega
      rw [hzero, pow_zero]
      exact one_dvd _
  have hbox_bound : ∀ k : K, ∃ z : ℤ,
      ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z).natAbs ≤
        ((box k).filter (fun π =>
          out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))).card := by
    intro k
    have hdiv_out : (2 : ℤ) ^ (t + full.card - d) ∣
        ∑ π ∈ box k, if out (runTree ask read π) = true then w π else 0 := by
      have hfib : (∑ π ∈ box k,
            if out (runTree ask read π) = true then w π else 0) =
          ∑ a : Fin d → Bool,
            ∑ π ∈ (box k).filter (fun π => runTree ask read π = a),
              if out (runTree ask read π) = true then w π else 0 := by
        symm
        exact Finset.sum_fiberwise (box k) (runTree ask read) _
      rw [hfib]
      apply Finset.dvd_sum
      intro a _
      by_cases hoa : out a = true
      · have hcongr : ∀ π ∈ (box k).filter (fun π => runTree ask read π = a),
            (if out (runTree ask read π) = true then w π else 0) = w π := by
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
          simp [hoa]
        rw [Finset.sum_congr rfl hcongr]
        exact hleaf_dvd k a
      · have hcongr : ∀ π ∈ (box k).filter (fun π => runTree ask read π = a),
            (if out (runTree ask read π) = true then w π else 0) = 0 := by
          intro π hπ
          rw [(Finset.mem_filter.mp hπ).2]
          simp [hoa]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const_zero]
        exact dvd_zero _
    rcases hdiv_out with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hvote_sum k, ← hz]
    exact natAbs_sum_le_card_filter (box k) w
      (fun π => vote (fun i => oddSignStd (π i)))
      (fun π => out (runTree ask read π))
      (fun π _ => hw_abs π)
  let boxErr : K → ℕ := fun k =>
    ((box k).filter (fun π =>
      out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))).card
  obtain ⟨k0, hk0⟩ := exists_min_le_sum boxErr
  obtain ⟨z0, hz0⟩ := hbox_bound k0
  refine ⟨z0, ?_⟩
  have hsum_le : (∑ k : K, boxErr k) ≤ errors := by
    have hdisj_err : ((Finset.univ : Finset K) : Set K).PairwiseDisjoint (fun k =>
        (box k).filter (fun π =>
          out (runTree ask read π) ≠ vote (fun i => oddSignStd (π i)))) := by
      intro k1 _ k2 _ hne
      exact Finset.disjoint_filter_filter (hbox_disj k1 k2 hne)
    rw [← Finset.card_biUnion hdisj_err]
    apply Finset.card_le_card
    intro π hπ
    rcases Finset.mem_biUnion.mp hπ with ⟨k, _, hkπ⟩
    rcases Finset.mem_filter.mp hkπ with ⟨hπbox, hneq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hbox_legal k π hπbox, runTree ask read π,
            fun i => runTree_spec ask read π i, hneq⟩
  calc
    copies * ((3 : ℤ) ^ full.card * alt - (2 : ℤ) ^ (t + full.card - d) * z0).natAbs
        ≤ copies * boxErr k0 := Nat.mul_le_mul_left copies hz0
    _ = Fintype.card K * boxErr k0 := by rw [hcardK]
    _ ≤ ∑ k : K, boxErr k := hk0
    _ ≤ errors := hsum_le

private lemma decide_congr_inst {P : Prop} (h1 h2 : Decidable P) :
    @decide P h1 = @decide P h2 := by
  by_cases h : P <;> simp [h]

private lemma oddSignStd_eq (σ : Equiv.Perm (Fin 3))
    (instD : DecidableEq (Fin 3))
    (h : Decidable ((@Equiv.Perm.sign (Fin 3) instD (Fin.fintype 3) σ : ℤ) = -1)) :
    @decide ((@Equiv.Perm.sign (Fin 3) instD (Fin.fintype 3) σ : ℤ) = -1) h = oddSignStd σ := by
  have heq : instD = instDecidableEqFin 3 := Subsingleton.elim _ _
  subst heq
  exact decide_congr_inst h _

private lemma readStd_eq {t : ℕ}
    (M : Finset (Fin t × (Fin 3 × Fin 3))) (π : Fin t → Equiv.Perm (Fin 3))
    (hp1 hp2 : DecidablePred (fun e : Fin t × (Fin 3 × Fin 3) => π e.1 e.2.1 = e.2.2))
    (h1 : Decidable ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) hp1 M).card % 2 = 1))
    (h2 : Decidable ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) hp2 M).card % 2 = 1)) :
    @decide ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) hp1 M).card % 2 = 1) h1 =
      @decide ((@Finset.filter _ (fun e => π e.1 e.2.1 = e.2.2) hp2 M).card % 2 = 1) h2 := by
  have heq : hp1 = hp2 := Subsingleton.elim _ _
  subst heq
  exact decide_congr_inst h1 h2

private lemma eq_iff_of_eq {α : Type*} (x y z : α) (h : y = z) : (x = y) ↔ (x = z) := by
  rw [h]

private lemma ne_iff_of_eq {α : Type*} (x y z : α) (h : y = z) : (x ≠ y) ↔ (x ≠ z) := by
  rw [h]

private lemma card_filter_congr_inst {α : Type*} (s : Finset α) (p q : α → Prop)
    (hp : DecidablePred p) (hq : DecidablePred q) (heq : ∀ x ∈ s, p x ↔ q x) :
    (@Finset.filter α p hp s).card = (@Finset.filter α q hq s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (heq x)

private lemma filter_congr_inst {α : Type*} (s : Finset α) (p q : α → Prop)
    (hp : DecidablePred p) (hq : DecidablePred q) (heq : ∀ x ∈ s, p x ↔ q x) :
    @Finset.filter α p hp s = @Finset.filter α q hq s := by
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right (heq x)

private lemma card_filter_univ_eq {α : Type*}
    (instF1 instF2 : Fintype α) (p q : α → Prop) (hp : DecidablePred p) (hq : DecidablePred q)
    (h : ∀ x : α, p x ↔ q x) :
    (@Finset.filter α p hp (@Finset.univ α instF1)).card =
      (@Finset.filter α q hq (@Finset.univ α instF2)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ _ instF1, @Finset.mem_univ _ instF2, true_and]
  exact h x

private lemma filter_univ_eq {α : Type*}
    (instF1 instF2 : Fintype α) (p q : α → Prop) (hp : DecidablePred p) (hq : DecidablePred q)
    (h : ∀ x : α, p x ↔ q x) :
    @Finset.filter α p hp (@Finset.univ α instF1) =
      @Finset.filter α q hq (@Finset.univ α instF2) := by
  ext x
  simp only [Finset.mem_filter, @Finset.mem_univ _ instF1, @Finset.mem_univ _ instF2, true_and]
  exact h x

private lemma le_of_eq_five {a₁ a₂ b₁ b₂ d₁ d₂ e₁ e₂ : ℕ} {x₁ x₂ z : ℤ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hx : x₁ = x₂) (hd : d₁ = d₂) (he : e₁ = e₂)
    (h : a₂ * ((3 : ℤ) ^ b₂ * x₂ - (2 : ℤ) ^ d₂ * z).natAbs ≤ e₂) :
    a₁ * ((3 : ℤ) ^ b₁ * x₁ - (2 : ℤ) ^ d₁ * z).natAbs ≤ e₁ := by
  subst ha; subst hb; subst hx; subst hd; subst he; exact h

end PEqualNP.Outside.L_pcx_607_aux

namespace PEqualNP.Outside.L_pcx_607_aux

private theorem error_bound : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t d : ℕ) (H : Fin t → Finset (Fin 3 × Fin 3))
  (vote : (Fin t → Bool) → Bool),
  let E := Fin t × (Fin 3 × Fin 3)
  let S := Fin t → Equiv.Perm (Fin 3)
  let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
  let oddSign := fun (σ : Equiv.Perm (Fin 3)) => decide ((Equiv.Perm.sign σ : ℤ) = -1)
  let count := fun (i : Fin t) (b : Bool) =>
    ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSign σ = b)).card
  let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
  let copies := ∏ i ∈ (Finset.univ : Finset (Fin t)) \ full, min (count i false) (count i true)
  let alt := ∑ s ∈ (Finset.univ : Finset (Fin t → Bool)).filter (fun s => vote s = true),
    (-1 : ℤ) ^ ((Finset.univ : Finset (Fin t)).filter (fun i => s i = true)).card
  let read := fun (M : Finset E) (π : S) =>
    decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
  let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
    a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  ∀ (ask : (i : Fin d) → (Fin i.val → Bool) → Finset E) (out : (Fin d → Bool) → Bool),
    let errors := ((Finset.univ : Finset S).filter (fun π =>
      (∀ i, legal i (π i)) ∧ ∃ a : Fin d → Bool,
        (∀ i, a i = read (ask i (past a i)) π) ∧ out a ≠ vote (fun i => oddSign (π i)))).card
    ∃ z : ℤ, copies * ((3 : ℤ)^full.card * alt - (2 : ℤ)^(t + full.card - d) * z).natAbs ≤ errors) := by
  dsimp only
  intro t d H vote ask out
  obtain ⟨z, hz⟩ := PEqualNP.Outside.L_pcx_607_aux.main_proof t d H vote ask out
  dsimp only at hz
  refine ⟨z, ?_⟩
  have hfull :
      @Finset.filter (Fin t) (fun i => H i = Finset.univ) (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ) :=
    PEqualNP.Outside.L_pcx_607_aux.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  refine PEqualNP.Outside.L_pcx_607_aux.le_of_eq_five ?_ ?_ ?_ ?_ ?_ hz
  · refine Finset.prod_congr (by ext i; simp [Finset.mem_sdiff, hfull]) fun i _ => ?_
    congr 1
    · exact PEqualNP.Outside.L_pcx_607_aux.card_filter_univ_eq _ _ _ _ _ _ (fun σ =>
        and_congr Iff.rfl (congrArg (· = false) (PEqualNP.Outside.L_pcx_607_aux.oddSignStd_eq σ _ _)).to_iff)
    · exact PEqualNP.Outside.L_pcx_607_aux.card_filter_univ_eq _ _ _ _ _ _ (fun σ =>
        and_congr Iff.rfl (congrArg (· = true) (PEqualNP.Outside.L_pcx_607_aux.oddSignStd_eq σ _ _)).to_iff)
  · exact congrArg Finset.card hfull
  · refine Finset.sum_congr
      (PEqualNP.Outside.L_pcx_607_aux.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)) fun s _ => ?_
    congr 1
    exact PEqualNP.Outside.L_pcx_607_aux.card_filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  · rw [congrArg Finset.card hfull]
  · refine PEqualNP.Outside.L_pcx_607_aux.card_filter_univ_eq _ _ _ _ _ _ fun π => ?_
    refine and_congr_right fun _ => exists_congr fun a => and_congr ?_ ?_
    · exact forall_congr' fun i =>
        PEqualNP.Outside.L_pcx_607_aux.eq_iff_of_eq (a i) _ _
          (PEqualNP.Outside.L_pcx_607_aux.readStd_eq
            (ask i (fun j => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π _ _ _ _)
    · exact PEqualNP.Outside.L_pcx_607_aux.ne_iff_of_eq (out a) _ _
        (congrArg vote (funext fun i => PEqualNP.Outside.L_pcx_607_aux.oddSignStd_eq (π i) _ _))

end PEqualNP.Outside.L_pcx_607_aux

namespace PEqualNP.Outside.L_pcx_607_aux


private def wt {n : ℕ} (s : Fin n → Bool) := (Finset.univ.filter (fun i => s i = true)).card

private lemma wt_cons {n : ℕ} (b : Bool) (s : Fin n → Bool) :
    wt (Fin.cons b s) = (if b then 1 else 0) + wt s := by
  simp only [wt, Finset.card_filter, Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ]

private lemma weight_card (n k : ℕ) :
    (Finset.univ.filter (fun s : Fin n → Bool => wt s = k)).card = n.choose k := by
  classical
  trans ((Finset.univ : Finset (Fin n)).powersetCard k).card
  swap
  · simp [Finset.card_powersetCard]
  apply Finset.card_bij (fun s _ => Finset.univ.filter (fun i => s i = true))
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
  · intro s hs r hr he
    funext i
    have h := Finset.ext_iff.mp he i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    cases h₁ : s i <;> cases h₂ : r i <;> simp_all
  · intro u hu
    refine ⟨fun i => decide (i ∈ u), ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [wt] using (Finset.mem_powersetCard.mp hu).2
    · ext i; simp

private lemma alt_formula (n k : ℕ) :
    (∑ s : Fin (n+1) → Bool, if k < wt s then (-1 : ℤ)^(wt s) else 0) =
      (-1 : ℤ)^(k+1) * n.choose k := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib]
  trans ∑ s : Fin n → Bool, if wt s = k then (-1 : ℤ)^(k+1) else 0
  · apply Finset.sum_congr rfl
    intro s _
    change (if k < wt (Fin.cons true s) then (-1 : ℤ)^wt (Fin.cons true s) else 0) +
      (if k < wt (Fin.cons false s) then (-1 : ℤ)^wt (Fin.cons false s) else 0) = _
    simp only [wt_cons, ↓reduceIte, Bool.false_eq_true, zero_add]
    by_cases h : wt s = k
    · simp [h, Nat.add_comm]
    · by_cases hl : k < wt s
      · simp [h, hl, hl.le, Nat.add_comm 1 (wt s), pow_succ]
      · simp [h, hl, show ¬ k < 1 + wt s by omega]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, weight_card, mul_comm]

private def digit (n : ℕ) := (Nat.digits 2 n).sum
private lemma digit_step {n : ℕ} (hn : 0 < n) : digit n = n % 2 + digit (n/2) := by
  simp [digit, Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 2) hn]
private lemma digit_twice (n : ℕ) : digit (2*n) = digit n := by
  cases n with
  | zero => rfl
  | succ n => rw [digit_step (by omega)]; simp

private lemma central_val (k : ℕ) : ((2*k).choose k).factorization 2 = digit k := by
  have h := sub_one_mul_multiplicity_choose_eq_sub_sum_digits' (p := 2) (n := k) (k := k)
  rw [Nat.factorization_def _ Nat.prime_two]
  change (2-1) * _ = digit k + digit k - digit (k+k) at h
  rw [← two_mul, digit_twice] at h
  simpa using h

private lemma val_half (n : ℕ) :
    (n.choose ((n+1)/2)).factorization 2 + 1 = digit (n+1) := by
  let k := n/2
  have hk : k = n/2 := rfl
  rcases Nat.mod_two_eq_zero_or_one n with he | ho
  · have hn : n = 2*k := by omega
    have hf : (n+1)/2 = k := by omega
    rw [hf, hn, central_val, digit_step (n := 2*k+1) (by omega)]
    rw [show (2*k+1)/2 = k by omega]; simp [Nat.add_comm]
  · have hn : n = 2*k+1 := by omega
    have hf : (n+1)/2 = k+1 := by omega
    have hC : (2*(k+1)).choose (k+1) = 2 * n.choose (k+1) := by
      rw [show 2*(k+1) = n+1 by omega, Nat.choose_succ_succ, hn, Nat.choose_symm_half]
      omega
    have h0 : n.choose (k+1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
    have h := central_val (k+1)
    rw [hC, Nat.factorization_mul (by decide) h0, Finsupp.add_apply, Nat.prime_two.factorization_self] at h
    rw [hf, show n+1 = 2*(k+1) by omega, digit_twice]
    omega

private lemma half_iff (n a : ℕ) : n/2 < a ↔ n < 2*a := by omega

private lemma finish_depth (n d q : ℕ) (hnat : 2^(n+1+q-d) ∣ 3^q * n.choose ((n+1)/2)) :
    q + (n+1 - (Nat.digits 2 (n+1)).sum) + 1 ≤ d := by
  let k := (n+1)/2
  have hk : k ≤ n := by dsimp [k]; omega
  have hc0 := (Nat.choose_pos hk).ne'
  have he := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by positivity) hc0)).mp hnat
  rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.factorization_pow] at he
  have h3 : (3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  change n+1+q-d ≤ q * (3 : ℕ).factorization 2 + (n.choose k).factorization 2 at he
  rw [h3, Nat.mul_zero, Nat.zero_add] at he
  have hd := val_half n
  have hdle := Nat.digit_sum_le 2 (n+1)
  change _ + 1 = (Nat.digits 2 (n+1)).sum at hd
  dsimp [k] at he
  omega



private def Solve {X Q : Type} (rd : Q → X → Bool) (ok : ℕ → Q → Prop) (target : X → Bool) :
    ℕ → (X → Prop) → Prop
  | 0, P => ∃ b, ∀ x, P x → target x = b
  | n+1, P => ∃ m, ok (n+1) m ∧ ∀ b, Solve rd ok target n (fun x => P x ∧ rd m x = b)

private lemma compileTree {X Q : Type} {rd : Q → X → Bool} {ok : ℕ → Q → Prop}
    {target : X → Bool} {n : ℕ} {P : X → Prop} (h : Solve rd ok target n P) :
    ∃ (ask : (i : Fin n) → (Fin i.val → Bool) → Q) (out : (Fin n → Bool) → Bool),
      (∀ i a, ok (n-i.val) (ask i a)) ∧
      ∀ x a, P x → (∀ i, a i = rd (ask i (fun j => a ⟨j.val, by omega⟩)) x) → out a = target x := by
  classical
  induction n generalizing P with
  | zero =>
    obtain ⟨b,hb⟩ := h
    exact ⟨fun i => i.elim0, fun _ => b, fun i => i.elim0, fun x _ hx _ => (hb x hx).symm⟩
  | succ n ih =>
    obtain ⟨m,hm,hnext⟩ := h
    choose ask out hv hc using fun b => ih (hnext b)
    let qa : (i : Fin (n+1)) → (Fin i.val → Bool) → Q :=
      Fin.cases (fun _ => m) (fun i a => ask (a ⟨0, Nat.zero_lt_succ _⟩) i (fun j => a j.succ))
    refine ⟨qa, fun a => out (a 0) (fun i => a i.succ), ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j => ?_) i
      · intro a; exact hm
      · intro a; change ok (n+1-(j.val+1)) _; rw [Nat.add_sub_add_right]; exact hv (a ⟨0, Nat.zero_lt_succ _⟩) j (fun k => a k.succ)
    · intro x a hx ha
      apply hc (a 0) x (fun i => a i.succ) ⟨hx, (ha 0).symm⟩
      intro i
      exact ha i.succ

private lemma idle {X Q : Type} {rd : Q → X → Bool} {ok : ℕ → Q → Prop} {target : X → Bool}
    (m : Q) (n : ℕ) {P : X → Prop} (h : ∀ j, j ≤ n → ok j m) (b : Bool) (hb : ∀ x, P x → target x = b) :
    Solve rd ok target n P := by
  induction n generalizing P with
  | zero => exact ⟨b,hb⟩
  | succ n ih =>
    exact ⟨m,h _ (by omega),fun _ => ih (fun j hj => h j (by omega)) (fun x hx => hb x hx.1)⟩

private def sc {X I : Type} (v : I → X → Bool) (L : List I) (x : X) : ℤ :=
  (L.map (fun i => if v i x then (1 : ℤ) else -1)).sum
private def orient {X I : Type} (v : I → X → Bool) (o : Option I) (x : X) : Bool :=
  o.elim false (fun i => v i x)
private def excess {X I : Type} (v : I → X → Bool) (o : Option I) (x : X) : ℤ :=
  o.elim 0 (fun i => if v i x then 1 else -1)

private lemma roundPairs {X Q I : Type} (rd : Q → X → Bool) (ok : ℕ → Q → Prop)
    (target : X → Bool) (v : I → X → Bool) (L : List I) (n : ℕ) (P : X → Prop)
    (hr : L.length / 2 ≤ n)
    (pair : ∀ i j, ∃ m, (∀ a, a ≤ n → ok a m) ∧ ∀ x, P x → rd m x = decide (v i x ≠ v j x))
    (next : ∀ (R : List I) (o : Option I) (P' : X → Prop), R.length ≤ L.length/2 →
      (∀ x, P' x → P x ∧ sc v L x = 2 * sc v R x + excess v o x) →
      Solve rd ok target (n-L.length/2) P') :
    Solve rd ok target n P := by
  induction L using List.twoStepInduction generalizing n P with
  | nil => simpa using next [] none P (by simp) (fun x hx => ⟨hx,by simp [sc,excess]⟩)
  | singleton i => simpa using next [] (some i) P (by simp) (fun x hx => ⟨hx,by simp [sc,excess]⟩)
  | cons_cons i j L ih =>
    cases n with
    | zero => simp at hr
    | succ n =>
      obtain ⟨m,hm,hmx⟩ := pair i j
      refine ⟨m,hm _ le_rfl,?_⟩
      intro b
      apply ih n (fun x => P x ∧ rd m x = b) (by simp at hr; omega)
      · intro i' j'
        obtain ⟨m',hm',hv⟩ := pair i' j'
        exact ⟨m',fun a ha => hm' a (by omega), fun x hx => hv x hx.1⟩
      · intro R o P' hlen he
        have hd : n - L.length/2 = n+1 - (i::j::L).length/2 := by simp; omega
        rw [hd]
        apply next (if b then R else i::R) o P' (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega)
        intro x hx
        obtain ⟨⟨hP,heq⟩,hs⟩ := he x hx
        refine ⟨hP, ?_⟩
        have hb := (hmx x hP).symm.trans heq
        cases b <;> cases h₁ : v i x <;> cases h₂ : v j x <;>
          simp [h₁,h₂] at hb <;> simp [sc,h₁,h₂] at hs ⊢ <;> omega

private def cost (n : ℕ) := n - (Nat.digits 2 n).sum

private lemma cost_mono : Monotone cost := by
  intro a b h
  have hf (i : ℕ) : i.factorial.factorization 2 = cost i := by
    simpa [cost] using Nat.sub_one_mul_factorization_factorial (n := i) Nat.prime_two
  rw [← hf, ← hf]
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
    (Nat.factorial_dvd_factorial h) 2

private lemma cost_step {m : ℕ} (hm : 0 < m) : cost m = m/2 + cost (m/2) := by
  have h := digit_step hm
  have hle := Nat.digit_sum_le 2 (m/2)
  dsimp [digit] at h
  dsimp [cost]
  omega

private def winning (z : ℤ) (tie : Bool) : Bool := if z = 0 then tie else decide (0 < z)

private lemma reduce_score {X I : Type} (v : I → X → Bool) (o f : Option I) (x : X) (z : ℤ) :
    winning (2*z + excess v o x) (orient v f x) = winning z (orient v (o.or f) x) := by
  cases o with
  | none =>
    simp only [excess, Option.elim, add_zero, Option.or, winning]
    split_ifs <;> first | rfl | (apply decide_eq_decide.mpr; omega) | omega
  | some i =>
    by_cases he : z = 0
    · subst z; cases h : v i x <;> simp [excess,orient,winning,h,Option.or]
    · cases h : v i x
      · change winning (2*z + (if v i x then 1 else -1)) _ = winning z _
        rw [h]
        simp only [Bool.false_eq_true, ↓reduceIte, winning, ite_eq_right he, ite_eq_right (show 2*z + -1 ≠ 0 by omega)]
        apply decide_eq_decide.mpr; omega
      · change winning (2*z + (if v i x then 1 else -1)) _ = winning z _
        rw [h]
        simp only [↓reduceIte, winning, ite_eq_right he, ite_eq_right (show 2*z + 1 ≠ 0 by omega)]
        apply decide_eq_decide.mpr; omega

private lemma majority_tree {X Q I : Type} (rd : Q → X → Bool) (ok : ℕ → Q → Prop)
    (target : X → Bool) (v : I → X → Bool) (L : List I) (f : Option I)
    (n : ℕ) (P : X → Prop) (depth : cost L.length + 1 ≤ n)
    (empty : ∃ m, ∀ a, a ≤ n → ok a m)
    (single : ∀ i, ∃ m, (∀ a, a ≤ n → ok a m) ∧ ∀ x, P x → rd m x = v i x)
    (pair : ∀ i j, ∃ m, (∀ a, a ≤ n → ok a m) ∧ ∀ x, P x → rd m x = decide (v i x ≠ v j x))
    (spec : ∀ x, P x → target x = winning (sc v L x) (orient v f x)) :
    Solve rd ok target n P := by
  by_cases hl : L.length = 0
  · have hL := List.length_eq_zero_iff.mp hl
    subst L
    obtain ⟨pad,hpad⟩ := empty
    cases f with
    | none =>
      exact idle pad n hpad false (fun x hx => by simpa [winning,sc,orient] using spec x hx)
    | some i =>
      cases n with
      | zero => omega
      | succ n =>
        obtain ⟨m,hm,hv⟩ := single i
        refine ⟨m,hm _ le_rfl,fun b => idle pad n (fun a ha => hpad a (by omega)) b ?_⟩
        intro x hx
        have hs := spec x hx.1
        have hq := hv x hx.1
        simpa [winning,sc,orient,← hq,hx.2] using hs
  · have hp : 0 < L.length := Nat.pos_of_ne_zero hl
    have hstep := cost_step hp
    apply roundPairs rd ok target v L n P (by omega) pair
    intro R o P' hlen he
    have hcost := cost_mono hlen
    have hsub : n-L.length/2 ≤ n := Nat.sub_le _ _
    apply majority_tree rd ok target v R (o.or f) (n-L.length/2) P' (by omega)
    · obtain ⟨pad,hpad⟩ := empty
      exact ⟨pad,fun a ha => hpad a (ha.trans hsub)⟩
    · intro i
      obtain ⟨m,hm,hv⟩ := single i
      exact ⟨m,fun a ha => hm a (ha.trans hsub),fun x hx => hv x (he x hx).1⟩
    · intro i j
      obtain ⟨m,hm,hv⟩ := pair i j
      exact ⟨m,fun a ha => hm a (ha.trans hsub),fun x hx => hv x (he x hx).1⟩
    · intro x hx
      rw [spec x (he x hx).1, (he x hx).2, reduce_score]
termination_by L.length
decreasing_by omega

private lemma withPrefix {X Q : Type} (rd : Q → X → Bool) (ok : ℕ → Q → Prop)
    (target : X → Bool) (q n : ℕ) (labels : Fin q → Q) (P : X → Prop)
    (permit : ∀ j, ok (n+q-j.val) (labels j))
    (cont : ∀ a : Fin q → Bool, Solve rd ok target n (fun x => P x ∧ ∀ i, rd (labels i) x = a i)) :
    Solve rd ok target (n+q) P := by
  induction q generalizing P with
  | zero =>
    obtain h := cont (fun i => i.elim0)
    simpa using h
  | succ q ih =>
    refine ⟨labels 0,permit 0,fun b => ?_⟩
    apply ih (fun i => labels i.succ) (fun x => P x ∧ rd (labels 0) x = b)
    · intro j
      simpa [← Nat.add_assoc] using permit j.succ
    · intro a
      have h := cont (Fin.cons b a)
      convert h using 2
      simp only [Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,and_assoc]

private lemma first_score {t : ℕ} (v : Fin t → Bool) :
    winning (sc (fun i (_ : Unit) => v i) (List.ofFn id) ()) false =
      decide (t < 2 * wt v) := by
  have hs : sc (fun i (_ : Unit) => v i) (List.ofFn id) () = 2 * (wt v : ℤ) - t := by
    simp only [sc,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq]
    calc
      _ = ∑ i : Fin t, (2 * (if v i then (1:ℤ) else 0) - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : v i = true <;> simp [h]
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole]; simp [wt]
  rw [hs]
  unfold winning
  split_ifs with he
  · symm; apply decide_eq_false; omega
  · apply decide_eq_decide.mpr; omega

private def mask (r c : Fin 3) : Finset (Fin 3 × Fin 3) :=
  (![![{(0, 1), (2, 0)}, {(0, 0), (1, 1)}, {(0, 0), (2, 2)}],
    ![{(0, 0), (1, 1)}, {(0, 0), (2, 2)}, {(0, 1), (2, 0)}],
    ![{(0, 0), (2, 2)}, {(0, 1), (2, 0)}, {(0, 0), (1, 1)}]] : Fin 3 → Fin 3 → Finset (Fin 3 × Fin 3)) r c

private def localRead (M : Finset (Fin 3 × Fin 3)) (σ : Equiv.Perm (Fin 3)) :=
  decide ((M.filter (fun e => σ e.1 = e.2)).card % 2 = 1)

private lemma mask_even : ∀ r c k : Fin 3, evenPerm k r ≠ c →
    localRead (mask r c) (evenPerm k) = false := by decide
private lemma mask_odd : ∀ r c k : Fin 3, oddPerm k r ≠ c →
    localRead (mask r c) (oddPerm k) = true := by decide

private lemma mask_correct {r c : Fin 3} (σ : Equiv.Perm (Fin 3)) (h : σ r ≠ c) :
    localRead (mask r c) σ = decide ((Equiv.Perm.sign σ : ℤ) = -1) := by
  rcases perm3_eq_even_or_odd σ with ⟨k,rfl⟩ | ⟨k,rfl⟩
  · rw [mask_even r c k h, evenPerm_sign]; decide
  · rw [mask_odd r c k h, oddPerm_sign]; decide
private abbrev Cell := Fin 3 × Fin 3
private abbrev Boards (t : ℕ) := Fin t → Equiv.Perm (Fin 3)
private abbrev Query (t : ℕ) := Finset (Fin t × Cell)
private def rdB {t : ℕ} (M : Query t) (x : Boards t) :=
  decide ((M.filter (fun e => x e.1 e.2.1 = e.2.2)).card % 2 = 1)
private def tag {t : ℕ} (i : Fin t) (M : Finset Cell) : Query t :=
  M.map ⟨Prod.mk i,fun _ _ h => congrArg Prod.snd h⟩
private lemma tag_fst {t : ℕ} {i : Fin t} {M : Finset Cell} {e : Fin t × Cell}
    (h : e ∈ tag i M) : e.1 = i := by
  obtain ⟨c,_,rfl⟩ := Finset.mem_map.mp h
  rfl
private lemma tag_read {t : ℕ} (i : Fin t) (M : Finset Cell) (x : Boards t) :
    rdB (tag i M) x = localRead M (x i) := by
  simp [tag,rdB,localRead,Finset.filter_map]; rfl
private lemma tag_small {t : ℕ} (i : Fin t) (M : Finset Cell) : ((tag i M).image Prod.fst).card ≤ 2 := by
  have h : (tag i M).image Prod.fst ⊆ {i} := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hj
    simpa using tag_fst he
  exact (Finset.card_le_card h).trans (by simp)
private lemma tag_pair_small {t : ℕ} (i j : Fin t) (M N : Finset Cell) :
    (((tag i M ∪ tag j N).image Prod.fst).card) ≤ 2 := by
  apply le_trans (Finset.card_le_card (t := {i,j}) _) Finset.card_le_two
  intro k hk
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hk
  rcases Finset.mem_union.mp he with h|h
  · simp [tag_fst h]
  · simp [tag_fst h]
private lemma par_add (a b : ℕ) : decide ((a+b) % 2 = 1) =
    decide (decide (a % 2 = 1) ≠ decide (b % 2 = 1)) := by
  apply decide_eq_decide.mpr
  by_cases ha : a % 2 = 1 <;> by_cases hb : b % 2 = 1 <;> simp [ha,hb] <;> omega
private lemma tag_pair {t : ℕ} {i j : Fin t} (ij : i ≠ j) (M N : Finset Cell) (x : Boards t) :
    rdB (tag i M ∪ tag j N) x = decide (localRead M (x i) ≠ localRead N (x j)) := by
  rw [← tag_read, ← tag_read]
  unfold rdB
  rw [Finset.filter_union,Finset.card_union_of_disjoint,par_add]
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact ij ((tag_fst (Finset.mem_filter.mp he).1).symm.trans (tag_fst (Finset.mem_filter.mp hf).1))
private lemma singleton_read {t : ℕ} (i : Fin t) (x : Boards t) :
    rdB {(i, (0,1))} x = decide (x i 0 = 1) := by
  by_cases h : x i 0 = 1 <;> simp [rdB,Finset.filter_singleton,h]

private lemma upper_std (t d : ℕ) (F : Finset (Fin t)) (P : Boards t → Prop)
    (nonfull : ∀ i ∉ F, ∃ r c : Fin 3, ∀ x, P x → x i r ≠ c)
    (hq : F.card ≤ d) (hd : t = 0 ∨ cost t + 1 ≤ d-F.card) :
    ∃ (order : Fin F.card → Fin t)
      (ask : (i : Fin d) → (Fin i.val → Bool) → Query t) (out : (Fin d → Bool) → Bool),
      Function.Injective order ∧ (∀ i, order i ∈ F) ∧
      (∀ x a, P x → (∀ i, a i = rdB (ask i (fun j => a ⟨j.val,by omega⟩)) x) →
        out a = decide (t < 2 * wt (fun i => oddSignStd (x i)))) ∧
      (∀ (i : Fin d) (h : i.val < F.card) a, ask i a = {(order ⟨i.val,h⟩,(0,1))}) ∧
      (∀ i : Fin d, F.card ≤ i.val → ∀ a, ((ask i a).image Prod.fst).card ≤ 2) := by
  classical
  let order : Fin F.card → Fin t := fun i => (F.equivFin.symm i).val
  let labels (j : Fin F.card) : Query t := {(order j,(0,1))}
  let ok (r : ℕ) (m : Query t) : Prop :=
    (∀ h : d-r < F.card, m = labels ⟨d-r,h⟩) ∧ (F.card ≤ d-r → (m.image Prod.fst).card ≤ 2)
  let v (i : Fin t) (x : Boards t) : Bool := oddSignStd (x i)
  let target (x : Boards t) : Bool := decide (t < 2 * wt (fun i => v i x))
  have htree : Solve rdB ok target d P := by
    let n := d - F.card
    have hd' : n + F.card = d := Nat.sub_add_cancel hq
    rw [← hd']
    apply withPrefix rdB ok target F.card n labels P
    · intro j
      have he : d - (n+F.card-j.val) = j.val := by omega
      unfold ok
      constructor
      · intro h; congr 2; exact Fin.ext he.symm
      · omega
    · intro a
      let P' (x : Boards t) : Prop := P x ∧ ∀ j, rdB (labels j) x = a j
      have small {m : Query t} (hm : (m.image Prod.fst).card ≤ 2) :
          ∀ j, j ≤ n → ok j m := by
        intro j hj; constructor
        · intro h; omega
        · exact fun _ => hm
      rcases hd with hzero | hsize
      · subst t
        apply idle (∅ : Query 0) n (small (by simp)) false
        intro x _
        simp [target,wt]
      · have miss (i : Fin t) : ∃ r c : Fin 3, ∀ x, P' x → x i r ≠ c := by
          by_cases hi : i ∈ F
          · let j := F.equivFin ⟨i,hi⟩
            have he : order j = i := congrArg Subtype.val (F.equivFin.symm_apply_apply ⟨i,hi⟩)
            cases hb : a j with
            | false =>
              refine ⟨0,1,?_⟩
              intro x hx
              have hr := hx.2 j
              rw [show labels j = {(i,(0,1))} by simp [labels,he],singleton_read,hb] at hr
              exact of_decide_eq_false hr
            | true =>
              refine ⟨0,0,?_⟩
              intro x hx
              have hr := hx.2 j
              rw [show labels j = {(i,(0,1))} by simp [labels,he],singleton_read,hb] at hr
              rw [of_decide_eq_true hr]; decide
          · obtain ⟨r,c,h⟩ := nonfull i hi
            exact ⟨r,c,fun x hx => h x hx.1⟩
        choose r c miss' using miss
        let M (i : Fin t) := mask (r i) (c i)
        have hM (i) (x) (hx : P' x) : localRead (M i) (x i) = v i x :=
          mask_correct (x i) (miss' i x hx)
        apply majority_tree rdB ok target v (List.ofFn id) none n P'
        · simpa [n] using hsize
        · exact ⟨∅,small (by simp)⟩
        · intro i
          exact ⟨tag i (M i),small (tag_small ..),fun x hx => (tag_read ..).trans (hM i x hx)⟩
        · intro i j
          by_cases ij : i = j
          · subst j
            exact ⟨∅,small (by simp),fun x _ => by simp [rdB]⟩
          · refine ⟨tag i (M i) ∪ tag j (M j),small (tag_pair_small ..),?_⟩
            intro x hx
            rw [tag_pair ij,hM i x hx,hM j x hx]
        · intro x _
          exact (first_score (fun i => v i x)).symm
  obtain ⟨ask,out,hallow,hcorrect⟩ := compileTree htree
  refine ⟨order,ask,out,fun _ _ h => F.equivFin.symm.injective (Subtype.ext h),
    fun i => (F.equivFin.symm i).property,hcorrect,?_,?_⟩
  · intro i h a
    have he : d-(d-i.val) = i.val := by omega
    have hh := (hallow i a).1 (by omega)
    simpa only [he,labels] using hh
  · intro i h a
    exact (hallow i a).2 (by omega)


end PEqualNP.Outside.L_pcx_607_aux

open PEqualNP.Outside.L_pcx_607_aux

theorem PEqualNP.Outside.L_pcx_607 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (t d : ℕ) (H : Fin t → Finset (Fin 3 × Fin 3)),
  let E := Fin t × (Fin 3 × Fin 3)
  let S := Fin t → Equiv.Perm (Fin 3)
  let legal := fun (i : Fin t) (σ : Equiv.Perm (Fin 3)) => ∀ r, (r, σ r) ∈ H i
  let oddSign := fun (σ : Equiv.Perm (Fin 3)) => decide ((Equiv.Perm.sign σ : ℤ) = -1)
  let full := (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ)
  let q := full.card
  let budget := if t = 0 then 0 else q + (t - (Nat.digits 2 t).sum) + 1
  let read := fun (M : Finset E) (π : S) =>
    decide (((M.filter (fun e => π e.1 e.2.1 = e.2.2)).card % 2) = 1)
  let past := fun (a : Fin d → Bool) (i : Fin d) (j : Fin i.val) =>
    a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩
  let works := fun (ask : (i : Fin d) → (Fin i.val → Bool) → Finset E)
    (out : (Fin d → Bool) → Bool) => ∀ (π : S) (a : Fin d → Bool),
    (∀ i, legal i (π i)) → (∀ i, a i = read (ask i (past a i)) π) →
    out a = decide (t < 2 * ((Finset.univ : Finset (Fin t)).filter (fun i => oddSign (π i) = true)).card)
  (∀ i b, ∃ σ, legal i σ ∧ oddSign σ = b) →
    ((∃ ask out, works ask out) → budget ≤ d) ∧
    (budget ≤ d → ∃ (order : Fin q → Fin t), ∃ ask out,
      Function.Injective order ∧ (∀ j, order j ∈ full) ∧ works ask out ∧
      (∀ (i : Fin d) (h : i.val < q) a, ask i a = {(order ⟨i.val, h⟩, (0, 1))}) ∧
      (∀ (i : Fin d), q ≤ i.val → ∀ a, ((ask i a).image Prod.fst).card ≤ 2))) := by
  intro t d H E S legal oddSign full q budget read past works avail
  let _ : ∀ p : Prop, Decidable p := Classical.propDecidable
  constructor
  · rintro ⟨ask, out, hw⟩
    cases t with
    | zero => simp [budget]
    | succ n =>
      let vote (s : Fin (n+1) → Bool) : Bool := decide ((n+1)/2 < wt s)
      obtain ⟨z,hz⟩ := error_bound (n+1) d H vote ask out
      dsimp only at hz
      have hc (i : Fin (n+1)) (b : Bool) :
          0 < ((Finset.univ : Finset (Equiv.Perm (Fin 3))).filter (fun σ => legal i σ ∧ oddSign σ = b)).card := by
        obtain ⟨σ,hl,hs⟩ := avail i b
        exact Finset.card_pos.mpr ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl,hs⟩⟩
      have hv (π : S) : vote (fun i => oddSign (π i)) =
          decide (n+1 < 2 * ((Finset.univ : Finset (Fin (n+1))).filter (fun i => oddSign (π i) = true)).card) := by
        apply decide_eq_decide.mpr
        have h : wt (fun i => oddSign (π i)) = ((Finset.univ : Finset (Fin (n+1))).filter (fun i => oddSign (π i) = true)).card := by
          apply congrArg Finset.card; ext i; simp
        rw [h]; exact half_iff _ _
      have herr : ((Finset.univ : Finset S).filter (fun π =>
        (∀ i, legal i (π i)) ∧ ∃ a : Fin d → Bool,
        (∀ i, a i = read (ask i (past a i)) π) ∧ out a ≠ vote (fun i => oddSign (π i)))).card = 0 := by
        apply Finset.card_eq_zero.mpr
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro π hπ
        rcases (Finset.mem_filter.mp hπ).2 with ⟨hl,a,ha,hbad⟩
        exact hbad ((hw π a hl ha).trans (hv π).symm)
      rw [herr] at hz
      have hprod := Finset.prod_pos (s := (Finset.univ : Finset (Fin (n+1))) \ full)
        (fun i _ => lt_min (hc i false) (hc i true))
      have heq := (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hz)).resolve_left (Nat.ne_of_gt hprod)
      have hzz := Int.natAbs_eq_zero.mp heq
      have hdiv : (2 : ℤ)^(n+1+q-d) ∣ (3 : ℤ)^q *
          (∑ s ∈ (Finset.univ : Finset (Fin (n+1) → Bool)).filter (fun s => vote s = true),
           (-1 : ℤ)^((Finset.univ : Finset (Fin (n+1))).filter (fun i => s i = true)).card) :=
        ⟨z, sub_eq_zero.mp hzz⟩
      let k := (n+1)/2
      have halt : (∑ s ∈ (Finset.univ : Finset (Fin (n+1) → Bool)).filter (fun s => vote s = true),
           (-1 : ℤ)^((Finset.univ : Finset (Fin (n+1))).filter (fun i => s i = true)).card) =
           (-1 : ℤ)^(k+1) * n.choose k := by
        rw [← alt_formula n k, Finset.sum_filter]
        refine Finset.sum_congr (by ext; simp only [Finset.mem_univ]) ?_
        intro s _
        have hwt : ((Finset.univ : Finset (Fin (n+1))).filter (fun i => s i = true)).card = wt s := by
          apply congrArg Finset.card; ext i; simp
        simp [vote,k,hwt]
      rw [halt, ← mul_assoc] at hdiv
      have hnat := Int.natAbs_dvd_natAbs.mpr hdiv
      simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one,
        Int.natAbs_natCast] at hnat
      simp only [budget, Nat.succ_ne_zero, ↓reduceIte]
      exact finish_depth n d q hnat
  · intro hd
    have hq : q ≤ d := by
      by_cases ht : t = 0
      · subst t; simp [q,full]
      · have hb : q + (cost t + 1) ≤ d := by simpa only [budget, ht, ↓reduceIte, Nat.add_assoc, cost] using hd
        exact (Nat.le_add_right q _).trans hb
    have hsize : t = 0 ∨ cost t + 1 ≤ d-q := by
      by_cases ht : t = 0
      · exact Or.inl ht
      · right
        have hb : q + (cost t + 1) ≤ d := by simpa only [budget, ht, ↓reduceIte, Nat.add_assoc, cost] using hd
        exact Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using hb)
    let P (x : Boards t) := ∀ i, legal i (x i)
    have hnf (i : Fin t) (hi : i ∉ full) : ∃ r c : Fin 3, ∀ x, P x → x i r ≠ c := by
      have hneq : H i ≠ Finset.univ := by simpa [full] using hi
      obtain ⟨⟨r,c⟩,hm⟩ := not_forall.mp (fun h => hneq (Finset.eq_univ_of_forall h))
      exact ⟨r,c,fun x hx h => hm (h ▸ hx i r)⟩
    obtain ⟨order,ask,out,hin,hfull,hcorrect,hfirst,hsupport⟩ := upper_std t d full P hnf hq hsize
    refine ⟨order,ask,out,hin,hfull,?_,?_,?_⟩
    · intro x a hx ha
      have hr (M : Query t) : read M x = rdB M x := readStd_eq M x _ _ _ _
      have hu := hcorrect x a hx (fun i => (ha i).trans (hr _))
      rw [hu]
      apply decide_eq_decide.mpr
      have hc : wt (fun i => oddSignStd (x i)) = ((Finset.univ : Finset (Fin t)).filter (fun i => oddSign (x i) = true)).card := by
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter,Finset.mem_univ,true_and]
        rw [show oddSign (x i) = oddSignStd (x i) from oddSignStd_eq _ _ _]
      rw [hc]
    · intro i h a
      exact hfirst i h a
    · intro i h a
      have he : (ask i a).image Prod.fst = @Finset.image _ _ (instDecidableEqFin t) Prod.fst (ask i a) := by ext; simp
      rw [he]
      exact hsupport i h a
