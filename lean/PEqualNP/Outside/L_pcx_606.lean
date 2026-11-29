import PEqualNP.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_pcx_606_aux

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

end PEqualNP.Outside.L_pcx_606_aux

theorem PEqualNP.Outside.L_pcx_606 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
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
  obtain ⟨z, hz⟩ := PEqualNP.Outside.L_pcx_606_aux.main_proof t d H vote ask out
  dsimp only at hz
  refine ⟨z, ?_⟩
  have hfull :
      @Finset.filter (Fin t) (fun i => H i = Finset.univ) (fun _ => Classical.propDecidable _) Finset.univ =
      (Finset.univ : Finset (Fin t)).filter (fun i => H i = Finset.univ) :=
    PEqualNP.Outside.L_pcx_606_aux.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  refine PEqualNP.Outside.L_pcx_606_aux.le_of_eq_five ?_ ?_ ?_ ?_ ?_ hz
  · refine Finset.prod_congr (by ext i; simp [Finset.mem_sdiff, hfull]) fun i _ => ?_
    congr 1
    · exact PEqualNP.Outside.L_pcx_606_aux.card_filter_univ_eq _ _ _ _ _ _ (fun σ =>
        and_congr Iff.rfl (congrArg (· = false) (PEqualNP.Outside.L_pcx_606_aux.oddSignStd_eq σ _ _)).to_iff)
    · exact PEqualNP.Outside.L_pcx_606_aux.card_filter_univ_eq _ _ _ _ _ _ (fun σ =>
        and_congr Iff.rfl (congrArg (· = true) (PEqualNP.Outside.L_pcx_606_aux.oddSignStd_eq σ _ _)).to_iff)
  · exact congrArg Finset.card hfull
  · refine Finset.sum_congr
      (PEqualNP.Outside.L_pcx_606_aux.filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)) fun s _ => ?_
    congr 1
    exact PEqualNP.Outside.L_pcx_606_aux.card_filter_univ_eq _ _ _ _ _ _ (fun _ => Iff.rfl)
  · rw [congrArg Finset.card hfull]
  · refine PEqualNP.Outside.L_pcx_606_aux.card_filter_univ_eq _ _ _ _ _ _ fun π => ?_
    refine and_congr_right fun _ => exists_congr fun a => and_congr ?_ ?_
    · exact forall_congr' fun i =>
        PEqualNP.Outside.L_pcx_606_aux.eq_iff_of_eq (a i) _ _
          (PEqualNP.Outside.L_pcx_606_aux.readStd_eq
            (ask i (fun j => a ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) π _ _ _ _)
    · exact PEqualNP.Outside.L_pcx_606_aux.ne_iff_of_eq (out a) _ _
        (congrArg vote (funext fun i => PEqualNP.Outside.L_pcx_606_aux.oddSignStd_eq (π i) _ _))
