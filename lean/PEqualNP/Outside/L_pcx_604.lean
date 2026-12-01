import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_604_aux

open Finset

variable {n : ℕ}

noncomputable def x (e : Fin n × Fin n) (π : Equiv.Perm (Fin n)) : ℤ := if π e.1 = e.2 then 1 else 0

noncomputable def xs (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  if ∀ e ∈ A, π e.1 = e.2 then 1 else 0

noncomputable def chi (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ℤ :=
  ∏ e ∈ A, (1 - 2 * x e π)

noncomputable def rd (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : Bool :=
  decide (((A.filter (fun e => π e.1 = e.2)).card % 2) = 1)

noncomputable def ind (A : Finset (Fin n × Fin n)) (b : Bool) (π : Equiv.Perm (Fin n)) : ℤ :=
  if rd A π = b then 1 else 0

lemma prod_x (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) : ∏ e ∈ A, x e π = xs A π := by
  unfold xs
  split_ifs with h
  · exact Finset.prod_eq_one (fun e he => by simp [x, h e he])
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    exact Finset.prod_eq_zero he (by simp [x, hne])

lemma xs_mul (A B : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    xs A π * xs B π = xs (A ∪ B) π := by
  unfold xs
  by_cases hA : ∀ e ∈ A, π e.1 = e.2 <;> by_cases hB : ∀ e ∈ B, π e.1 = e.2
  · have : ∀ e ∈ A ∪ B, π e.1 = e.2 := by
      intro e he; rcases Finset.mem_union.mp he with h | h
      · exact hA e h
      · exact hB e h
    rw [if_pos hA, if_pos hB, if_pos this]; norm_num
  · have : ¬ ∀ e ∈ A ∪ B, π e.1 = e.2 := fun h => hB (fun e he => h e (Finset.mem_union_right _ he))
    rw [if_pos hA, if_neg hB, if_neg this]; norm_num
  · have : ¬ ∀ e ∈ A ∪ B, π e.1 = e.2 := fun h => hA (fun e he => h e (Finset.mem_union_left _ he))
    rw [if_neg hA, if_pos hB, if_neg this]; norm_num
  · have : ¬ ∀ e ∈ A ∪ B, π e.1 = e.2 := fun h => hA (fun e he => h e (Finset.mem_union_left _ he))
    rw [if_neg hA, if_neg hB, if_neg this]; norm_num

lemma xs_empty (π : Equiv.Perm (Fin n)) : xs ∅ π = 1 := by simp [xs]

lemma neg_one_pow_ite (k : ℕ) : (-1 : ℤ) ^ k = if k % 2 = 1 then -1 else 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [if_neg (by omega)]; exact Even.neg_one_pow (Nat.even_iff.mpr h)
  · rw [if_pos h]; exact Odd.neg_one_pow (Nat.odd_iff.mpr h)

lemma chi_eq (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    chi A π = if rd A π then -1 else 1 := by
  have h1 : chi A π = ∏ e ∈ A, (if π e.1 = e.2 then (-1 : ℤ) else 1) := by
    unfold chi; refine Finset.prod_congr rfl (fun e _ => ?_); unfold x; split_ifs <;> norm_num
  rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, neg_one_pow_ite]
  unfold rd
  simp only [decide_eq_true_eq]

lemma chi_expand (A : Finset (Fin n × Fin n)) (π : Equiv.Perm (Fin n)) :
    chi A π = ∑ S ∈ A.powerset, (-2 : ℤ) ^ S.card * xs S π := by
  unfold chi
  have : ∀ e ∈ A, (1 - 2 * x e π) = (-2 * x e π) + 1 := fun e _ => by ring
  rw [Finset.prod_congr rfl this, Finset.prod_add]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, prod_x]

noncomputable def W (H : Finset (Fin n × Fin n)) (f : Equiv.Perm (Fin n) → ℤ) : ℤ :=
  ∑ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H),
    (Equiv.Perm.sign π : ℤ) * f π

noncomputable def T (H P : Finset (Fin n × Fin n)) : ℤ :=
  ∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H)).filter
    (fun π => ∀ e ∈ P, π e.1 = e.2), (Equiv.Perm.sign π : ℤ)

lemma W_xs (H P : Finset (Fin n × Fin n)) : W H (xs P) = T H P := by
  unfold W T
  conv_rhs => rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  unfold xs
  split_ifs <;> simp

lemma ind_expand (A : Finset (Fin n × Fin n)) (b : Bool) (π : Equiv.Perm (Fin n)) :
    ind A b π = (if b then 0 else 1) + (if b then -1 else 1) *
      ∑ S ∈ A.powerset.erase ∅, (-1 : ℤ) ^ S.card * 2 ^ (S.card - 1) * xs S π := by
  have h2 : 2 * ind A b π = 1 + (if b then -1 else 1) * chi A π := by
    rw [chi_eq]; unfold ind
    cases b <;> cases h : rd A π <;> simp
  have hc : chi A π = 1 + ∑ S ∈ A.powerset.erase ∅, (-2 : ℤ) ^ S.card * xs S π := by
    rw [chi_expand, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset A)]
    simp [xs_empty]
  have hk : ∀ S ∈ A.powerset.erase ∅, (-2 : ℤ) ^ S.card * xs S π =
      2 * ((-1 : ℤ) ^ S.card * 2 ^ (S.card - 1) * xs S π) := by
    intro S hS
    have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    have h0 : S.card ≠ 0 := fun h => hne (Finset.card_eq_zero.mp h)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [hk, Nat.succ_sub_one, neg_pow, pow_succ (2 : ℤ)]
    ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
  rw [h2, hc, Finset.sum_congr rfl hk, ← Finset.mul_sum]
  cases b <;> simp <;> ring

lemma T_zero (H P : Finset (Fin n × Fin n))
    (h : ¬ (P ⊆ H ∧ ∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f)) : T H P = 0 := by
  unfold T
  apply Finset.sum_eq_zero
  intro π hπ
  exfalso
  apply h
  obtain ⟨hb', hp⟩ := Finset.mem_filter.mp hπ
  have hb := (Finset.mem_filter.mp hb').2
  constructor
  · intro e he
    have h1 := hb e.1
    rw [hp e he] at h1
    exact h1
  · intro e he f hf hor
    rcases hor with h1 | h1
    · exact Prod.ext h1 (by rw [← hp e he, ← hp f hf, h1])
    · have : π e.1 = π f.1 := by rw [hp e he, hp f hf, h1]
      exact Prod.ext (π.injective this) h1

lemma lhs_eq {d : ℕ} (H : Finset (Fin n × Fin n)) (M : Fin d → Finset (Fin n × Fin n)) (b : Fin d → Bool)
    (Z : Finset (Fin n × Fin n)) :
    ∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H)).filter
        (fun π => ∀ i, rd (M i) π = b i),
      (if rd Z π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ)) =
    W H (fun π => chi Z π * ∏ i, ind (M i) (b i) π) := by
  unfold W
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun π _ => ?_)
  dsimp only
  have hp : ∏ i, ind (M i) (b i) π = if ∀ i, rd (M i) π = b i then 1 else 0 := by
    unfold ind
    rw [Finset.prod_boole]
    simp
  rw [hp, chi_eq]
  by_cases h : ∀ i, rd (M i) π = b i
  · rw [if_pos h, if_pos h]
    cases rd Z π <;> simp
  · rw [if_neg h, if_neg h]
    simp

lemma core {d : ℕ} (H : Finset (Fin n × Fin n)) (m : ℤ) (M : Fin d → Finset (Fin n × Fin n)) (b : Fin d → Bool)
    (Z : Finset (Fin n × Fin n)) :
    ∀ (J : Finset (Fin d)) (Q : Finset (Fin n × Fin n)) (c : ℤ),
      (∀ P : Finset (Fin n × Fin n), m ∣ c * 2 ^ (P.card - (J.card + Q.card)) * T H P) →
      m ∣ c * W H (fun π => xs Q π * chi Z π * ∏ i ∈ J, ind (M i) (b i) π) := by
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro Q c hyp
    have hW : W H (fun π => xs Q π * chi Z π * ∏ i ∈ (∅ : Finset (Fin d)), ind (M i) (b i) π) =
        ∑ S ∈ Z.powerset, (-2 : ℤ) ^ S.card * T H (Q ∪ S) := by
      simp only [Finset.prod_empty, mul_one]
      unfold W
      simp_rw [chi_expand, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [← W_xs]
      unfold W
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [← xs_mul]
      ring
    rw [hW, Finset.mul_sum]
    apply Finset.dvd_sum
    intro S _
    have h1 := hyp (Q ∪ S)
    simp only [Finset.card_empty, zero_add] at h1
    have hle : (Q ∪ S).card - Q.card ≤ S.card := by
      have := Finset.card_union_le Q S
      omega
    obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℤ) hle
    have : c * ((-2 : ℤ) ^ S.card * T H (Q ∪ S)) =
        (c * 2 ^ ((Q ∪ S).card - Q.card) * T H (Q ∪ S)) * ((-1) ^ S.card * r) := by
      rw [neg_pow, hr]; ring
    rw [this]
    exact Dvd.dvd.mul_right h1 _
  | insert a J ha ih =>
    intro Q c hyp
    rw [Finset.card_insert_of_notMem ha] at hyp
    set G : Finset (Fin n × Fin n) → ℤ :=
      fun Q' => W H (fun π => xs Q' π * chi Z π * ∏ i ∈ J, ind (M i) (b i) π) with hG
    have hsplit : W H (fun π => xs Q π * chi Z π * ∏ i ∈ insert a J, ind (M i) (b i) π) =
        (if b a then 0 else 1) * G Q + (if b a then -1 else 1) *
          ∑ S ∈ (M a).powerset.erase ∅, (-1 : ℤ) ^ S.card * 2 ^ (S.card - 1) * G (Q ∪ S) := by
      simp only [hG]
      unfold W
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun π _ => ?_)
      rw [Finset.prod_insert ha, ind_expand]
      simp only [add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, ← xs_mul]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun S _ => by ring)
    rw [hsplit, mul_add]
    apply dvd_add
    · have hQ := ih Q c (fun P => by
        have h := hyp P
        have hle : P.card - (J.card + 1 + Q.card) ≤ P.card - (J.card + Q.card) := by omega
        obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℤ) hle
        rw [hr]
        have : c * (2 ^ (P.card - (J.card + 1 + Q.card)) * r) * T H P =
            c * 2 ^ (P.card - (J.card + 1 + Q.card)) * T H P * r := by ring
        rw [this]
        exact Dvd.dvd.mul_right h r)
      have : c * ((if b a then 0 else 1) * G Q) = c * G Q * (if b a then 0 else 1) := by ring
      rw [this]
      exact Dvd.dvd.mul_right hQ _
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.dvd_sum
      intro S hS
      have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hS1 : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hu := Finset.card_union_le Q S
      have hQS := ih (Q ∪ S) (c * 2 ^ (S.card - 1)) (fun P => by
        have h := hyp P
        have hle : P.card - (J.card + 1 + Q.card) ≤
            (S.card - 1) + (P.card - (J.card + (Q ∪ S).card)) := by omega
        obtain ⟨r, hr⟩ := pow_dvd_pow (2 : ℤ) hle
        rw [pow_add] at hr
        have : c * 2 ^ (S.card - 1) * 2 ^ (P.card - (J.card + (Q ∪ S).card)) * T H P =
            c * 2 ^ (P.card - (J.card + 1 + Q.card)) * T H P * r := by
          rw [mul_assoc c, hr]; ring
        rw [this]
        exact Dvd.dvd.mul_right h r)
      have : c * ((if b a then -1 else 1) * ((-1 : ℤ) ^ S.card * 2 ^ (S.card - 1) * G (Q ∪ S))) =
          c * 2 ^ (S.card - 1) * G (Q ∪ S) * ((if b a then -1 else 1) * (-1) ^ S.card) := by ring
      rw [this]
      exact Dvd.dvd.mul_right hQS _

theorem main_std (n d : ℕ) (m : ℤ) (H : Finset (Fin n × Fin n)) :
    (∀ (M : Fin d → Finset (Fin n × Fin n)) (b : Fin d → Bool) (Z : Finset (Fin n × Fin n)),
      m ∣ ∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H)).filter
          (fun π => ∀ i, rd (M i) π = b i),
        (if rd Z π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ))) ↔
    ∀ P : Finset (Fin n × Fin n), P ⊆ H →
      (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      m ∣ (2 : ℤ) ^ (P.card - d) * T H P := by
  constructor
  · intro hL P _ _
    set L := P.toList with hLdef
    have hnd : L.Nodup := Finset.nodup_toList P
    have hlen : L.length = P.card := Finset.length_toList P
    let M : Fin d → Finset (Fin n × Fin n) := fun i => if h : i.val < L.length then {L[i.val]'h} else ∅
    let b : Fin d → Bool := fun i => decide (i.val < L.length)
    let Q : Finset (Fin n × Fin n) := (L.take d).toFinset
    have hQP : Q ⊆ P := by
      intro e he
      exact Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp he))
    have hQcard : Q.card = min d P.card := by
      rw [List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _)), List.length_take, hlen]
    have hRcard : (P \ Q).card = P.card - d := by
      rw [Finset.card_sdiff_of_subset hQP, hQcard]; omega
    have hrd1 : ∀ (e : Fin n × Fin n) (π : Equiv.Perm (Fin n)), rd {e} π = decide (π e.1 = e.2) := by
      intro e π; unfold rd
      by_cases h : π e.1 = e.2 <;> simp [Finset.filter_singleton, h]
    have hrd0 : ∀ π : Equiv.Perm (Fin n), rd ∅ π = false := by intro π; unfold rd; simp
    have hfilt : ∀ π : Equiv.Perm (Fin n), (∀ i, rd (M i) π = b i) ↔ (∀ e ∈ Q, π e.1 = e.2) := by
      intro π
      constructor
      · intro h e he
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
        rw [List.length_take] at hj
        have hjd : j < d := lt_of_lt_of_le hj (min_le_left _ _)
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hh := h ⟨j, hjd⟩
        simp only [M, b, dif_pos hjl, hrd1, decide_eq_true hjl] at hh
        rw [List.getElem_take]
        exact of_decide_eq_true hh
      · intro h i
        by_cases hi : i.val < L.length
        · simp only [M, b, dif_pos hi, hrd1]
          rw [decide_eq_true hi]
          apply decide_eq_true
          apply h
          apply List.mem_toFinset.mpr
          have hi2 : i.val < (L.take d).length := by rw [List.length_take]; exact lt_min i.isLt hi
          have := List.getElem_mem hi2
          rwa [List.getElem_take] at this
        · simp only [M, b, dif_neg hi, hrd0]
          rw [decide_eq_false hi]
    have hprod : ∀ π, ∏ i, ind (M i) (b i) π = xs Q π := by
      intro π
      have h1 : ∏ i, ind (M i) (b i) π = if ∀ i, rd (M i) π = b i then 1 else 0 := by
        unfold ind; rw [Finset.prod_boole]; simp
      rw [h1]; unfold xs
      by_cases h : ∀ i, rd (M i) π = b i
      · rw [if_pos h, if_pos ((hfilt π).mp h)]
      · rw [if_neg h, if_neg (fun h' => h ((hfilt π).mpr h'))]
    have hsumchi : ∀ π, ∑ S ∈ (P \ Q).powerset, (-1 : ℤ) ^ S.card * chi S π =
        2 ^ (P \ Q).card * xs (P \ Q) π := by
      intro π
      have h := Finset.prod_add (fun e => -(1 - 2 * x e π)) (fun _ => (1 : ℤ)) (P \ Q)
      have hl : ∏ e ∈ P \ Q, (-(1 - 2 * x e π) + 1) = 2 ^ (P \ Q).card * xs (P \ Q) π := by
        rw [← prod_x, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun e _ => by ring)
      rw [hl] at h
      rw [h]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [Finset.prod_const_one, mul_one, Finset.prod_neg]
      rfl
    have hxsP : ∀ π, xs P π = xs (P \ Q) π * xs Q π := by
      intro π; rw [xs_mul, Finset.sdiff_union_of_subset hQP]
    have key : 2 ^ (P \ Q).card * T H P = ∑ S ∈ (P \ Q).powerset, (-1 : ℤ) ^ S.card *
        ∑ π ∈ ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => ∀ i, (i, π i) ∈ H)).filter
          (fun π => ∀ i, rd (M i) π = b i),
          (if rd S π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ)) := by
      calc 2 ^ (P \ Q).card * T H P = 2 ^ (P \ Q).card * W H (xs P) := by rw [W_xs]
        _ = W H (fun π => (2 ^ (P \ Q).card * xs (P \ Q) π) * xs Q π) := by
          unfold W; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun π _ => ?_)
          rw [hxsP π]; ring
        _ = W H (fun π => (∑ S ∈ (P \ Q).powerset, (-1 : ℤ) ^ S.card * chi S π) * xs Q π) := by
          simp_rw [hsumchi]
        _ = ∑ S ∈ (P \ Q).powerset, (-1 : ℤ) ^ S.card * W H (fun π => chi S π * xs Q π) := by
          unfold W
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun S _ => Finset.sum_congr rfl (fun π _ => by ring))
        _ = _ := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [lhs_eq]
          unfold W
          congr 1
          exact Finset.sum_congr rfl (fun π _ => by dsimp only; rw [hprod])
    have hdvd : m ∣ 2 ^ (P \ Q).card * T H P := by
      rw [key]
      exact Finset.dvd_sum (fun S _ => Dvd.dvd.mul_left (hL M b S) _)
    rwa [hRcard] at hdvd
  · intro hP M b Z
    have hall : ∀ P : Finset (Fin n × Fin n), m ∣ 2 ^ (P.card - d) * T H P := by
      intro P
      by_cases h : P ⊆ H ∧ ∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f
      · exact hP P h.1 h.2
      · rw [T_zero H P h, mul_zero]; exact dvd_zero m
    rw [lhs_eq]
    have h := core H m M b Z Finset.univ ∅ 1 (fun P => by
      rw [Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero, one_mul]; exact hall P)
    simpa [xs_empty] using h

end PEqualNP.Outside.L_pcx_604_aux

theorem PEqualNP.Outside.L_pcx_604 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n d : ℕ) (m : ℤ),
  let E := Fin n × Fin n
  let S := Equiv.Perm (Fin n)
  ∀ H : Finset E,
    let boards := (Finset.univ : Finset S).filter (fun π => ∀ i, (i, π i) ∈ H)
    let read := fun (M : Finset E) (π : S) =>
      decide (((M.filter (fun e => π e.1 = e.2)).card % 2) = 1)
    (∀ (M : Fin d → Finset E) (b : Fin d → Bool) (Z : Finset E),
      m ∣ ∑ π ∈ boards.filter (fun π => ∀ i, read (M i) π = b i),
        (if read Z π then -(Equiv.Perm.sign π : ℤ) else (Equiv.Perm.sign π : ℤ))) ↔
    ∀ P : Finset E, P ⊆ H →
      (∀ e ∈ P, ∀ f ∈ P, e.1 = f.1 ∨ e.2 = f.2 → e = f) →
      m ∣ (2 : ℤ) ^ (P.card - d) *
        (∑ π ∈ boards.filter (fun π => ∀ e ∈ P, π e.1 = e.2), (Equiv.Perm.sign π : ℤ))) := by
  intro n d m
  dsimp only
  intro H
  have h := PEqualNP.Outside.L_pcx_604_aux.main_std n d m H
  unfold PEqualNP.Outside.L_pcx_604_aux.rd PEqualNP.Outside.L_pcx_604_aux.T at h
  convert h
