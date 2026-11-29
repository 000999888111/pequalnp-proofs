import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_69722_aux

private lemma even_mul_succ (m : Nat) : 2 * (m * (m + 1) / 2) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by omega : 0 < 2), Nat.mul_add, ih]

private lemma sum_range_sub (k : Nat) :
    (Finset.range k).sum (fun v => k - v) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Finset.range (k + 1)).sum (fun v => k + 1 - v) =
        (Finset.range k).sum (fun v => k - v) + (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.add_sub_add_right]
    rw [h1, ih]
    have he1 := even_mul_succ k
    have he2 := even_mul_succ (k + 1)
    have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

private lemma sum_range_succ_id (k : Nat) :
    (Finset.range k).sum (fun i => i + 1) = k * (k + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have he1 := even_mul_succ k
    have he2 := even_mul_succ (k + 1)
    have heq : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega

open Classical in
private lemma card_mod_eq (q a j : Nat) (hq : 0 < q) (hj : j < q) :
    ((Finset.univ : Finset (Fin a)).filter (fun k => k.val % q = j)).card =
    a / q + if j < a % q then 1 else 0 := by
  let m := a / q + if j < a % q then 1 else 0
  have hd := Nat.div_add_mod a q
  trans (Finset.univ : Finset (Fin m)).card
  · symm
    refine Finset.card_bij (fun (t : Fin m) _ =>
      (⟨q * t.val + j, by
        by_cases hlt : j < a % q
        · have hm : m = a / q + 1 := by dsimp [m]; rw [if_pos hlt]
          have ht : t.val ≤ a / q := by omega
          have h1 : q * t.val ≤ q * (a / q) := Nat.mul_le_mul_left q ht
          omega
        · have hm : m = a / q := by dsimp [m]; rw [if_neg hlt]; omega
          have ht : t.val + 1 ≤ a / q := by omega
          have h1 : q * (t.val + 1) ≤ q * (a / q) := Nat.mul_le_mul_left q ht
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega⟩ : Fin a)) ?_ ?_ ?_
    · intro t _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    · intro t1 _ t2 _ heq
      have hv : q * t1.val + j = q * t2.val + j := congrArg Fin.val heq
      have hmul : q * t1.val = q * t2.val := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hq hmul)
    · intro k hk
      have hmod : k.val % q = j := (Finset.mem_filter.mp hk).2
      have hdk : q * (k.val / q) + j = k.val := by rw [← hmod]; exact Nat.div_add_mod k.val q
      have ht_lt : k.val / q < m := by
        by_cases hlt : j < a % q
        · have hm : m = a / q + 1 := by dsimp [m]; rw [if_pos hlt]
          by_contra hge
          have h1 : a / q + 1 ≤ k.val / q := by omega
          have h2 : q * (a / q + 1) ≤ q * (k.val / q) := Nat.mul_le_mul_left q h1
          rw [Nat.mul_add, Nat.mul_one] at h2
          have hrm : a % q < q := Nat.mod_lt a hq
          omega
        · have hm : m = a / q := by dsimp [m]; rw [if_neg hlt]; omega
          by_contra hge
          have h1 : a / q ≤ k.val / q := by omega
          have h2 : q * (a / q) ≤ q * (k.val / q) := Nat.mul_le_mul_left q h1
          omega
      refine ⟨⟨k.val / q, ht_lt⟩, Finset.mem_univ _, Fin.ext hdk⟩
  · rw [Finset.card_univ, Fintype.card_fin]

open Classical in
private lemma hungarian_duality {q : Nat} (M : Fin q → Fin q → Nat) :
    ∃ (u w : Fin q → ℤ) (g : Equiv.Perm (Fin q)),
      (∀ i j, (M i j : ℤ) ≤ u i + w j) ∧
      (∑ i : Fin q, u i) + (∑ j : Fin q, w j) = ∑ i : Fin q, (M i (g i) : ℤ) := by
  let P : Nat → Prop := fun s =>
    ∃ u w : Fin q → ℤ, (∀ i j, (M i j : ℤ) ≤ u i + w j) ∧
      (∑ i : Fin q, u i) + (∑ j : Fin q, w j) = (s : ℤ)
  have hex : ∃ s, P s := by
    let B : Nat := ∑ i : Fin q, ∑ j : Fin q, M i j
    refine ⟨q * B, fun _ => (B : ℤ), fun _ => 0, fun i j => ?_, ?_⟩
    · have h1 : M i j ≤ ∑ j' : Fin q, M i j' :=
        Finset.single_le_sum (f := fun j' => M i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin q, M i j' ≤ B :=
        Finset.single_le_sum (f := fun i' => ∑ j' : Fin q, M i' j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h3 : M i j ≤ B := h1.trans h2
      dsimp only
      omega
    · simp [Finset.sum_const]
  let s0 := Nat.find hex
  obtain ⟨u, w, hle, hsum⟩ := Nat.find_spec hex
  let N : Fin q → Finset (Fin q) := fun i => Finset.univ.filter (fun j => (M i j : ℤ) = u i + w j)
  have hhall : ∀ S : Finset (Fin q), S.card ≤ (S.biUnion N).card := by
    intro S
    by_contra hlt
    let U := S.biUnion N
    have hcard_lt : U.card < S.card := by dsimp only [U]; omega
    let u' : Fin q → ℤ := fun i => if i ∈ S then u i - 1 else u i
    let w' : Fin q → ℤ := fun j => if j ∈ U then w j + 1 else w j
    have hle' : ∀ i j, (M i j : ℤ) ≤ u' i + w' j := by
      intro i j
      have hij := hle i j
      dsimp [u', w']
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ U
      · rw [if_pos hi, if_pos hj]; omega
      · rw [if_pos hi, if_neg hj]
        have hne : (M i j : ℤ) ≠ u i + w j := by
          intro heq
          apply hj
          exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
        omega
      · rw [if_neg hi, if_pos hj]; omega
      · rw [if_neg hi, if_neg hj]; omega
    have hsum_u' : ∑ i : Fin q, u' i = (∑ i : Fin q, u i) - (S.card : ℤ) := by
      have hrew : ∀ i : Fin q, u' i = u i - if i ∈ S then (1 : ℤ) else 0 := by
        intro i; dsimp [u']; split_ifs <;> omega
      simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
      simp
    have hsum_w' : ∑ j : Fin q, w' j = (∑ j : Fin q, w j) + (U.card : ℤ) := by
      have hrew : ∀ j : Fin q, w' j = w j + if j ∈ U then (1 : ℤ) else 0 := by
        intro j; dsimp [w']; split_ifs <;> omega
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
      simp
    have htot' : (∑ i : Fin q, u' i) + (∑ j : Fin q, w' j) = (s0 : ℤ) - (S.card : ℤ) + (U.card : ℤ) := by
      rw [hsum_u', hsum_w']; omega
    have hnonneg : (0 : ℤ) ≤ (∑ i : Fin q, u' i) + (∑ j : Fin q, w' j) := by
      have h1 : ∑ i : Fin q, (M i i : ℤ) ≤ ∑ i : Fin q, (u' i + w' i) :=
        Finset.sum_le_sum fun i _ => hle' i i
      have h2 : (0 : ℤ) ≤ ∑ i : Fin q, (M i i : ℤ) :=
        Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
      rw [Finset.sum_add_distrib] at h1
      omega
    let s1 : Nat := ((∑ i : Fin q, u' i) + (∑ j : Fin q, w' j)).toNat
    have hs1_eq : (s1 : ℤ) = (∑ i : Fin q, u' i) + (∑ j : Fin q, w' j) :=
      Int.toNat_of_nonneg hnonneg
    have hs1_lt : s1 < s0 := by omega
    exact Nat.find_min hex hs1_lt ⟨u', w', hle', hs1_eq.symm⟩
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  let g : Equiv.Perm (Fin q) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  refine ⟨u, w, g, hle, ?_⟩
  have htight : ∀ i : Fin q, (M i (g i) : ℤ) = u i + w (g i) := fun i =>
    (Finset.mem_filter.mp (hfmem i)).2
  simp_rw [htight, Finset.sum_add_distrib]
  congr 1
  exact (Equiv.sum_comp g w).symm

open Classical in
private lemma aligned_even_z (n q : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) (D v : Nat)
    (hv_lt : v < q)
    (hv_le : (Finset.univ : Finset (Fin q)).sum (fun i => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card / q) +
      v + ((Finset.univ : Finset (Fin q)).filter (fun i => v < ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card % q)).card ≤ D) :
    ∃ z : Fin n → Fin q,
      (∀ g : Equiv.Perm (Fin q), ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card ≤ D) ∧
      ((∃ i0 : Fin q, q ≤ ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i0)).card) → Function.Surjective z) := by
  have hq_pos : 0 < q := by omega
  let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
  have hex_eqv : ∀ i : Fin q, Nonempty (Fin (a i) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = i))) :=
    fun i => Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe])
  let eqv : ∀ i : Fin q, Fin (a i) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = i)) :=
    fun i => Classical.choice (hex_eqv i)
  let z : Fin n → Fin q := fun p =>
    ⟨((eqv (x p)).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val % q, Nat.mod_lt _ hq_pos⟩
  have hM_eval : ∀ i j : Fin q,
      ((Finset.univ : Finset (Fin n)).filter (fun p => x p = i ∧ z p = j)).card =
      a i / q + if j.val < a i % q then 1 else 0 := by
    intro i j
    rw [← card_mod_eq q (a i) j.val hq_pos j.isLt]
    symm
    refine Finset.card_bij (fun (k : Fin (a i)) _ => (eqv i k).1) ?_ ?_ ?_
    · intro k hk
      have hmod : k.val % q = j.val := (Finset.mem_filter.mp hk).2
      have hx_eq : x (eqv i k).1 = i := (Finset.mem_filter.mp (eqv i k).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq, ?_⟩
      apply Fin.ext
      dsimp [z]
      have hval : ((eqv (x (eqv i k).1)).symm ⟨(eqv i k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val = k.val := by
        generalize_proofs hp
        revert hp
        rw [hx_eq]
        intro hp
        have heq_sub : (⟨(eqv i k).1, hp⟩ : ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = i))) = eqv i k :=
          Subtype.ext rfl
        rw [heq_sub, Equiv.symm_apply_apply]
      rw [hval, hmod]
    · intro k1 _ k2 _ heq
      exact (eqv i).injective (Subtype.ext heq)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hxp, hzp⟩
      let k := (eqv i).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩⟩
      have hval : ((eqv (x p)).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val = k.val := by
        dsimp [k]
        generalize_proofs hp1 hp2
        revert hp1 hp2
        rw [hxp]
        intro hp1 hp2
        rfl
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hz_val := congrArg Fin.val hzp
        dsimp [z] at hz_val
        rw [hval] at hz_val
        exact hz_val
      · dsimp [k]; rw [Equiv.apply_symm_apply]
  refine ⟨z, fun g => ?_, ?_⟩
  · have hagree : ((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).card =
        (Finset.univ : Finset (Fin q)).sum (fun i => a i / q) +
        ((Finset.univ : Finset (Fin q)).filter (fun i => (g.symm i).val < a i % q)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := x)
        (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))) (t := (Finset.univ : Finset (Fin q)))
        (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      have hterm : ∀ i : Fin q,
          (((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).filter (fun p => x p = i)).card =
          a i / q + if (g.symm i).val < a i % q then 1 else 0 := by
        intro i
        rw [← hM_eval i (g.symm i)]
        congr 1; ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, ((Equiv.symm_apply_eq g).mpr h1).symm⟩
        · rintro ⟨h1, h2⟩; rw [h1, h2, Equiv.apply_symm_apply]; exact ⟨rfl, rfl⟩
      rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.sum_const]
      simp
    rw [hagree]
    have hsub : (Finset.univ : Finset (Fin q)).filter (fun i => (g.symm i).val < a i % q) ⊆
        (Finset.univ : Finset (Fin q)).filter (fun i => (g.symm i).val < v) ∪
        (Finset.univ : Finset (Fin q)).filter (fun i => v < a i % q) := by
      intro i hi
      have hlt : (g.symm i).val < a i % q := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases h1 : (g.symm i).val < v
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hcard_v : ((Finset.univ : Finset (Fin q)).filter (fun i => (g.symm i).val < v)).card = v := by
      trans (Finset.univ : Finset (Fin v)).card
      · symm
        refine Finset.card_bij (fun (k : Fin v) _ => g ⟨k.val, lt_trans k.isLt hv_lt⟩) ?_ ?_ ?_
        · intro k _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [Equiv.symm_apply_apply]; exact k.isLt
        · intro k1 _ k2 _ heq
          exact Fin.ext (congrArg (fun (y : Fin q) => y.val) (g.injective heq))
        · intro i hi
          have hlt : (g.symm i).val < v := (Finset.mem_filter.mp hi).2
          refine ⟨⟨(g.symm i).val, hlt⟩, Finset.mem_univ _, ?_⟩
          have h1 : (⟨(g.symm i).val, lt_trans hlt hv_lt⟩ : Fin q) = g.symm i := Fin.ext rfl
          rw [h1, Equiv.apply_symm_apply]
      · rw [Finset.card_univ, Fintype.card_fin]
    have hle1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hcard_v] at hle1
    dsimp only [a] at hv_le hle1 ⊢
    omega
  · rintro ⟨i0, hi0⟩ j
    have hpos : 0 < ((Finset.univ : Finset (Fin n)).filter (fun p => x p = i0 ∧ z p = j)).card := by
      rw [hM_eval i0 j]
      have hdiv_pos : 1 ≤ a i0 / q := Nat.div_pos hi0 hq_pos
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p, (Finset.mem_filter.mp hp).2.2⟩

open Classical in
private lemma ord_lower_bound (n q t : Nat) (hq : 2 ≤ q) (ht1 : 1 ≤ t) (x : Fin n → Fin q)
    (hall_v : ∀ v : Nat, v < q →
      t ≤ (Finset.univ : Finset (Fin q)).sum (fun i => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card / q) +
        v + ((Finset.univ : Finset (Fin q)).filter (fun i => v < ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card % q)).card) :
    let h := min t (q - 1)
    q * (t - h) + h * (h + 1) / 2 ≤ n := by
  intro h
  have hq_pos : 0 < q := by omega
  have hh_le_t : h ≤ t := min_le_left t (q - 1)
  have hh_le_q1 : h ≤ q - 1 := min_le_right t (q - 1)
  let colors := (Finset.univ : Finset (Fin q))
  let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
  let S := colors.sum (fun i => a i / q)
  have hn_sum : n = q * S + colors.sum (fun i => a i % q) := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := x)
      (s := (Finset.univ : Finset (Fin n))) (t := colors) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    have hrew : ∀ i : Fin q, a i = q * (a i / q) + a i % q := fun i => (Nat.div_add_mod (a i) q).symm
    calc n = colors.sum a := hpart
      _ = colors.sum (fun i => q * (a i / q) + a i % q) := Finset.sum_congr rfl fun i _ => hrew i
      _ = colors.sum (fun i => q * (a i / q)) + colors.sum (fun i => a i % q) := Finset.sum_add_distrib
      _ = q * S + colors.sum (fun i => a i % q) := by rw [← Finset.mul_sum]
  by_cases htS : t ≤ S
  · have hhq : h * (h + 1) / 2 ≤ q * h := by
      have he := even_mul_succ h
      have h1 : h * (h + 1) ≤ h * q := Nat.mul_le_mul_left h (by omega)
      have h2 : h * q = q * h := Nat.mul_comm h q
      omega
    have hqt : q * (t - h) + q * h = q * t := by rw [← Nat.mul_add]; congr 1; omega
    have hqSt : q * t ≤ q * S := Nat.mul_le_mul_left q htS
    omega
  · let k := t - S
    have hk1 : 1 ≤ k := by omega
    have hq1_lt : q - 1 < q := by omega
    have hlast := hall_v (q - 1) hq1_lt
    have hempty : (colors.filter (fun i => q - 1 < a i % q)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      have hmod := Nat.mod_lt (a i) hq_pos
      omega
    rw [hempty, Nat.add_zero] at hlast
    have hk_le_q1 : k ≤ q - 1 := by dsimp only [k, S, colors, a] at hlast ⊢; omega
    have hk_le_h : k ≤ h := by dsimp [h]; exact le_min (by omega) hk_le_q1
    have hrem_sum : colors.sum (fun i => a i % q) =
        (Finset.range q).sum (fun v => (colors.filter (fun i => v < a i % q)).card) := by
      have h1 : ∀ i : Fin q, a i % q = (Finset.range q).sum (fun v => if v < a i % q then 1 else 0) := by
        intro i
        have hlt_q : a i % q < q := Nat.mod_lt (a i) hq_pos
        rw [← Finset.sum_filter, Finset.sum_const]
        have hfeq : (Finset.range q).filter (fun v => v < a i % q) = Finset.range (a i % q) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfeq, Finset.card_range]; simp
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      rw [← Finset.sum_filter, Finset.sum_const]; simp
    have hrem_lb : k * (k + 1) / 2 ≤ colors.sum (fun i => a i % q) := by
      rw [hrem_sum, ← sum_range_sub k]
      have hsub_rng : Finset.range k ⊆ Finset.range q := Finset.range_mono (by omega)
      calc (Finset.range k).sum (fun v => k - v)
          ≤ (Finset.range k).sum (fun v => (colors.filter (fun i => v < a i % q)).card) := by
            apply Finset.sum_le_sum; intro v hv
            have hv_lt : v < k := Finset.mem_range.mp hv
            have hvv := hall_v v (by omega)
            dsimp only [k, S, colors, a] at hvv ⊢
            omega
        _ ≤ (Finset.range q).sum (fun v => (colors.filter (fun i => v < a i % q)).card) :=
            Finset.sum_le_sum_of_subset hsub_rng
    have hmono : q * (t - h) + h * (h + 1) / 2 ≤ q * (t - k) + k * (k + 1) / 2 := by
      have heh := even_mul_succ h
      have hek := even_mul_succ k
      have hdiff_q : q * (t - k) = q * (t - h) + q * (h - k) := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdiff_sq : h * (h + 1) = k * (k + 1) + (h - k) * (h + k + 1) := by
        have hhk : h = k + (h - k) := by omega
        generalize h - k = d at hhk ⊢
        rw [hhk]
        ring
      have hle_2q : (h - k) * (h + k + 1) ≤ (h - k) * (2 * q) :=
        Nat.mul_le_mul_left (h - k) (by omega)
      have hcomm : (h - k) * (2 * q) = 2 * (q * (h - k)) := by ring
      omega
    have hSt : t - k = S := by omega
    rw [hSt] at hmono
    omega

open Classical in
private lemma ord_exists_word (n q t : Nat) (hq : 2 ≤ q) (ht1 : 1 ≤ t)
    (hm_le : let h := min t (q - 1); q * (t - h) + h * (h + 1) / 2 ≤ n) :
    ∃ x : Fin n → Fin q, ∀ z : Fin n → Fin q, ∃ g : Equiv.Perm (Fin q),
      t ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card := by
  have hq_pos : 0 < q := by omega
  let h := min t (q - 1)
  have hh_le_t : h ≤ t := min_le_left t (q - 1)
  have hh_le_q1 : h ≤ q - 1 := min_le_right t (q - 1)
  have hh1 : 1 ≤ h := by dsimp [h]; omega
  let colors := (Finset.univ : Finset (Fin q))
  let m := q * (t - h) + h * (h + 1) / 2
  let b : Fin q → Nat := fun i =>
    if i.val = 0 then q * (t - h) + 1
    else if i.val < h then i.val + 1
    else 0
  have hb_sum : colors.sum b = m := by
    have hsum_h : (Finset.range h).sum (fun j => if j = 0 then q * (t - h) + 1 else j + 1) = m := by
      have hrew : ∀ j ∈ Finset.range h,
          (if j = 0 then q * (t - h) + 1 else j + 1) = (if j = 0 then q * (t - h) else 0) + (j + 1) := by
        intro j _; split_ifs <;> omega
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, sum_range_succ_id h]
      have h0 : (Finset.range h).sum (fun j => if j = 0 then q * (t - h) else 0) = q * (t - h) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; rw [if_neg hj]
        · intro habs; exact absurd (Finset.mem_range.mpr (by omega)) habs
      rw [h0]
    rw [← hsum_h]
    have hsplit : colors.sum b = (colors.filter (fun i : Fin q => i.val < h)).sum b := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hge : ¬ (i.val < h) := fun hlt => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hne0 : i.val ≠ 0 := by omega
      simp only [b, if_neg hne0, if_neg hge]
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i1 _ i2 _ heq; exact Fin.ext heq
    · intro j hj
      have hj_lt : j < h := Finset.mem_range.mp hj
      exact ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, rfl⟩
    · intro i hi
      have hi_lt : i.val < h := (Finset.mem_filter.mp hi).2
      by_cases h0 : i.val = 0
      · simp only [b, if_pos h0]
      · simp only [b, if_neg h0, if_pos hi_lt]
  have hcard_sig : Fintype.card (Sigma (fun i : Fin q => Fin (b i))) = m := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hb_sum
  let eqvM : Fin m ≃ Sigma (fun i : Fin q => Fin (b i)) :=
    Classical.choice (Fintype.card_eq.mp (by rw [Fintype.card_fin, hcard_sig]))
  let x' : Fin m → Fin q := fun p => (eqvM p).1
  have ha'_eq : ∀ i : Fin q, ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = i)).card = b i := by
    intro i
    trans (Finset.univ : Finset (Fin (b i))).card
    · symm
      refine Finset.card_bij (fun (k : Fin (b i)) _ => eqvM.symm ⟨i, k⟩) ?_ ?_ ?_
      · intro k _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        dsimp [x']; rw [Equiv.apply_symm_apply]
      · intro k1 _ k2 _ heq
        have h1 : (⟨i, k1⟩ : Sigma (fun i : Fin q => Fin (b i))) = ⟨i, k2⟩ := eqvM.symm.injective heq
        exact eq_of_heq (Sigma.mk.inj h1).2
      · intro p hp
        have hxp : (eqvM p).1 = i := (Finset.mem_filter.mp hp).2
        cases hsig : eqvM p with
        | mk i' k =>
          rw [hsig] at hxp; dsimp at hxp; subst hxp
          refine ⟨k, Finset.mem_univ _, ?_⟩
          rw [← hsig, Equiv.symm_apply_apply]
    · rw [Finset.card_univ, Fintype.card_fin]
  have hdiv_b : ∀ i : Fin q, b i / q = if i.val = 0 then t - h else 0 := by
    intro i; dsimp [b]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos h0, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : 1 < q), Nat.add_zero]
    · rw [if_neg h0, if_neg h0]
      split_ifs with hlt
      · exact Nat.div_eq_of_lt (by omega)
      · simp
  have hmod_b : ∀ i : Fin q, b i % q = if i.val < h then i.val + 1 else 0 := by
    intro i; dsimp [b]
    by_cases h0 : i.val = 0
    · rw [if_pos h0, if_pos (by omega : i.val < h), h0, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    · rw [if_neg h0]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt (by omega)
      · simp
  have hS_b : colors.sum (fun i => b i / q) = t - h := by
    rw [Finset.sum_congr rfl (fun i _ => hdiv_b i), Finset.sum_eq_single (⟨0, hq_pos⟩ : Fin q)]
    · simp
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      rw [if_neg hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hx'_good : ∀ z' : Fin m → Fin q, ∃ g : Equiv.Perm (Fin q),
      t ≤ ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = g (z' p))).card := by
    intro z'
    let M : Fin q → Fin q → Nat := fun i j =>
      ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = i ∧ z' p = j)).card
    have hrow : ∀ i : Fin q, ∑ j : Fin q, M i j = b i := by
      intro i
      rw [← ha'_eq i]
      have hpart := Finset.card_eq_sum_card_fiberwise (f := z')
        (s := (Finset.univ : Finset (Fin m)).filter (fun p => x' p = i)) (t := colors)
        (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [M]; congr 1; ext p; simp [Finset.mem_filter]
    have hdiag : ∀ g : Equiv.Perm (Fin q), ∑ i : Fin q, M i (g i) =
        ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = g.symm (z' p))).card := by
      intro g
      have hpart := Finset.card_eq_sum_card_fiberwise (f := x')
        (s := (Finset.univ : Finset (Fin m)).filter (fun p => x' p = g.symm (z' p))) (t := colors)
        (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [M]; congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, ((Equiv.eq_symm_apply g).mp h1).symm⟩
    obtain ⟨u, w, g, hle, hsum⟩ := hungarian_duality M
    refine ⟨g.symm, ?_⟩
    rw [← hdiag g]
    let Wsum : ℤ := ∑ j : Fin q, w j
    let c : ℤ := Wsum / (q : ℤ)
    let vint : ℤ := Wsum % (q : ℤ)
    have hqZ : (0 : ℤ) < (q : ℤ) := by omega
    have hv_nonneg : (0 : ℤ) ≤ vint := Int.emod_nonneg Wsum (by omega)
    have hv_ltZ : vint < (q : ℤ) := Int.emod_lt_of_pos Wsum hqZ
    have hdiv : (q : ℤ) * c + vint = Wsum := Int.mul_ediv_add_emod Wsum (q : ℤ)
    let v : Nat := vint.toNat
    have hv_eq : (v : ℤ) = vint := Int.toNat_of_nonneg hv_nonneg
    have hv_lt : v < q := by omega
    let u' : Fin q → ℤ := fun i => u i + c
    let w' : Fin q → ℤ := fun j => w j - c
    have hle' : ∀ i j, (M i j : ℤ) ≤ u' i + w' j := by
      intro i j; dsimp [u', w']; have := hle i j; omega
    have hsum_w' : ∑ j : Fin q, w' j = (v : ℤ) := by
      dsimp [w']
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul]
      change Wsum - (q : ℤ) * c = (v : ℤ)
      omega
    have hsum_tot' : (∑ i : Fin q, u' i) + (v : ℤ) = ((∑ i : Fin q, M i (g i) : Nat) : ℤ) := by
      have hu' : ∑ i : Fin q, u' i = (∑ i : Fin q, u i) + (q : ℤ) * c := by
        dsimp [u']
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
      have hcast : ∑ i : Fin q, (M i (g i) : ℤ) = ((∑ i : Fin q, M i (g i) : Nat) : ℤ) :=
        (Nat.cast_sum _ _).symm
      rw [← hcast, ← hsum]
      omega
    have hrow_u' : ∀ i : Fin q, ((b i / q : Nat) : ℤ) + (if v < b i % q then (1 : ℤ) else 0) ≤ u' i := by
      intro i
      have ha_le : (b i : ℤ) ≤ (q : ℤ) * u' i + (v : ℤ) := by
        have h1 : ∑ j : Fin q, (M i j : ℤ) ≤ ∑ j : Fin q, (u' i + w' j) :=
          Finset.sum_le_sum fun j _ => hle' i j
        have h2 : ∑ j : Fin q, (M i j : ℤ) = (b i : ℤ) := by rw [← hrow i, Nat.cast_sum]
        rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_w'] at h1
        exact h1
      have hda : (b i : ℤ) = (q : ℤ) * ((b i / q : Nat) : ℤ) + ((b i % q : Nat) : ℤ) := by
        have h := Nat.div_add_mod (b i) q; exact_mod_cast h.symm
      by_cases hlt : v < b i % q
      · rw [if_pos hlt]
        by_contra hnot
        have hle1 : u' i ≤ ((b i / q : Nat) : ℤ) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : ℤ) ≤ (q : ℤ))
        omega
      · rw [if_neg hlt]
        by_contra hnot
        have hle1 : u' i + 1 ≤ ((b i / q : Nat) : ℤ) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : ℤ) ≤ (q : ℤ))
        rw [mul_add, mul_one] at hmul
        omega
    have hsum_lb : ∑ i : Fin q, (((b i / q : Nat) : ℤ) + (if v < b i % q then (1 : ℤ) else 0)) ≤ ∑ i : Fin q, u' i :=
      Finset.sum_le_sum fun i _ => hrow_u' i
    rw [Finset.sum_add_distrib] at hsum_lb
    have hfilt : ∑ i : Fin q, (if v < b i % q then (1 : ℤ) else 0) =
        ((colors.filter (fun i => v < b i % q)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const]; simp [colors]
    have hquot : ∑ i : Fin q, ((b i / q : Nat) : ℤ) = ((colors.sum (fun i => b i / q) : Nat) : ℤ) :=
      (Nat.cast_sum _ _).symm
    rw [hfilt, hquot, hS_b] at hsum_lb
    have hge_t : t ≤ (t - h) + v + (colors.filter (fun i => v < b i % q)).card := by
      by_cases hvh : v < h
      · have hcard_gt : (colors.filter (fun i => v < b i % q)).card = h - v := by
          trans (Finset.univ : Finset (Fin (h - v))).card
          · symm
            refine Finset.card_bij (fun (k : Fin (h - v)) _ => (⟨v + k.val, by omega⟩ : Fin q)) ?_ ?_ ?_
            · intro k _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [hmod_b]; dsimp; rw [if_pos (by omega)]; omega
            · intro k1 _ k2 _ heq
              have := congrArg (fun (y : Fin q) => y.val) heq; dsimp at this; exact Fin.ext (by omega)
            · intro i hi
              have hlt : v < b i % q := (Finset.mem_filter.mp hi).2
              rw [hmod_b] at hlt
              have hi_lt : i.val < h := by by_contra hge; rw [if_neg hge] at hlt; omega
              rw [if_pos hi_lt] at hlt
              refine ⟨⟨i.val - v, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · rw [Finset.card_univ, Fintype.card_fin]
        rw [hcard_gt]; omega
      · omega
    omega
  let x : Fin n → Fin q := fun p => if hp : p.val < m then x' ⟨p.val, hp⟩ else ⟨0, hq_pos⟩
  refine ⟨x, fun z => ?_⟩
  let z' : Fin m → Fin q := fun p => z ⟨p.val, lt_of_lt_of_le p.isLt hm_le⟩
  obtain ⟨g, hg⟩ := hx'_good z'
  refine ⟨g, hg.trans ?_⟩
  apply Finset.card_le_card_of_injOn (fun p : Fin m => (⟨p.val, lt_of_lt_of_le p.isLt hm_le⟩ : Fin n))
  · intro p hp
    have hxp : x' p = g (z' p) := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, x, dif_pos p.isLt]
    exact hxp
  · intro p1 _ p2 _ heq
    exact Fin.ext (congrArg (fun (y : Fin n) => y.val) heq)

open Classical in
private lemma exists_sorted_perm {q : Nat} (a : Fin q → Nat) :
    ∃ σ : Equiv.Perm (Fin q), ∀ i j : Fin q, i ≤ j → a (σ j) ≤ a (σ i) := by
  let Φ : Equiv.Perm (Fin q) → Nat := fun σ => ∑ i : Fin q, (q - i.val) * a (σ i)
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm (Fin q))) Φ
    ⟨1, Finset.mem_univ _⟩
  refine ⟨σ, fun i j hij => ?_⟩
  by_contra hlt
  have hne : i ≠ j := fun heq => by subst heq; omega
  have hilt : i.val < j.val := lt_of_le_of_ne hij (fun h => hne (Fin.ext h))
  let σ' : Equiv.Perm (Fin q) := (Equiv.swap i j).trans σ
  have hle_max : Φ σ' ≤ Φ σ := hmax σ' (Finset.mem_univ _)
  have hsplit : ∀ f : Fin q → Nat, ∑ r : Fin q, f r =
      f i + f j + ((Finset.univ.erase i).erase j).sum f := by
    intro f
    have hj_mem : j ∈ (Finset.univ : Finset (Fin q)).erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), ← Finset.add_sum_erase _ f hj_mem, Nat.add_assoc]
  have hrest : ((Finset.univ.erase i).erase j).sum (fun r => (q - r.val) * a (σ' r)) =
      ((Finset.univ.erase i).erase j).sum (fun r => (q - r.val) * a (σ r)) := by
    apply Finset.sum_congr rfl; intro r hr
    have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
    have hri : r ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
    dsimp [σ']; rw [Equiv.swap_apply_of_ne_of_ne hri hrj]
  have hσ'i : σ' i = σ j := by dsimp [σ']; simp
  have hσ'j : σ' j = σ i := by dsimp [σ']; simp
  have h1 := hsplit (fun r => (q - r.val) * a (σ' r))
  have h2 := hsplit (fun r => (q - r.val) * a (σ r))
  dsimp [Φ] at hle_max
  rw [h1, h2, hrest, hσ'i, hσ'j] at hle_max
  have hqi : q - i.val = (q - j.val) + (j.val - i.val) := by have := j.isLt; omega
  have hsub_a : a (σ j) = a (σ i) + (a (σ j) - a (σ i)) := by omega
  have hpos_prod : 1 ≤ (j.val - i.val) * (a (σ j) - a (σ i)) := Nat.mul_pos (by omega) (by omega)
  have hdiff : (q - i.val) * a (σ j) + (q - j.val) * a (σ i) =
      (q - i.val) * a (σ i) + (q - j.val) * a (σ j) + (j.val - i.val) * (a (σ j) - a (σ i)) := by
    have h1 := hqi
    have h2 := hsub_a
    generalize j.val - i.val = dx at h1 ⊢
    generalize a (σ j) - a (σ i) = da at h2 ⊢
    rw [h1, h2]
    ring
  omega

private lemma prefix_locate {q : Nat} (c : Fin q → Nat) (k : Nat) (hk : k ≤ q)
    (hi_lo : Nat) (hlo : hi_lo ≤ k)
    (t : Nat) (ht : t < ((Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k)).sum c) :
    ∃ r : Fin q, hi_lo ≤ r.val ∧ r.val < k ∧
      ((Finset.univ : Finset (Fin q)).filter (fun r' => hi_lo ≤ r'.val ∧ r'.val < r.val)).sum c ≤ t ∧
      t < ((Finset.univ : Finset (Fin q)).filter (fun r' => hi_lo ≤ r'.val ∧ r'.val < r.val)).sum c + c r := by
  induction k with
  | zero =>
    have hempty : (Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < 0) = ∅ := by
      ext r; simp
    rw [hempty, Finset.sum_empty] at ht; omega
  | succ k ih =>
    by_cases hlt_lo : k < hi_lo
    · have hempty : (Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k + 1) = ∅ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
      rw [hempty, Finset.sum_empty] at ht; omega
    · let rk : Fin q := ⟨k, by omega⟩
      have hsplit : (Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k + 1) =
          insert rk ((Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rk]
        omega
      have hnotmem : rk ∉ (Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k) := by
        simp [rk]
      rw [hsplit, Finset.sum_insert hnotmem] at ht
      by_cases ht_prev : t < ((Finset.univ : Finset (Fin q)).filter (fun r => hi_lo ≤ r.val ∧ r.val < k)).sum c
      · obtain ⟨r, hr1, hr2, hr3, hr4⟩ := ih (by omega) (by omega) ht_prev
        exact ⟨r, hr1, by omega, hr3, hr4⟩
      · exact ⟨rk, by dsimp [rk]; omega, by dsimp [rk]; omega, by dsimp [rk]; omega, by rw [Nat.add_comm] at ht; dsimp [rk]; omega⟩

open Classical in
private lemma cyclic_fill_bad (n q : Nat) (hq : 2 ≤ q) (hqn : q ≤ n)
    (x : Fin n → Fin q) (σ : Equiv.Perm (Fin q))
    (c : Fin q → Nat) (hc_eq : ∀ r : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r)).card = c r)
    (hc_lt : ∀ r : Fin q, c r < q)
    (k v : Nat) (hkq : k ≤ q) (hvq : v < q)
    (htop : q - v ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c)
    (hbot : ∀ r : Fin q, k ≤ r.val → c r ≤ v) :
    ∃ z : Fin n → Fin q, Function.Surjective z ∧
      ∀ g : Equiv.Perm (Fin q), ((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).card ≤ k + v := by
  have hq_pos : 0 < q := by omega
  have hsum_c : (Finset.univ : Finset (Fin q)).sum c = n := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n => σ.symm (x p))
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    rw [hpart]
    apply Finset.sum_congr rfl; intro r _
    rw [← hc_eq r]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Equiv.symm_apply_eq σ).symm
  let S_k := ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c
  let m_bot := ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val)).sum c
  have hsplit_n : S_k + m_bot = n := by
    rw [← hsum_c]
    have hcompl : (Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val) =
        (Finset.univ : Finset (Fin q)).filter (fun r => ¬ (r.val < k)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [show m_bot = _ from congrArg (Finset.sum · c) hcompl]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  let start := min m_bot v
  have hstart_le_v : start ≤ v := min_le_right m_bot v
  have hstart_le_bot : start ≤ m_bot := min_le_left m_bot v
  have hstart_lt_q : start < q := by omega
  have hSk_ge : q - start ≤ S_k := by
    by_cases hmv : m_bot ≤ v
    · have hs : start = m_bot := min_eq_left hmv
      rw [hs]; omega
    · have hs : start = v := min_eq_right (le_of_not_ge hmv)
      rw [hs]; exact htop
  have hex_eqv : ∀ r : Fin q, Nonempty (Fin (c r) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r))) :=
    fun r => Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe, hc_eq r])
  let eqv : ∀ r : Fin q, Fin (c r) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r)) :=
    fun r => Classical.choice (hex_eqv r)
  let prefTop : Fin q → Nat := fun r =>
    ((Finset.univ : Finset (Fin q)).filter (fun r' => 0 ≤ r'.val ∧ r'.val < r.val)).sum c
  let prefBot : Fin q → Nat := fun r =>
    ((Finset.univ : Finset (Fin q)).filter (fun r' => k ≤ r'.val ∧ r'.val < r.val)).sum c
  let z : Fin n → Fin q := fun p =>
    let r := σ.symm (x p)
    let idx := ((eqv r).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.apply_symm_apply σ (x p)).symm⟩⟩).val
    if r.val < k then
      ⟨(start + prefTop r + idx) % q, Nat.mod_lt _ hq_pos⟩
    else if hv : 0 < v then
      ⟨(prefBot r + idx) % v, lt_trans (Nat.mod_lt _ hv) hvq⟩
    else
      ⟨0, hq_pos⟩
  have hidx_val : ∀ (r : Fin q) (t : Fin (c r)),
      let p := (eqv r t).1
      σ.symm (x p) = r ∧
      ((eqv (σ.symm (x p))).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.apply_symm_apply σ (x p)).symm⟩⟩).val = t.val := by
    intro r t
    let p := (eqv r t).1
    have hxp : x p = σ r := (Finset.mem_filter.mp (eqv r t).2).2
    have hrp : σ.symm (x p) = r := by rw [hxp, Equiv.symm_apply_apply]
    refine ⟨hrp, ?_⟩
    generalize_proofs hp
    revert hp
    rw [hrp]
    intro hp
    have heq_sub : (⟨p, hp⟩ : ↥((Finset.univ : Finset (Fin n)).filter (fun p' => x p' = σ r))) = eqv r t :=
      Subtype.ext rfl
    rw [heq_sub, Equiv.symm_apply_apply]
  have hmod_inj : ∀ {m a b1 b2 : Nat}, 0 < m → b1 < m → b2 < m → (a + b1) % m = (a + b2) % m → b1 = b2 := by
    intro m a b1 b2 hm hb1 hb2 heq
    have hadd : (a + b1 + (m - a % m)) % m = (a + b2 + (m - a % m)) % m := by
      rw [Nat.add_mod, heq, ← Nat.add_mod]
    have hd := Nat.div_add_mod a m
    have hmlt : a % m < m := Nat.mod_lt a hm
    have h1 : a + b1 + (m - a % m) = b1 + (a / m + 1) * m := by
      have hmul : (a / m + 1) * m = m * (a / m) + m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2 : a + b2 + (m - a % m) = b2 + (a / m + 1) * m := by
      have hmul : (a / m + 1) * m = m * (a / m) + m := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at hadd
    exact hadd
  refine ⟨z, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < start
    · have hv_pos : 0 < v := by omega
      have hbot_eq : ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val ∧ r.val < q)).sum c = m_bot := by
        congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, r.isLt, and_true]
      obtain ⟨r, hrk, _, hle_p, hlt_p⟩ := prefix_locate c q le_rfl k hkq j.val (by rw [hbot_eq]; omega)
      let t : Fin (c r) := ⟨j.val - prefBot r, by dsimp [prefBot]; omega⟩
      refine ⟨(eqv r t).1, ?_⟩
      obtain ⟨hrp, hval⟩ := hidx_val r t
      apply Fin.ext
      dsimp [z]
      rw [hval, hrp, if_neg (by omega : ¬ r.val < k), dif_pos hv_pos]
      dsimp [t]
      have hsum_j : prefBot r + (j.val - prefBot r) = j.val := by dsimp [prefBot]; omega
      rw [hsum_j, Nat.mod_eq_of_lt (by omega : j.val < v)]
    · have htop_eq : ((Finset.univ : Finset (Fin q)).filter (fun r => 0 ≤ r.val ∧ r.val < k)).sum c = S_k :=
        Finset.sum_congr (by ext r; simp) (fun _ _ => rfl)
      obtain ⟨r, _, hrk, hle_p, hlt_p⟩ := prefix_locate c k hkq 0 (Nat.zero_le k) (j.val - start) (by rw [htop_eq]; omega)
      let t : Fin (c r) := ⟨j.val - start - prefTop r, by dsimp [prefTop]; omega⟩
      refine ⟨(eqv r t).1, ?_⟩
      obtain ⟨hrp, hval⟩ := hidx_val r t
      apply Fin.ext
      dsimp [z]
      rw [hval, hrp, if_pos hrk]
      dsimp [t]
      have hsum_j : start + prefTop r + (j.val - start - prefTop r) = j.val := by dsimp [prefTop]; omega
      rw [hsum_j, Nat.mod_eq_of_lt j.isLt]
  · intro g
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n => σ.symm (x p))
      (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p)))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [hpart]
    have hcell_le : ∀ r : Fin q,
        (((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).filter (fun p => σ.symm (x p) = r)).card ≤
        (if r.val < k then 1 else 0) + (if (g.symm (σ r)).val < v then 1 else 0) := by
      intro r
      have hle1 : (((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).filter (fun p => σ.symm (x p) = r)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro p1 hp1 p2 hp2
        rcases Finset.mem_filter.mp hp1 with ⟨hp1', hr1⟩
        rcases Finset.mem_filter.mp hp2 with ⟨hp2', hr2⟩
        have hx1 : x p1 = σ r := (Equiv.symm_apply_eq σ).mp hr1
        have hx2 : x p2 = σ r := (Equiv.symm_apply_eq σ).mp hr2
        have hz_eq : z p1 = z p2 := g.injective ((Finset.mem_filter.mp hp1').2.symm.trans (hx1.trans (hx2.symm.trans (Finset.mem_filter.mp hp2').2)))
        let t1 : Fin (c r) := (eqv r).symm ⟨p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩⟩
        let t2 : Fin (c r) := (eqv r).symm ⟨p2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩⟩
        have hp1_eq : (eqv r t1).1 = p1 := by dsimp [t1]; rw [Equiv.apply_symm_apply]
        have hp2_eq : (eqv r t2).1 = p2 := by dsimp [t2]; rw [Equiv.apply_symm_apply]
        obtain ⟨hrp1, hval1⟩ := hidx_val r t1
        obtain ⟨hrp2, hval2⟩ := hidx_val r t2
        have hzv := congrArg Fin.val hz_eq
        rw [← hp1_eq, ← hp2_eq] at hzv
        dsimp [z] at hzv
        rw [hval1, hval2, hrp1, hrp2] at hzv
        have ht_eq : t1 = t2 := by
          by_cases hrk : r.val < k
          · rw [if_pos hrk, if_pos hrk] at hzv
            exact Fin.ext (hmod_inj hq_pos (lt_trans t1.isLt (hc_lt r)) (lt_trans t2.isLt (hc_lt r)) hzv)
          · rw [if_neg hrk, if_neg hrk] at hzv
            have hcr_le : c r ≤ v := hbot r (by omega)
            have hv_pos : 0 < v := lt_of_le_of_lt (Nat.zero_le t1.val) (lt_of_lt_of_le t1.isLt hcr_le)
            rw [dif_pos hv_pos, dif_pos hv_pos] at hzv
            exact Fin.ext (hmod_inj hv_pos (lt_of_lt_of_le t1.isLt hcr_le) (lt_of_lt_of_le t2.isLt hcr_le) hzv)
        rw [← hp1_eq, ← hp2_eq, ht_eq]
      by_cases hrk : r.val < k
      · rw [if_pos hrk]; omega
      · rw [if_neg hrk, Nat.zero_add]
        by_cases hjv : (g.symm (σ r)).val < v
        · rw [if_pos hjv]; exact hle1
        · rw [if_neg hjv]
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p hp hrp
          have hxp : x p = σ r := (Equiv.symm_apply_eq σ).mp hrp
          have hzg : x p = g (z p) := (Finset.mem_filter.mp hp).2
          have hzp : z p = g.symm (σ r) := ((Equiv.symm_apply_eq g).mpr (hxp.symm.trans hzg)).symm
          let t1 : Fin (c r) := (eqv r).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxp⟩⟩
          have hcr_le : c r ≤ v := hbot r (by omega)
          have hv_pos : 0 < v := lt_of_le_of_lt (Nat.zero_le t1.val) (lt_of_lt_of_le t1.isLt hcr_le)
          have hlt_v : (z p).val < v := by
            dsimp only [z]
            generalize ((eqv (σ.symm (x p))).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.apply_symm_apply σ (x p)).symm⟩⟩).val = idx
            rw [hrp, if_neg hrk, dif_pos hv_pos]
            exact Nat.mod_lt _ hv_pos
          rw [hzp] at hlt_v
          omega
    have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin q))) (fun r _ => hcell_le r)
    rw [Finset.sum_add_distrib] at hsum_le
    have hsum1 : (Finset.univ : Finset (Fin q)).sum (fun r => if r.val < k then 1 else 0) = k := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      trans (Finset.univ : Finset (Fin k)).card
      · symm
        refine Finset.card_bij (fun (t : Fin k) _ => (⟨t.val, lt_of_lt_of_le t.isLt hkq⟩ : Fin q)) ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.isLt⟩
        · intro t1 _ t2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
        · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rw [Finset.card_univ, Fintype.card_fin]
    have hsum2 : (Finset.univ : Finset (Fin q)).sum (fun r => if (g.symm (σ r)).val < v then 1 else 0) = v := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      let π : Equiv.Perm (Fin q) := σ.trans g.symm
      trans (Finset.univ : Finset (Fin v)).card
      · symm
        refine Finset.card_bij (fun (t : Fin v) _ => π.symm ⟨t.val, lt_trans t.isLt hvq⟩) ?_ ?_ ?_
        · intro t _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have h1 : g.symm (σ (π.symm ⟨t.val, lt_trans t.isLt hvq⟩)) = ⟨t.val, lt_trans t.isLt hvq⟩ :=
            Equiv.apply_symm_apply π _
          rw [h1]; exact t.isLt
        · intro t1 _ t2 _ heq
          exact Fin.ext (congrArg (fun (y : Fin q) => y.val) (π.symm.injective heq))
        · intro r hr
          have hlt : (π r).val < v := (Finset.mem_filter.mp hr).2
          refine ⟨⟨(π r).val, hlt⟩, Finset.mem_univ _, ?_⟩
          have h1 : (⟨(π r).val, lt_trans hlt hvq⟩ : Fin q) = π r := Fin.ext rfl
          rw [h1, Equiv.symm_apply_apply]
      · rw [Finset.card_univ, Fintype.card_fin]
    omega

open Classical in
private lemma surj_duality_fwd (n q t : Nat) (hq : 2 ≤ q) (ht1 : 1 ≤ t) (htq : t ≤ q)
    (x : Fin n → Fin q) (σ : Equiv.Perm (Fin q))
    (c : Fin q → Nat) (hc_eq : ∀ r : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r)).card = c r)
    (hc_anti : ∀ i j : Fin q, i ≤ j → c j ≤ c i)
    (hgood : ∀ (k : Nat) (hk : k < t),
      ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c ≤ q - t + k ∨
      t - k ≤ c ⟨k, lt_of_lt_of_le hk htq⟩) :
    ∀ z : Fin n → Fin q, Function.Surjective z → ∃ g : Equiv.Perm (Fin q),
      t ≤ ((Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))).card := by
  intro z hz
  let M : Fin q → Fin q → Nat := fun r j =>
    ((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r ∧ z p = j)).card
  have hrow : ∀ r : Fin q, ∑ j : Fin q, M r j = c r := by
    intro r; rw [← hc_eq r]
    have hpart := Finset.card_eq_sum_card_fiberwise (f := z)
      (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [hpart]; apply Finset.sum_congr rfl; intro j _
    dsimp only [M]; congr 1; ext p; simp [Finset.mem_filter]
  have hcol : ∀ j : Fin q, 1 ≤ ∑ r : Fin q, M r j := by
    intro j
    obtain ⟨p, hp⟩ := hz j
    have h1 : 1 ≤ M (σ.symm (x p)) j :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Equiv.apply_symm_apply σ (x p)).symm, hp⟩⟩
    exact h1.trans (Finset.single_le_sum (f := fun r => M r j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have hdiag : ∀ g : Equiv.Perm (Fin q), ∑ r : Fin q, M r (g r) =
      ((Finset.univ : Finset (Fin n)).filter (fun p => x p = (g.symm.trans σ) (z p))).card := by
    intro g
    have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n => σ.symm (x p))
      (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = (g.symm.trans σ) (z p)))
      (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
    rw [hpart]; apply Finset.sum_congr rfl; intro r _
    dsimp only [M]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.trans_apply]
    constructor
    · rintro ⟨h1, h2⟩; rw [h1, h2, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have hxr : x p = σ r := (Equiv.symm_apply_eq σ).mp h2
      rw [hxr] at h1
      have hg : r = g.symm (z p) := σ.injective h1
      exact ⟨hxr, ((Equiv.eq_symm_apply g).mp hg).symm⟩
  obtain ⟨u, w, g, hle, hsum⟩ := hungarian_duality M
  refine ⟨g.symm.trans σ, ?_⟩
  rw [← hdiag g]
  by_contra hlt_t
  have hsum_le : (∑ r : Fin q, u r) + (∑ j : Fin q, w j) ≤ ((t - 1 : Nat) : ℤ) := by
    rw [hsum, ← Nat.cast_sum]
    omega
  obtain ⟨j0, _, hj0_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q)) w
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let m0 := w j0
  let u' : Fin q → ℤ := fun r => u r + m0
  let w' : Fin q → ℤ := fun j => w j - m0
  have hw'_nonneg : ∀ j : Fin q, (0 : ℤ) ≤ w' j := fun j => by
    dsimp [w', m0]; have := hj0_min j (Finset.mem_univ j); omega
  have hw'_j0 : w' j0 = 0 := by dsimp [w', m0]; omega
  have hle' : ∀ r j, (M r j : ℤ) ≤ u' r + w' j := fun r j => by
    dsimp [u', w']; have := hle r j; omega
  have hu'_nonneg : ∀ r : Fin q, (0 : ℤ) ≤ u' r := fun r => by
    have h1 := hle' r j0; rw [hw'_j0] at h1; omega
  have htot' : (∑ r : Fin q, u' r) + (∑ j : Fin q, w' j) ≤ ((t - 1 : Nat) : ℤ) := by
    have hu_eq : ∑ r : Fin q, u' r = (∑ r : Fin q, u r) + (q : ℤ) * m0 := by
      dsimp [u']; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hw_eq : ∑ j : Fin q, w' j = (∑ j : Fin q, w j) - (q : ℤ) * m0 := by
      dsimp [w']; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    omega
  let Pset := (Finset.univ : Finset (Fin q)).filter (fun r => 0 < u' r)
  let Zcol := (Finset.univ : Finset (Fin q)).filter (fun j => w' j = 0)
  let k := Pset.card
  let v := (∑ j : Fin q, w' j).toNat
  have hv_nonneg : (0 : ℤ) ≤ ∑ j : Fin q, w' j := Finset.sum_nonneg fun j _ => hw'_nonneg j
  have hv_eq : (v : ℤ) = ∑ j : Fin q, w' j := Int.toNat_of_nonneg hv_nonneg
  have hk_le_u : (k : ℤ) ≤ ∑ r : Fin q, u' r := by
    have h1 : ∑ r : Fin q, (if 0 < u' r then (1 : ℤ) else 0) ≤ ∑ r : Fin q, u' r :=
      Finset.sum_le_sum fun r _ => by have := hu'_nonneg r; split_ifs <;> omega
    have h2 : ∑ r : Fin q, (if 0 < u' r then (1 : ℤ) else 0) = (k : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const]; simp [k, Pset]
    omega
  have hkv_le : k + v ≤ t - 1 := by omega
  have hk_lt_t : k < t := by omega
  have hv'_le : v ≤ t - 1 - k := by omega
  have hZcol_card : q - v ≤ Zcol.card := by
    have hpos_col : ((Finset.univ : Finset (Fin q)).filter (fun j => ¬ w' j = 0)).card ≤ v := by
      have h1 : ∑ j : Fin q, (if ¬ w' j = 0 then (1 : ℤ) else 0) ≤ ∑ j : Fin q, w' j :=
        Finset.sum_le_sum fun j _ => by have := hw'_nonneg j; split_ifs <;> omega
      have h2 : ∑ j : Fin q, (if ¬ w' j = 0 then (1 : ℤ) else 0) =
          (((Finset.univ : Finset (Fin q)).filter (fun j => ¬ w' j = 0)).card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const]; simp
      omega
    have htot_col := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := fun j => w' j = 0)
    rw [Finset.card_univ, Fintype.card_fin] at htot_col
    dsimp [Zcol]; omega
  have hPset_sum : Zcol.card ≤ Pset.sum c := by
    have h1 : Zcol.card ≤ Zcol.sum (fun j => (Finset.univ : Finset (Fin q)).sum (fun r => M r j)) := by
      calc Zcol.card = Zcol.sum (fun _ => 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hcol j
    have h2 : Zcol.sum (fun j => (Finset.univ : Finset (Fin q)).sum (fun r => M r j)) =
        Zcol.sum (fun j => Pset.sum (fun r => M r j)) := by
      apply Finset.sum_congr rfl; intro j hj
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hrP
      have hu0 : u' r = 0 := by
        have hpos : ¬ (0 < u' r) := fun h => hrP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hnn := hu'_nonneg r; omega
      have hw0 : w' j = 0 := (Finset.mem_filter.mp hj).2
      have hle0 := hle' r j
      omega
    have h3 : Zcol.sum (fun j => Pset.sum (fun r => M r j)) ≤ Pset.sum c := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum; intro r _
      rw [← hrow r]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    omega
  have hSk_ge_Pset : Pset.sum c ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c := by
    let TopK := (Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)
    have hTopK_card : TopK.card = k := by
      trans (Finset.univ : Finset (Fin k)).card
      · symm
        refine Finset.card_bij (fun (i : Fin k) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
        · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
        · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rw [Finset.card_univ, Fintype.card_fin]
    have hdiff_eq : (Pset \ TopK).card = (TopK \ Pset).card := by
      have h1 := Finset.card_sdiff_add_card_inter Pset TopK
      have h2 := Finset.card_sdiff_add_card_inter TopK Pset
      rw [Finset.inter_comm] at h2
      omega
    have hP_split : Pset.sum c = (Pset ∩ TopK).sum c + (Pset \ TopK).sum c := by
      have hd : Disjoint (Pset ∩ TopK) (Pset \ TopK) := by
        rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu : (Pset ∩ TopK) ∪ (Pset \ TopK) = Pset := by
        ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases h : r ∈ TopK <;> tauto
      rw [← Finset.sum_union hd, hu]
    have hT_split : TopK.sum c = (Pset ∩ TopK).sum c + (TopK \ Pset).sum c := by
      have hd : Disjoint (TopK ∩ Pset) (TopK \ Pset) := by
        rw [Finset.disjoint_left]; intro r h1 h2; exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu : (TopK ∩ Pset) ∪ (TopK \ Pset) = TopK := by
        ext r; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; by_cases h : r ∈ Pset <;> tauto
      rw [Finset.inter_comm, ← Finset.sum_union hd, hu]
    rw [hP_split, hT_split]
    apply Nat.add_le_add_left
    let rk : Fin q := ⟨k, by omega⟩
    have hle_rk : (Pset \ TopK).sum c ≤ (Pset \ TopK).card * c rk := by
      calc (Pset \ TopK).sum c ≤ (Pset \ TopK).sum (fun _ => c rk) := by
            apply Finset.sum_le_sum; intro r hr
            have hnotT : ¬ (r.val < k) := fun h => (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact hc_anti rk r (Fin.le_def.mpr (by dsimp [rk]; omega))
        _ = (Pset \ TopK).card * c rk := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    have hge_rk : (TopK \ Pset).card * c rk ≤ (TopK \ Pset).sum c := by
      calc (TopK \ Pset).card * c rk = (TopK \ Pset).sum (fun _ => c rk) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        _ ≤ (TopK \ Pset).sum c := by
            apply Finset.sum_le_sum; intro r hr
            have hT : r.val < k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
            exact hc_anti r rk (Fin.le_def.mpr (by dsimp [rk]; omega))
    rw [hdiff_eq] at hle_rk
    exact hle_rk.trans hge_rk
  have hck_le : c ⟨k, by omega⟩ ≤ v := by
    by_contra hgt
    have hsub : (Finset.univ : Finset (Fin q)).filter (fun r => r.val ≤ k) ⊆ Pset := by
      intro r hr
      have hrk : r.val ≤ k := (Finset.mem_filter.mp hr).2
      have hcr_gt : v < c r := lt_of_lt_of_le (by omega) (hc_anti r ⟨k, by omega⟩ (Fin.le_def.mpr hrk))
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hu0
      have hu_eq0 : u' r = 0 := by have := hu'_nonneg r; omega
      have hsum_r : (c r : ℤ) ≤ ∑ j : Fin q, (u' r + w' j) := by
        rw [← hrow r, Nat.cast_sum]
        exact Finset.sum_le_sum fun j _ => hle' r j
      simp only [hu_eq0, zero_add] at hsum_r
      omega
    have hcard_le1 : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val ≤ k)).card = k + 1 := by
      trans (Finset.univ : Finset (Fin (k + 1))).card
      · symm
        refine Finset.card_bij (fun (i : Fin (k + 1)) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
        · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩
        · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
        · intro r hr; exact ⟨⟨r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · rw [Finset.card_univ, Fintype.card_fin]
    have hcard_le := Finset.card_le_card hsub
    rw [hcard_le1] at hcard_le
    dsimp [k] at hcard_le
    omega
  rcases hgood k hk_lt_t with h1 | h2
  · omega
  · omega

open Classical in
private lemma antitone_interp {q : Nat} (L U : Fin q → Nat)
    (hL : ∀ i j : Fin q, i ≤ j → L j ≤ L i)
    (hU : ∀ i j : Fin q, i ≤ j → U j ≤ U i)
    (hLU : ∀ r : Fin q, L r ≤ U r)
    (n : Nat) (hn1 : (Finset.univ : Finset (Fin q)).sum L ≤ n)
    (hn2 : n ≤ (Finset.univ : Finset (Fin q)).sum U) :
    ∃ c : Fin q → Nat, (∀ i j : Fin q, i ≤ j → c j ≤ c i) ∧
      (∀ r : Fin q, L r ≤ c r ∧ c r ≤ U r) ∧ (Finset.univ : Finset (Fin q)).sum c = n := by
  have hstep : ∀ δ : Nat, (Finset.univ : Finset (Fin q)).sum L + δ ≤ (Finset.univ : Finset (Fin q)).sum U →
      ∃ c : Fin q → Nat, (∀ i j : Fin q, i ≤ j → c j ≤ c i) ∧
        (∀ r : Fin q, L r ≤ c r ∧ c r ≤ U r) ∧
        (Finset.univ : Finset (Fin q)).sum c = (Finset.univ : Finset (Fin q)).sum L + δ := by
    intro δ
    induction δ with
    | zero =>
      intro _; exact ⟨L, hL, fun r => ⟨le_rfl, hLU r⟩, by simp⟩
    | succ δ ih =>
      intro hle
      obtain ⟨c, hc_anti, hc_bnd, hc_sum⟩ := ih (by omega)
      have hex : ∃ r : Fin q, c r < U r := by
        by_contra hall
        have hge : ∀ r : Fin q, U r ≤ c r := fun r => by
          by_contra hlt; exact hall ⟨r, by omega⟩
        have hsum_ge : (Finset.univ : Finset (Fin q)).sum U ≤ (Finset.univ : Finset (Fin q)).sum c :=
          Finset.sum_le_sum fun r _ => hge r
        omega
      let S := (Finset.univ : Finset (Fin q)).filter (fun r => c r < U r)
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
      obtain ⟨r0, hr0_mem, hr0_min⟩ := Finset.exists_min_image S (fun r : Fin q => r.val) hSne
      have hr0_lt : c r0 < U r0 := (Finset.mem_filter.mp hr0_mem).2
      let c' : Fin q → Nat := fun r => if r = r0 then c r + 1 else c r
      refine ⟨c', ?_, ?_, ?_⟩
      · intro i j hij
        dsimp [c']
        by_cases hi : i = r0 <;> by_cases hj : j = r0
        · rw [if_pos hi, if_pos hj, hi, hj]
        · rw [if_pos hi, if_neg hj]
          have := hc_anti i j hij; omega
        · rw [if_neg hi, if_pos hj]
          have hilt : i.val < r0.val := by
            rw [← hj]; exact lt_of_le_of_ne hij (fun h => hi (hj ▸ Fin.ext h))
          have hi_eq : c i = U i := by
            have hle_i := (hc_bnd i).2
            by_contra hne
            have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            have := hr0_min i hi_mem
            omega
          have hUi_ge : U r0 ≤ U i := hU i r0 (hj ▸ hij)
          rw [hj]; omega
        · rw [if_neg hi, if_neg hj]; exact hc_anti i j hij
      · intro r
        dsimp [c']
        have := hc_bnd r
        split_ifs with hr
        · subst hr; omega
        · exact this
      · have hrew : ∀ r : Fin q, c' r = c r + if r = r0 then 1 else 0 := fun r => by
          dsimp [c']; split_ifs <;> omega
        simp_rw [hrew, Finset.sum_add_distrib]
        have h1 : (Finset.univ : Finset (Fin q)).sum (fun r => if r = r0 then 1 else 0) = 1 := by
          rw [Finset.sum_eq_single r0]
          · simp
          · intro r _ hr; rw [if_neg hr]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        rw [h1, hc_sum]; omega
  obtain ⟨c, h1, h2, h3⟩ := hstep (n - (Finset.univ : Finset (Fin q)).sum L) (by omega)
  exact ⟨c, h1, h2, by omega⟩

open Classical in
private lemma main_thm (n q : Nat) (hq : 2 ≤ q) (hqn : q ≤ n) (t : Nat) :
    let W := Fin n → Fin q
    let agree := fun (x z : W) (g : Equiv.Perm (Fin q)) =>
      ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card
    let h := min t (q - 1)
    let tri := fun k : Nat => k * (k + 1) / 2
    (∃ x : W, ∀ z : W, Function.Surjective z → ∃ g : Equiv.Perm (Fin q), t ≤ agree x z g) ↔
      q * (t - h) + tri h ≤ n ∨
        (t ≤ q ∧ ∃ j : Nat, j < t ∧
          let d := t - j - 1
          let b := max 1 d
          let P := q - t + j
          j * b ≤ P ∧ (j + 1) * b + tri d ≤ n ∧
            n ≤ (if j = 0 then q * (q - 1) else P + (q - j) * (P / j))) := by
  intro W agree h tri
  have hq_pos : 0 < q := by omega
  by_cases ht0 : t = 0
  · subst ht0
    have hh0 : h = 0 := by dsimp [h]; omega
    rw [hh0]
    constructor
    · intro _; left; simp [tri]
    · intro _; exact ⟨fun _ => ⟨0, hq_pos⟩, fun _ _ => ⟨1, Nat.zero_le _⟩⟩
  · have ht1 : 1 ≤ t := by omega
    constructor
    · rintro ⟨x, hx⟩
      let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
      by_cases hbig : ∃ i0 : Fin q, q ≤ a i0
      · left
        apply ord_lower_bound n q t hq ht1 x
        intro v hv
        by_contra hlt
        obtain ⟨z, hz_le, hz_surj⟩ := aligned_even_z n q hq x (t - 1) v hv (by omega)
        obtain ⟨g, hg⟩ := hx z (hz_surj hbig)
        have := hz_le g
        dsimp only [agree] at hg
        omega
      · right
        have ha_lt : ∀ i : Fin q, a i < q := fun i => by
          by_contra hge; exact hbig ⟨i, by omega⟩
        obtain ⟨σ, hσ_anti⟩ := exists_sorted_perm a
        let c : Fin q → Nat := fun r => a (σ r)
        have hc_eq : ∀ r : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun p => x p = σ r)).card = c r :=
          fun _ => rfl
        have hc_lt : ∀ r : Fin q, c r < q := fun r => ha_lt (σ r)
        have hsum_c : (Finset.univ : Finset (Fin q)).sum c = n := by
          have hpart := Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n => σ.symm (x p))
            (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin q))) (fun _ _ => Finset.mem_univ _)
          rw [Finset.card_univ, Fintype.card_fin] at hpart
          rw [hpart]; apply Finset.sum_congr rfl; intro r _
          rw [← hc_eq r]; congr 1; ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Equiv.symm_apply_eq σ).symm
        have htq : t ≤ q := by
          by_contra hgt
          have htop_q : q - 0 ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < q)).sum c := by
            have hfeq : (Finset.univ : Finset (Fin q)).filter (fun r => r.val < q) = Finset.univ := by
              ext r; simp [r.isLt]
            rw [hfeq, hsum_c]; omega
          obtain ⟨z, hz_surj, hz_le⟩ := cyclic_fill_bad n q hq hqn x σ c hc_eq hc_lt q 0 le_rfl hq_pos htop_q
            (fun r hr => absurd r.isLt (not_lt.mpr hr))
          obtain ⟨g, hg⟩ := hx z hz_surj
          have := hz_le g
          dsimp only [agree] at hg
          omega
        refine ⟨htq, ?_⟩
        have hcond : ∀ (k : Nat) (hk : k < t),
            ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c ≤ q - t + k ∨
            t - k ≤ c ⟨k, lt_of_lt_of_le hk htq⟩ := by
          intro k hk
          by_contra hnot
          have h1 : q - (t - 1 - k) ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c := by omega
          have h2 : ∀ r : Fin q, k ≤ r.val → c r ≤ t - 1 - k := fun r hr => by
            have := hσ_anti ⟨k, by omega⟩ r (Fin.le_def.mpr hr)
            dsimp only [c] at hnot this ⊢; omega
          obtain ⟨z, hz_surj, hz_le⟩ := cyclic_fill_bad n q hq hqn x σ c hc_eq hc_lt k (t - 1 - k) (by omega) (by omega) h1 h2
          obtain ⟨g, hg⟩ := hx z hz_surj
          have := hz_le g
          dsimp only [agree] at hg
          omega
        have hc_pos : ∀ r : Fin q, r.val < t → 1 ≤ c r := by
          have hlast_pos : 1 ≤ c ⟨t - 1, by omega⟩ := by
            rcases hcond (t - 1) (by omega) with hS | hc
            · by_contra hz0
              have hc0 : c ⟨t - 1, by omega⟩ = 0 := by omega
              have hrest0 : ∀ r : Fin q, t - 1 ≤ r.val → c r = 0 := fun r hr => by
                have := hσ_anti ⟨t - 1, by omega⟩ r (Fin.le_def.mpr hr); dsimp only [c] at hc0 this ⊢; omega
              have hS_eq : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < t - 1)).sum c = n := by
                rw [← hsum_c]
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro r _ hr
                exact hrest0 r (by by_contra hlt; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
              omega
            · omega
          intro r hr
          exact hlast_pos.trans (hσ_anti r ⟨t - 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega)))
        let A := (Finset.range t).filter (fun k =>
          ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c ≤ q - t + k)
        have h0A : 0 ∈ A := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1, ?_⟩
          have hempty : (Finset.univ : Finset (Fin q)).filter (fun r => r.val < 0) = ∅ := by ext r; simp
          rw [hempty, Finset.sum_empty]; omega
        obtain ⟨j, hjA, hjmax⟩ := Finset.exists_max_image A id ⟨0, h0A⟩
        have hjt : j < t := Finset.mem_range.mp (Finset.mem_filter.mp hjA).1
        have hSj_le : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum c ≤ q - t + j :=
          (Finset.mem_filter.mp hjA).2
        let d := t - j - 1
        let b := max 1 d
        let P := q - t + j
        have htail_ge : ∀ (k : Nat), j < k → ∀ (hkt : k < t), t - k ≤ c ⟨k, lt_of_lt_of_le hkt htq⟩ := by
          intro k hjk hkt
          rcases hcond k hkt with hS | hc
          · have hkA : k ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkt, hS⟩
            have := hjmax k hkA
            dsimp at this; omega
          · exact hc
        have hcj_ge_b : b ≤ c ⟨j, by omega⟩ := by
          have h1 : 1 ≤ c ⟨j, by omega⟩ := hc_pos ⟨j, by omega⟩ hjt
          dsimp [b]
          apply max_le h1
          by_cases hd0 : d = 0
          · omega
          · have hlt : j + 1 < t := by dsimp [d] at hd0; omega
            have hge := htail_ge (j + 1) (by omega) hlt
            have hanti := hσ_anti ⟨j, by omega⟩ ⟨j + 1, by omega⟩ (Fin.le_def.mpr (by dsimp; omega))
            dsimp [c, d] at hge hanti ⊢; omega
        have hjb_le_P : j * b ≤ P := by
          have h1 : j * b ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum c := by
            have hcard : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).card = j := by
              trans (Finset.univ : Finset (Fin j)).card
              · symm
                refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
                · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rw [Finset.card_univ, Fintype.card_fin]
            calc j * b = ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum (fun _ => b) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard]
              _ ≤ _ := Finset.sum_le_sum fun r hr =>
                  hcj_ge_b.trans (hσ_anti r ⟨j, by omega⟩ (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hr).2; dsimp; omega)))
          exact h1.trans hSj_le
        have hlb_n : (j + 1) * b + tri d ≤ n := by
          let S1 := (Finset.univ : Finset (Fin q)).filter (fun r => r.val ≤ j)
          let S2 := (Finset.univ : Finset (Fin q)).filter (fun r => j < r.val ∧ r.val < t)
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro r h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hS1_ge : (j + 1) * b ≤ S1.sum c := by
            have hcard : S1.card = j + 1 := by
              trans (Finset.univ : Finset (Fin (j + 1))).card
              · symm
                refine Finset.card_bij (fun (i : Fin (j + 1)) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩
                · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                · intro r hr; exact ⟨⟨r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rw [Finset.card_univ, Fintype.card_fin]
            calc (j + 1) * b = S1.sum (fun _ => b) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard]
              _ ≤ S1.sum c := Finset.sum_le_sum fun r hr =>
                  hcj_ge_b.trans (hσ_anti r ⟨j, by omega⟩ (Fin.le_def.mpr (Finset.mem_filter.mp hr).2))
          have hS2_ge : tri d ≤ S2.sum c := by
            dsimp [tri]
            rw [← sum_range_sub d]
            have hbij : (Finset.range d).sum (fun i => d - i) = S2.sum (fun r => t - r.val) := by
              refine Finset.sum_bij (fun i hi => (⟨j + 1 + i, by have := Finset.mem_range.mp hi; dsimp [d] at *; omega⟩ : Fin q)) ?_ ?_ ?_ ?_
              · intro i hi
                have hi_lt : i < d := Finset.mem_range.mp hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [d] at hi_lt ⊢; omega⟩
              · intro i1 _ i2 _ heq
                have := congrArg (fun (y : Fin q) => y.val) heq; dsimp at this; omega
              · intro r hr
                have hr2 := (Finset.mem_filter.mp hr).2
                refine ⟨r.val - (j + 1), Finset.mem_range.mpr (by dsimp [d]; omega), Fin.ext (by dsimp; omega)⟩
              · intro i hi
                have hi_lt : i < d := Finset.mem_range.mp hi
                dsimp [d] at hi_lt ⊢; omega
            rw [hbij]
            apply Finset.sum_le_sum; intro r hr
            have hr2 := (Finset.mem_filter.mp hr).2
            exact htail_ge r.val hr2.1 hr2.2
          have hsub_n : S1.sum c + S2.sum c ≤ n := by
            rw [← hsum_c, ← Finset.sum_union hdisj]
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          omega
        have hub_n : n ≤ if j = 0 then q * (q - 1) else P + (q - j) * (P / j) := by
          by_cases hj0 : j = 0
          · rw [if_pos hj0, ← hsum_c]
            calc (Finset.univ : Finset (Fin q)).sum c
                ≤ (Finset.univ : Finset (Fin q)).sum (fun _ => q - 1) :=
                  Finset.sum_le_sum fun r _ => by have := hc_lt r; dsimp only [c] at this ⊢; omega
              _ = q * (q - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
          · rw [if_neg hj0]
            have hj_pos : 0 < j := by omega
            have hcjm1 : c ⟨j - 1, by omega⟩ ≤ P / j := by
              have hmul : j * c ⟨j - 1, by omega⟩ ≤ P := by
                have hcard : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).card = j := by
                  trans (Finset.univ : Finset (Fin j)).card
                  · symm
                    refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
                    · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                    · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
                  · rw [Finset.card_univ, Fintype.card_fin]
                have h1 : j * c ⟨j - 1, by omega⟩ ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum c := by
                  calc j * c ⟨j - 1, by omega⟩ = ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum (fun _ => c ⟨j - 1, by omega⟩) := by
                        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard]
                    _ ≤ _ := Finset.sum_le_sum fun r hr =>
                        hσ_anti r ⟨j - 1, by omega⟩ (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hr).2; dsimp; omega))
                exact h1.trans hSj_le
              exact (Nat.le_div_iff_mul_le hj_pos).mpr (by rw [Nat.mul_comm]; exact hmul)
            have hsplit : n = ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum c +
                ((Finset.univ : Finset (Fin q)).filter (fun r => ¬ r.val < j)).sum c := by
              rw [← hsum_c]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
            have hcard_rest : ((Finset.univ : Finset (Fin q)).filter (fun r => ¬ r.val < j)).card = q - j := by
              have hcard_lt : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).card = j := by
                trans (Finset.univ : Finset (Fin j)).card
                · symm
                  refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
                  · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                  · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · rw [Finset.card_univ, Fintype.card_fin]
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q))) (p := fun r => r.val < j)
              rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at htot
              omega
            have hrest_le : ((Finset.univ : Finset (Fin q)).filter (fun r => ¬ r.val < j)).sum c ≤ (q - j) * (P / j) := by
              calc ((Finset.univ : Finset (Fin q)).filter (fun r => ¬ r.val < j)).sum c
                  ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => ¬ r.val < j)).sum (fun _ => P / j) :=
                    Finset.sum_le_sum fun r hr =>
                      (hσ_anti ⟨j - 1, by omega⟩ r (Fin.le_def.mpr (by have := (Finset.mem_filter.mp hr).2; dsimp; omega))).trans hcjm1
                _ = (q - j) * (P / j) := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hcard_rest]
            omega
        exact ⟨j, hjt, hjb_le_P, hlb_n, hub_n⟩
    · rintro (hord | ⟨htq, j, hjt, hjb_le_P, hlb_n, hub_n⟩)
      · obtain ⟨x, hx⟩ := ord_exists_word n q t hq ht1 hord
        exact ⟨x, fun z _ => hx z⟩
      · let d := t - j - 1
        let b := max 1 d
        let P := q - t + j
        have hb1 : 1 ≤ b := le_max_left 1 d
        have hdb : d ≤ b := le_max_right 1 d
        let L : Fin q → Nat := fun r =>
          if r.val ≤ j then b
          else if r.val < t then t - r.val
          else 0
        have hL_anti : ∀ i1 i2 : Fin q, i1 ≤ i2 → L i2 ≤ L i1 := by
          intro i1 i2 h12
          dsimp [L]
          by_cases h1 : i1.val ≤ j <;> by_cases h2 : i2.val ≤ j
          · rw [if_pos h1, if_pos h2]
          · rw [if_pos h1, if_neg h2]
            split_ifs with h2t
            · dsimp [d] at hdb; omega
            · exact Nat.zero_le _
          · exfalso; exact h1 (le_trans (Fin.le_def.mp h12) h2)
          · rw [if_neg h1, if_neg h2]
            split_ifs <;> omega
        have hL_sum : (Finset.univ : Finset (Fin q)).sum L = (j + 1) * b + tri d := by
          let S1 := (Finset.univ : Finset (Fin q)).filter (fun r => r.val ≤ j)
          let S2 := (Finset.univ : Finset (Fin q)).filter (fun r => j < r.val ∧ r.val < t)
          have hdisj : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]; intro r h1 h2
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          have hsub : (Finset.univ : Finset (Fin q)).sum L = (S1 ∪ S2).sum L := by
            symm; apply Finset.sum_subset (Finset.subset_univ _)
            intro r _ hr
            have h1 : ¬ r.val ≤ j := fun h => hr (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            have h2 : ¬ r.val < t := fun h => hr (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h⟩))
            simp only [L, if_neg h1, if_neg h2]
          rw [hsub, Finset.sum_union hdisj]
          have hS1 : S1.sum L = (j + 1) * b := by
            have h1 : ∀ r ∈ S1, L r = b := fun r hr => by dsimp [L]; rw [if_pos (Finset.mem_filter.mp hr).2]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            congr 1
            trans (Finset.univ : Finset (Fin (j + 1))).card
            · symm
              refine Finset.card_bij (fun (i : Fin (j + 1)) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
              · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩
              · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
              · intro r hr; exact ⟨⟨r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · rw [Finset.card_univ, Fintype.card_fin]
          have hS2 : S2.sum L = tri d := by
            have h1 : ∀ r ∈ S2, L r = t - r.val := fun r hr => by
              have hr2 := (Finset.mem_filter.mp hr).2
              dsimp [L]; rw [if_neg (by omega), if_pos hr2.2]
            rw [Finset.sum_congr rfl h1]
            dsimp [tri]; rw [← sum_range_sub d]
            symm
            refine Finset.sum_bij (fun i hi => (⟨j + 1 + i, by have := Finset.mem_range.mp hi; dsimp [d] at *; omega⟩ : Fin q)) ?_ ?_ ?_ ?_
            · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp hi; dsimp [d] at *; omega⟩
            · intro i1 _ i2 _ heq; have := congrArg (fun (y : Fin q) => y.val) heq; dsimp at this; omega
            · intro r hr; have hr2 := (Finset.mem_filter.mp hr).2
              exact ⟨r.val - (j + 1), Finset.mem_range.mpr (by dsimp [d]; omega), Fin.ext (by dsimp; omega)⟩
            · intro i hi; have := Finset.mem_range.mp hi; dsimp [d] at *; omega
          rw [hS1, hS2]
        let U : Fin q → Nat := fun r =>
          if j = 0 then q - 1
          else if r.val < P % j then P / j + 1
          else P / j
        have hU_anti : ∀ i1 i2 : Fin q, i1 ≤ i2 → U i2 ≤ U i1 := by
          intro i1 i2 h12
          dsimp [U]
          by_cases hj0 : j = 0
          · rw [if_pos hj0, if_pos hj0]
          · rw [if_neg hj0, if_neg hj0]
            split_ifs <;> omega
        have hLU : ∀ r : Fin q, L r ≤ U r := by
          intro r
          dsimp [L, U]
          by_cases hj0 : j = 0
          · rw [if_pos hj0]
            split_ifs <;> dsimp [b, d] at * <;> omega
          · rw [if_neg hj0]
            have hj_pos : 0 < j := by omega
            have hbQ : b ≤ P / j := (Nat.le_div_iff_mul_le hj_pos).mpr (by rw [Nat.mul_comm]; exact hjb_le_P)
            split_ifs <;> dsimp [d] at hdb <;> omega
        have hU_sum : (Finset.univ : Finset (Fin q)).sum U =
            if j = 0 then q * (q - 1) else P + (q - j) * (P / j) := by
          by_cases hj0 : j = 0
          · rw [if_pos hj0]
            have h1 : ∀ r : Fin q, U r = q - 1 := fun r => by dsimp [U]; rw [if_pos hj0]
            rw [Finset.sum_congr rfl (fun r _ => h1 r), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
          · rw [if_neg hj0]
            have hj_pos : 0 < j := by omega
            have hR_lt : P % j < j := Nat.mod_lt P hj_pos
            have hrew : ∀ r : Fin q, U r = P / j + if r.val < P % j then 1 else 0 := fun r => by
              dsimp [U]; rw [if_neg hj0]; split_ifs <;> omega
            rw [Finset.sum_congr rfl (fun r _ => hrew r), Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
            have hcard_R : (Finset.univ : Finset (Fin q)).sum (fun r => if r.val < P % j then 1 else 0) = P % j := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
              trans (Finset.univ : Finset (Fin (P % j))).card
              · symm
                refine Finset.card_bij (fun (i : Fin (P % j)) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
                · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · rw [Finset.card_univ, Fintype.card_fin]
            rw [hcard_R]
            have hd := Nat.div_add_mod P j
            have hsplit_q : q * (P / j) = j * (P / j) + (q - j) * (P / j) := by
              rw [← Nat.add_mul]; congr 1; omega
            omega
        obtain ⟨c, hc_anti, hc_bnd, hc_sum⟩ := antitone_interp L U hL_anti hU_anti hLU n (by rw [hL_sum]; exact hlb_n) (by rw [hU_sum]; exact hub_n)
        have hcard_sig : Fintype.card (Sigma (fun r : Fin q => Fin (c r))) = n := by
          rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hc_sum
        let eqvN : Fin n ≃ Sigma (fun r : Fin q => Fin (c r)) :=
          Classical.choice (Fintype.card_eq.mp (by rw [Fintype.card_fin, hcard_sig]))
        let x : Fin n → Fin q := fun p => (eqvN p).1
        have hx_cnt : ∀ r : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun p => x p = (1 : Equiv.Perm (Fin q)) r)).card = c r := by
          intro r
          trans (Finset.univ : Finset (Fin (c r))).card
          · symm
            refine Finset.card_bij (fun (k : Fin (c r)) _ => eqvN.symm ⟨r, k⟩) ?_ ?_ ?_
            · intro k _
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              dsimp [x]; rw [Equiv.apply_symm_apply]
            · intro k1 _ k2 _ heq
              have h1 : (⟨r, k1⟩ : Sigma (fun r : Fin q => Fin (c r))) = ⟨r, k2⟩ := eqvN.symm.injective heq
              exact eq_of_heq (Sigma.mk.inj h1).2
            · intro p hp
              have hxp : (eqvN p).1 = r := (Finset.mem_filter.mp hp).2
              cases hsig : eqvN p with
              | mk r' k =>
                rw [hsig] at hxp; dsimp at hxp; subst hxp
                refine ⟨k, Finset.mem_univ _, ?_⟩
                rw [← hsig, Equiv.symm_apply_apply]
          · rw [Finset.card_univ, Fintype.card_fin]
        refine ⟨x, surj_duality_fwd n q t hq ht1 htq x 1 c hx_cnt hc_anti ?_⟩
        intro k hkt
        by_cases hkj : k ≤ j
        · left
          by_cases hk0 : k = 0
          · subst hk0
            have hempty : (Finset.univ : Finset (Fin q)).filter (fun r => r.val < 0) = ∅ := by ext r; simp
            rw [hempty, Finset.sum_empty]; omega
          · have hj_pos : 0 < j := by omega
            have hj0 : j ≠ 0 := by omega
            have hbQ : 1 ≤ P / j := by
              have h1 : b ≤ P / j := (Nat.le_div_iff_mul_le hj_pos).mpr (by rw [Nat.mul_comm]; exact hjb_le_P)
              omega
            have hUj : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum U = P := by
              have hR_lt : P % j < j := Nat.mod_lt P hj_pos
              have hrew : ∀ r : Fin q, U r = P / j + if r.val < P % j then 1 else 0 := fun r => by
                dsimp [U]; rw [if_neg hj0]; split_ifs <;> omega
              rw [Finset.sum_congr rfl (fun r _ => hrew r), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
              have hcard_j : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).card = j := by
                trans (Finset.univ : Finset (Fin j)).card
                · symm
                  refine Finset.card_bij (fun (i : Fin j) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
                  · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                  · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · rw [Finset.card_univ, Fintype.card_fin]
              have hcard_R : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum (fun r => if r.val < P % j then 1 else 0) = P % j := by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
                trans (Finset.univ : Finset (Fin (P % j))).card
                · symm
                  refine Finset.card_bij (fun (i : Fin (P % j)) _ => (⟨i.val, by omega⟩ : Fin q)) ?_ ?_ ?_
                  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩, i.isLt⟩
                  · intro i1 _ i2 _ heq; exact Fin.ext (congrArg (fun (y : Fin q) => y.val) heq)
                  · intro r hr; exact ⟨⟨r.val, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
                · rw [Finset.card_univ, Fintype.card_fin]
              rw [hcard_j, hcard_R]
              exact Nat.div_add_mod P j
            have hsplit_j : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < j)).sum U =
                ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum U +
                ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val ∧ r.val < j)).sum U := by
              rw [← Finset.sum_union]
              · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · rw [Finset.disjoint_left]; intro r h1 h2
                have := (Finset.mem_filter.mp h1).2
                have := (Finset.mem_filter.mp h2).2
                omega
            have hmid_ge : j - k ≤ ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val ∧ r.val < j)).sum U := by
              have hcard_m : ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val ∧ r.val < j)).card = j - k := by
                trans (Finset.univ : Finset (Fin (j - k))).card
                · symm
                  refine Finset.card_bij (fun (i : Fin (j - k)) _ => (⟨k + i.val, by have := i.isLt; omega⟩ : Fin q)) ?_ ?_ ?_
                  · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; have := i.isLt; omega⟩
                  · intro i1 _ i2 _ heq; have := congrArg (fun (y : Fin q) => y.val) heq; dsimp at this; exact Fin.ext (by omega)
                  · intro r hr; have hr2 := (Finset.mem_filter.mp hr).2
                    exact ⟨⟨r.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
                · rw [Finset.card_univ, Fintype.card_fin]
              calc j - k = ((Finset.univ : Finset (Fin q)).filter (fun r => k ≤ r.val ∧ r.val < j)).sum (fun _ => 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, hcard_m]
                _ ≤ _ := Finset.sum_le_sum fun r _ => by simp only [U, if_neg hj0]; split_ifs <;> omega
            have hc_le_U : ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum c ≤
                ((Finset.univ : Finset (Fin q)).filter (fun r => r.val < k)).sum U :=
              Finset.sum_le_sum fun r _ => (hc_bnd r).2
            dsimp [P] at hUj
            omega
        · right
          have hge := (hc_bnd ⟨k, by omega⟩).1
          dsimp [L] at hge
          rw [if_neg (by omega), if_pos hkt] at hge
          exact hge

open Classical in
private lemma main_thm_wrap (n q : Nat) (hq : 2 ≤ q) (hqn : q ≤ n) (t : Nat)
    (agree0 : (Fin n → Fin q) → (Fin n → Fin q) → Equiv.Perm (Fin q) → Nat)
    (hagree0 : ∀ x z g, agree0 x z g = ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card) :
    let h := min t (q - 1)
    let tri := fun k : Nat => k * (k + 1) / 2
    (∃ x : Fin n → Fin q, ∀ z : Fin n → Fin q, Function.Surjective z →
      ∃ g : Equiv.Perm (Fin q), t ≤ agree0 x z g) ↔
    q * (t - h) + tri h ≤ n ∨
      (t ≤ q ∧ ∃ j : Nat, j < t ∧
        let d := t - j - 1
        let b := max 1 d
        let P := q - t + j
        j * b ≤ P ∧ (j + 1) * b + tri d ≤ n ∧
          n ≤ (if j = 0 then q * (q - 1) else P + (q - j) * (P / j))) := by
  have hag : agree0 = fun x z g => ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card :=
    funext fun x => funext fun z => funext fun g => hagree0 x z g
  subst hag
  exact main_thm n q hq hqn t

end PEqualNP.Outside.L_meta_69722_aux

theorem PEqualNP.Outside.L_meta_69722 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q →
  let W := Fin n → Fin q
  let agree := fun (x z : W) (g : Equiv.Perm (Fin q)) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card
  q ≤ n → ∀ t : Nat,
    let h := min t (q-1)
    let tri := fun k : Nat => k*(k+1)/2
    (∃ x : W, ∀ z : W, Function.Surjective z →
      ∃ g : Equiv.Perm (Fin q), t ≤ agree x z g) ↔
    q*(t-h) + tri h ≤ n ∨
      (t ≤ q ∧ ∃ j : Nat, j < t ∧
        let d := t-j-1
        let b := max 1 d
        let P := q-t+j
        j*b ≤ P ∧ (j+1)*b + tri d ≤ n ∧
          n ≤ (if j = 0 then q*(q-1) else P+(q-j)*(P/j)))) := by
  intro n q hq W agree hqn t
  dsimp only
  convert PEqualNP.Outside.L_meta_69722_aux.main_thm_wrap n q hq hqn t agree
    (fun x z g => congrArg Finset.card (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
