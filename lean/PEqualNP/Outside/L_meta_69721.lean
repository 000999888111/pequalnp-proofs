import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

namespace PEqualNP.Outside.L_meta_69721_aux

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
  have hmul_comm : q * (a / q) + a % q = a := hd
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
private lemma part1 (n q : Nat) (hq : 2 ≤ q) (x : Fin n → Fin q) (D : Nat) :
    let W := Fin n → Fin q
    let agree := fun (x z : W) (g : Equiv.Perm (Fin q)) =>
      ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card
    let colors := (Finset.univ : Finset (Fin q))
    let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
    (∃ z : W, ∀ g : Equiv.Perm (Fin q), agree x z g ≤ D) ↔
      ∃ v : Nat, v < q ∧
        colors.sum (fun i => a i / q) + v + (colors.filter (fun i => v < a i % q)).card ≤ D := by
  intro W agree colors a
  have hq_pos : 0 < q := by omega
  constructor
  · rintro ⟨z, hz⟩
    let M : Fin q → Fin q → Nat := fun i j =>
      ((Finset.univ : Finset (Fin n)).filter (fun p => x p = i ∧ z p = j)).card
    have hrow : ∀ i : Fin q, ∑ j : Fin q, M i j = a i := by
      intro i
      have hpart := Finset.card_eq_sum_card_fiberwise (f := z)
        (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = i)) (t := colors)
        (fun _ _ => Finset.mem_univ _)
      dsimp only [a]
      rw [hpart]
      apply Finset.sum_congr rfl; intro j _
      dsimp only [M]
      congr 1; ext p; simp [Finset.mem_filter]
    have hdiag : ∀ g : Equiv.Perm (Fin q), ∑ i : Fin q, M i (g i) = agree x z g.symm := by
      intro g
      have hpart := Finset.card_eq_sum_card_fiberwise (f := x)
        (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = g.symm (z p))) (t := colors)
        (fun _ _ => Finset.mem_univ _)
      dsimp only [agree]
      rw [hpart]
      apply Finset.sum_congr rfl; intro i _
      dsimp only [M]
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, h2, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h2, ((Equiv.eq_symm_apply g).mp h1).symm⟩
    obtain ⟨u, w, g, hle, hsum⟩ := hungarian_duality M
    have hsum_le : (∑ i : Fin q, u i) + (∑ j : Fin q, w j) ≤ (D : ℤ) := by
      rw [hsum]
      have h1 : ∑ i : Fin q, (M i (g i) : ℤ) = ((∑ i : Fin q, M i (g i) : Nat) : ℤ) :=
        (Nat.cast_sum _ _).symm
      rw [h1, hdiag g]
      exact Int.ofNat_le.mpr (hz g.symm)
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
    have hsum_tot' : (∑ i : Fin q, u' i) + (v : ℤ) ≤ (D : ℤ) := by
      have hu' : ∑ i : Fin q, u' i = (∑ i : Fin q, u i) + (q : ℤ) * c := by
        dsimp [u']
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp only [nsmul_eq_mul]
      omega
    have hrow_u' : ∀ i : Fin q, ((a i / q : Nat) : ℤ) + (if v < a i % q then (1 : ℤ) else 0) ≤ u' i := by
      intro i
      have ha_le : (a i : ℤ) ≤ (q : ℤ) * u' i + (v : ℤ) := by
        have h1 : ∑ j : Fin q, (M i j : ℤ) ≤ ∑ j : Fin q, (u' i + w' j) :=
          Finset.sum_le_sum fun j _ => hle' i j
        have h2 : ∑ j : Fin q, (M i j : ℤ) = (a i : ℤ) := by
          rw [← hrow i, Nat.cast_sum]
        rw [h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hsum_w'] at h1
        exact h1
      have hda : (a i : ℤ) = (q : ℤ) * ((a i / q : Nat) : ℤ) + ((a i % q : Nat) : ℤ) := by
        have h := Nat.div_add_mod (a i) q
        exact_mod_cast h.symm
      by_cases hlt : v < a i % q
      · rw [if_pos hlt]
        by_contra hnot
        have hle1 : u' i ≤ ((a i / q : Nat) : ℤ) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : ℤ) ≤ (q : ℤ))
        omega
      · rw [if_neg hlt]
        by_contra hnot
        have hle1 : u' i + 1 ≤ ((a i / q : Nat) : ℤ) := by omega
        have hmul := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : ℤ) ≤ (q : ℤ))
        rw [mul_add, mul_one] at hmul
        omega
    have hsum_lb : ∑ i : Fin q, (((a i / q : Nat) : ℤ) + (if v < a i % q then (1 : ℤ) else 0)) ≤ ∑ i : Fin q, u' i :=
      Finset.sum_le_sum fun i _ => hrow_u' i
    rw [Finset.sum_add_distrib] at hsum_lb
    have hfilt : ∑ i : Fin q, (if v < a i % q then (1 : ℤ) else 0) =
        ((colors.filter (fun i => v < a i % q)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const]
      simp [colors]
    have hquot : ∑ i : Fin q, ((a i / q : Nat) : ℤ) = ((colors.sum (fun i => a i / q) : Nat) : ℤ) :=
      (Nat.cast_sum _ _).symm
    rw [hfilt, hquot] at hsum_lb
    refine ⟨v, hv_lt, ?_⟩
    omega
  · rintro ⟨v, hv_lt, hv_le⟩
    have hex_eqv : ∀ i : Fin q, Nonempty (Fin (a i) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = i))) :=
      fun i => Fintype.card_eq.mp (by rw [Fintype.card_fin, Fintype.card_coe])
    let eqv : ∀ i : Fin q, Fin (a i) ≃ ↥((Finset.univ : Finset (Fin n)).filter (fun p => x p = i)) :=
      fun i => Classical.choice (hex_eqv i)
    let z : W := fun p =>
      ⟨((eqv (x p)).symm ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val % q, Nat.mod_lt _ hq_pos⟩
    refine ⟨z, fun g => ?_⟩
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
    have hagree : agree x z g =
        colors.sum (fun i => a i / q) + (colors.filter (fun i => (g.symm i).val < a i % q)).card := by
      have hpart := Finset.card_eq_sum_card_fiberwise (f := x)
        (s := (Finset.univ : Finset (Fin n)).filter (fun p => x p = g (z p))) (t := colors)
        (fun _ _ => Finset.mem_univ _)
      rw [show agree x z g = _ from hpart]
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
    have hsub : colors.filter (fun i => (g.symm i).val < a i % q) ⊆
        colors.filter (fun i => (g.symm i).val < v) ∪ colors.filter (fun i => v < a i % q) := by
      intro i hi
      have hlt : (g.symm i).val < a i % q := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_union]
      by_cases h1 : (g.symm i).val < v
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
    have hcard_v : (colors.filter (fun i => (g.symm i).val < v)).card = v := by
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
    omega

open Classical in
private lemma main_thm (n q : Nat) (hq : 2 ≤ q) :
    let W := Fin n → Fin q
    let agree := fun (x z : W) (g : Equiv.Perm (Fin q)) =>
      ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card
    let colors := (Finset.univ : Finset (Fin q))
    (∀ (x : W) (D : Nat),
      let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
      (∃ z : W, ∀ g : Equiv.Perm (Fin q), agree x z g ≤ D) ↔
        ∃ v : Nat, v < q ∧
          colors.sum (fun i => a i / q) + v + (colors.filter (fun i => v < a i % q)).card ≤ D)
    ∧ ∀ t : Nat,
      let h := min t (q - 1)
      (∃ x : W, ∀ z : W, ∃ g : Equiv.Perm (Fin q), t ≤ agree x z g) ↔
        q * (t - h) + h * (h + 1) / 2 ≤ n := by
  intro W agree colors
  have hq_pos : 0 < q := by omega
  refine ⟨fun x D => part1 n q hq x D, fun t => ?_⟩
  intro h
  by_cases ht0 : t = 0
  · subst ht0
    have hh0 : h = 0 := by dsimp [h]; omega
    rw [hh0]
    simp only [Nat.sub_zero, Nat.mul_zero, Nat.zero_add, Nat.zero_mul, Nat.zero_div, Nat.zero_le, iff_true]
    exact ⟨fun _ => ⟨0, hq_pos⟩, fun _ => ⟨1, trivial⟩⟩
  · have ht1 : 1 ≤ t := by omega
    have hh_le_t : h ≤ t := min_le_left t (q - 1)
    have hh_le_q1 : h ≤ q - 1 := min_le_right t (q - 1)
    have hh1 : 1 ≤ h := by dsimp [h]; omega
    constructor
    · rintro ⟨x, hx⟩
      let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
      have hall_v : ∀ v : Nat, v < q →
          t ≤ colors.sum (fun i => a i / q) + v + (colors.filter (fun i => v < a i % q)).card := by
        intro v hv
        by_contra hlt
        have hex_v : ∃ v' : Nat, v' < q ∧
            colors.sum (fun i => a i / q) + v' + (colors.filter (fun i => v' < a i % q)).card ≤ t - 1 :=
          ⟨v, hv, by omega⟩
        obtain ⟨z, hz⟩ := (part1 n q hq x (t - 1)).mpr hex_v
        obtain ⟨g, hg⟩ := hx z
        have hzg := hz g
        dsimp only [agree] at hg hzg
        omega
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
        have hk_le_q1 : k ≤ q - 1 := by omega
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
                have := hall_v v (by omega)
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
    · intro hm_le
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
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin]
        exact hb_sum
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
              rw [hsig] at hxp
              dsimp at hxp
              subst hxp
              refine ⟨k, Finset.mem_univ _, ?_⟩
              rw [← hsig, Equiv.symm_apply_apply]
        · rw [Finset.card_univ, Fintype.card_fin]
      have hdiv_b : ∀ i : Fin q, b i / q = if i.val = 0 then t - h else 0 := by
        intro i
        dsimp [b]
        by_cases h0 : i.val = 0
        · rw [if_pos h0, if_pos h0, Nat.mul_add_div hq_pos, Nat.div_eq_of_lt (by omega : 1 < q), Nat.add_zero]
        · rw [if_neg h0, if_neg h0]
          split_ifs with hlt
          · exact Nat.div_eq_of_lt (by omega)
          · simp
      have hmod_b : ∀ i : Fin q, b i % q = if i.val < h then i.val + 1 else 0 := by
        intro i
        dsimp [b]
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
      have hno_bad : ¬ ∃ z' : Fin m → Fin q, ∀ g : Equiv.Perm (Fin q),
          ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = g (z' p))).card ≤ t - 1 := by
        have hp1 := part1 m q hq x' (t - 1)
        dsimp only at hp1
        rw [hp1]
        rintro ⟨v, hv_lt, hv_le⟩
        simp_rw [ha'_eq] at hv_le
        rw [hS_b] at hv_le
        by_cases hvh : v < h
        · have hcard_gt : (colors.filter (fun i => v < b i % q)).card = h - v := by
            trans (Finset.univ : Finset (Fin (h - v))).card
            · symm
              refine Finset.card_bij (fun (k : Fin (h - v)) _ => (⟨v + k.val, by omega⟩ : Fin q)) ?_ ?_ ?_
              · intro k _
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                rw [hmod_b]; dsimp; rw [if_pos (by omega)]; omega
              · intro k1 _ k2 _ heq
                have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
              · intro i hi
                have hlt : v < b i % q := (Finset.mem_filter.mp hi).2
                rw [hmod_b] at hlt
                have hi_lt : i.val < h := by
                  by_contra hge; rw [if_neg hge] at hlt; omega
                rw [if_pos hi_lt] at hlt
                refine ⟨⟨i.val - v, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
            · rw [Finset.card_univ, Fintype.card_fin]
          rw [hcard_gt] at hv_le
          omega
        · omega
      have hx'_good : ∀ z' : Fin m → Fin q, ∃ g : Equiv.Perm (Fin q),
          t ≤ ((Finset.univ : Finset (Fin m)).filter (fun p => x' p = g (z' p))).card := by
        intro z'
        by_contra hno_g
        apply hno_bad
        refine ⟨z', fun g => ?_⟩
        by_contra hgt
        exact hno_g ⟨g, by omega⟩
      let x : W := fun p => if hp : p.val < m then x' ⟨p.val, hp⟩ else ⟨0, hq_pos⟩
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
private lemma main_thm_wrap (n q : Nat) (hq : 2 ≤ q)
    (agree0 : (Fin n → Fin q) → (Fin n → Fin q) → Equiv.Perm (Fin q) → Nat)
    (hagree0 : ∀ x z g, agree0 x z g = ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card)
    (colors0 : Finset (Fin q)) (hcolors0 : colors0 = Finset.univ)
    (a0 : (Fin n → Fin q) → Fin q → Nat)
    (ha0 : ∀ x i, a0 x i = ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card) :
    (∀ (x : Fin n → Fin q) (D : Nat),
      (∃ z : Fin n → Fin q, ∀ g : Equiv.Perm (Fin q), agree0 x z g ≤ D) ↔
        ∃ v : Nat, v < q ∧
          colors0.sum (fun i => a0 x i / q) + v + (colors0.filter (fun i => v < a0 x i % q)).card ≤ D)
    ∧ ∀ t : Nat,
      let h := min t (q - 1)
      (∃ x : Fin n → Fin q, ∀ z : Fin n → Fin q, ∃ g : Equiv.Perm (Fin q), t ≤ agree0 x z g) ↔
        q * (t - h) + h * (h + 1) / 2 ≤ n := by
  have hag : agree0 = fun x z g => ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card :=
    funext fun x => funext fun z => funext fun g => hagree0 x z g
  have ha : a0 = fun x i => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card :=
    funext fun x => funext fun i => ha0 x i
  subst hag; subst hcolors0; subst ha
  exact main_thm n q hq

end PEqualNP.Outside.L_meta_69721_aux

theorem PEqualNP.Outside.L_meta_69721 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q →
  let W := Fin n → Fin q
  let agree := fun (x z : W) (g : Equiv.Perm (Fin q)) =>
    ((Finset.univ : Finset (Fin n)).filter (fun i => x i = g (z i))).card
  let colors := (Finset.univ : Finset (Fin q))
  (∀ (x : W) (D : Nat),
    let a := fun i : Fin q => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card
    (∃ z : W, ∀ g : Equiv.Perm (Fin q), agree x z g ≤ D) ↔
      ∃ v : Nat, v < q ∧
        colors.sum (fun i => a i / q) + v + (colors.filter (fun i => v < a i % q)).card ≤ D)
  ∧ ∀ t : Nat,
    let h := min t (q-1)
    (∃ x : W, ∀ z : W, ∃ g : Equiv.Perm (Fin q), t ≤ agree x z g) ↔
      q*(t-h) + h*(h+1)/2 ≤ n) := by
  intro n q hq W agree colors
  have hmain := PEqualNP.Outside.L_meta_69721_aux.main_thm_wrap n q hq
    agree (fun x z g => congrArg Finset.card (by ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
    colors rfl
    (fun x i => ((Finset.univ : Finset (Fin n)).filter (fun j => x j = i)).card)
    (fun x i => congrArg Finset.card (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  refine ⟨fun x D => ?_, hmain.2⟩
  dsimp only
  convert hmain.1 x D
