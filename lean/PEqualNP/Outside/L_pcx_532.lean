import PEqualNP.Defs
import Mathlib.FieldTheory.Finite.GaloisField
namespace PEqualNP.Outside.L_pcx_532

def Latin (n : ℕ) (f : Fin n × Fin n → Fin n) : Prop :=
  (∀ i : Fin n, Function.Injective (fun j : Fin n => f (i,j))) ∧
  (∀ j : Fin n, Function.Injective (fun i : Fin n => f (i,j)))

def Recover (n e z m : ℕ) : Prop :=
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  let E := Fin n × Fin n
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  ∃ (ask : Fin m → Finset E) (decode : (Fin m → Option Bool) → Finset E),
    ∀ X : Finset E, X.card ≤ 1 → ∀ y : Fin m → Option Bool,
      let bit := fun i : Fin m => decide (pm (ask i \ X))
      (Finset.univ.filter (fun i : Fin m => y i = none)).card ≤ z →
      (Finset.univ.filter (fun i : Fin m => y i = some (!(bit i)))).card ≤ e →
      decode y = X

end PEqualNP.Outside.L_pcx_532
namespace PEqualNP.Outside.L_pcx_532

namespace Rnd

open Finset

/-! R part: `rand_squares`.  Squares `sq σ (i,j) = σ j + i` (cyclic square with relabelled columns).
Counting over tuples `ω : Fin d → Perm (Fin n)`: for cells in different rows and columns exactly
`n!/(n-1)` permutations collide; a fixed pair has at least `k = d/2+1` collisions in at most
`C(d,k) (n!/(n-1))^k (n!)^(d-k)` tuples; union over `n(n-1)/2 * n(n-1)` oriented pairs. -/

theorem choose_step (d : ℕ) (hd : 2 ≤ d) :
    (d + 2).choose (d / 2 + 1 + 1) ≤ 5 * d.choose (d / 2 + 1) := by
  have h1 : (d + 1 + 1).choose (d / 2 + 1 + 1)
      = (d + 1).choose (d / 2 + 1) + (d + 1).choose (d / 2 + 1 + 1) := Nat.choose_succ_succ' _ _
  have h2 : (d + 1).choose (d / 2 + 1) = d.choose (d / 2) + d.choose (d / 2 + 1) :=
    Nat.choose_succ_succ' _ _
  have h3 : (d + 1).choose (d / 2 + 1 + 1) = d.choose (d / 2 + 1) + d.choose (d / 2 + 1 + 1) :=
    Nat.choose_succ_succ' _ _
  have h4 : d.choose (d / 2) ≤ 2 * d.choose (d / 2 + 1) := by
    have e := Nat.choose_succ_right_eq d (d / 2)
    have hpos : 0 < d - d / 2 := by omega
    have hle : d / 2 + 1 ≤ 2 * (d - d / 2) := by omega
    have : d.choose (d / 2) * (d - d / 2) ≤ 2 * d.choose (d / 2 + 1) * (d - d / 2) := by
      rw [← e]
      calc d.choose (d / 2 + 1) * (d / 2 + 1) ≤ d.choose (d / 2 + 1) * (2 * (d - d / 2)) :=
            Nat.mul_le_mul_left _ hle
        _ = 2 * d.choose (d / 2 + 1) * (d - d / 2) := by ring
    exact Nat.le_of_mul_le_mul_right this hpos
  have h5 : d.choose (d / 2 + 1 + 1) ≤ d.choose (d / 2 + 1) := by
    have e := Nat.choose_succ_right_eq d (d / 2 + 1)
    have : d.choose (d / 2 + 1 + 1) * (d / 2 + 1 + 1) ≤ d.choose (d / 2 + 1) * (d / 2 + 1 + 1) := by
      rw [e]; exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right this (by omega)
  have h0 : (d + 2).choose (d / 2 + 1 + 1) = (d + 1 + 1).choose (d / 2 + 1 + 1) := rfl
  omega

theorem base (m C : ℕ) (hm : 5 ≤ m) (hC : 36 * C < 50 * 5 ^ 13) :
    (m + 1) * m * ((m + 1) * m) * C < 2 * m ^ 17 := by
  have h1 : 25 * ((m + 1) * (m + 1)) ≤ 36 * (m * m) := by nlinarith
  have h2 : 5 ^ 13 ≤ m ^ 13 := Nat.pow_le_pow_left hm 13
  have h3 : 0 < m ^ 4 := by positivity
  have h4 : 36 * C * m ^ 4 < 50 * m ^ 13 * m ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le hC (Nat.mul_le_mul_left _ h2)) h3
  have h5 : 25 * ((m + 1) * m * ((m + 1) * m) * C) ≤ 36 * C * m ^ 4 := by
    calc 25 * ((m + 1) * m * ((m + 1) * m) * C) = (25 * ((m + 1) * (m + 1))) * (m * m) * C := by ring
      _ ≤ (36 * (m * m)) * (m * m) * C := by gcongr
      _ = 36 * C * m ^ 4 := by ring
  have h6 : 50 * m ^ 13 * m ^ 4 = 25 * (2 * m ^ 17) := by ring
  have h7 : 25 * ((m + 1) * m * ((m + 1) * m) * C) < 25 * (2 * m ^ 17) := by
    calc _ ≤ 36 * C * m ^ 4 := h5
      _ < 50 * m ^ 13 * m ^ 4 := h4
      _ = _ := h6
  exact Nat.lt_of_mul_lt_mul_left h7

theorem numeric (m d : ℕ) (hm : 5 ≤ m) (hd : 32 ≤ d) :
    (m + 1) * m * ((m + 1) * m) * d.choose (d / 2 + 1) < 2 * m ^ (d / 2 + 1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases (show d = 32 ∨ d = 33 ∨ 34 ≤ d by omega) with h | h | h
    · subst h
      have hc : Nat.choose 32 17 = 565722720 := by
        rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
        norm_num [Nat.factorial]
      show (m + 1) * m * ((m + 1) * m) * Nat.choose 32 17 < 2 * m ^ 17
      exact base m _ hm (by rw [hc]; norm_num)
    · subst h
      have hc : Nat.choose 33 17 = 1166803110 := by
        rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
        norm_num [Nat.factorial]
      show (m + 1) * m * ((m + 1) * m) * Nat.choose 33 17 < 2 * m ^ 17
      exact base m _ hm (by rw [hc]; norm_num)
    · have ih' := ih (d - 2) (by omega) (by omega)
      have hs := choose_step (d - 2) (by omega)
      have e1 : d - 2 + 2 = d := by omega
      have e2 : (d - 2) / 2 + 1 + 1 = d / 2 + 1 := by omega
      rw [e1, e2] at hs
      have e3 : d / 2 + 1 = ((d - 2) / 2 + 1) + 1 := by omega
      calc (m + 1) * m * ((m + 1) * m) * d.choose (d / 2 + 1)
          ≤ (m + 1) * m * ((m + 1) * m) * (5 * (d - 2).choose ((d - 2) / 2 + 1)) :=
            Nat.mul_le_mul_left _ hs
        _ = 5 * ((m + 1) * m * ((m + 1) * m) * (d - 2).choose ((d - 2) / 2 + 1)) := by ring
        _ < 5 * (2 * m ^ ((d - 2) / 2 + 1)) := Nat.mul_lt_mul_of_pos_left ih' (by norm_num)
        _ ≤ m * (2 * m ^ ((d - 2) / 2 + 1)) := Nat.mul_le_mul_right _ hm
        _ = 2 * m ^ (d / 2 + 1) := by rw [e3, pow_succ]; ring

theorem tail_bound {α : Type*} [Fintype α] [DecidableEq α] (C : Finset α) (d k : ℕ) :
    (univ.filter (fun ω : Fin d → α => k ≤ (univ.filter (fun t => ω t ∈ C)).card)).card
      ≤ d.choose k * (C.card ^ k * Fintype.card α ^ (d - k)) := by
  calc _ ≤ (((univ : Finset (Fin d)).powersetCard k).biUnion
          (fun S => Fintype.piFinset (fun t => if t ∈ S then C else univ))).card := by
        apply card_le_card
        intro ω hω
        simp only [mem_filter, mem_univ, true_and] at hω
        obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hω
        simp only [mem_biUnion, mem_powersetCard, Fintype.mem_piFinset]
        refine ⟨S, ⟨subset_univ _, hcard⟩, fun t => ?_⟩
        split_ifs with ht
        · have := hS ht
          simp only [mem_filter, mem_univ, true_and] at this
          exact this
        · exact mem_univ _
    _ ≤ ∑ S ∈ (univ : Finset (Fin d)).powersetCard k,
          (Fintype.piFinset (fun t => if t ∈ S then C else univ)).card := card_biUnion_le
    _ = ∑ S ∈ (univ : Finset (Fin d)).powersetCard k, C.card ^ k * Fintype.card α ^ (d - k) := by
        apply sum_congr rfl
        intro S hS
        rw [mem_powersetCard] at hS
        rw [Fintype.card_piFinset]
        simp only [apply_ite Finset.card, prod_ite, prod_const, card_univ]
        have hA : (univ.filter (fun t : Fin d => t ∈ S)).card = k := by
          rw [filter_mem_eq_inter, univ_inter, hS.2]
        have hB : (univ.filter (fun t : Fin d => t ∉ S)).card = d - k := by
          rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
            card_univ, Fintype.card_fin, hS.2]
        rw [hA, hB]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

theorem fib_eq {n : ℕ} (j j' : Fin n) (b a a' : Fin n) (ha : a ≠ b) (ha' : a' ≠ b) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b ∧ σ j = a)).card =
    (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b ∧ σ j = a')).card := by
  refine card_nbij' (fun σ => Equiv.swap a a' * σ) (fun σ => Equiv.swap a a' * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ.1, hσ.2]
    exact ⟨Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha'), Equiv.swap_apply_left _ _⟩
  · intro σ hσ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ ⊢
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ.1, hσ.2]
    exact ⟨Equiv.swap_apply_of_ne_of_ne (Ne.symm ha) (Ne.symm ha'), Equiv.swap_apply_right _ _⟩
  · intro σ _
    exact Equiv.swap_mul_self_mul _ _ _
  · intro σ _
    exact Equiv.swap_mul_self_mul _ _ _

theorem coll_count {n : ℕ} [NeZero n] (j j' : Fin n) (hj : j ≠ j') (δ : Fin n) (hδ : δ ≠ 0) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = σ j' + δ)).card * (n - 1) = n.factorial := by
  have hb : ∀ b : Fin n,
      (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b ∧ σ j = b + δ)).card * (n - 1)
        = (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b)).card := by
    intro b
    have hbd : b + δ ≠ b := add_ne_left.2 hδ
    have hsplit : (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b)).card
        = ∑ a ∈ univ.erase b, ((univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b)).filter
            (fun σ => σ j = a)).card := by
      apply card_eq_sum_card_fiberwise
      intro σ hσ
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hσ
      simp only [mem_coe, mem_erase, mem_univ, and_true]
      intro h
      apply hj
      apply σ.injective
      rw [h, hσ]
    rw [hsplit, sum_congr rfl (g := fun _ =>
        (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b ∧ σ j = b + δ)).card)]
    · rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
        Nat.mul_comm]
    · intro a ha
      rw [filter_filter]
      exact fib_eq j j' b a (b + δ) (ne_of_mem_erase ha) hbd
  have htot : ∑ b : Fin n, (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b)).card
      = n.factorial := by
    rw [← card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ j') (s := univ)
      (t := univ)]
    · rw [card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro σ _
      exact mem_coe.2 (mem_univ _)
  have hN : (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = σ j' + δ)).card
      = ∑ b : Fin n, (univ.filter (fun σ : Equiv.Perm (Fin n) => σ j' = b ∧ σ j = b + δ)).card := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin n) => σ j') (t := univ)]
    · apply sum_congr rfl
      intro b _
      rw [filter_filter]
      congr 1
      apply filter_congr
      intro σ _
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [h1, h2]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h2, h1], h1⟩
    · intro σ _
      exact mem_coe.2 (mem_univ _)
  rw [hN, sum_mul, ← htot]
  exact sum_congr rfl (fun b _ => hb b)

def sq {n : ℕ} (σ : Equiv.Perm (Fin n)) (c : Fin n × Fin n) : Fin n := σ c.2 + c.1

theorem sq_latin {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) : Latin n (sq σ) := by
  constructor
  · intro i j1 j2 h
    simp only [sq] at h
    exact σ.injective (add_right_cancel h)
  · intro j i1 i2 h
    simp only [sq] at h
    exact add_left_cancel h

theorem sq_coll {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (i i' j j' : Fin n) :
    sq σ (i, j) = sq σ (i', j') ↔ σ j = σ j' + (i' - i) := by
  simp only [sq]
  constructor
  · intro h
    rw [← add_sub_assoc]
    exact eq_sub_of_add_eq h
  · intro h
    rw [h, add_assoc, sub_add_cancel]

theorem main (n d : ℕ) (hn6 : 6 ≤ n) (hd : 32 ≤ d) :
    ∃ ω : Fin d → Equiv.Perm (Fin n), ∀ c c' : Fin n × Fin n, c ≠ c' →
      2 * (univ.filter (fun t => sq (ω t) c = sq (ω t) c')).card ≤ d := by
  have : NeZero n := ⟨by omega⟩
  set k := d / 2 + 1 with hk
  have hkd : k ≤ d := by omega
  let Cs : (Fin n × Fin n) × (Fin n × Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun q => univ.filter (fun σ => sq σ (q.1.1, q.2.1) = sq σ (q.1.2, q.2.2))
  let Bad : (Fin n × Fin n) × (Fin n × Fin n) → Finset (Fin d → Equiv.Perm (Fin n)) :=
    fun q => univ.filter (fun ω => k ≤ (univ.filter (fun t => ω t ∈ Cs q)).card)
  let T : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 < p.2)
  let O : Finset (Fin n × Fin n) := univ.filter (fun p => p.1 ≠ p.2)
  let bad : Finset (Fin d → Equiv.Perm (Fin n)) := univ.filter (fun ω => ∃ c c' : Fin n × Fin n,
    c ≠ c' ∧ d < 2 * (univ.filter (fun t => sq (ω t) c = sq (ω t) c')).card)
  have hsub : bad ⊆ (T ×ˢ O).biUnion Bad := by
    intro ω hω
    simp only [bad, mem_filter, mem_univ, true_and] at hω
    obtain ⟨⟨i, j⟩, ⟨i', j'⟩, hcc, hlt⟩ := hω
    have hii : i ≠ i' := by
      intro hi
      subst hi
      have : (univ.filter (fun t => sq (ω t) (i, j) = sq (ω t) (i, j'))) = ∅ := by
        apply filter_eq_empty_iff.2
        intro t _ h
        simp only [sq] at h
        exact hcc (by rw [(ω t).injective (add_right_cancel h)])
      rw [this, card_empty] at hlt
      omega
    have hjj : j ≠ j' := by
      intro hj
      subst hj
      have : (univ.filter (fun t => sq (ω t) (i, j) = sq (ω t) (i', j))) = ∅ := by
        apply filter_eq_empty_iff.2
        intro t _ h
        simp only [sq] at h
        exact hii (add_left_cancel h)
      rw [this, card_empty] at hlt
      omega
    simp only [mem_biUnion, mem_product]
    rcases lt_or_gt_of_ne hii with h | h
    · refine ⟨((i, i'), (j, j')), ⟨?_, ?_⟩, ?_⟩
      · simp [T, h]
      · simp [O, hjj]
      · simp only [Bad, Cs, mem_filter, mem_univ, true_and]
        omega
    · refine ⟨((i', i), (j', j)), ⟨?_, ?_⟩, ?_⟩
      · simp [T, h]
      · simp [O, Ne.symm hjj]
      · simp only [Bad, Cs, mem_filter, mem_univ, true_and]
        have e : (univ.filter (fun t => sq (ω t) (i', j') = sq (ω t) (i, j)))
            = univ.filter (fun t => sq (ω t) (i, j) = sq (ω t) (i', j')) :=
          filter_congr (fun t _ => eq_comm)
        rw [e]
        omega
  have hBad : ∀ q ∈ T ×ˢ O, (Bad q).card * (n - 1) ^ k ≤ d.choose k * n.factorial ^ d := by
    rintro ⟨⟨i, i'⟩, ⟨j, j'⟩⟩ hq
    simp only [T, O, mem_product, mem_filter, mem_univ, true_and] at hq
    have hcs : (Cs ((i, i'), (j, j'))).card * (n - 1) = n.factorial := by
      have e : Cs ((i, i'), (j, j'))
          = univ.filter (fun σ : Equiv.Perm (Fin n) => σ j = σ j' + (i' - i)) := by
        apply filter_congr
        intro σ _
        exact sq_coll σ i i' j j'
      rw [e]
      exact coll_count j j' hq.2 (i' - i) (sub_ne_zero.2 (ne_of_gt hq.1))
    have htb := tail_bound (Cs ((i, i'), (j, j'))) d k
    rw [Fintype.card_perm, Fintype.card_fin] at htb
    calc (Bad ((i, i'), (j, j'))).card * (n - 1) ^ k
        ≤ d.choose k * ((Cs ((i, i'), (j, j'))).card ^ k * n.factorial ^ (d - k)) * (n - 1) ^ k :=
          Nat.mul_le_mul_right _ htb
      _ = d.choose k * (((Cs ((i, i'), (j, j'))).card * (n - 1)) ^ k * n.factorial ^ (d - k)) := by
          ring
      _ = d.choose k * n.factorial ^ d := by rw [hcs, ← pow_add, Nat.add_sub_cancel' hkd]
  have hO : O.card = n * (n - 1) := by
    have e : O = (univ : Finset (Fin n)).offDiag := by
      ext p
      simp [O, mem_offDiag]
    rw [e, offDiag_card, card_univ, Fintype.card_fin, Nat.mul_sub_one]
  have hT : 2 * T.card = n * (n - 1) := by
    have hsw : T.card = (univ.filter (fun p : Fin n × Fin n => p.2 < p.1)).card := by
      apply card_nbij' Prod.swap Prod.swap
      · intro p hp
        simp only [T, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp
      · intro p hp
        simp only [T, mem_coe, mem_filter, mem_univ, true_and] at hp ⊢
        exact hp
      · intro p _
        rfl
      · intro p _
        rfl
    have hsplit := card_filter_add_card_filter_not (s := O) (fun p : Fin n × Fin n => p.1 < p.2)
    have e1 : O.filter (fun p : Fin n × Fin n => p.1 < p.2) = T := by
      ext p
      simp only [O, T, filter_filter, mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨ne_of_lt h, h⟩
    have e2 : O.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)
        = univ.filter (fun p : Fin n × Fin n => p.2 < p.1) := by
      ext p
      simp only [O, filter_filter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact lt_of_le_of_ne (not_lt.1 h2) (Ne.symm h1)
      · intro h
        exact ⟨ne_of_gt h, not_lt.2 (le_of_lt h)⟩
    rw [e1, e2, ← hsw, hO] at hsplit
    omega
  have hnum := numeric (n - 1) d (by omega) hd
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hnum
  have hF : 0 < n.factorial ^ d := pow_pos (Nat.factorial_pos n) d
  have hcard : bad.card < n.factorial ^ d := by
    have h1 : bad.card * (n - 1) ^ k ≤ (T.card * O.card) * (d.choose k * n.factorial ^ d) := by
      calc bad.card * (n - 1) ^ k ≤ ((T ×ˢ O).biUnion Bad).card * (n - 1) ^ k :=
            Nat.mul_le_mul_right _ (card_le_card hsub)
        _ ≤ (∑ q ∈ T ×ˢ O, (Bad q).card) * (n - 1) ^ k :=
            Nat.mul_le_mul_right _ card_biUnion_le
        _ = ∑ q ∈ T ×ˢ O, (Bad q).card * (n - 1) ^ k := sum_mul _ _ _
        _ ≤ ∑ q ∈ T ×ˢ O, d.choose k * n.factorial ^ d := sum_le_sum hBad
        _ = (T.card * O.card) * (d.choose k * n.factorial ^ d) := by
            rw [sum_const, card_product, smul_eq_mul]
    have h2 : 2 * (bad.card * (n - 1) ^ k)
        ≤ n * (n - 1) * (n * (n - 1)) * d.choose k * n.factorial ^ d := by
      calc 2 * (bad.card * (n - 1) ^ k)
          ≤ 2 * ((T.card * O.card) * (d.choose k * n.factorial ^ d)) := Nat.mul_le_mul_left _ h1
        _ = (2 * T.card) * O.card * d.choose k * n.factorial ^ d := by ring
        _ = _ := by rw [hT, hO]
    have h3 : n * (n - 1) * (n * (n - 1)) * d.choose k * n.factorial ^ d
        < 2 * (n - 1) ^ k * n.factorial ^ d := Nat.mul_lt_mul_of_pos_right hnum hF
    have h4 : 2 * (bad.card * (n - 1) ^ k) < 2 * (n.factorial ^ d * (n - 1) ^ k) := by
      calc _ ≤ _ := h2
        _ < _ := h3
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_mul_lt_mul_left h4)
  have hex : ∃ ω, ω ∉ bad := by
    by_contra hne
    push Not at hne
    have e : bad = univ := eq_univ_of_forall hne
    rw [e, card_univ, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_fin] at hcard
    exact lt_irrefl _ hcard
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, fun c c' hcc => ?_⟩
  by_contra hc
  push Not at hc
  exact hω (mem_filter.2 ⟨mem_univ _, c, c', hcc, hc⟩)

end Rnd

theorem rand_squares (n d : ℕ) (hn : 4 ≤ n) (hnp : ¬ ∃ p a : Nat, Nat.Prime p ∧ n = p^(a+1)) (hd : 32 ≤ d) :
    ∃ L : Fin d → Fin n × Fin n → Fin n, (∀ k, Latin n (L k)) ∧
      ∀ c c' : Fin n × Fin n, c ≠ c' → 2 * (Finset.univ.filter (fun k => L k c = L k c')).card ≤ d := by
  have hn6 : 6 ≤ n := by
    by_contra h
    push Not at h
    interval_cases n
    · exact hnp ⟨2, 1, Nat.prime_two, by norm_num⟩
    · exact hnp ⟨5, 0, Nat.prime_five, by norm_num⟩
  have : NeZero n := ⟨by omega⟩
  obtain ⟨ω, hω⟩ := Rnd.main n d hn6 hd
  exact ⟨fun t => Rnd.sq (ω t), fun t => Rnd.sq_latin (ω t), hω⟩

end PEqualNP.Outside.L_pcx_532

namespace PEqualNP.Outside.L_pcx_532

namespace Lo

/-- A set of cells contains the graph of a permutation. -/
def PM (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A

theorem pm_mono {n : ℕ} {A B : Finset (Fin n × Fin n)} (h : A ⊆ B) (hA : PM n A) : PM n B := by
  obtain ⟨p, hp⟩ := hA
  exact ⟨p, fun i => h (hp i)⟩

theorem dec_self {P : Prop} {_ : Decidable P} (h : decide P = !decide P) : False :=
  (Bool.eq_not_self _).mp h

theorem dec_flip {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} (h : decide P = !decide Q) :
    P ↔ ¬ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

theorem mem_filt {α : Type*} {p : α → Prop} {_ : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ s.filter p) : p a :=
  (Finset.mem_filter.1 h).2

/-- The classical and the usual set difference agree. -/
theorem pm_cl_iff {n : ℕ} (A B : Finset (Fin n × Fin n)) :
    (letI : ∀ a : Prop, Decidable a := Classical.propDecidable; PM n (A \ B)) ↔ PM n (A \ B) := by
  congr!

/-- The adversary argument: two allowed sets whose answers agree outside at most `2e+z` queries
are equal (erase `min z |D|` of the differing replies, show the second set's value on at most `e`
more and the first set's value on the rest). -/
theorem sep {n e z m : ℕ} (hrec : Recover n e z m) :
    ∃ ask : Fin m → Finset (Fin n × Fin n), ∀ X X' : Finset (Fin n × Fin n), X.card ≤ 1 →
      X'.card ≤ 1 → ∀ D : Finset (Fin m), D.card ≤ 2*e+z →
        (∀ i, i ∉ D → (PM n (ask i \ X) ↔ PM n (ask i \ X'))) → X = X' := by
  obtain ⟨ask, decode, h⟩ := hrec
  refine ⟨ask, fun X X' hX hX' D hD hagree => ?_⟩
  obtain ⟨Z, hZD, hZc⟩ := Finset.exists_subset_card_eq (min_le_right z D.card)
  obtain ⟨F, hFD, hFc⟩ := Finset.exists_subset_card_eq (min_le_right e (D \ Z).card)
  have hDZ : (D \ Z).card = D.card - Z.card := Finset.card_sdiff_of_subset hZD
  have hF2 : ((D \ Z) \ F).card ≤ e := by
    rw [Finset.card_sdiff_of_subset hFD, hDZ]; omega
  have hZz : Z.card ≤ z := by omega
  have hFe : F.card ≤ e := by omega
  let y : Fin m → Option Bool := fun i =>
    if i ∈ Z then none else
      if i ∈ F then
        some (letI : ∀ a : Prop, Decidable a := Classical.propDecidable; decide (PM n (ask i \ X')))
      else some (letI : ∀ a : Prop, Decidable a := Classical.propDecidable; decide (PM n (ask i \ X)))
  have hnone : ∀ i, y i = none → i ∈ Z := by
    intro i hi
    by_contra hiZ
    simp only [y, hiZ, ↓reduceIte] at hi
    split_ifs at hi
  have e1 : decode y = X := by
    refine h X hX y (le_trans (Finset.card_le_card ?_) hZz) (le_trans (Finset.card_le_card ?_) hFe)
    · intro i hi
      exact hnone i (mem_filt (a := i) hi)
    · intro i hi
      have hy := mem_filt hi
      by_contra hiF
      by_cases hiZ : i ∈ Z
      · simp only [y, hiZ, ↓reduceIte] at hy
        exact Option.some_ne_none _ hy.symm
      · simp only [y, hiZ, hiF, ↓reduceIte] at hy
        exact dec_self (P := letI : ∀ a : Prop, Decidable a := Classical.propDecidable;
          PM n (ask i \ X)) (Option.some.inj hy)
  have e2 : decode y = X' := by
    refine h X' hX' y (le_trans (Finset.card_le_card ?_) hZz) (le_trans (Finset.card_le_card ?_) hF2)
    · intro i hi
      exact hnone i (mem_filt (a := i) hi)
    · intro i hi
      have hy := mem_filt hi
      by_cases hiZ : i ∈ Z
      · simp only [y, hiZ, ↓reduceIte] at hy
        exact (Option.some_ne_none _ hy.symm).elim
      by_cases hiF : i ∈ F
      · simp only [y, hiZ, hiF, ↓reduceIte] at hy
        exact (dec_self (P := letI : ∀ a : Prop, Decidable a := Classical.propDecidable;
          PM n (ask i \ X')) (Option.some.inj hy)).elim
      simp only [y, hiZ, hiF, ↓reduceIte] at hy
      have hfl := dec_flip (P := letI : ∀ a : Prop, Decidable a := Classical.propDecidable;
          PM n (ask i \ X)) (Q := letI : ∀ a : Prop, Decidable a := Classical.propDecidable;
          PM n (ask i \ X')) (Option.some.inj hy)
      rw [pm_cl_iff, pm_cl_iff] at hfl
      have hiD : i ∈ D := by
        by_contra hiD
        have hag := hagree i hiD
        by_cases hq : PM n (ask i \ X')
        · exact hfl.1 (hag.2 hq) hq
        · exact hq (hag.1 (hfl.2 hq))
      exact Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hiD, hiZ⟩, hiF⟩
  exact e1.symm.trans e2

/-- Sensitive cells of one query lie on one permutation graph, so there are at most `n`. -/
theorem sens_card {n : ℕ} (A S : Finset (Fin n × Fin n)) :
    (∀ c ∈ S, PM n A ∧ ¬ PM n (A \ {c})) → S.card ≤ n := by
  classical
  intro hS
  by_cases h : PM n A
  · obtain ⟨p, hp⟩ := h
    calc S.card ≤ (Finset.univ.image (fun j : Fin n => (j, p j))).card := by
          apply Finset.card_le_card
          intro c hc
          by_contra hcn
          apply (hS c hc).2
          refine ⟨p, fun i => ?_⟩
          rw [Finset.mem_sdiff, Finset.mem_singleton]
          refine ⟨hp i, ?_⟩
          rintro rfl
          exact hcn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  · calc S.card ≤ (∅ : Finset (Fin n × Fin n)).card :=
          Finset.card_le_card (fun c hc => absurd (hS c hc).1 h)
      _ ≤ n := by simp

/-- Signatures: the queries a cell is sensitive for; their sizes add up to at most `m n`. -/
theorem sig_exists {n m : ℕ} (ask : Fin m → Finset (Fin n × Fin n)) :
    ∃ sig : Fin n × Fin n → Finset (Fin m),
      (∀ c i, i ∈ sig c ↔ (PM n (ask i) ∧ ¬ PM n (ask i \ {c}))) ∧ ∑ c, (sig c).card ≤ m * n := by
  classical
  refine ⟨fun c => Finset.univ.filter (fun i => PM n (ask i) ∧ ¬ PM n (ask i \ {c})),
    fun c i => by simp, ?_⟩
  calc ∑ c, (Finset.univ.filter (fun i => PM n (ask i) ∧ ¬ PM n (ask i \ {c}))).card
      = ∑ i, (Finset.univ.filter (fun c => PM n (ask i) ∧ ¬ PM n (ask i \ {c}))).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
    _ ≤ ∑ _i : Fin m, n := Finset.sum_le_sum (fun i _ => sens_card (ask i) _ (fun c hc => by
        simpa using hc))
    _ = m * n := by simp

theorem pm_diff_iff {n : ℕ} (A : Finset (Fin n × Fin n)) (c : Fin n × Fin n) :
    PM n (A \ {c}) ↔ (PM n A ∧ ¬ (PM n A ∧ ¬ PM n (A \ {c}))) := by
  constructor
  · intro h
    exact ⟨pm_mono Finset.sdiff_subset h, fun h2 => h2.2 h⟩
  · intro h
    by_contra h3
    exact h.2 ⟨h.1, h3⟩

theorem lower_big {n m d : ℕ} (hn : 4 ≤ n) (ask : Fin m → Finset (Fin n × Fin n)) :
    (∀ X X' : Finset (Fin n × Fin n), X.card ≤ 1 → X'.card ≤ 1 →
      ∀ D : Finset (Fin m), D.card + 1 ≤ d →
        (∀ i, i ∉ D → (PM n (ask i \ X) ↔ PM n (ask i \ X'))) → X = X') → n * d ≤ m := by
  intro hsep
  obtain ⟨sig, hmem, hsum⟩ := sig_exists ask
  have hsig : ∀ c, d ≤ (sig c).card := fun c => by
    by_contra hlt
    have := hsep ∅ {c} (by simp) (by simp) (sig c) (by omega) (fun i hi => by
      rw [hmem, not_and, not_not] at hi
      rw [Finset.sdiff_empty]
      exact ⟨hi, fun h => pm_mono Finset.sdiff_subset h⟩)
    exact Finset.singleton_ne_empty c this.symm
  have h1 : ∑ _c : Fin n × Fin n, d ≤ ∑ c, (sig c).card := Finset.sum_le_sum (fun c _ => hsig c)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h1
  have h2 : n * (n * d) ≤ n * m := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 (by omega)

theorem lower_one {n m : ℕ} (hn : 4 ≤ n) (ask : Fin m → Finset (Fin n × Fin n)) :
    (∀ X X' : Finset (Fin n × Fin n), X.card ≤ 1 → X'.card ≤ 1 →
      (∀ i, (PM n (ask i \ X) ↔ PM n (ask i \ X'))) → X = X') → 2 * n - 1 ≤ m := by
  classical
  intro hsep
  obtain ⟨sig, hmem, hsum⟩ := sig_exists ask
  have key : ∀ c i, PM n (ask i \ {c}) ↔ (PM n (ask i) ∧ i ∉ sig c) := fun c i => by
    rw [hmem]; exact pm_diff_iff _ _
  have hne : ∀ c, 1 ≤ (sig c).card := fun c => by
    by_contra hlt
    have h0 : sig c = ∅ := Finset.card_eq_zero.1 (by omega)
    have := hsep ∅ {c} (by simp) (by simp) (fun i => by
      rw [key, h0, Finset.sdiff_empty]
      simp)
    exact Finset.singleton_ne_empty c this.symm
  have hinj : ∀ c c', sig c = sig c' → c = c' := fun c c' h => by
    have := hsep {c} {c'} (by simp) (by simp) (fun i => by rw [key c i, key c' i, h])
    exact Finset.singleton_injective this
  have hT : (Finset.univ.filter (fun c : Fin n × Fin n => (sig c).card = 1)).card ≤ m := by
    calc (Finset.univ.filter (fun c : Fin n × Fin n => (sig c).card = 1)).card
        ≤ ((Finset.univ : Finset (Fin m)).powersetCard 1).card := by
          apply Finset.card_le_card_of_injOn sig
          · intro c hc
            rw [Finset.mem_coe, Finset.mem_filter] at hc
            rw [Finset.mem_coe, Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, hc.2⟩
          · intro c _ c' _ h
            exact hinj c c' h
      _ = m := by simp
  have h2 : ∑ _c : Fin n × Fin n, 2 ≤ ∑ c, ((sig c).card + if (sig c).card = 1 then 1 else 0) :=
    Finset.sum_le_sum (fun c _ => by have := hne c; split_ifs <;> omega)
  rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul] at h2
  by_contra hlt
  have h3 : m + 2 ≤ 2 * n := by omega
  have h4 := Nat.mul_le_mul_right (n + 1) h3
  nlinarith

end Lo

theorem lower : letI : ∀ a : Prop, Decidable a := Classical.propDecidable
    ∀ n e z m : ℕ, 4 ≤ n → Recover n e z m → (if 2*e+z+1 = 1 then 2*n-1 else n*(2*e+z+1)) ≤ m := by
  intro n e z m hn hrec
  obtain ⟨ask, hsep⟩ := Lo.sep hrec
  split_ifs with hd
  · exact Lo.lower_one hn ask
      (fun X X' hX hX' hall => hsep X X' hX hX' ∅ (by simp) (fun i _ => hall i))
  · exact Lo.lower_big hn ask
      (fun X X' hX hX' D hD hagree => hsep X X' hX hX' D (by omega) hagree)

end PEqualNP.Outside.L_pcx_532

namespace PEqualNP.Outside.L_pcx_532

namespace Up

/-- a set of cells holds a permutation graph -/
def PM (n : ℕ) (A : Finset (Fin n × Fin n)) : Prop := ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A

/-- the cells where a square takes the value v -/
def cls {n : ℕ} (L : Fin n × Fin n → Fin n) (v : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun c => L c = v)

theorem pm_cls_sdiff {n : ℕ} (L : Fin n × Fin n → Fin n) (hL : Latin n L) (v : Fin n)
    (X : Finset (Fin n × Fin n)) : PM n (cls L v \ X) ↔ ∀ c ∈ X, L c ≠ v := by
  obtain ⟨hrow, hcol⟩ := hL
  have hsurj : ∀ i : Fin n, ∃ j, L (i, j) = v := fun i =>
    (Finite.injective_iff_surjective.mp (hrow i)) v
  choose p hp using hsurj
  have pinj : Function.Injective p := by
    intro i i' h
    apply hcol (p i)
    show L (i, p i) = L (i', p i)
    rw [hp i, h, hp i']
  constructor
  · rintro ⟨q, hq⟩ c hc hcv
    have h1 := hq c.1
    simp only [cls, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hq1 : q c.1 = c.2 := hrow c.1 (by show L (c.1, q c.1) = L (c.1, c.2); rw [h1a, hcv])
    apply h1b
    rw [hq1]
    exact hc
  · intro h
    refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp pinj), fun i => ?_⟩
    simp only [cls, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.ofBijective_apply]
    exact ⟨hp i, fun hx => h _ hx (hp i)⟩

theorem card_le_one_cases {α : Type*} (X : Finset α) (h : X.card ≤ 1) :
    X = ∅ ∨ ∃ c, X = {c} := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact Or.inl (Finset.card_eq_zero.mp h0)
  · exact Or.inr (Finset.card_eq_one.mp h1)

/-- the coding lemma: classes of Latin squares, indexed by a finite type, as queries -/
theorem recover_of_classes (n e z m : ℕ) {ι : Type} [Fintype ι] (hcard : Fintype.card ι ≤ m)
    (Lat : ι → Fin n × Fin n → Fin n) (val : ι → Fin n) (hLat : ∀ q, Latin n (Lat q))
    (h1 : ∀ c, 2*e+z+1 ≤ (Finset.univ.filter (fun q => Lat q c = val q)).card)
    (h2 : ∀ c c', c ≠ c' →
      2*e+z+1 ≤ (Finset.univ.filter (fun q => ¬ (Lat q c = val q ↔ Lat q c' = val q))).card) :
    Recover n e z m := by
  classical
  obtain ⟨emb⟩ : Nonempty (ι ↪ Fin m) := Function.Embedding.nonempty_of_card_le
    (by simpa using hcard)
  let ask : Fin m → Finset (Fin n × Fin n) := fun i =>
    Finset.univ.filter (fun c => ∃ q, emb q = i ∧ Lat q c = val q)
  have hask : ∀ q, ask (emb q) = cls (Lat q) (val q) := by
    intro q
    ext c
    simp only [ask, cls, Finset.mem_filter, Finset.mem_univ, true_and, emb.injective.eq_iff]
    constructor
    · rintro ⟨q', rfl, h⟩
      exact h
    · intro h
      exact ⟨q, rfl, h⟩
  -- the distance at the level of the index type
  have hdist : ∀ X X' : Finset (Fin n × Fin n), X.card ≤ 1 → X'.card ≤ 1 → X ≠ X' →
      2*e+z+1 ≤ (Finset.univ.filter (fun q =>
        ¬ ((∀ c ∈ X, Lat q c ≠ val q) ↔ (∀ c ∈ X', Lat q c ≠ val q)))).card := by
    intro X X' hX hX' hne
    rcases card_le_one_cases X hX with rfl | ⟨c, rfl⟩ <;>
      rcases card_le_one_cases X' hX' with rfl | ⟨c', rfl⟩
    · exact absurd rfl hne
    · refine le_trans (h1 c') (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simp [hq]
    · refine le_trans (h1 c) (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simp [hq]
    · have hcc : c ≠ c' := fun h => hne (by rw [h])
      refine le_trans (h2 c c' hcc) (Finset.card_le_card ?_)
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      simp only [Finset.mem_singleton, forall_eq]
      tauto
  -- the distance at the level of the queries
  have key : ∀ X X' : Finset (Fin n × Fin n), X.card ≤ 1 → X'.card ≤ 1 → X ≠ X' →
      2*e+z+1 ≤ (Finset.univ.filter (fun i : Fin m =>
        ¬ (PM n (ask i \ X) ↔ PM n (ask i \ X')))).card := by
    intro X X' hX hX' hne
    refine le_trans (hdist X X' hX hX' hne) ?_
    refine Finset.card_le_card_of_injOn emb ?_ emb.injective.injOn
    intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hq ⊢
    rw [hask q, pm_cls_sdiff _ (hLat q), pm_cls_sdiff _ (hLat q)]
    exact hq
  unfold Recover
  intro E pm
  let cons : Finset (Fin n × Fin n) → (Fin m → Option Bool) → Prop := fun X y =>
    X.card ≤ 1 ∧ (Finset.univ.filter (fun i : Fin m => y i = none)).card ≤ z ∧
      (Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X)))))).card ≤ e
  have uniq : ∀ X X' y, cons X y → cons X' y → X = X' := by
    intro X X' y ⟨hX, hz, he⟩ ⟨hX', _, he'⟩
    by_contra hne
    have hk := key X X' hX hX' hne
    have hsub : Finset.univ.filter (fun i : Fin m => ¬ (PM n (ask i \ X) ↔ PM n (ask i \ X'))) ⊆
        (Finset.univ.filter (fun i : Fin m => y i = none) ∪
          Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X)))))) ∪
          Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X'))))) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      cases hy : y i with
      | none => exact Or.inl (Or.inl rfl)
      | some b =>
        by_cases hP : PM n (ask i \ X) <;> by_cases hQ : PM n (ask i \ X') <;> cases b <;>
          simp_all
    have hc := Finset.card_le_card hsub
    have hu1 := Finset.card_union_le
      (Finset.univ.filter (fun i : Fin m => y i = none) ∪
          Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X))))))
      (Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X'))))))
    have hu2 := Finset.card_union_le
      (Finset.univ.filter (fun i : Fin m => y i = none))
      (Finset.univ.filter (fun i : Fin m => y i = some (!(decide (PM n (ask i \ X))))))
    omega
  refine ⟨ask, fun y => if h : ∃ X, cons X y then h.choose else ∅, ?_⟩
  intro X hX y bit hz he
  have hbit : ∀ i, bit i = decide (PM n (ask i \ X)) := by
    intro i
    simp only [bit, pm, PM]
    refine decide_eq_decide.mpr ⟨fun ⟨p, hp⟩ => ⟨p, fun j => ?_⟩, fun ⟨p, hp⟩ => ⟨p, fun j => ?_⟩⟩
    · have := hp j
      simp only [Finset.mem_sdiff] at this ⊢
      exact this
    · have := hp j
      simp only [Finset.mem_sdiff] at this ⊢
      exact this
  have hcons : cons X y := by
    refine ⟨hX, by convert hz, ?_⟩
    simp only [hbit] at he
    convert he
  have hex : ∃ X, cons X y := ⟨X, hcons⟩
  simp only [dif_pos hex]
  exact uniq _ _ y hex.choose_spec hcons

/-- d Latin squares with pairwise small overlaps give a code of n*d queries -/
theorem recover_of_squares (n e z m : ℕ) (L : Fin (2*e+z+1) → Fin n × Fin n → Fin n)
    (hL : ∀ k, Latin n (L k))
    (hov : ∀ c c' : Fin n × Fin n, c ≠ c' →
      2 * (Finset.univ.filter (fun k => L k c = L k c')).card ≤ 2*e+z+1)
    (hm : n * (2*e+z+1) ≤ m) : Recover n e z m := by
  refine recover_of_classes n e z m (ι := Fin (2*e+z+1) × Fin n) ?_ (fun q => L q.1) (fun q => q.2)
    (fun q => hL q.1) ?_ ?_
  · simp only [Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm]
    exact hm
  · intro c
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (2*e+z+1))))
      (t := Finset.univ.filter (fun q : Fin (2*e+z+1) × Fin n => L q.1 c = q.2))
      (fun k => (k, L k c)) ?_ ?_
    · simpa using this
    · intro k _
      simp
    · intro k _ k' _ h
      exact congrArg Prod.fst h
  · intro c c' hcc
    have hK := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2*e+z+1)))) (fun k => L k c = L k c')
    have h2 := hov c c' hcc
    have hmap := Finset.card_le_card_of_injOn
      (s := (Finset.univ.filter (fun k : Fin (2*e+z+1) => ¬ L k c = L k c')) ×ˢ
        (Finset.univ : Finset Bool))
      (t := Finset.univ.filter
        (fun q : Fin (2*e+z+1) × Fin n => ¬ (L q.1 c = q.2 ↔ L q.1 c' = q.2)))
      (fun kb => (kb.1, if kb.2 then L kb.1 c else L kb.1 c')) ?_ ?_
    · simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
        at hmap hK
      omega
    · rintro ⟨k, b⟩ hkb
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hkb
      have hkb' : ¬ L k c' = L k c := fun h => hkb h.symm
      cases b
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Bool.false_eq_true, if_false]
        tauto
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, if_true]
        tauto
    · rintro ⟨k, b⟩ hkb ⟨k', b'⟩ _ h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true] at hkb
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      cases b <;> cases b' <;> simp_all

/-- the case d = 1 from an orthogonal pair: 2n-1 queries -/
theorem recover_d1 (n m : ℕ) (f g : Fin n × Fin n → Fin n) (hf : Latin n f) (hg : Latin n g)
    (hfg : Function.Injective (fun u : Fin n × Fin n => (f u, g u))) (hm : 2*n-1 ≤ m) :
    Recover n 0 0 m := by
  refine recover_of_classes n 0 0 m (ι := Fin n ⊕ Fin (n-1)) ?_
    (fun q => Sum.elim (fun _ => f) (fun _ => g) q)
    (fun q => Sum.elim (fun v => v) (fun w => ⟨w.val + 1, by have := w.isLt; omega⟩) q)
    ?_ ?_ ?_
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro q
    cases q with
    | inl _ => exact hf
    | inr _ => exact hg
  · intro c
    have : 0 < (Finset.univ.filter (fun q : Fin n ⊕ Fin (n-1) =>
        Sum.elim (fun _ => f) (fun _ => g) q c =
          Sum.elim (fun v => v) (fun w => (⟨w.val + 1, by have := w.isLt; omega⟩ : Fin n)) q)).card :=
      Finset.card_pos.mpr ⟨Sum.inl (f c), by simp⟩
    omega
  · intro c c' hcc
    have hpos : (Finset.univ.filter (fun q : Fin n ⊕ Fin (n-1) =>
        ¬ (Sum.elim (fun _ => f) (fun _ => g) q c =
          Sum.elim (fun v => v) (fun w => (⟨w.val + 1, by have := w.isLt; omega⟩ : Fin n)) q ↔
          Sum.elim (fun _ => f) (fun _ => g) q c' =
          Sum.elim (fun v => v) (fun w => (⟨w.val + 1, by have := w.isLt; omega⟩ : Fin n)) q))).Nonempty := by
      by_cases hfc : f c = f c'
      · have hgc : g c ≠ g c' := by
          intro hgc
          apply hcc
          apply hfg
          simp only [hfc, hgc]
        have hgv : (g c).val ≠ (g c').val := fun h => hgc (Fin.ext h)
        by_cases h0 : (g c).val = 0
        · refine ⟨Sum.inr ⟨(g c').val - 1, by have := (g c').isLt; omega⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr, Fin.ext_iff]
          intro h
          have := h.mpr (by omega)
          omega
        · refine ⟨Sum.inr ⟨(g c).val - 1, by have := (g c).isLt; omega⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inr, Fin.ext_iff]
          intro h
          have := h.mp (by omega)
          omega
      · refine ⟨Sum.inl (f c), ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.elim_inl]
        intro h
        exact hfc (h.mp trivial).symm
    have := Finset.card_pos.mpr hpos
    omega

/-- a set of indices in a block of Fin d -/
theorem card_fin_block (d lo hi : ℕ) (s : Finset (Fin d)) (hs : ∀ k ∈ s, lo ≤ k.val ∧ k.val < hi) :
    s.card ≤ hi - lo := by
  have := Finset.card_le_card_of_injOn (s := s) (t := Finset.Ico lo hi) (fun k : Fin d => k.val) ?_
    Fin.val_injective.injOn
  · simpa using this
  · intro k hk
    rw [Finset.mem_coe] at hk
    rw [Finset.mem_coe, Finset.mem_Ico]
    exact hs k hk

/-- squares from a pairwise orthogonal family, assigned in blocks -/
theorem squares_of_family (n d r : ℕ) (F : Fin r → Fin n × Fin n → Fin n) (hF : ∀ j, Latin n (F j))
    (horth : ∀ j j' : Fin r, j ≠ j' → ∀ c c' : Fin n × Fin n,
      F j c = F j c' → F j' c = F j' c' → c = c')
    (b : Fin d → Fin r) (hb : ∀ j, 2 * (Finset.univ.filter (fun k => b k = j)).card ≤ d) :
    ∃ L : Fin d → Fin n × Fin n → Fin n, (∀ k, Latin n (L k)) ∧
      ∀ c c' : Fin n × Fin n, c ≠ c' →
        2 * (Finset.univ.filter (fun k => L k c = L k c')).card ≤ d := by
  refine ⟨fun k => F (b k), fun k => hF (b k), ?_⟩
  intro c c' hcc
  by_cases h : ∃ j, F j c = F j c'
  · obtain ⟨j, hj⟩ := h
    refine le_trans ?_ (hb j)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hne
    exact hcc (horth j (b k) (Ne.symm hne) c c' hj hk)
  · have h0 : (Finset.univ.filter (fun k => F (b k) c = F (b k) c')).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk
      exact h ⟨b k, hk⟩
    simp only [h0]
    omega

/-- three blocks of sizes d/2, d/2, d - 2(d/2) -/
def blk3 (d : ℕ) (k : Fin d) : Fin 3 :=
  ⟨if k.val < d/2 then 0 else if k.val < 2*(d/2) then 1 else 2, by split_ifs <;> omega⟩

theorem blk3_card (d : ℕ) (hd : 2 ≤ d) (j : Fin 3) :
    2 * (Finset.univ.filter (fun k => blk3 d k = j)).card ≤ d := by
  obtain ⟨j, hj⟩ := j
  have key := card_fin_block d (if j = 0 then 0 else if j = 1 then d/2 else 2*(d/2))
    (if j = 0 then d/2 else if j = 1 then 2*(d/2) else d)
    (Finset.univ.filter (fun k => blk3 d k = ⟨j, hj⟩)) ?_
  · split_ifs at key <;> omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hv := congrArg Fin.val hk
    simp only [blk3] at hv
    have := k.isLt
    split_ifs at hv ⊢ <;> omega

/-- two blocks of sizes d/2, d - d/2 -/
def blk2 (d : ℕ) (k : Fin d) : Fin 2 :=
  ⟨if k.val < d/2 then 0 else 1, by split_ifs <;> omega⟩

theorem blk2_card (d : ℕ) (hd : d % 2 = 0) (j : Fin 2) :
    2 * (Finset.univ.filter (fun k => blk2 d k = j)).card ≤ d := by
  obtain ⟨j, hj⟩ := j
  have key := card_fin_block d (if j = 0 then 0 else d/2) (if j = 0 then d/2 else d)
    (Finset.univ.filter (fun k => blk2 d k = ⟨j, hj⟩)) ?_
  · split_ifs at key <;> omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hv := congrArg Fin.val hk
    simp only [blk2] at hv
    have := k.isLt
    split_ifs at hv ⊢ <;> omega

/-- an orthogonal pair as a family of two -/
theorem pair_family (n : ℕ) (f g : Fin n × Fin n → Fin n)
    (hfg : Function.Injective (fun u : Fin n × Fin n => (f u, g u))) :
    ∀ j j' : Fin 2, j ≠ j' → ∀ c c' : Fin n × Fin n,
      (![f, g] : Fin 2 → Fin n × Fin n → Fin n) j c = (![f, g] : Fin 2 → Fin n × Fin n → Fin n) j c' →
      (![f, g] : Fin 2 → Fin n × Fin n → Fin n) j' c = (![f, g] : Fin 2 → Fin n × Fin n → Fin n) j' c' →
        c = c' := by
  intro j j' hjj c c' h1 h2
  fin_cases j <;> fin_cases j'
  · exact absurd rfl hjj
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one] at h1 h2
    exact hfg (Prod.ext h1 h2)
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one] at h1 h2
    exact hfg (Prod.ext h2 h1)
  · exact absurd rfl hjj

theorem two_mul_inj (n : ℕ) (hodd : n % 2 = 1) (x y : ℕ) (hx : x < n) (hy : y < n)
    (h : (x + x) % n = (y + y) % n) : x = y := by
  rcases Nat.lt_or_ge (x + x) n with h3 | h3 <;> rcases Nat.lt_or_ge (y + y) n with h4 | h4
  · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4] at h
    omega
  · rw [Nat.mod_eq_of_lt h3, Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_of_lt h4, Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at h
    omega
  · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- odd n: (i+j, i-j) is an orthogonal pair -/
theorem odd_pair (n : ℕ) (hn : 1 ≤ n) (hodd : n % 2 = 1) :
    ∃ f g : Fin n × Fin n → Fin n, Latin n f ∧ Latin n g ∧
      Function.Injective (fun u : Fin n × Fin n => (f u, g u)) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun c => c.1 + c.2, fun c => c.1 - c.2, ⟨fun i j j' h => ?_, fun j i i' h => ?_⟩,
    ⟨fun i j j' h => ?_, fun j i i' h => ?_⟩, ?_⟩
  · simpa using h
  · simpa using h
  · simpa using h
  · simpa using h
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hii : i + i = i' + i' := by
      calc i + i = (i + j) + (i - j) := by abel
        _ = (i' + j') + (i' - j') := by rw [h1, h2]
        _ = i' + i' := by abel
    have hi : i = i' := by
      apply Fin.ext
      have hv := congrArg Fin.val hii
      rw [Fin.val_add, Fin.val_add] at hv
      exact two_mul_inj n hodd _ _ i.isLt i'.isLt hv
    subst hi
    have hj : j = j' := by simpa using h1
    rw [hj]

/-- prime powers: three pairwise orthogonal squares from the field of order n -/
theorem field_squares (n p a : ℕ) (hp : p.Prime) (hn : n = p^(a+1)) (h4 : 4 ≤ n) :
    ∃ F : Fin 3 → Fin n × Fin n → Fin n, (∀ j, Latin n (F j)) ∧
      ∀ j j' : Fin 3, j ≠ j' → ∀ c c' : Fin n × Fin n,
        F j c = F j c' → F j' c = F j' c' → c = c' := by
  have := Fact.mk hp
  have hK : Nat.card (GaloisField p (a+1)) = n := by
    rw [GaloisField.card p (a+1) (by omega), hn]
  let φ : GaloisField p (a+1) ≃ Fin n := Finite.equivFinOfCardEq hK
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ : ∃ s t u : GaloisField p (a+1),
      s ≠ 0 ∧ t ≠ 0 ∧ u ≠ 0 ∧ s ≠ t ∧ s ≠ u ∧ t ≠ u := by
    classical
    haveI : Fintype (GaloisField p (a+1)) := Fintype.ofFinite _
    have hc : 2 < (Finset.univ.erase (0 : GaloisField p (a+1))).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, hK]
      omega
    obtain ⟨s, hs, t, ht, u, hu, h1, h2, h3⟩ := Finset.two_lt_card.mp hc
    exact ⟨s, t, u, (Finset.mem_erase.mp hs).1, (Finset.mem_erase.mp ht).1,
      (Finset.mem_erase.mp hu).1, h1, h2, h3⟩
  let sl : Fin 3 → GaloisField p (a+1) := ![s, t, u]
  have hsl0 : ∀ j, sl j ≠ 0 := by
    intro j
    fin_cases j
    · exact hs
    · exact ht
    · exact hu
  have hslinj : ∀ j j', j ≠ j' → sl j ≠ sl j' := by
    intro j j' hjj
    fin_cases j <;> fin_cases j'
    all_goals first
      | exact absurd rfl hjj
      | exact hst | exact hsu | exact htu
      | exact Ne.symm hst | exact Ne.symm hsu | exact Ne.symm htu
  refine ⟨fun j c => φ (sl j * φ.symm c.1 + φ.symm c.2), fun j => ⟨fun i x y h => ?_, fun x i i' h => ?_⟩, ?_⟩
  · have h' := φ.injective h
    simpa using h'
  · have h' := φ.injective h
    have h'' : sl j * φ.symm i = sl j * φ.symm i' := by simpa using h'
    have := mul_left_cancel₀ (hsl0 j) h''
    simpa using this
  · intro j j' hjj c c' h1 h2
    have e1 := φ.injective h1
    have e2 := φ.injective h2
    have hx : φ.symm c.1 = φ.symm c'.1 := by
      have hm : (sl j - sl j') * (φ.symm c.1 - φ.symm c'.1) = 0 := by
        linear_combination e1 - e2
      rcases mul_eq_zero.mp hm with h | h
      · exact absurd (sub_eq_zero.mp h) (hslinj j j' hjj)
      · exact sub_eq_zero.mp h
    have hy : φ.symm c.2 = φ.symm c'.2 := by
      rw [hx] at e1
      simpa using e1
    exact Prod.ext (φ.symm.injective hx) (φ.symm.injective hy)

end Up

theorem upper : letI : ∀ a : Prop, Decidable a := Classical.propDecidable
    ∀ n e z m : ℕ, 4 ≤ n →
    (32 ≤ 2*e+z+1 ∨ (∃ p a : Nat, Nat.Prime p ∧ n = p^(a+1)) ∨
      ((n % 2 = 1 ∨ ∃ f g : Fin n × Fin n → Fin n, Latin n f ∧ Latin n g ∧
          Function.Injective (fun u : Fin n × Fin n => (f u, g u))) ∧
        (2*e+z+1 = 1 ∨ (2*e+z+1) % 2 = 0))) →
    (if 2*e+z+1 = 1 then 2*n-1 else n*(2*e+z+1)) ≤ m → Recover n e z m := by
  intro n e z m hn hcase hcost
  have pair_of : ((∃ p a : Nat, Nat.Prime p ∧ n = p^(a+1)) ∨ n % 2 = 1 ∨
      ∃ f g : Fin n × Fin n → Fin n, Latin n f ∧ Latin n g ∧
        Function.Injective (fun u : Fin n × Fin n => (f u, g u))) →
      ∃ f g : Fin n × Fin n → Fin n, Latin n f ∧ Latin n g ∧
        Function.Injective (fun u : Fin n × Fin n => (f u, g u)) := by
    rintro (⟨p, a, hp, hpn⟩ | hodd | hpr)
    · obtain ⟨F, hF, horth⟩ := Up.field_squares n p a hp hpn hn
      exact ⟨F 0, F 1, hF 0, hF 1, fun c c' h =>
        horth 0 1 (by decide) c c' (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
    · exact Up.odd_pair n (by omega) hodd
    · exact hpr
  split_ifs at hcost with hd1
  · have he0 : e = 0 := by omega
    have hz0 : z = 0 := by omega
    subst he0
    subst hz0
    obtain ⟨f, g, hf, hg, hfg⟩ := pair_of (by
      rcases hcase with h | h | ⟨h, _⟩
      · omega
      · exact Or.inl h
      · exact Or.inr h)
    exact Up.recover_d1 n m f g hf hg hfg hcost
  · have hd2 : 2 ≤ 2*e+z+1 := by omega
    by_cases hpp : ∃ p a : Nat, Nat.Prime p ∧ n = p^(a+1)
    · obtain ⟨p, a, hp, hpn⟩ := hpp
      obtain ⟨F, hF, horth⟩ := Up.field_squares n p a hp hpn hn
      obtain ⟨L, hL, hov⟩ := Up.squares_of_family n (2*e+z+1) 3 F hF horth
        (Up.blk3 (2*e+z+1)) (Up.blk3_card (2*e+z+1) hd2)
      exact Up.recover_of_squares n e z m L hL hov hcost
    · rcases hcase with h32 | hpp' | ⟨hpo, hev⟩
      · obtain ⟨L, hL, hov⟩ := rand_squares n (2*e+z+1) hn hpp h32
        exact Up.recover_of_squares n e z m L hL hov hcost
      · exact absurd hpp' hpp
      · have hev' : (2*e+z+1) % 2 = 0 := by
          rcases hev with h | h
          · exact absurd h hd1
          · exact h
        obtain ⟨f, g, hf, hg, hfg⟩ := pair_of (Or.inr hpo)
        obtain ⟨L, hL, hov⟩ := Up.squares_of_family n (2*e+z+1) 2 ![f, g]
          (fun j => by
            fin_cases j
            · exact hf
            · exact hg)
          (Up.pair_family n f g hfg) (Up.blk2 (2*e+z+1)) (Up.blk2_card (2*e+z+1) hev')
        exact Up.recover_of_squares n e z m L hL hov hcost

end PEqualNP.Outside.L_pcx_532

theorem PEqualNP.Outside.L_pcx_532 :
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ n e z m : Nat, 4 ≤ n →
  let E := Fin n × Fin n
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let recover : Prop :=
    ∃ (ask : Fin m → Finset E) (decode : (Fin m → Option Bool) → Finset E),
      ∀ X : Finset E, X.card ≤ 1 → ∀ y : Fin m → Option Bool,
        let bit := fun i : Fin m => decide (pm (ask i \ X))
        (Finset.univ.filter (fun i : Fin m => y i = none)).card ≤ z →
        (Finset.univ.filter (fun i : Fin m => y i = some (!(bit i)))).card ≤ e →
        decode y = X
  let d := 2*e+z+1
  let cost := if d = 1 then 2*n-1 else n*d
  let latin := fun f : E → Fin n =>
    (∀ i : Fin n, Function.Injective (fun j : Fin n => f (i,j))) ∧
    (∀ j : Fin n, Function.Injective (fun i : Fin n => f (i,j)))
  let pairExists := ∃ f g : E → Fin n, latin f ∧ latin g ∧
    Function.Injective (fun u : E => (f u,g u))
  (recover → cost ≤ m) ∧
    ((32 ≤ d ∨ (∃ p a : Nat, Nat.Prime p ∧ n = p^(a+1)) ∨
      ((n % 2 = 1 ∨ pairExists) ∧ (d = 1 ∨ d % 2 = 0))) → cost ≤ m → recover) := by
  intro n e z m hn
  exact ⟨PEqualNP.Outside.L_pcx_532.lower n e z m hn, PEqualNP.Outside.L_pcx_532.upper n e z m hn⟩
