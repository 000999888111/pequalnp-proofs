import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace PEqualNP.Outside.L_meta_69717

open Finset

private lemma sum_fin_val (q : Nat) :
    (∑ i : Fin q, i.val) = q * (q - 1) / 2 := by
  have h1 : (∑ i : Fin q, i.val) = ∑ i ∈ range q, i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) q]
  rw [h1, Finset.sum_range_id]

private lemma hermite_sum (q : Nat) (hq : 0 < q) (m : Nat) :
    (∑ k : Fin q, (m + q - 1 - k.val) / q) = m := by
  induction m with
  | zero =>
    apply Finset.sum_eq_zero
    intro k _
    have hk : 0 + q - 1 - k.val < q := by omega
    exact Nat.div_eq_of_lt hk
  | succ m ih =>
    let k0 : Fin q := ⟨m % q, Nat.mod_lt m hq⟩
    have hstep : ∀ k : Fin q,
        (m + 1 + q - 1 - k.val) / q =
          (m + q - 1 - k.val) / q + if k = k0 then 1 else 0 := by
      intro k
      have hk : k.val < q := k.isLt
      by_cases heq : k = k0
      · subst heq
        simp only [↓reduceIte, k0]
        have hmod : m % q < q := Nat.mod_lt m hq
        have hdiv : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
        have hA : m + 1 + q - 1 - m % q = q * (m / q + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hB : m + q - 1 - m % q = q * (m / q) + (q - 1) := by omega
        rw [hA, hB, Nat.mul_div_right _ hq]
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt (by omega : q - 1 < q), Nat.add_zero]
      · simp only [heq, ↓reduceIte, Nat.add_zero]
        have hne : k.val ≠ m % q := fun h => heq (Fin.ext h)
        have hA : m + 1 + q - 1 - k.val = (m + q - 1 - k.val) + 1 := by omega
        rw [hA]
        have hrem : (m + q - 1 - k.val) % q ≠ q - 1 := by
          intro h
          have hdiv : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          have hmod : m % q < q := Nat.mod_lt m hq
          by_cases hlt : k.val < m % q
          · have h1 : m + q - 1 - k.val = q * (m / q + 1) + (m % q - 1 - k.val) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            rw [h1, Nat.mul_add_mod] at h
            rw [Nat.mod_eq_of_lt (by omega)] at h
            omega
          · have h1 : m + q - 1 - k.val = q * (m / q) + (m % q + q - 1 - k.val) := by omega
            rw [h1, Nat.mul_add_mod] at h
            rw [Nat.mod_eq_of_lt (by omega)] at h
            omega
        have hlt : (m + q - 1 - k.val) % q + 1 < q := by
          have := Nat.mod_lt (m + q - 1 - k.val) hq
          omega
        have heq2 : (m + q - 1 - k.val) + 1 =
            q * ((m + q - 1 - k.val) / q) + ((m + q - 1 - k.val) % q + 1) := by
          have := Nat.div_add_mod (m + q - 1 - k.val) q
          omega
        rw [heq2, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, Nat.add_zero]
    calc
      (∑ k : Fin q, (m + 1 + q - 1 - k.val) / q)
          = ∑ k : Fin q, ((m + q - 1 - k.val) / q + if k = k0 then 1 else 0) :=
            Finset.sum_congr rfl (fun k _ => hstep k)
      _ = (∑ k : Fin q, (m + q - 1 - k.val) / q) + ∑ k : Fin q, (if k = k0 then 1 else 0) :=
            Finset.sum_add_distrib
      _ = m + 1 := by simp [ih]

private lemma egervary {q : Nat} (M : Fin q → Fin q → Nat) :
    ∃ (g : Equiv.Perm (Fin q)) (u v : Fin q → ℤ),
      (∀ i j, (M i j : ℤ) ≤ u i + v j) ∧
      (∑ i : Fin q, (M i (g i) : ℤ)) = (∑ i : Fin q, u i) + (∑ j : Fin q, v j) := by
  let P : Nat → Prop := fun k =>
    ∃ u v : Fin q → ℤ, (∀ i j, (M i j : ℤ) ≤ u i + v j) ∧
      (∑ i : Fin q, u i) + (∑ j : Fin q, v j) = (k : ℤ)
  have hP : ∃ k, P k := by
    refine ⟨∑ i : Fin q, ∑ j : Fin q, M i j, fun i => ((∑ j : Fin q, M i j : Nat) : ℤ), fun _ => 0, ?_, ?_⟩
    · intro i j
      simp only [add_zero]
      exact Nat.cast_le.mpr (Finset.single_le_sum (f := fun j => M i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    · simp only [Finset.sum_const_zero, add_zero, Nat.cast_sum]
  classical
  let k := Nat.find hP
  obtain ⟨u, v, huv, hsum⟩ := Nat.find_spec hP
  let t : Fin q → Finset (Fin q) := fun i => Finset.univ.filter (fun j => (M i j : ℤ) = u i + v j)
  have hHall : ∀ S : Finset (Fin q), S.card ≤ (S.biUnion t).card := by
    intro S
    by_contra hlt
    push_neg at hlt
    let N := S.biUnion t
    let u' : Fin q → ℤ := fun i => if i ∈ S then u i - 1 else u i
    let v' : Fin q → ℤ := fun j => if j ∈ N then v j + 1 else v j
    have huv' : ∀ i j, (M i j : ℤ) ≤ u' i + v' j := by
      intro i j
      have hle := huv i j
      dsimp only [u', v']
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ N
      · simp [hi, hj]; linarith
      · simp only [hi, hj, ↓reduceIte]
        have hnot : j ∉ t i := fun hm => hj (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)
        have hne : (M i j : ℤ) ≠ u i + v j := by
          intro heq
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        omega
      · simp [hi, hj]; linarith
      · simp [hi, hj]; exact hle
    have hsu' : (∑ i : Fin q, u' i) = (∑ i : Fin q, u i) - (S.card : ℤ) := by
      have h1 : ∀ i : Fin q, u' i = u i - (if i ∈ S then (1 : ℤ) else 0) := by
        intro i; dsimp only [u']; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsv' : (∑ j : Fin q, v' j) = (∑ j : Fin q, v j) + (N.card : ℤ) := by
      have h1 : ∀ j : Fin q, v' j = v j + (if j ∈ N then (1 : ℤ) else 0) := by
        intro j; dsimp only [v']; split_ifs <;> ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have htot : (∑ i : Fin q, u' i) + (∑ j : Fin q, v' j) = (k : ℤ) - (S.card : ℤ) + (N.card : ℤ) := by
      rw [hsu', hsv']; linarith
    have hnonneg : 0 ≤ (∑ i : Fin q, u' i) + (∑ j : Fin q, v' j) := by
      calc
        (0 : ℤ) ≤ ∑ i : Fin q, (M i i : ℤ) :=
          Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
        _ ≤ ∑ i : Fin q, (u' i + v' i) :=
          Finset.sum_le_sum (fun i _ => huv' i i)
        _ = (∑ i : Fin q, u' i) + (∑ j : Fin q, v' j) := Finset.sum_add_distrib
    let k' := ((∑ i : Fin q, u' i) + (∑ j : Fin q, v' j)).toNat
    have hk'eq : (k' : ℤ) = (∑ i : Fin q, u' i) + (∑ j : Fin q, v' j) :=
      Int.toNat_of_nonneg hnonneg
    have hk'lt : k' < k := by
      have : (k' : ℤ) < (k : ℤ) := by
        rw [hk'eq, htot]
        have : (N.card : ℤ) < (S.card : ℤ) := Nat.cast_lt.mpr hlt
        linarith
      exact Int.ofNat_lt.mp this
    exact Nat.find_min hP hk'lt ⟨u', v', huv', hk'eq.symm⟩
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hHall
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  let g : Equiv.Perm (Fin q) := Equiv.ofBijective f hfbij
  refine ⟨g, u, v, huv, ?_⟩
  have htight : ∀ i : Fin q, (M i (g i) : ℤ) = u i + v (g i) := by
    intro i
    have hm := hfmem i
    rw [Finset.mem_filter] at hm
    exact hm.2
  calc
    (∑ i : Fin q, (M i (g i) : ℤ))
        = ∑ i : Fin q, (u i + v (g i)) := Finset.sum_congr rfl (fun i _ => htight i)
    _ = (∑ i : Fin q, u i) + ∑ i : Fin q, v (g i) := Finset.sum_add_distrib
    _ = (∑ i : Fin q, u i) + ∑ j : Fin q, v j := by rw [Equiv.sum_comp g v]

private lemma exists_x_good (n q : Nat) (hq : 2 ≤ q) (hn : q * (q - 1) < n) :
    ∃ x : Fin n → Fin q, ∀ z : Fin n → Fin q, ∃ g : Equiv.Perm (Fin q),
      (n + q * (q - 1) / 2) / q ≤
        ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j))).card := by
  let T := (n + q * (q - 1) / 2) / q
  have hq0 : 0 < q := by omega
  have hq_le_T : q - 1 ≤ T := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    have : (q - 1) * q = q * (q - 1) := Nat.mul_comm _ _
    omega
  have hsum_le : (∑ i : Fin q, (T - i.val)) ≤ n := by
    have hle : ∀ i : Fin q, i.val ≤ T := fun i => by omega
    have hcast : ((∑ i : Fin q, (T - i.val) : Nat) : ℤ) =
        (q : ℤ) * (T : ℤ) - ((∑ i : Fin q, i.val : Nat) : ℤ) := by
      rw [Nat.cast_sum, Nat.cast_sum]
      have hterm : ∀ i : Fin q, ((T - i.val : Nat) : ℤ) = (T : ℤ) - (i.val : ℤ) :=
        fun i => Nat.cast_sub (hle i)
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_fin_val] at hcast
    have hqT : q * T ≤ n + q * (q - 1) / 2 := Nat.mul_div_le _ _
    have hcast2 : ((∑ i : Fin q, (T - i.val) : Nat) : ℤ) ≤ (n : ℤ) := by
      rw [hcast]
      have : (q : ℤ) * (T : ℤ) ≤ (n : ℤ) + ((q * (q - 1) / 2 : Nat) : ℤ) := by exact_mod_cast hqT
      linarith
    exact Int.ofNat_le.mp hcast2
  let rem := n - ∑ i : Fin q, (T - i.val)
  let c : Fin q → Nat := fun i => (T - i.val) + if i.val = 0 then rem else 0
  have hc_ge : ∀ i : Fin q, T - i.val ≤ c i := fun i => Nat.le_add_right _ _
  have hc_sum : (∑ i : Fin q, c i) = n := by
    have h1 : (∑ i : Fin q, c i) =
        (∑ i : Fin q, (T - i.val)) + ∑ i : Fin q, (if i.val = 0 then rem else 0) :=
      Finset.sum_add_distrib
    rw [h1]
    have h2 : (∑ i : Fin q, (if i.val = 0 then rem else 0)) = rem := by
      let i0 : Fin q := ⟨0, hq0⟩
      rw [Finset.sum_eq_single i0]
      · simp [i0]
      · intro b _ hb
        have : b.val ≠ 0 := fun h => hb (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [h2]
    omega
  let e : Fin n ≃ Σ i : Fin q, Fin (c i) := (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, hc_sum])).symm
  let x : Fin n → Fin q := fun v => (e v).1
  have hx_card : ∀ i : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i)).card = c i := by
    intro i
    let f : Fin (c i) ↪ Fin n :=
      ⟨fun k => e.symm ⟨i, k⟩, fun a b hab => by
        have := e.symm.injective hab
        exact eq_of_heq (Sigma.mk.inj this).2⟩
    have himg : (Finset.univ : Finset (Fin n)).filter (fun v => x v = i) = Finset.univ.map f := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, x]
      constructor
      · intro hv
        let p := e v
        have hp : p.1 = i := hv
        refine ⟨hp ▸ p.2, ?_⟩
        apply e.injective
        change e (e.symm ⟨i, hp ▸ p.2⟩) = p
        rw [Equiv.apply_symm_apply]
        exact Sigma.ext hp.symm (by cases hp; exact HEq.rfl)
      · rintro ⟨k, rfl⟩
        change (e (e.symm ⟨i, k⟩)).1 = i
        rw [Equiv.apply_symm_apply]
    rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine ⟨x, ?_⟩
  intro z
  let M : Fin q → Fin q → Nat := fun i j =>
    ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = j)).card
  have hM_row : ∀ i : Fin q, (∑ j : Fin q, M i j) = c i := by
    intro i
    rw [← hx_card i]
    have hbi : (Finset.univ : Finset (Fin n)).filter (fun v => x v = i) =
        Finset.univ.biUnion (fun j : Fin q => Finset.univ.filter (fun v => x v = i ∧ z v = j)) := by
      ext v; simp
    rw [hbi, Finset.card_biUnion]
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
    exact hab (hva.2.symm.trans hvb.2)
  obtain ⟨g0, u, v, huv, hopt⟩ := egervary M
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq0⟩, Finset.mem_univ _⟩
  let m : ℤ := Finset.univ.inf' hne u
  have hm_le : ∀ i : Fin q, m ≤ u i := fun i => Finset.inf'_le u (Finset.mem_univ i)
  obtain ⟨imin, _, hmin⟩ := Finset.exists_mem_eq_inf' hne u
  let S : Finset (Fin q) := Finset.univ.filter (fun i => m < u i)
  have hS_lt : S.card < q := by
    have hnot : imin ∉ S := by
      intro hmem
      have hlt : m < u imin := (Finset.mem_filter.mp hmem).2
      have heq : m = u imin := hmin
      omega
    have hsub : S ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hnot (h ▸ Finset.mem_univ imin))
    simpa using Finset.card_lt_card hsub
  let I : Finset (Fin q) := Finset.univ.filter (fun i => i.val ≤ S.card)
  have hI_card : I.card = S.card + 1 := by
    have hbi : I = (Finset.range (S.card + 1)).attach.image
        (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
      ext i
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hi
        exact ⟨i.val, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Fin.ext rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hbi, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      exact Subtype.ext (congrArg Fin.val hab)
  have hex_i0 : ∃ i0 ∈ I, i0 ∉ S := by
    by_contra hall
    push_neg at hall
    have hsub : I ⊆ S := fun a ha => hall a ha
    have := Finset.card_le_card hsub
    omega
  obtain ⟨i0, hi0I, hi0S⟩ := hex_i0
  have hi0_le : i0.val ≤ S.card := (Finset.mem_filter.mp hi0I).2
  have hui0 : u i0 = m := by
    have h1 := hm_le i0
    have h2 : ¬ m < u i0 := fun h => hi0S (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, h⟩)
    omega
  have hsum_u : (q : ℤ) * m + (S.card : ℤ) ≤ ∑ i : Fin q, u i := by
    have hterm : ∀ i : Fin q, m + (if i ∈ S then (1 : ℤ) else 0) ≤ u i := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have := (Finset.mem_filter.mp hi).2
        omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact hm_le i
    calc
      (q : ℤ) * m + (S.card : ℤ)
          = (∑ _i : Fin q, m) + ∑ i : Fin q, (if i ∈ S then (1 : ℤ) else 0) := by
            simp [Finset.sum_boole]
      _ = ∑ i : Fin q, (m + if i ∈ S then (1 : ℤ) else 0) := Finset.sum_add_distrib.symm
      _ ≤ ∑ i : Fin q, u i := Finset.sum_le_sum (fun i _ => hterm i)
  have hrow_i0 : (T : ℤ) - (S.card : ℤ) ≤ (q : ℤ) * m + ∑ j : Fin q, v j := by
    have h1 : ((c i0 : Nat) : ℤ) ≤ ∑ j : Fin q, (u i0 + v j) := by
      rw [← hM_row i0, Nat.cast_sum]
      exact Finset.sum_le_sum (fun j _ => huv i0 j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hui0] at h1
    have h2 : (T : ℤ) - (i0.val : ℤ) ≤ (c i0 : ℤ) := by
      have hc := hc_ge i0
      have hiT : i0.val ≤ T := by omega
      have hsub : ((T - i0.val : Nat) : ℤ) = (T : ℤ) - (i0.val : ℤ) := Nat.cast_sub hiT
      have hle2 : ((T - i0.val : Nat) : ℤ) ≤ (c i0 : ℤ) := Nat.cast_le.mpr hc
      linarith
    have h3 : (i0.val : ℤ) ≤ (S.card : ℤ) := Nat.cast_le.mpr hi0_le
    linarith
  have hT_le_M : T ≤ ∑ i : Fin q, M i (g0 i) := by
    have hcast : (T : ℤ) ≤ ((∑ i : Fin q, M i (g0 i) : Nat) : ℤ) := by
      rw [Nat.cast_sum, hopt]
      linarith
    exact Int.ofNat_le.mp hcast
  refine ⟨g0.symm, ?_⟩
  have hAeq : ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g0.symm (z j))).card =
      ∑ i : Fin q, M i (g0 i) := by
    have hbi : (Finset.univ : Finset (Fin n)).filter (fun j => x j = g0.symm (z j)) =
        Finset.univ.biUnion (fun i : Fin q => Finset.univ.filter (fun v => x v = i ∧ z v = g0 i)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hv
        refine ⟨x v, rfl, ?_⟩
        rw [hv, Equiv.apply_symm_apply]
      · rintro ⟨i, rfl, hz⟩
        rw [hz, Equiv.symm_apply_apply]
    rw [hbi, Finset.card_biUnion]
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hva hvb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
    exact hab (hva.1.symm.trans hvb.1)
  rw [hAeq]
  exact hT_le_M

private lemma rec_heq {α : Type*} {P : α → Type*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h; rfl

private lemma exists_map_le_cap {α : Type*} [Fintype α] [DecidableEq α] {q : Nat}
    (r : Fin q → Nat) (hcard : Fintype.card α ≤ ∑ j : Fin q, r j) :
    ∃ f : α → Fin q, ∀ j : Fin q, ((Finset.univ : Finset α).filter (fun a => f a = j)).card ≤ r j := by
  have hle : Fintype.card α ≤ Fintype.card (Σ j : Fin q, Fin (r j)) := by
    simpa [Fintype.card_sigma] using hcard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  refine ⟨fun a => (emb a).1, ?_⟩
  intro j
  let S := (Finset.univ : Finset α).filter (fun a => (emb a).1 = j)
  let g : S → Fin (r j) := fun a =>
    (Finset.mem_filter.mp a.2).2 ▸ (emb a.1).2
  have hginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    apply emb.injective
    have ha : (emb a.1).1 = j := (Finset.mem_filter.mp a.2).2
    have hb : (emb b.1).1 = j := (Finset.mem_filter.mp b.2).2
    have h1 : (emb a.1).1 = (emb b.1).1 := ha.trans hb.symm
    have h2 : HEq (emb a.1).2 (emb b.1).2 := by
      have hpa : HEq (ha ▸ (emb a.1).2) (emb a.1).2 := rec_heq (P := fun k => Fin (r k)) ha (emb a.1).2
      have hpb : HEq (hb ▸ (emb b.1).2) (emb b.1).2 := rec_heq (P := fun k => Fin (r k)) hb (emb b.1).2
      exact hpa.symm.trans ((heq_of_eq hab).trans hpb)
    exact Sigma.ext h1 h2
  have hle2 := Fintype.card_le_of_injective g hginj
  rw [Fintype.card_coe, Fintype.card_fin] at hle2
  exact hle2

private lemma exists_surj_z_bad (n q : Nat) (hq : 2 ≤ q) (hn : q * (q - 1) < n) (x : Fin n → Fin q) :
    ∃ z : Fin n → Fin q, Function.Surjective z ∧
      ∀ g : Equiv.Perm (Fin q),
        ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j))).card ≤
          (n + q * (q - 1) / 2) / q := by
  classical
  let T := (n + q * (q - 1) / 2) / q
  have hq0 : 0 < q := by omega
  let c : Fin q → Nat := fun i => ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i)).card
  have hc_sum : (∑ i : Fin q, c i) = n := by
    have hbi : (Finset.univ : Finset (Fin n)) =
        Finset.univ.biUnion (fun i : Fin q => Finset.univ.filter (fun v => x v = i)) := by
      ext v; simp
    have h1 := congrArg Finset.card hbi
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion] at h1
    · exact h1.symm
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
      exact hab (hva.symm.trans hvb)
  let u : Fin q → Fin q → Nat := fun k i => (c i + q - 1 - k.val) / q
  let f : Fin q → Nat := fun k => k.val + ∑ i : Fin q, u k i
  have hf_sum : (∑ k : Fin q, f k) = n + q * (q - 1) / 2 := by
    calc
      (∑ k : Fin q, f k)
          = (∑ k : Fin q, k.val) + ∑ k : Fin q, ∑ i : Fin q, u k i := Finset.sum_add_distrib
      _ = q * (q - 1) / 2 + ∑ i : Fin q, ∑ k : Fin q, u k i := by
            rw [sum_fin_val, Finset.sum_comm]
      _ = q * (q - 1) / 2 + ∑ i : Fin q, c i := by
            congr 1
            exact Finset.sum_congr rfl (fun i _ => hermite_sum q hq0 (c i))
      _ = n + q * (q - 1) / 2 := by rw [hc_sum]; omega
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq0⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ f hne
  have hfk_le : f k ≤ T := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    calc
      f k * q = ∑ _j : Fin q, f k := by simp [Nat.mul_comm]
      _ ≤ ∑ j : Fin q, f j := Finset.sum_le_sum (fun j _ => hk_min j (Finset.mem_univ j))
      _ = n + q * (q - 1) / 2 := hf_sum
  let cap : Fin q → Fin q → Nat := fun i j => u k i + if j.val < k.val then 1 else 0
  have hcap_sum : ∀ i : Fin q, c i ≤ ∑ j : Fin q, cap i j := by
    intro i
    have h1 : (∑ j : Fin q, cap i j) = q * u k i + k.val := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      congr 1
      rw [Finset.sum_boole]
      have hcard_lt : (Finset.univ.filter (fun j : Fin q => j.val < k.val)).card = k.val := by
        have hbi : Finset.univ.filter (fun j : Fin q => j.val < k.val) =
            (Finset.range k.val).attach.image
              (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · intro hj
            exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact Finset.mem_range.mp ha
        rw [hbi, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      simpa using hcard_lt
    rw [h1]
    have hdiv := Nat.div_add_mod (c i + q - 1 - k.val) q
    have hmod := Nat.mod_lt (c i + q - 1 - k.val) hq0
    have hklt : k.val < q := k.isLt
    dsimp only [u]
    omega
  let S : Finset (Fin q) := Finset.univ.filter (fun i => 1 ≤ u k i)
  have hnotS_le : ∀ i, i ∉ S → c i ≤ q - 1 := by
    intro i hi
    have hu0 : u k i = 0 := by
      have : ¬ 1 ≤ u k i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      omega
    have hlt : c i + q - 1 - k.val < q := by
      by_contra hge
      push_neg at hge
      have h1 : 1 ≤ (c i + q - 1 - k.val) / q := (Nat.le_div_iff_mul_le hq0).mpr (by omega)
      dsimp only [u] at hu0
      omega
    have hklt : k.val < q := k.isLt
    omega
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : n ≤ q * (q - 1) := by
      calc
        n = ∑ i : Fin q, c i := hc_sum.symm
        _ ≤ ∑ _i : Fin q, (q - 1) := Finset.sum_le_sum (fun i _ => hnotS_le i (by simp [hemp]))
        _ = q * (q - 1) := by simp
    omega
  let VS : Finset (Fin n) := Finset.univ.filter (fun v => x v ∈ S)
  have hVS_card : q ≤ VS.card := by
    have hbi : VS = S.biUnion (fun i => Finset.univ.filter (fun v => x v = i)) := by
      ext v; simp [VS]
    have hcardVS : VS.card = ∑ i ∈ S, c i := by
      rw [hbi, Finset.card_biUnion]
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
      exact hab (hva.symm.trans hvb)
    have hsplit : (∑ i ∈ S, c i) + (∑ i ∈ Sᶜ, c i) = n := by
      rw [Finset.sum_add_sum_compl, hc_sum]
    have hSc_card : Sᶜ.card ≤ q - 1 := by
      have h1 : S.card + Sᶜ.card = q := by
        simpa using Finset.card_add_card_compl S
      have h2 : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
      omega
    have hSc_sum : (∑ i ∈ Sᶜ, c i) ≤ (q - 1) * (q - 1) := by
      calc
        (∑ i ∈ Sᶜ, c i) ≤ ∑ _i ∈ Sᶜ, (q - 1) :=
          Finset.sum_le_sum (fun i hi => hnotS_le i (Finset.mem_compl.mp hi))
        _ = Sᶜ.card * (q - 1) := by simp
        _ ≤ (q - 1) * (q - 1) := Nat.mul_le_mul_right _ hSc_card
    have hq_mul : (q - 1) * (q - 1) + q = q * (q - 1) + 1 := by
      cases q with
      | zero => omega
      | succ q' => simp only [Nat.add_sub_cancel]; ring
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hVS_card
  let eB : B ≃ Fin q := Fintype.equivFinOfCardEq (by simp [hBcard])
  have hrem_map : ∀ i : Fin q,
      ∃ fi : ({v : Fin n // x v = i ∧ v ∉ B}) → Fin q,
        ∀ j : Fin q,
          ((Finset.univ.filter (fun a : {v : Fin n // x v = i ∧ v ∉ B} => fi a = j)).card) ≤
            cap i j - if (∃ v : B, x v.1 = i ∧ eB v = j) then 1 else 0 := by
    intro i
    let Ai : Finset (Fin n) := Finset.univ.filter (fun v => x v = i ∧ v ∉ B)
    let Bi : Finset (Fin n) := Finset.univ.filter (fun v => x v = i ∧ v ∈ B)
    let usedi : Finset (Fin q) := Bi.attach.image (fun v => eB ⟨v.1, (Finset.mem_filter.mp v.2).2.2⟩)
    have hused_iff : ∀ j : Fin q, j ∈ usedi ↔ ∃ v : B, x v.1 = i ∧ eB v = j := by
      intro j
      simp only [usedi, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨v, hv, hjeq⟩
        have hfv := Finset.mem_filter.mp hv
        exact ⟨v, hfv.2.2, hfv.2.1, hjeq⟩
      · rintro ⟨v, hvB, hxv, hjeq⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv, hvB⟩, hjeq⟩
    have hused_card : usedi.card = Bi.card := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 : (⟨a.1, (Finset.mem_filter.mp a.2).2.2⟩ : B) = ⟨b.1, (Finset.mem_filter.mp b.2).2.2⟩ :=
          eB.injective hab
        exact Subtype.ext (congrArg (fun x : B => x.1) h1)
    have hused_le : ∀ j ∈ usedi, 1 ≤ cap i j := by
      intro j hj
      obtain ⟨v, hxv, _⟩ := (hused_iff j).mp hj
      have hvVS : v.1 ∈ VS := hBsub v.2
      have hiS : i ∈ S := by
        rw [← hxv]
        exact (Finset.mem_filter.mp hvVS).2
      have hu1 : 1 ≤ u k i := (Finset.mem_filter.mp hiS).2
      dsimp only [cap]
      omega
    have hAi_Bi : Ai.card + Bi.card = c i := by
      have hdisj : Disjoint Ai Bi := by
        rw [Finset.disjoint_left]
        intro v hva hvb
        exact (Finset.mem_filter.mp hva).2.2 (Finset.mem_filter.mp hvb).2.2
      have hunion : Ai ∪ Bi = Finset.univ.filter (fun v => x v = i) := by
        ext v; simp [Ai, Bi]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    let r : Fin q → Nat := fun j => cap i j - if j ∈ usedi then 1 else 0
    have hr_sum : Fintype.card {v : Fin n // x v = i ∧ v ∉ B} ≤ ∑ j : Fin q, r j := by
      have hcardA : Fintype.card {v : Fin n // x v = i ∧ v ∉ B} = Ai.card := by
        simpa [Ai] using Fintype.card_subtype (fun v : Fin n => x v = i ∧ v ∉ B)
      rw [hcardA]
      have hle_j : ∀ j : Fin q, (if j ∈ usedi then 1 else 0) ≤ cap i j := by
        intro j
        split_ifs with hj
        · exact hused_le j hj
        · exact Nat.zero_le _
      have hsum_r : (∑ j : Fin q, r j) + usedi.card = ∑ j : Fin q, cap i j := by
        calc
          (∑ j : Fin q, r j) + usedi.card
              = (∑ j : Fin q, r j) + ∑ j : Fin q, (if j ∈ usedi then 1 else 0) := by
                simp [Finset.sum_boole]
          _ = ∑ j : Fin q, (r j + if j ∈ usedi then 1 else 0) := Finset.sum_add_distrib.symm
          _ = ∑ j : Fin q, cap i j :=
                Finset.sum_congr rfl (fun j _ => Nat.sub_add_cancel (hle_j j))
      have hci := hcap_sum i
      omega
    obtain ⟨fi, hfi⟩ := exists_map_le_cap r hr_sum
    refine ⟨fi, fun j => ?_⟩
    have := hfi j
    dsimp only [r] at this
    simpa [hused_iff j] using this
  choose fi hfi using hrem_map
  let z : Fin n → Fin q := fun v =>
    if hv : v ∈ B then eB ⟨v, hv⟩ else fi (x v) ⟨v, rfl, hv⟩
  refine ⟨z, ?_, ?_⟩
  · intro j
    refine ⟨(eB.symm j).1, ?_⟩
    have hv : (eB.symm j).1 ∈ B := (eB.symm j).2
    simp [z, hv]
  · intro g
    have hcell : ∀ i j : Fin q,
        ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = j)).card ≤ cap i j := by
      intro i j
      let S1 := (Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = j ∧ v ∈ B)
      let S2 := (Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = j ∧ v ∉ B)
      have hsplit : (Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = j) = S1 ∪ S2 := by
        ext v; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2.2
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hS1 : S1.card ≤ if (∃ v : B, x v.1 = i ∧ eB v = j) then 1 else 0 := by
        by_cases hex : ∃ v : B, x v.1 = i ∧ eB v = j
        · simp only [hex, ↓reduceIte]
          apply Finset.card_le_one.mpr
          intro v1 hv1 v2 hv2
          have h1 := (Finset.mem_filter.mp hv1).2
          have h2 := (Finset.mem_filter.mp hv2).2
          have hz1 : eB ⟨v1, h1.2.2⟩ = j := by simpa [z, h1.2.2] using h1.2.1
          have hz2 : eB ⟨v2, h2.2.2⟩ = j := by simpa [z, h2.2.2] using h2.2.1
          exact congrArg Subtype.val (eB.injective (hz1.trans hz2.symm))
        · simp only [hex, ↓reduceIte]
          apply Nat.le_zero.mpr
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro v hv
          have h1 := (Finset.mem_filter.mp hv).2
          have hz1 : eB ⟨v, h1.2.2⟩ = j := by simpa [z, h1.2.2] using h1.2.1
          exact hex ⟨⟨v, h1.2.2⟩, h1.1, hz1⟩
      have hS2 : S2.card ≤ cap i j - if (∃ v : B, x v.1 = i ∧ eB v = j) then 1 else 0 := by
        let T2 := Finset.univ.filter (fun a : {v : Fin n // x v = i ∧ v ∉ B} => fi i a = j)
        have hbij : S2.card = T2.card := by
          apply Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2.1, (Finset.mem_filter.mp hv).2.2.2⟩)
          · intro v hv
            have h1 := (Finset.mem_filter.mp hv).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hz : fi (x v) ⟨v, rfl, h1.2.2⟩ = j := by simpa [z, h1.2.2] using h1.2.1
            have hxv : x v = i := h1.1
            subst hxv
            exact hz
          · intro v1 _ v2 _ h; exact congrArg Subtype.val h
          · intro a ha
            refine ⟨a.1, ?_, by cases a; rfl⟩
            have hfa : fi i a = j := (Finset.mem_filter.mp ha).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, a.2.1, ?_, a.2.2⟩
            simp only [z, a.2.2, ↓reduceDIte]
            cases a with
            | mk av ah =>
              rcases ah with ⟨hxv, hvB⟩
              subst hxv
              exact hfa
        rw [hbij]
        exact hfi i j
      have h1_le : (if (∃ v : B, x v.1 = i ∧ eB v = j) then 1 else 0) ≤ cap i j := by
        split_ifs with hex
        · obtain ⟨v, hxv, _⟩ := hex
          have hiS : i ∈ S := by
            rw [← hxv]; exact (Finset.mem_filter.mp (hBsub v.2)).2
          have hu1 : 1 ≤ u k i := (Finset.mem_filter.mp hiS).2
          dsimp only [cap]; omega
        · exact Nat.zero_le _
      omega
    have hAeq : ((Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j))).card =
        ∑ i : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = g.symm i)).card := by
      have hbi : (Finset.univ : Finset (Fin n)).filter (fun j => x j = g (z j)) =
          Finset.univ.biUnion (fun i : Fin q => Finset.univ.filter (fun v => x v = i ∧ z v = g.symm i)) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro hv
          refine ⟨x v, rfl, ?_⟩
          rw [hv, Equiv.symm_apply_apply]
        · rintro ⟨i, rfl, hz⟩
          rw [hz, Equiv.apply_symm_apply]
      rw [hbi, Finset.card_biUnion]
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hva hvb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hva hvb
      exact hab (hva.1.symm.trans hvb.1)
    rw [hAeq]
    calc
      (∑ i : Fin q, ((Finset.univ : Finset (Fin n)).filter (fun v => x v = i ∧ z v = g.symm i)).card)
          ≤ ∑ i : Fin q, cap i (g.symm i) := Finset.sum_le_sum (fun i _ => hcell i (g.symm i))
      _ = (∑ i : Fin q, u k i) + ∑ i : Fin q, (if (g.symm i).val < k.val then 1 else 0) := Finset.sum_add_distrib
      _ = (∑ i : Fin q, u k i) + ∑ j : Fin q, (if j.val < k.val then 1 else 0) := by
            rw [Equiv.sum_comp g.symm (fun j : Fin q => if j.val < k.val then 1 else 0)]
      _ = f k := by
            have hcard_lt : (∑ j : Fin q, (if j.val < k.val then 1 else 0)) = k.val := by
              rw [Finset.sum_boole]
              have hbi : Finset.univ.filter (fun j : Fin q => j.val < k.val) =
                  (Finset.range k.val).attach.image
                    (fun a => ⟨a.1, by have := Finset.mem_range.mp a.2; omega⟩) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
                constructor
                · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
                · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
              rw [hbi, Finset.card_image_of_injective]
              · simp
              · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
            rw [hcard_lt]
            dsimp only [f]
            omega
      _ ≤ T := hfk_le

private lemma words_comap_top {n q : Nat} (z : Fin n → Fin q) (hz : Function.Surjective z) :
    ((Finset.univ : Finset (Fin n → Fin q)).filter
      (fun w => ∀ i j, (SimpleGraph.comap z (⊤ : SimpleGraph (Fin q))).Adj i j → w i ≠ w j)) ⊆
    (Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun g => fun v => g (z v)) := by
  intro w hw
  have hcol : ∀ i j, z i ≠ z j → w i ≠ w j := by
    intro i j hne
    exact (Finset.mem_filter.mp hw).2 i j hne
  let s : Fin q → Fin n := fun c => Classical.choose (hz c)
  have hs : ∀ c : Fin q, z (s c) = c := fun c => Classical.choose_spec (hz c)
  let gfn : Fin q → Fin q := fun c => w (s c)
  have hginj : Function.Injective gfn := by
    intro c1 c2 h
    by_contra hne
    have hzne : z (s c1) ≠ z (s c2) := by rw [hs c1, hs c2]; exact hne
    exact hcol (s c1) (s c2) hzne h
  let g : Equiv.Perm (Fin q) := Equiv.ofBijective gfn (Finite.injective_iff_bijective.mp hginj)
  rw [Finset.mem_image]
  refine ⟨g, Finset.mem_univ g, ?_⟩
  funext v
  have hneq : ∀ c : Fin q, c ≠ z v → g.symm (w v) ≠ c := by
    intro c hc hEq
    have hzne : z v ≠ z (s c) := by rw [hs c]; exact hc.symm
    have hwne : w v ≠ w (s c) := hcol v (s c) hzne
    have hweq : w v = g c := by rw [← hEq, Equiv.apply_symm_apply]
    exact hwne hweq
  have hsymm : g.symm (w v) = z v := by
    by_contra hne
    exact hneq (g.symm (w v)) hne rfl
  rw [← hsymm, Equiv.apply_symm_apply]

private lemma main_proof :
    ∀ (n q : Nat), 2 ≤ q → q * (q - 1) < n →
      let V := Fin n
      let W := V → Fin q
      let A := fun (x z : W) => ((Finset.univ : Finset V).filter (fun j => x j = z j)).card
      let T := (n + q * (q - 1) / 2) / q
      (∀ t : Nat, (∃ x : W, ∀ z : W, Function.Surjective z → ∃ g : Equiv.Perm (Fin q),
        t ≤ A x (fun j => g (z j))) ↔ t ≤ T) ∧
      ∀ (r : Nat) (B : ℚ), r < n → (q.factorial : ℚ) < B →
        let words := fun (G : SimpleGraph V) =>
          @Finset.filter W (fun z => ∀ i j, G.Adj i j → z i ≠ z j) (fun _ => Classical.propDecidable _) (Finset.univ : Finset W)
        let score := fun (G : SimpleGraph V) (x : W) => (words G).sum (fun z => B ^ (A x z))
        let e := (q.factorial : ℚ) * B ^ (n - r - 1) / 2
        (∃ (x : W) (accept : ℚ → Bool), ∀ (G : SimpleGraph V) (y : ℚ),
          |y - score G x| ≤ e → (accept y = true ↔ (words G).Nonempty)) ↔ n ≤ r + T := by
  intro n q hq hn
  dsimp only
  let T := (n + q * (q - 1) / 2) / q
  constructor
  · intro t
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨z, hz_surj, hz_bad⟩ := exists_surj_z_bad n q hq hn x
      obtain ⟨g, hg⟩ := hx z hz_surj
      exact hg.trans (hz_bad g)
    · intro ht
      obtain ⟨x, hx⟩ := exists_x_good n q hq hn
      refine ⟨x, fun z _ => ?_⟩
      obtain ⟨g, hg⟩ := hx z
      exact ⟨g, ht.trans hg⟩
  · intro r B hr hB
    have hqfac_pos : (0 : ℚ) < (q.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
    have hqfac_ge2 : (2 : ℚ) ≤ (q.factorial : ℚ) := by
      have : 2 ≤ q.factorial := by
        have := Nat.factorial_le hq
        simpa using this
      exact_mod_cast this
    have hB1 : (1 : ℚ) < B := by linarith
    have hBpos : (0 : ℚ) < B := by linarith
    have hBnonneg : (0 : ℚ) ≤ B := by linarith
    have he_nonneg : (0 : ℚ) ≤ (q.factorial : ℚ) * B ^ (n - r - 1) / 2 := by positivity
    let words : SimpleGraph (Fin n) → Finset (Fin n → Fin q) := fun G =>
      @Finset.filter (Fin n → Fin q) (fun z => ∀ i j, G.Adj i j → z i ≠ z j)
        (fun _ => Classical.propDecidable _) (Finset.univ : Finset (Fin n → Fin q))
    let A : (Fin n → Fin q) → (Fin n → Fin q) → Nat := fun x z =>
      ((Finset.univ : Finset (Fin n)).filter (fun j => x j = z j)).card
    let score : SimpleGraph (Fin n) → (Fin n → Fin q) → ℚ := fun G x =>
      (words G).sum (fun z => B ^ (A x z))
    let e : ℚ := (q.factorial : ℚ) * B ^ (n - r - 1) / 2
    constructor
    · rintro ⟨x, accept, hacc⟩
      by_contra hlt
      push Not at hlt
      have hT_le : T ≤ n - r - 1 := by omega
      obtain ⟨z, hz_surj, hz_bad⟩ := exists_surj_z_bad n q hq hn x
      have hmem_w : ∀ (G : SimpleGraph (Fin n)) (w : Fin n → Fin q),
          w ∈ words G ↔ ∀ i j, G.Adj i j → w i ≠ w j := by
        intro G w
        simp [words]
      let G0 : SimpleGraph (Fin n) := ⊤
      have hG0_empty : words G0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hwinj : Function.Injective w := by
          intro i j hij
          by_contra hne
          exact (hmem_w G0 w).mp hw i j hne hij
        have hle := Fintype.card_le_of_injective w hwinj
        simp only [Fintype.card_fin] at hle
        have hqn : q < n := by
          have : q * 1 ≤ q * (q - 1) := Nat.mul_le_mul_left q (by omega)
          omega
        omega
      have hG0_score : score G0 x = 0 := by
        dsimp only [score]
        rw [hG0_empty, Finset.sum_empty]
      have hacc0 : accept e = false := by
        have h0 := (hacc G0 e (by change |e - score G0 x| ≤ e; rw [hG0_score, sub_zero, abs_of_nonneg he_nonneg])).mp
        cases hval : accept e
        · rfl
        · exfalso
          have hne : (words G0).Nonempty := h0 hval
          rw [hG0_empty] at hne
          exact Finset.not_nonempty_empty hne
      let G1 : SimpleGraph (Fin n) := SimpleGraph.comap z (⊤ : SimpleGraph (Fin q))
      have hG1_ne : (words G1).Nonempty := by
        refine ⟨z, (hmem_w G1 z).mpr ?_⟩
        intro i j hij
        exact hij
      have hG1_sub : words G1 ⊆ (Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun g => fun v => g (z v)) := by
        have h1 := words_comap_top z hz_surj
        have h2 : words G1 = (Finset.univ : Finset (Fin n → Fin q)).filter (fun w => ∀ i j, G1.Adj i j → w i ≠ w j) :=
          Finset.filter_congr_decidable Finset.univ _ _
        rw [h2]
        exact h1
      have hG1_score_nonneg : (0 : ℚ) ≤ score G1 x :=
        Finset.sum_nonneg (fun _ _ => pow_nonneg hBnonneg _)
      have hG1_score_le : score G1 x ≤ 2 * e := by
        have hterm_le : ∀ w ∈ words G1, B ^ (A x w) ≤ B ^ (n - r - 1) := by
          intro w hw
          obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp (hG1_sub hw)
          exact pow_le_pow_right₀ (by linarith) ((hz_bad g).trans hT_le)
        have hcard_le : (words G1).card ≤ q.factorial := by
          calc
            (words G1).card ≤ ((Finset.univ : Finset (Equiv.Perm (Fin q))).image (fun g => fun v => g (z v))).card :=
              Finset.card_le_card hG1_sub
            _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin q))).card := Finset.card_image_le
            _ = q.factorial := by simp [Fintype.card_perm]
        calc
          score G1 x ≤ (words G1).sum (fun _ => B ^ (n - r - 1)) := Finset.sum_le_sum hterm_le
          _ = ((words G1).card : ℚ) * B ^ (n - r - 1) := by simp
          _ ≤ (q.factorial : ℚ) * B ^ (n - r - 1) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (pow_nonneg hBnonneg _)
          _ = 2 * e := by dsimp only [e]; ring
      have habs1 : |e - score G1 x| ≤ e := by
        rw [abs_le]
        constructor <;> linarith
      have hacc1 : accept e = true := (hacc G1 e habs1).mpr hG1_ne
      rw [hacc0] at hacc1
      exact Bool.false_ne_true hacc1
    · intro hle
      obtain ⟨x, hx⟩ := exists_x_good n q hq hn
      refine ⟨x, fun y => decide (e < y), ?_⟩
      intro G y hy
      rw [decide_eq_true_iff]
      constructor
      · intro he_lt
        by_contra hemp
        have h0 : words G = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hsc0 : score G x = 0 := by dsimp only [score]; rw [h0, Finset.sum_empty]
        change |y - score G x| ≤ e at hy
        rw [hsc0, sub_zero, abs_le] at hy
        linarith
      · rintro ⟨z, hz⟩
        have hmem_w : ∀ (w : Fin n → Fin q), w ∈ words G ↔ ∀ i j, G.Adj i j → w i ≠ w j := by
          intro w; simp [words]
        obtain ⟨g, hg⟩ := hx z
        let w : Fin n → Fin q := fun v => g (z v)
        have hw_mem : w ∈ words G := by
          refine (hmem_w w).mpr ?_
          intro i j hij
          have hzne := (hmem_w z).mp hz i j hij
          exact fun h => hzne (g.injective h)
        have hsc_ge : B ^ T ≤ score G x := by
          calc
            B ^ T ≤ B ^ (A x w) := pow_le_pow_right₀ (by linarith) hg
            _ ≤ score G x := Finset.single_le_sum (fun _ _ => pow_nonneg hBnonneg _) hw_mem
        have hpow_ge : B ^ (n - r - 1 + 1) ≤ B ^ T := by
          apply pow_le_pow_right₀ (by linarith)
          omega
        have h2e_lt : 2 * e < B ^ (n - r - 1 + 1) := by
          rw [pow_succ]
          have h1 : (q.factorial : ℚ) * B ^ (n - r - 1) < B * B ^ (n - r - 1) :=
            mul_lt_mul_of_pos_right hB (pow_pos hBpos _)
          dsimp only [e]
          linarith
        change |y - score G x| ≤ e at hy
        rw [abs_le] at hy
        linarith

end PEqualNP.Outside.L_meta_69717

theorem PEqualNP.Outside.L_meta_69717 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (n q : Nat), 2 ≤ q → q*(q-1) < n →
  let V := Fin n
  let W := V → Fin q
  let A := fun (x z : W) => ((Finset.univ : Finset V).filter (fun j => x j = z j)).card
  let T := (n + q*(q-1)/2)/q
  (∀ t : Nat, (∃ x : W, ∀ z : W, Function.Surjective z → ∃ g : Equiv.Perm (Fin q),
    t ≤ A x (fun j => g (z j))) ↔ t ≤ T) ∧
  ∀ (r : Nat) (B : ℚ), r < n → (q.factorial : ℚ) < B →
    let words := fun (G : SimpleGraph V) =>
      (Finset.univ : Finset W).filter (fun z => ∀ i j, G.Adj i j → z i ≠ z j)
    let score := fun (G : SimpleGraph V) (x : W) => (words G).sum (fun z => B^(A x z))
    let e := (q.factorial : ℚ)*B^(n-r-1)/2
    (∃ (x : W) (accept : ℚ → Bool), ∀ (G : SimpleGraph V) (y : ℚ),
      |y - score G x| ≤ e → (accept y = true ↔ (words G).Nonempty)) ↔ n ≤ r + T) := by
  intro n q hq hn
  have h := PEqualNP.Outside.L_meta_69717.main_proof n q hq hn
  have hA : ∀ (x z : Fin n → Fin q),
      (@Finset.filter (Fin n) (fun j => x j = z j) (fun _ => Classical.propDecidable _) Finset.univ) =
      Finset.univ.filter (fun j => x j = z j) :=
    fun x z => Finset.filter_congr_decidable Finset.univ (fun j => x j = z j) _
  have hU : @Finset.univ (Fin n → Fin q)
      (@Pi.instFintype (Fin n) (fun _ => Fin q) (fun _ _ => Classical.propDecidable _) _ _) =
      (Finset.univ : Finset (Fin n → Fin q)) :=
    congrArg (@Finset.univ (Fin n → Fin q)) (Subsingleton.elim _ _)
  dsimp only at h ⊢
  refine ⟨fun t => ?_, fun r B hr hB => ?_⟩
  · have h1 := h.1 t
    simp_rw [hA]
    exact h1
  · have h2 := h.2 r B hr hB
    simp_rw [hA, hU]
    exact h2
