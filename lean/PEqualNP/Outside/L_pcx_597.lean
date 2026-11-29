import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_597

theorem dep {m n : ℕ} (A : Fin m → Fin n → ℚ) (U : Finset (Fin n)) (hU : m < U.card) :
    ∃ z : Fin n → ℚ, (∀ p, p ∉ U → z p = 0) ∧ (∀ i, ∑ p, A i p * z p = 0) ∧ ∃ p ∈ U, 0 < z p := by
  have hli : ¬ LinearIndepOn ℚ (fun q : Fin n => fun i => A i q) (U : Set (Fin n)) := by
    intro hl
    have h1 := LinearIndependent.fintype_card_le_finrank hl
    rw [Module.finrank_fin_fun] at h1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h1
    omega
  rw [linearIndepOn_finset_iff] at hli
  simp only [not_forall] at hli
  obtain ⟨g, hg, q, hqU, hq⟩ := hli
  have key : ∀ s : ℚ, ∀ i, ∑ p, A i p * (if p ∈ U then s * g p else 0) = 0 := by
    intro s i
    have h1 := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    simp only [mul_ite, mul_zero]
    rw [Fintype.sum_ite_mem]
    calc ∑ p ∈ U, A i p * (s * g p) = s * ∑ p ∈ U, g p * A i p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun p _ => by ring)
      _ = 0 := by rw [h1, mul_zero]
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · refine ⟨fun p => if p ∈ U then (-1) * g p else 0, ?_, key (-1), q, hqU, ?_⟩
    · intro p hp
      simp only [hp, ite_false]
    · simp only [hqU, ite_true]
      linarith
  · refine ⟨fun p => if p ∈ U then 1 * g p else 0, ?_, key 1, q, hqU, ?_⟩
    · intro p hp
      simp only [hp, ite_false]
    · simp only [hqU, ite_true]
      linarith

theorem cara {m n : ℕ} (A : Fin m → Fin n → ℚ) : ∀ (k : ℕ) (U : Finset (Fin n)), U.card ≤ k →
    ∀ x : Fin n → ℚ, (∀ p, 0 ≤ x p) → (∀ p, p ∉ U → x p = 0) →
    ∃ (U' : Finset (Fin n)) (x' : Fin n → ℚ), U' ⊆ U ∧ U'.card ≤ m ∧ (∀ p, 0 ≤ x' p) ∧
      (∀ p, p ∉ U' → x' p = 0) ∧ ∀ i, ∑ p, A i p * x' p = ∑ p, A i p * x p := by
  intro k
  induction k with
  | zero =>
    intro U hU x hx0 hxU
    exact ⟨U, x, subset_refl U, by omega, hx0, hxU, fun i => rfl⟩
  | succ k ih =>
    intro U hU x hx0 hxU
    by_cases hm : U.card ≤ m
    · exact ⟨U, x, subset_refl U, hm, hx0, hxU, fun i => rfl⟩
    · obtain ⟨z, hzU, hz0, q, hqU, hq⟩ := dep A U (by omega)
      have hne : (U.filter (fun p => 0 < z p)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hqU, hq⟩⟩
      obtain ⟨p0, hp0, hmin⟩ := (U.filter (fun p => 0 < z p)).exists_min_image (fun p => x p / z p) hne
      have hp0' := Finset.mem_filter.1 hp0
      have ht0 : 0 ≤ x p0 / z p0 := div_nonneg (hx0 p0) (le_of_lt hp0'.2)
      obtain ⟨x1, hx1⟩ : ∃ x1 : Fin n → ℚ, ∀ p, x1 p = x p - x p0 / z p0 * z p := ⟨_, fun p => rfl⟩
      have hx10 : ∀ p, 0 ≤ x1 p := by
        intro p
        rw [hx1 p]
        by_cases hpU : p ∈ U
        · by_cases hzp : 0 < z p
          · have h1 := hmin p (Finset.mem_filter.2 ⟨hpU, hzp⟩)
            have h2 := (le_div_iff₀ hzp).1 h1
            linarith
          · have h3 : z p ≤ 0 := le_of_not_gt hzp
            have h4 : x p0 / z p0 * z p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h3
            linarith [hx0 p]
        · rw [hxU p hpU, hzU p hpU]
          simp
      have hx1U : ∀ p, p ∉ U.erase p0 → x1 p = 0 := by
        intro p hp
        rw [hx1 p]
        rw [Finset.mem_erase] at hp
        by_cases hpp : p = p0
        · subst hpp
          have : z p ≠ 0 := ne_of_gt hp0'.2
          field_simp
          ring
        · have hpU : p ∉ U := fun h => hp ⟨hpp, h⟩
          rw [hxU p hpU, hzU p hpU]
          simp
      have hcard : (U.erase p0).card ≤ k := by
        rw [Finset.card_erase_of_mem hp0'.1]
        omega
      obtain ⟨U', x', hU'sub, hU'card, hx'0, hx'U, hx'eq⟩ := ih (U.erase p0) hcard x1 hx10 hx1U
      refine ⟨U', x', hU'sub.trans (Finset.erase_subset _ _), hU'card, hx'0, hx'U, fun i => ?_⟩
      rw [hx'eq i]
      have e : ∀ p, A i p * x1 p = A i p * x p - x p0 / z p0 * (A i p * z p) := by
        intro p
        rw [hx1 p]
        ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hz0 i, mul_zero, sub_zero]

theorem gens {G : Type*} [AddCommGroup G] [Finite G] {ι : Type*} [DecidableEq ι] (f : ι → G)
    (X : Finset ι) :
    ∃ Y ⊆ X, AddSubgroup.closure (f '' (Y : Set ι)) = AddSubgroup.closure (f '' (X : Set ι)) ∧
      2 ^ Y.card ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨∅, subset_refl _, rfl, by simp⟩
  | insert x X hxX ih =>
    obtain ⟨Y, hYX, hYcl, hYcard⟩ := ih
    have hins : ∀ Z : Finset ι, AddSubgroup.closure (f '' ((insert x Z : Finset ι) : Set ι)) =
        AddSubgroup.closure {f x} ⊔ AddSubgroup.closure (f '' (Z : Set ι)) := by
      intro Z
      rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, AddSubgroup.closure_union]
    by_cases hx : f x ∈ AddSubgroup.closure (f '' (X : Set ι))
    · have h1 : AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) =
          AddSubgroup.closure (f '' (X : Set ι)) := by
        rw [hins, sup_eq_right]
        exact (AddSubgroup.closure_le _).2 (Set.singleton_subset_iff.2 hx)
      exact ⟨Y, hYX.trans (Finset.subset_insert _ _), by rw [h1, hYcl], by rw [h1]; exact hYcard⟩
    · have hxY : x ∉ Y := fun h => hxX (hYX h)
      have hle : AddSubgroup.closure (f '' (X : Set ι)) ≤
          AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) := by
        rw [hins]
        exact le_sup_right
      have hne : AddSubgroup.closure (f '' (X : Set ι)) ≠
          AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι)) := by
        intro heq
        apply hx
        rw [heq]
        exact AddSubgroup.subset_closure ⟨x, by simp, rfl⟩
      have hlt : Nat.card (AddSubgroup.closure (f '' (X : Set ι))) <
          Nat.card (AddSubgroup.closure (f '' ((insert x X : Finset ι) : Set ι))) := by
        by_contra hc
        exact hne (AddSubgroup.eq_of_le_of_card_ge hle (not_lt.1 hc))
      obtain ⟨c, hc⟩ := AddSubgroup.card_dvd_of_le hle
      refine ⟨insert x Y, Finset.insert_subset_insert _ hYX, by rw [hins, hins, hYcl], ?_⟩
      rw [Finset.card_insert_of_notMem hxY, pow_succ, hc]
      rw [hc] at hlt
      have hc2 : 1 < c := by
        apply Nat.lt_of_mul_lt_mul_left (a := Nat.card (AddSubgroup.closure (f '' (X : Set ι))))
        rw [mul_one]
        exact hlt
      calc 2 ^ Y.card * 2 ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) * 2 :=
            Nat.mul_le_mul_right 2 hYcard
        _ ≤ Nat.card (AddSubgroup.closure (f '' (X : Set ι))) * c := Nat.mul_le_mul_left _ hc2

theorem rep {G : Type*} [AddCommGroup G] {ι : Type*} [DecidableEq ι] (f : ι → G) (Y : Finset ι)
    (x : G) (hx : x ∈ AddSubgroup.closure (f '' (Y : Set ι))) :
    ∃ c : ι → ℤ, x = ∑ p ∈ Y, c p • f p := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨p, hp, rfl⟩ := hy
    refine ⟨fun q => if q = p then 1 else 0, ?_⟩
    simp only [ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_coe] at hp
    simp [hp]
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨d, rfl⟩ := hz
    exact ⟨c + d, by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩
  | neg y _ hy =>
    obtain ⟨c, rfl⟩ := hy
    exact ⟨-c, by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]⟩

theorem resid {m n : ℕ} (D : ℕ) [NeZero D] (a : Fin m → Fin n → ℤ) (Gs : Finset (Fin n))
    (hGs : AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        (Gs : Set (Fin n))) =
      AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        ((Finset.univ : Finset (Fin n)) : Set (Fin n))))
    (z : Fin n → ℤ) :
    ∃ c : Fin n → ℤ, (∀ p, 0 ≤ c p) ∧ (∀ p, p ∈ Gs → c p ≤ (D:ℤ) - 1) ∧
      (∀ p, p ∉ Gs → c p = 0) ∧ ∀ i, (D : ℤ) ∣ ∑ p, a i p * z p - ∑ p, a i p * c p := by
  have hDpos : (0:ℤ) < D := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne D)
  have hmem : (fun i => ((∑ p, a i p * z p : ℤ) : ZMod D)) ∈ AddSubgroup.closure
      ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) '' (Gs : Set (Fin n))) := by
    rw [hGs]
    have : (fun i => ((∑ p, a i p * z p : ℤ) : ZMod D)) =
        ∑ p, z p • (fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) p := by
      ext i
      simp only [Finset.sum_apply, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    rw [this]
    exact AddSubgroup.sum_mem _ (fun p _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_univ p)))) _)
  obtain ⟨c, hc⟩ := rep _ Gs _ hmem
  refine ⟨fun p => if p ∈ Gs then c p % (D:ℤ) else 0, ?_, ?_, ?_, ?_⟩
  · intro p
    dsimp only
    split_ifs
    · exact Int.emod_nonneg _ (ne_of_gt hDpos)
    · exact le_refl 0
  · intro p hp
    dsimp only
    rw [ite_eq_left hp]
    have := Int.emod_lt_of_pos (c p) hDpos
    omega
  · intro p hp
    dsimp only
    rw [ite_eq_right hp]
  · intro i
    have h1 : (D:ℤ) ∣ ∑ p, a i p * z p - ∑ p ∈ Gs, c p * a i p := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have := congrFun hc i
      rw [Finset.sum_apply] at this
      simp only [Pi.smul_apply, zsmul_eq_mul] at this
      push_cast at this ⊢
      rw [this, sub_self]
    have h2 : (D:ℤ) ∣ ∑ p ∈ Gs, c p * a i p -
        ∑ p, a i p * (if p ∈ Gs then c p % (D:ℤ) else 0) := by
      have e : ∑ p, a i p * (if p ∈ Gs then c p % (D:ℤ) else 0) =
          ∑ p ∈ Gs, a i p * (c p % (D:ℤ)) := by
        simp only [mul_ite, mul_zero]
        rw [Fintype.sum_ite_mem]
      rw [e, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro p _
      have : c p * a i p - a i p * (c p % (D:ℤ)) = (D:ℤ) * (c p / D * a i p) := by
        rw [Int.emod_def]
        ring
      rw [this]
      exact ⟨_, rfl⟩
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

theorem arith (m D L h N A B : ℤ) (hm : 1 ≤ m) (hD : 1 ≤ D) (hL : 1 ≤ L) (hh : 0 ≤ h)
    (hN : N ≤ (m-1) * A + (D-1) * B) (hA : A ≤ m * L) (hB : B ≤ h * m) :
    1 + m * N ≤ m^2 * ((m+D)*L + h*D) := by
  have h1 : m * N ≤ m * ((m-1) * A + (D-1) * B) := mul_le_mul_of_nonneg_left hN (by linarith)
  have h2 : (m-1) * A ≤ (m-1) * (m * L) := mul_le_mul_of_nonneg_left hA (by linarith)
  have h3 : (D-1) * B ≤ (D-1) * (h * m) := mul_le_mul_of_nonneg_left hB (by linarith)
  have h4 : m * ((m-1) * A + (D-1) * B) ≤ m * ((m-1) * (m * L) + (D-1) * (h * m)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 1 ≤ m * L := by nlinarith
  have h5' : 1 ≤ m^2 * L := by nlinarith
  have h6 : 0 ≤ m^2 * L * D := by positivity
  have h7 : 0 ≤ m^2 * h := by positivity
  nlinarith

theorem iso_comb {m n : ℕ} (a g : Fin m → Fin n → ℤ) (D : ℤ) (hg1 : ∀ i, ∑ p, a i p * g i p = D)
    (hg2 : ∀ i j, j ≠ i → ∑ p, a j p * g i p = 0) (y : Fin m → ℤ) (j : Fin m) :
    ∑ p, a j p * ∑ i, y i * g i p = D * y j := by
  calc ∑ p, a j p * ∑ i, y i * g i p = ∑ p, ∑ i, y i * (a j p * g i p) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = ∑ i, ∑ p, y i * (a j p * g i p) := Finset.sum_comm
    _ = ∑ i, y i * ∑ p, a j p * g i p := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    _ = y j * ∑ p, a j p * g j p := by
        apply Finset.sum_eq_single j
        · intro i _ hij
          rw [hg2 i j (Ne.symm hij), mul_zero]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
    _ = D * y j := by rw [hg1 j, mul_comm]

set_option maxHeartbeats 4000000 in
theorem main (m n h L : ℕ) (hm : 0 < m) (hn : 0 < n) (a : Fin m → Fin n → ℤ)
    (ha : ∀ i p, a i p = 0 ∨ a i p = 1)
    (k : ℤ) (hk0 : 0 < k) (hkc : ∀ p, ∑ i, a i p = k)
    (hsym : ∀ p p' : Fin n, ∃ (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)), π p = p' ∧
      ∀ i x, a (ρ i) (π x) = a i x)
    (g : Fin m → Fin n → ℤ)
    (hg1 : ∀ i, ∑ p, a i p * g i p = (2:ℤ)^h)
    (hg2 : ∀ i j, j ≠ i → ∑ p, a j p * g i p = 0)
    (hgL : ∀ i, ∑ p, (g i p).natAbs ≤ L) :
    ∃ S : Finset (Fin n), S.card ≤ m*(L+h+1) ∧
      ∀ r : ℕ, (m:ℤ)^2*(((m:ℤ)+(2:ℤ)^h)*(L:ℤ)+(h:ℤ)*(2:ℤ)^h) ≤ (r:ℤ) →
        (∃ z : Fin n → ℤ, ∑ p, z p = (r:ℤ) ∧ ∀ i, (n:ℤ) * ∑ p, a i p * z p = (r:ℤ) * ∑ p, a i p) →
        ∃ w : Fin n → ℤ, (∑ p, w p = (r:ℤ) ∧ ∀ i, (n:ℤ) * ∑ p, a i p * w p = (r:ℤ) * ∑ p, a i p) ∧
          (∀ p, 0 ≤ w p) ∧ ∀ p, p ∉ S → w p = 0 := by
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2^h := ⟨_, rfl⟩
  have hDz' : ((D:ℕ):ℤ) = (2:ℤ)^h := by rw [hD]; push_cast; rfl
  rw [← hDz']
  rw [← hDz'] at hg1
  have hDpos : 0 < D := by rw [hD]; positivity
  have : NeZero D := ⟨by omega⟩
  have hL : 1 ≤ L := by
    by_contra hL0
    have hL0 : L = 0 := by omega
    have hz : ∀ p, g ⟨0, hm⟩ p = 0 := by
      intro p
      have := hgL ⟨0, hm⟩
      rw [hL0, Nat.le_zero, Finset.sum_eq_zero_iff] at this
      exact Int.natAbs_eq_zero.1 (this p (Finset.mem_univ p))
    have := hg1 ⟨0, hm⟩
    simp only [hz, mul_zero, Finset.sum_const_zero] at this
    have : (0:ℤ) < (D:ℤ) := by exact_mod_cast hDpos
    omega
  obtain ⟨Gs, -, hGs, hGcard⟩ :=
    gens (fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) Finset.univ
  have hGs_card : Gs.card ≤ h * m := by
    have h1 : Nat.card (AddSubgroup.closure ((fun p : Fin n => fun i : Fin m => ((a i p : ℤ) : ZMod D)) ''
        ((Finset.univ : Finset (Fin n)) : Set (Fin n)))) ≤ D ^ m := by
      calc _ ≤ Nat.card (Fin m → ZMod D) := AddSubgroup.card_le_card_addGroup _
        _ = D ^ m := by simp [Nat.card_eq_fintype_card, ZMod.card]
    have h2 : 2 ^ Gs.card ≤ 2 ^ (h * m) := by
      rw [pow_mul, ← hD]
      exact hGcard.trans h1
    exact (pow_le_pow_iff_right₀ (by norm_num)).1 h2
  have hres := resid D a Gs hGs
  have hA0 : ∀ i p, (0:ℚ) ≤ (a i p : ℚ) := fun i p => by rcases ha i p with h | h <;> simp [h]
  have hA1 : ∀ i p, (a i p : ℚ) ≤ 1 := fun i p => by rcases ha i p with h | h <;> simp [h]
  have colq : ∀ x : Fin n → ℚ, ∑ i, ∑ p, (a i p : ℚ) * x p = (k:ℚ) * ∑ p, x p := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast hkc p
  have colz : ∀ x : Fin n → ℤ, ∑ i, ∑ p, a i p * x p = k * ∑ p, x p := by
    intro x
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [← Finset.sum_mul, hkc p]
  have hk0q : (k:ℚ) ≠ 0 := by exact_mod_cast hk0.ne'
  have hnq : (0:ℚ) < n := by exact_mod_cast hn
  have hmq : (1:ℚ) ≤ m := by exact_mod_cast hm
  obtain ⟨U0, v, -, hU0, hv0, hvU, hveq⟩ := cara (fun i p => (a i p : ℚ)) n Finset.univ (by simp)
    (fun _ => (1:ℚ)) (fun _ => zero_le_one) (fun p hp => absurd (Finset.mem_univ p) hp)
  have hveq' : ∀ i, ∑ p, (a i p : ℚ) * v p = ∑ p, (a i p : ℚ) := by
    intro i
    have := hveq i
    simp only [mul_one] at this
    exact this
  have hvsum : ∑ p, v p = (n : ℚ) := by
    have h3 : ∑ i, ∑ p, (a i p : ℚ) * v p = ∑ i, ∑ p, (a i p : ℚ) * (fun _ => (1:ℚ)) p := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hveq' i]
      simp
    rw [colq v, colq (fun _ => (1:ℚ))] at h3
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h3
    exact mul_left_cancel₀ hk0q h3
  obtain ⟨q, -, hq⟩ : ∃ q ∈ U0, (n:ℚ) ≤ m * v q := by
    have hsU : ∑ p ∈ U0, v p = ∑ p, v p :=
      Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => hvU p hp)
    have hne : U0.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty, hvsum] at hsU
      linarith
    refine Finset.exists_le_of_sum_le (f := fun _ => (n:ℚ)) (g := fun q => (m:ℚ) * v q) hne ?_
    show ∑ i ∈ U0, (n:ℚ) ≤ ∑ i ∈ U0, (m:ℚ) * v i
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsU, hvsum]
    have : (U0.card : ℚ) ≤ m := by exact_mod_cast hU0
    exact mul_le_mul_of_nonneg_right this hnq.le
  have hcopy : ∀ p, ∃ V : Fin n → ℚ, (∀ x, 0 ≤ V x) ∧
      (∀ i, ∑ x, (a i x : ℚ) * V x = ∑ x, (a i x : ℚ)) ∧ (n:ℚ) ≤ m * V p := by
    intro p
    obtain ⟨π, ρ, hπ, hρ⟩ := hsym q p
    refine ⟨fun x => v (π.symm x), fun x => hv0 _, ?_, ?_⟩
    · intro i
      have e1 : ∑ x, (a i x : ℚ) * v (π.symm x) = ∑ y, (a i (π y) : ℚ) * v y := by
        rw [← Equiv.sum_comp π]
        simp only [Equiv.symm_apply_apply]
      have e2 : ∀ y, a i (π y) = a (ρ.symm i) y := by
        intro y
        have := hρ (ρ.symm i) y
        rwa [Equiv.apply_symm_apply] at this
      have e3 : ∑ x, (a i x : ℚ) = ∑ y, (a i (π y) : ℚ) :=
        (Equiv.sum_comp π (fun x => (a i x : ℚ))).symm
      rw [e1, e3]
      simp only [e2]
      exact hveq' (ρ.symm i)
    · have : π.symm p = q := by rw [← hπ, Equiv.symm_apply_apply]
      simp only [this]
      exact hq
  choose V hV0 hVeq hVp using hcopy
  obtain ⟨R, hR⟩ : ∃ R : Fin n → ℤ, ∀ p, R p = ((m:ℤ) - 1) * ∑ i, |g i p| := ⟨_, fun p => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin n → ℤ, ∀ p, μ p = R p + (if p ∈ Gs then (D:ℤ) - 1 else 0) :=
    ⟨_, fun p => rfl⟩
  have hmz : (1:ℤ) ≤ m := by exact_mod_cast hm
  have hDz : (1:ℤ) ≤ D := by exact_mod_cast hDpos
  have hR0 : ∀ p, 0 ≤ R p := fun p => by
    rw [hR p]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by
    rw [hμ p]
    have := hR0 p
    split_ifs <;> linarith
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = ∑ p, μ p := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Finset.sum_nonneg (fun p _ => hμ0 p)
  have hNq : (N:ℚ) = ∑ p, (μ p : ℚ) := by rw [hN]; push_cast; rfl
  have hsumabs : ∑ p, ∑ i, |g i p| ≤ (m:ℤ) * L := by
    rw [Finset.sum_comm]
    have e : ∀ i, (((∑ p, (g i p).natAbs : ℕ) : ℤ)) = ∑ p, |g i p| := fun i => by
      rw [Nat.cast_sum]
      simp only [Int.natCast_natAbs]
    calc ∑ i, ∑ p, |g i p| = ∑ i, ((∑ p, (g i p).natAbs : ℕ) : ℤ) := by simp only [e]
      _ ≤ ∑ i : Fin m, (L : ℤ) := Finset.sum_le_sum (fun i _ => by exact_mod_cast hgL i)
      _ = m * L := by simp
  have hNb : N ≤ ((m:ℤ) - 1) * (m * L) + ((D:ℤ) - 1) * (h * m) := by
    have e : N = ((m:ℤ) - 1) * ∑ p, ∑ i, |g i p| + ((D:ℤ) - 1) * Gs.card := by
      rw [hN]
      simp only [hμ, hR, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Fintype.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [e]
    have h1 : ((m:ℤ) - 1) * ∑ p, ∑ i, |g i p| ≤ ((m:ℤ) - 1) * (m * L) :=
      mul_le_mul_of_nonneg_left hsumabs (by linarith)
    have h2 : ((D:ℤ) - 1) * Gs.card ≤ ((D:ℤ) - 1) * (h * m) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hGs_card) (by linarith)
    linarith
  have hbig : (1:ℤ) + m * N ≤ (m:ℤ)^2 * ((m + D) * L + h * D) :=
    arith m D L h N _ _ hmz hDz (by exact_mod_cast hL) (by positivity) hNb le_rfl le_rfl
  obtain ⟨F, hF⟩ : ∃ F : Fin n → ℚ, ∀ x, F x = 1 + ∑ p, (μ p : ℚ) * (m * V p x) - n * μ x :=
    ⟨_, fun x => rfl⟩
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    have h1 : (μ x : ℚ) * (m * V x x) ≤ ∑ p, (μ p : ℚ) * (m * V p x) :=
      Finset.single_le_sum (f := fun p => (μ p : ℚ) * (m * V p x))
        (fun p _ => mul_nonneg (by exact_mod_cast hμ0 p) (mul_nonneg (by positivity) (hV0 p x)))
        (Finset.mem_univ x)
    have h2 : (n:ℚ) * μ x ≤ (μ x : ℚ) * (m * V x x) := by
      have h3 := hVp x
      have h4 : (0:ℚ) ≤ μ x := by exact_mod_cast hμ0 x
      have := mul_le_mul_of_nonneg_left h3 h4
      linarith
    rw [hF x]
    linarith
  have hMF : ∀ i, ∑ x, (a i x : ℚ) * F x =
      (1 + m * N) * ∑ x, (a i x : ℚ) - n * ∑ x, (a i x : ℚ) * μ x := by
    intro i
    have e1 : ∀ x, (a i x : ℚ) * F x = (a i x : ℚ) + ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) -
        n * ((a i x : ℚ) * μ x) := by
      intro x
      rw [hF x]
      have : (a i x : ℚ) * ∑ p, (μ p : ℚ) * (m * V p x) =
          ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
      rw [← this]
      ring
    have e2 : ∑ x, ∑ p, (μ p : ℚ) * m * ((a i x : ℚ) * V p x) = m * N * ∑ x, (a i x : ℚ) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hVeq]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← hNq]
      ring
    have e3 : ∑ x, (n:ℚ) * ((a i x : ℚ) * μ x) = n * ∑ x, (a i x : ℚ) * μ x := by
      rw [Finset.mul_sum]
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, e3]
    ring
  obtain ⟨T, F', -, hT, hF'0, hF'T, hF'eq⟩ := cara (fun i p => (a i p : ℚ)) n Finset.univ (by simp)
    F hF0 (fun p hp => absurd (Finset.mem_univ p) hp)
  have hF'eq' : ∀ i, ∑ p, (a i p : ℚ) * F' p = ∑ p, (a i p : ℚ) * F p := hF'eq
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Fin n → ℚ, ∀ x, Φ x = n * μ x + F' x := ⟨_, fun x => rfl⟩
  have hMΦ : ∀ i, ∑ x, (a i x : ℚ) * Φ x = (1 + m * N) * ∑ x, (a i x : ℚ) := by
    intro i
    have e1 : ∀ x, (a i x : ℚ) * Φ x = n * ((a i x : ℚ) * μ x) + (a i x : ℚ) * F' x := by
      intro x
      rw [hΦ x]
      ring
    simp only [e1, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hF'eq' i, hMF i]
    ring
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (Fin n), Q = Finset.univ.filter (fun p => ∃ i, g i p ≠ 0) :=
    ⟨_, rfl⟩
  have hQcard : Q.card ≤ m * L := by
    rw [hQ]
    calc (Finset.univ.filter (fun p => ∃ i, g i p ≠ 0)).card
          = ∑ p ∈ Finset.univ.filter (fun p => ∃ i, g i p ≠ 0), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ Finset.univ.filter (fun p => ∃ i, g i p ≠ 0), ∑ i, (g i p).natAbs := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hp).2
          have : 1 ≤ (g i p).natAbs := Int.natAbs_pos.2 hi
          exact this.trans (Finset.single_le_sum (f := fun i => (g i p).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      _ ≤ ∑ p, ∑ i, (g i p).natAbs := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ i, ∑ p, (g i p).natAbs := Finset.sum_comm
      _ ≤ ∑ i : Fin m, L := Finset.sum_le_sum (fun i _ => hgL i)
      _ = m * L := by simp
  have hQg : ∀ p, p ∉ Q → ∀ i, g i p = 0 := by
    intro p hp i
    by_contra hne
    exact hp (hQ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ p, i, hne⟩)
  refine ⟨Gs ∪ Q ∪ T, ?_, ?_⟩
  · calc (Gs ∪ Q ∪ T).card ≤ (Gs ∪ Q).card + T.card := Finset.card_union_le _ _
      _ ≤ Gs.card + Q.card + T.card := by have := Finset.card_union_le Gs Q; omega
      _ ≤ h * m + m * L + m := by linarith
      _ = m * (L + h + 1) := by ring
  · intro r hr hz
    obtain ⟨z, hz1, hz2⟩ := hz
    have hrN : (1:ℚ) + m * N ≤ r := by
      have h3 : (1:ℤ) + m * N ≤ r := le_trans hbig hr
      exact_mod_cast h3
    have hpos : (0:ℚ) < 1 + m * N := by
      have : (0:ℚ) ≤ N := by exact_mod_cast hN0
      have : (0:ℚ) ≤ m * N := mul_nonneg (by linarith) this
      linarith
    obtain ⟨c, hc0, hcD, hcG, hcdiv⟩ := hres (fun p => z p - R p)
    obtain ⟨Zt, hZt⟩ : ∃ Zt : Fin m → ℤ, ∀ i,
        Zt i = ∑ p, a i p * (z p - R p) - ∑ p, a i p * c p := ⟨_, fun i => rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ lam : ℚ, lam = r / (n * (1 + m * N)) := ⟨_, rfl⟩
    have hlam0 : 0 ≤ lam := by
      rw [hlam]
      exact div_nonneg (Nat.cast_nonneg r) (le_of_lt (mul_pos hnq hpos))
    have hlamn : 1 ≤ lam * n := by
      rw [hlam, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hnq hpos)]
      have := mul_le_mul_of_nonneg_right hrN hnq.le
      linarith
    obtain ⟨X', hX'⟩ : ∃ X' : Fin n → ℚ, ∀ p, X' p = lam * Φ p - R p - c p := ⟨_, fun p => rfl⟩
    have hX'0 : ∀ p, 0 ≤ X' p := by
      intro p
      have h1 : (μ p : ℚ) ≤ lam * Φ p := by
        rw [hΦ p]
        have hμq : (0:ℚ) ≤ μ p := by exact_mod_cast hμ0 p
        have := mul_nonneg (sub_nonneg.2 hlamn) hμq
        have := mul_nonneg hlam0 (hF'0 p)
        linarith
      have h2 : (R p : ℚ) + c p ≤ μ p := by
        have : R p + c p ≤ μ p := by
          rw [hμ p]
          split_ifs with hp
          · linarith [hcD p hp]
          · rw [hcG p hp]
        exact_mod_cast this
      rw [hX' p]
      linarith
    have hX'S : ∀ p, p ∉ Gs ∪ Q ∪ T → X' p = 0 := by
      intro p hp
      simp only [Finset.mem_union, not_or] at hp
      obtain ⟨⟨hpG, hpQ⟩, hpT⟩ := hp
      have hg0 := hQg p hpQ
      have hRp : R p = 0 := by rw [hR p]; simp [hg0]
      have hμp : μ p = 0 := by rw [hμ p, hRp]; simp [hpG]
      rw [hX' p, hΦ p, hμp, hF'T p hpT, hRp, hcG p hpG]
      simp
    have hMX' : ∀ i, ∑ p, (a i p : ℚ) * X' p = (Zt i : ℚ) := by
      intro i
      have e1 : ∀ p, (a i p : ℚ) * X' p =
          lam * ((a i p : ℚ) * Φ p) - (a i p : ℚ) * R p - (a i p : ℚ) * c p := by
        intro p
        rw [hX' p]
        ring
      simp only [e1, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hMΦ i, hZt i]
      have hq : (n:ℚ) * ∑ p, (a i p : ℚ) * (z p : ℚ) = (r:ℚ) * ∑ p, (a i p : ℚ) := by
        have := hz2 i
        exact_mod_cast this
      have e2 : lam * ((1 + m * N) * ∑ x, (a i x : ℚ)) = ∑ p, (a i p : ℚ) * (z p : ℚ) := by
        rw [hlam, div_mul_eq_mul_div, div_eq_iff (ne_of_gt (mul_pos hnq hpos))]
        have : (r:ℚ) * ((1 + m * N) * ∑ x, (a i x : ℚ)) =
            ((r:ℚ) * ∑ x, (a i x : ℚ)) * (1 + m * N) := by ring
        rw [this, ← hq]
        ring
      rw [e2]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
    obtain ⟨U2, X2, hU2S, hU2, hX20, hX2U, hX2eq⟩ := cara (fun i p => (a i p : ℚ))
      (Gs ∪ Q ∪ T).card (Gs ∪ Q ∪ T) le_rfl X' hX'0 hX'S
    have hX2eq' : ∀ i, ∑ p, (a i p : ℚ) * X2 p = (Zt i : ℚ) := fun i => (hX2eq i).trans (hMX' i)
    have hDq : (0:ℚ) < D := by exact_mod_cast hDpos
    obtain ⟨fl, hfl⟩ : ∃ fl : Fin n → ℤ, ∀ p, fl p = ⌊X2 p / D⌋ := ⟨_, fun p => rfl⟩
    have hfl0 : ∀ p, 0 ≤ fl p := fun p => by
      rw [hfl p]
      exact Int.floor_nonneg.2 (div_nonneg (hX20 p) hDq.le)
    have hfl1 : ∀ p, (D:ℚ) * fl p ≤ X2 p := fun p => by
      rw [hfl p]
      have := Int.floor_le (X2 p / D)
      rw [le_div_iff₀ hDq] at this
      linarith
    have hfl2 : ∀ p, X2 p < (D:ℚ) * fl p + D := fun p => by
      rw [hfl p]
      have := Int.lt_floor_add_one (X2 p / D)
      rw [div_lt_iff₀ hDq] at this
      linarith
    have hflU : ∀ p, p ∉ U2 → fl p = 0 := fun p hp => by
      rw [hfl p, hX2U p hp]
      simp
    have hdiv : ∀ i, (D:ℤ) ∣ Zt i - ∑ p, a i p * (D * fl p) := by
      intro i
      apply dvd_sub
      · rw [hZt i]
        exact hcdiv i
      · apply Finset.dvd_sum
        intro p _
        exact ⟨a i p * fl p, by ring⟩
    choose y hy using hdiv
    have hyq : ∀ i, (D:ℚ) * y i = ∑ p, (a i p : ℚ) * (X2 p - D * fl p) := by
      intro i
      have h1 := congrArg (fun x : ℤ => (x : ℚ)) (hy i)
      push_cast at h1
      rw [← h1, ← hX2eq' i, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    have hy0 : ∀ i, 0 ≤ y i := by
      intro i
      have h1 : (0:ℚ) ≤ ∑ p, (a i p : ℚ) * (X2 p - D * fl p) :=
        Finset.sum_nonneg (fun p _ => mul_nonneg (hA0 i p) (by linarith [hfl1 p]))
      rw [← hyq i] at h1
      have : (0:ℚ) ≤ y i := by
        by_contra hneg
        have := mul_neg_of_pos_of_neg hDq (lt_of_not_ge hneg)
        linarith
      exact_mod_cast this
    have hym : ∀ i, y i ≤ (m:ℤ) - 1 := by
      intro i
      have h1 : ∑ p, (a i p : ℚ) * (X2 p - D * fl p) =
          ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro p _ hp
        rw [hX2U p hp, hflU p hp]
        simp
      have h2 : ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) < D * m := by
        rcases U2.eq_empty_or_nonempty with he | hne
        · rw [he, Finset.sum_empty]
          positivity
        · calc ∑ p ∈ U2, (a i p : ℚ) * (X2 p - D * fl p) < ∑ p ∈ U2, (D:ℚ) := by
                apply Finset.sum_lt_sum_of_nonempty hne
                intro p _
                have h7 : (a i p : ℚ) * (X2 p - D * fl p) ≤ 1 * (X2 p - D * fl p) :=
                  mul_le_mul_of_nonneg_right (hA1 i p) (by linarith [hfl1 p])
                linarith [hfl2 p]
            _ = U2.card * D := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ D * m := by
                have : (U2.card : ℚ) ≤ m := by exact_mod_cast hU2
                rw [mul_comm]
                exact mul_le_mul_of_nonneg_left this hDq.le
      rw [← h1, ← hyq i] at h2
      have h3 : (y i : ℚ) < m := lt_of_mul_lt_mul_left h2 hDq.le
      have h4 : y i < (m:ℤ) := by exact_mod_cast h3
      omega
    obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ p, w p = R p + c p + D * fl p + ∑ i, y i * g i p :=
      ⟨_, fun p => rfl⟩
    have hMw : ∀ j, ∑ p, a j p * w p = ∑ p, a j p * z p := by
      intro j
      have e1 : ∀ p, a j p * w p = a j p * R p + a j p * c p + a j p * (D * fl p) +
          a j p * ∑ i, y i * g i p := by
        intro p
        rw [hw p]
        ring
      simp only [e1, Finset.sum_add_distrib]
      rw [iso_comb a g (D:ℤ) hg1 hg2 y j]
      have h1 := hy j
      rw [hZt j] at h1
      have e2 : ∑ p, a j p * (z p - R p) = ∑ p, a j p * z p - ∑ p, a j p * R p := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      rw [e2] at h1
      linarith
    refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
    · have h3 : ∑ i, ∑ p, a i p * w p = ∑ i, ∑ p, a i p * z p :=
        Finset.sum_congr rfl (fun i _ => hMw i)
      rw [colz w, colz z, hz1] at h3
      exact mul_left_cancel₀ hk0.ne' h3
    · intro i
      rw [hMw i]
      exact hz2 i
    · intro p
      rw [hw p]
      have h1 : 0 ≤ R p + ∑ i, y i * g i p := by
        rw [hR p, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_nonneg
        intro i _
        have h2 := hy0 i
        have h3 := hym i
        have h4 := neg_abs_le (g i p)
        have h5 := abs_nonneg (g i p)
        have h6 : y i * (-|g i p|) ≤ y i * g i p := mul_le_mul_of_nonneg_left h4 h2
        have h7 : y i * |g i p| ≤ ((m:ℤ) - 1) * |g i p| := mul_le_mul_of_nonneg_right h3 h5
        linarith
      have h8 : (0:ℤ) ≤ D * fl p := mul_nonneg (by positivity) (hfl0 p)
      have e : R p + c p + D * fl p + ∑ i, y i * g i p = (R p + ∑ i, y i * g i p) + c p + D * fl p := by
        ring
      rw [e]
      exact add_nonneg (add_nonneg h1 (hc0 p)) h8
    · intro p hp
      have hp' := hp
      simp only [Finset.mem_union, not_or] at hp'
      obtain ⟨⟨hpG, hpQ⟩, hpT⟩ := hp'
      have hg0 := hQg p hpQ
      have hRp : R p = 0 := by rw [hR p]; simp [hg0]
      have hpU2 : p ∉ U2 := fun h => hp (hU2S h)
      rw [hw p, hRp, hcG p hpG, hflU p hpU2]
      simp [hg0]

end PEqualNP.Outside.L_pcx_597

theorem PEqualNP.Outside.L_pcx_597 : letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ m n h L : Nat, 0 < m → 0 < n →
  ∀ E : Fin m → Fin n → Bool,
    let D := 2^h
    let a := fun (i : Fin m) (p : Fin n) => if E i p = true then (1 : ℤ) else 0
    let profile := fun (w : Fin n → ℤ) (i : Fin m) =>
      Finset.univ.sum (fun p => a i p * w p)
    let uniform := fun (r : Nat) (w : Fin n → ℤ) =>
      Finset.univ.sum w = (r : ℤ) ∧
        ∀ i, (n : ℤ) * profile w i = (r : ℤ) * Finset.univ.sum (a i)
    (∃ k : ℤ, 0 < k ∧ ∀ p, Finset.univ.sum (fun i => a i p) = k) →
    (∀ p p' : Fin n, ∃ (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      π p = p' ∧ ∀ i x, E (ρ i) (π x) = E i x) →
    (∀ i : Fin m, ∃ g : Fin n → ℤ,
      (∀ j, profile g j = if j = i then (D : ℤ) else 0) ∧
        Finset.univ.sum (fun p => (g p).natAbs) ≤ L) →
    ∃ S : Finset (Fin n), S.card ≤ m*(L+h+1) ∧
      ∀ r : Nat, m^2*((m+D)*L+h*D) ≤ r → (∃ z, uniform r z) →
        ∃ w : Fin n → ℤ, uniform r w ∧ (∀ p, 0 ≤ w p) ∧ ∀ p, p ∉ S → w p = 0 := by
  intro m n h L hm hn E D a profile uniform hk hsym hiso
  obtain ⟨k, hk0, hkc⟩ := hk
  have ha : ∀ i p, a i p = 0 ∨ a i p = 1 := by
    intro i p
    by_cases hE : E i p = true
    · right
      exact ite_eq_left hE
    · left
      exact ite_eq_right hE
  have hsym' : ∀ p p' : Fin n, ∃ (π : Equiv.Perm (Fin n)) (ρ : Equiv.Perm (Fin m)),
      π p = p' ∧ ∀ i x, a (ρ i) (π x) = a i x := by
    intro p p'
    obtain ⟨π, ρ, h1, h2⟩ := hsym p p'
    refine ⟨π, ρ, h1, fun i x => ?_⟩
    dsimp only [a]
    rw [h2 i x]
  choose g hg hgL using hiso
  have hg1 : ∀ i, ∑ p, a i p * g i p = (2:ℤ)^h := by
    intro i
    have := hg i i
    rw [ite_eq_left (rfl : i = i)] at this
    exact this
  have hg2 : ∀ i j, j ≠ i → ∑ p, a j p * g i p = 0 := by
    intro i j hji
    have := hg i j
    rw [ite_eq_right hji] at this
    exact this
  exact PEqualNP.Outside.L_pcx_597.main m n h L hm hn a ha k hk0 hkc hsym' g hg1 hg2 hgL
