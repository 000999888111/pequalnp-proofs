import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1550

def wt {d : ℕ} (v : Fin d × Fin 3) : ℕ :=
  if v.2 = 1 then 2 + 2 ^ (v.1.val + 1) else 1

def locCost (i : ℕ) (a b : Bool) : ℕ :=
  if a && b then 2 else if (!a) && (!b) then 2 + 2 ^ (i + 1) else 3 + 2 ^ (i + 1)

def cost {d : ℕ} (z : Finset (Fin d) × Finset (Fin d)) : ℕ :=
  ∑ i : Fin d, locCost i.val (decide (i ∈ z.1)) (decide (i ∈ z.2))

def ok {d : ℕ} (b : ℕ) (z : Finset (Fin d) × Finset (Fin d)) : Prop :=
  ∃ C : Finset (Fin d × Fin 3), (∀ i : Fin d,
    ((i, 0) ∈ C ∨ (i, 1) ∈ C) ∧ ((i, 1) ∈ C ∨ (i, 2) ∈ C)) ∧
    C.sum wt ≤ b ∧ (∀ i, i ∈ z.1 ↔ (i, 0) ∈ C) ∧
    (∀ i, i ∈ z.2 ↔ (i, 2) ∈ C)

def step {d : ℕ} (b : ℕ) (z y : Finset (Fin d) × Finset (Fin d)) : Prop :=
  ok b z ∧ ok b y ∧ (z.1 = y.1 ∨ z.2 = y.2)

def hits {d : ℕ} (b : ℕ) (H : Finset (Finset (Fin d) × Finset (Fin d))) : Prop :=
  ∀ z, ok b z → ∃ h ∈ H, ok b h ∧ Relation.ReflTransGen (step b) z h

lemma ok_iff_cost_le {d : ℕ} (b : ℕ) (z : Finset (Fin d) × Finset (Fin d)) :
    ok b z ↔ cost z ≤ b := by
  constructor
  · rintro ⟨C, hcov, hsum, h1, h2⟩
    have hfib : C.sum wt = ∑ i : Fin d, (C.filter (fun v => v.1 = i)).sum wt := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hloc : ∀ i : Fin d, locCost i.val (decide (i ∈ z.1)) (decide (i ∈ z.2)) ≤
        (C.filter (fun v => v.1 = i)).sum wt := by
      intro i
      have hci := hcov i
      have hi1 := h1 i
      have hi2 := h2 i
      have hsub : ∀ s : Finset (Fin 3),
          (∀ k ∈ s, (i, k) ∈ C) → s.sum (fun k => wt (i, k)) ≤ (C.filter (fun v => v.1 = i)).sum wt := by
        intro s hs
        have himg : s.image (fun k => (i, k)) ⊆ C.filter (fun v => v.1 = i) := by
          intro v hv
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_filter.mpr ⟨hs k hk, rfl⟩
        calc s.sum (fun k => wt (i, k))
            = (s.image (fun k => (i, k))).sum wt :=
              (Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)).symm
          _ ≤ (C.filter (fun v => v.1 = i)).sum wt :=
              Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.zero_le _)
      by_cases ha : i ∈ z.1 <;> by_cases hb : i ∈ z.2
      · simp only [locCost, ha, hb, decide_true, Bool.and_self, ite_true]
        have h02 := hsub {0, 2} (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hi1.mp ha
          · exact hi2.mp hb)
        simp [wt] at h02
        exact h02
      · simp [locCost, ha, hb]
        have h1m : (i, 1) ∈ C := by
          rcases hci.2 with h | h
          · exact h
          · exact absurd (hi2.mpr h) hb
        have h01 := hsub {0, 1} (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hi1.mp ha
          · exact h1m)
        simp [wt] at h01
        omega
      · simp [locCost, ha, hb]
        have h1m : (i, 1) ∈ C := by
          rcases hci.1 with h | h
          · exact absurd (hi1.mpr h) ha
          · exact h
        have h12 := hsub {1, 2} (fun k hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact h1m
          · exact hi2.mp hb)
        simp [wt] at h12
        omega
      · simp only [locCost, ha, hb, decide_false, Bool.and_self, ite_false, Bool.not_false, ite_true]
        have h1m : (i, 1) ∈ C := by
          rcases hci.1 with h | h
          · exact absurd (hi1.mpr h) ha
          · exact h
        have h1s := hsub {1} (fun k hk => by
          simp only [Finset.mem_singleton] at hk; subst hk; exact h1m)
        simp [wt] at h1s
        exact h1s
    calc cost z ≤ C.sum wt := by rw [cost, hfib]; exact Finset.sum_le_sum fun i _ => hloc i
      _ ≤ b := hsum
  · intro hle
    let C : Finset (Fin d × Fin 3) :=
      Finset.univ.filter fun v =>
        (v.2 = 0 ∧ v.1 ∈ z.1) ∨ (v.2 = 2 ∧ v.1 ∈ z.2) ∨ (v.2 = 1 ∧ ¬ (v.1 ∈ z.1 ∧ v.1 ∈ z.2))
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases ha : i ∈ z.1 <;> by_cases hb : i ∈ z.2 <;> simp [C, ha, hb]
    · have hfib : C.sum wt = ∑ i : Fin d, (C.filter (fun v => v.1 = i)).sum wt := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      have hterm : ∀ i : Fin d, (C.filter (fun v => v.1 = i)).sum wt =
          locCost i.val (decide (i ∈ z.1)) (decide (i ∈ z.2)) := by
        intro i
        have heq_f : ∀ s : Finset (Fin 3),
            C.filter (fun v => v.1 = i) = s.image (fun k => (i, k)) →
            (C.filter (fun v => v.1 = i)).sum wt = s.sum (fun k => wt (i, k)) := by
          intro s hs
          rw [hs, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
        by_cases ha : i ∈ z.1 <;> by_cases hb : i ∈ z.2
        · rw [heq_f {0, 2} (by ext ⟨j, k⟩; by_cases hj : j = i; exact (by subst hj; fin_cases k <;> simp [C, ha, hb]); exact (by simp [C, hj, Ne.symm hj]))]
          simp [wt, locCost, ha, hb]
        · rw [heq_f {0, 1} (by ext ⟨j, k⟩; by_cases hj : j = i; exact (by subst hj; fin_cases k <;> simp [C, ha, hb]); exact (by simp [C, hj, Ne.symm hj]))]
          simp [wt, locCost, ha, hb]; omega
        · rw [heq_f {1, 2} (by ext ⟨j, k⟩; by_cases hj : j = i; exact (by subst hj; fin_cases k <;> simp [C, ha, hb]); exact (by simp [C, hj, Ne.symm hj]))]
          simp [wt, locCost, ha, hb]; omega
        · rw [heq_f {1} (by ext ⟨j, k⟩; by_cases hj : j = i; exact (by subst hj; fin_cases k <;> simp [C, ha, hb]); exact (by simp [C, hj, Ne.symm hj]))]
          simp [wt, locCost, ha, hb]
      rw [hfib, Finset.sum_congr rfl fun i _ => hterm i]
      exact hle
    · intro i; simp [C]
    · intro i; simp [C]

lemma cost_diag_eq {d : ℕ} (S : Finset (Fin d)) :
    cost (S, S) = 2 * d + 2 * ∑ i ∈ Finset.univ \ S, 2 ^ i.val := by
  have hterm : ∀ i : Fin d, locCost i.val (decide (i ∈ S)) (decide (i ∈ S)) =
      2 + if i ∈ Finset.univ \ S then 2 * 2 ^ i.val else 0 := by
    intro i
    by_cases hi : i ∈ S
    · simp [locCost, hi]
    · simp [locCost, hi, pow_succ]; ring
  rw [cost, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]
  have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ Finset.univ \ S) = Finset.univ \ S := by
    ext i; simp
  rw [hfilt]
  ring

lemma sum_pow2_univ (d : ℕ) : ∑ i : Fin d, 2 ^ i.val = 2 ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [pow_succ]
    omega

lemma sum_pow2_lt {d : ℕ} (T : Finset (Fin d)) : ∑ i ∈ T, 2 ^ i.val ≤ 2 ^ d - 1 := by
  have hsub : ∑ i ∈ T, 2 ^ i.val ≤ ∑ i : Fin d, 2 ^ i.val :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [sum_pow2_univ] at hsub
  exact hsub

lemma sum_pow2_inj {d : ℕ} {T1 T2 : Finset (Fin d)}
    (h : ∑ i ∈ T1, 2 ^ i.val = ∑ i ∈ T2, 2 ^ i.val) : T1 = T2 := by
  induction d with
  | zero => ext i; exact i.elim0
  | succ d ih =>
    let lift : Fin d → Fin (d + 1) := Fin.castSucc
    let S1 : Finset (Fin d) := Finset.univ.filter fun i => i.castSucc ∈ T1
    let S2 : Finset (Fin d) := Finset.univ.filter fun i => i.castSucc ∈ T2
    have hsplit : ∀ T : Finset (Fin (d + 1)),
        ∑ i ∈ T, 2 ^ i.val =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.castSucc ∈ T), 2 ^ i.val) +
        if Fin.last d ∈ T then 2 ^ d else 0 := by
      intro T
      have h1 : ∑ i ∈ T, 2 ^ i.val = ∑ i : Fin (d + 1), if i ∈ T then 2 ^ i.val else 0 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1; ext i; simp
      rw [h1, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsplit T1, hsplit T2] at h
    have hlt1 := sum_pow2_lt S1
    have hlt2 := sum_pow2_lt S2
    have h1pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    dsimp only [S1, S2] at hlt1 hlt2
    have hlast_iff : Fin.last d ∈ T1 ↔ Fin.last d ∈ T2 := by
      by_cases h1 : Fin.last d ∈ T1 <;> by_cases h2 : Fin.last d ∈ T2 <;> simp [h1, h2] at h ⊢ <;> omega
    have hsumS : ∑ i ∈ S1, 2 ^ i.val = ∑ i ∈ S2, 2 ^ i.val := by
      by_cases h1 : Fin.last d ∈ T1
      · have h2 := hlast_iff.mp h1; simp [h1, h2] at h; exact h
      · have h2 : Fin.last d ∉ T2 := fun hc => h1 (hlast_iff.mpr hc)
        simp [h1, h2] at h; exact h
    have hSeq : S1 = S2 := ih hsumS
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast_iff
    · intro k
      have hk := Finset.ext_iff.mp hSeq k
      simpa [S1, S2] using hk

lemma exists_diag_sum {d k : ℕ} (hk : k < 2 ^ d) :
    ∃ S : Finset (Fin d), ∑ i ∈ Finset.univ \ S, 2 ^ i.val = k := by
  induction d generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨∅, by simp⟩
  | succ d ih =>
    have hq : k / 2 < 2 ^ d := by
      have : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
      omega
    obtain ⟨S0, hS0⟩ := ih hq
    let T0 : Finset (Fin d) := Finset.univ \ S0
    let T : Finset (Fin (d + 1)) :=
      T0.image Fin.succ ∪ if k % 2 = 1 then {0} else ∅
    let S : Finset (Fin (d + 1)) := Finset.univ \ T
    refine ⟨S, ?_⟩
    have hcomp : Finset.univ \ S = T := by
      ext i; simp [S]
    rw [hcomp]
    have hdisj : Disjoint (T0.image Fin.succ) (if k % 2 = 1 then ({0} : Finset (Fin (d + 1))) else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
      split_ifs at hx2
      · simp only [Finset.mem_singleton] at hx2
        exact Fin.succ_ne_zero i hx2
      · exact Finset.notMem_empty _ hx2
    rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ h)]
    have h1 : ∑ i ∈ T0, 2 ^ i.succ.val = 2 * ∑ i ∈ T0, 2 ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [pow_succ, mul_comm]
    rw [h1, hS0]
    split_ifs with hmod
    · simp; omega
    · simp; omega

lemma cost_diag_inj {d : ℕ} {S T : Finset (Fin d)} (h : cost (S, S) = cost (T, T)) : S = T := by
  rw [cost_diag_eq, cost_diag_eq] at h
  have h1 : ∑ i ∈ Finset.univ \ S, 2 ^ i.val = ∑ i ∈ Finset.univ \ T, 2 ^ i.val := by omega
  have h2 := sum_pow2_inj h1
  ext i
  have hi := Finset.ext_iff.mp h2 i
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
  tauto

lemma cost_ge_2d {d : ℕ} (z : Finset (Fin d) × Finset (Fin d)) : 2 * d ≤ cost z := by
  have hloc : ∀ i : Fin d, 2 ≤ locCost i.val (decide (i ∈ z.1)) (decide (i ∈ z.2)) := by
    intro i; have := Nat.zero_le (2 ^ (i.val + 1)); simp only [locCost]; split_ifs <;> omega
  calc 2 * d = ∑ _i : Fin d, 2 := by simp [mul_comm]
    _ ≤ cost z := Finset.sum_le_sum fun i _ => hloc i

lemma cost_left_le {d : ℕ} (z : Finset (Fin d) × Finset (Fin d)) : cost (z.1, z.1) ≤ cost z := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := Nat.zero_le (2 ^ i.val)
  by_cases ha : i ∈ z.1 <;> by_cases hb : i ∈ z.2 <;> simp [locCost, ha, hb] <;> omega

lemma cost_right_le {d : ℕ} (z : Finset (Fin d) × Finset (Fin d)) : cost (z.2, z.2) ≤ cost z := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := Nat.zero_le (2 ^ i.val)
  by_cases ha : i ∈ z.1 <;> by_cases hb : i ∈ z.2 <;> simp [locCost, ha, hb] <;> omega

lemma cost_strict_of_ne {d : ℕ} {S T : Finset (Fin d)} (hne : S ≠ T) :
    cost (S, S) < cost (S, T) ∧ cost (T, T) < cost (S, T) := by
  have hex : ∃ i : Fin d, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
    by_contra hno
    push Not at hno
    apply hne
    ext i
    have := hno i
    tauto
  obtain ⟨i0, hi0⟩ := hex
  have hi0p := Nat.zero_le (2 ^ i0.val)
  constructor
  · apply Finset.sum_lt_sum (fun i _ => by
      have := Nat.zero_le (2 ^ i.val)
      by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;> simp [locCost, ha, hb] <;> omega)
    refine ⟨i0, Finset.mem_univ _, ?_⟩
    rcases hi0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [locCost, h1, h2] <;> omega
  · apply Finset.sum_lt_sum (fun i _ => by
      have := Nat.zero_le (2 ^ i.val)
      by_cases ha : i ∈ S <;> by_cases hb : i ∈ T <;> simp [locCost, ha, hb] <;> omega)
    refine ⟨i0, Finset.mem_univ _, ?_⟩
    rcases hi0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [locCost, h1, h2] <;> omega

lemma step_symm {d : ℕ} {b : ℕ} {z y : Finset (Fin d) × Finset (Fin d)}
    (h : step b z y) : step b y z :=
  ⟨h.2.1, h.1, h.2.2.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)⟩

lemma isolated_at_birth {d : ℕ} (S : Finset (Fin d)) (y : Finset (Fin d) × Finset (Fin d))
    (h : Relation.ReflTransGen (step (cost (S, S))) (S, S) y) : y = (S, S) := by
  have h1 : ∀ z, step (cost (S, S)) (S, S) z → z = (S, S) := by
    intro z hz
    have hle : cost z ≤ cost (S, S) := (ok_iff_cost_le _ _).mp hz.2.1
    rcases hz.2.2 with h1 | h2
    · by_cases hne : S = z.2
      · exact Prod.ext h1.symm hne.symm
      · have hlt := (cost_strict_of_ne hne).1
        have hzeq : z = (S, z.2) := Prod.ext h1.symm rfl
        rw [hzeq] at hle
        omega
    · by_cases hne : z.1 = S
      · exact Prod.ext hne h2.symm
      · have hlt := (cost_strict_of_ne hne).2
        have hzeq : z = (z.1, S) := Prod.ext rfl h2.symm
        rw [hzeq] at hle
        omega
  have haux : ∀ x, Relation.ReflTransGen (step (cost (S, S))) x y → x = (S, S) → y = (S, S) := by
    intro x hxy
    induction hxy using Relation.ReflTransGen.head_induction_on with
    | refl => intro hx; exact hx
    | head hstep _ ih => intro hx; subst hx; exact ih (h1 _ hstep)
  exact haux (S, S) h rfl

lemma reach_symm {d b : ℕ} {x y : Finset (Fin d) × Finset (Fin d)}
    (h : Relation.ReflTransGen (step b) x y) : Relation.ReflTransGen (step b) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (step_symm hst) ih

lemma reach_univ_of_slack {d : ℕ} {b : ℕ} (S : Finset (Fin d)) (h : cost (S, S) + 1 ≤ b) :
    Relation.ReflTransGen (step b) (S, S) (Finset.univ, Finset.univ) := by
  have hgen : ∀ k : ℕ, ∀ S : Finset (Fin d), (Finset.univ \ S).card = k → cost (S, S) + 1 ≤ b →
      Relation.ReflTransGen (step b) (S, S) (Finset.univ, Finset.univ) := by
    intro k
    induction k with
    | zero =>
      intro S hcard _
      have heq : S = Finset.univ := by
        have h1 : Finset.univ \ S = ∅ := Finset.card_eq_zero.mp hcard
        exact Finset.Subset.antisymm (Finset.subset_univ S) (Finset.sdiff_eq_empty_iff_subset.mp h1)
      subst heq
      exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro S hcard hslack
      have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨i0, hi0⟩ := hne
      have hi0S : i0 ∉ S := (Finset.mem_sdiff.mp hi0).2
      let S' := insert i0 S
      have hcard' : (Finset.univ \ S').card = k := by
        have h1 : Finset.univ \ S' = (Finset.univ \ S).erase i0 := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, S', Finset.mem_insert, Finset.mem_univ, true_and]
          tauto
        rw [h1, Finset.card_erase_of_mem hi0, hcard]
        omega
      have hcost_mid : cost (S, S') = cost (S, S) + 1 := by
        rw [cost, cost, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : ∑ i ∈ Finset.univ.erase i0, locCost i.val (decide (i ∈ S)) (decide (i ∈ S')) =
            ∑ i ∈ Finset.univ.erase i0, locCost i.val (decide (i ∈ S)) (decide (i ∈ S)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
          simp [S', hne]
        rw [hrest]
        simp [S', hi0S, locCost]
        omega
      have hcost_S' : cost (S', S') + 2 ^ (i0.val + 1) = cost (S, S) := by
        rw [cost, cost, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have hrest : ∑ i ∈ Finset.univ.erase i0, locCost i.val (decide (i ∈ S')) (decide (i ∈ S')) =
            ∑ i ∈ Finset.univ.erase i0, locCost i.val (decide (i ∈ S)) (decide (i ∈ S)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
          simp [S', hne]
        rw [hrest]
        simp [S', hi0S, locCost]
        omega
      have hst1 : step b (S, S) (S, S') :=
        ⟨(ok_iff_cost_le _ _).mpr (by omega), (ok_iff_cost_le _ _).mpr (by omega), Or.inl rfl⟩
      have h2pos : 1 ≤ 2 ^ (i0.val + 1) := Nat.one_le_two_pow
      have hst2 : step b (S, S') (S', S') :=
        ⟨(ok_iff_cost_le _ _).mpr (by omega), (ok_iff_cost_le _ _).mpr (by omega), Or.inr rfl⟩
      have hih := ih S' hcard' (by omega)
      exact Relation.ReflTransGen.head hst1 (Relation.ReflTransGen.head hst2 hih)
  exact hgen (Finset.univ \ S).card S rfl h

lemma part1 (d b r : ℕ) :
    (∃ H : Finset (Finset (Fin d) × Finset (Fin d)), H.card ≤ r ∧ hits b H) ↔
    (if b < 2 * d then 0 else
      if 2 * d < b ∧ b ≤ 2 * d + 2 * (2 ^ d - 1) ∧ b % 2 = 0 then 2 else 1) ≤ r := by
  have huniv_cost : cost ((Finset.univ : Finset (Fin d)), (Finset.univ : Finset (Fin d))) = 2 * d := by
    rw [cost_diag_eq]; simp
  by_cases hlt : b < 2 * d
  · simp only [hlt, ite_true, Nat.zero_le, iff_true]
    refine ⟨∅, by simp, fun z hz => ?_⟩
    have := cost_ge_2d z
    have := (ok_iff_cost_le b z).mp hz
    omega
  · simp only [hlt, ite_false]
    have hok_univ : ok b ((Finset.univ : Finset (Fin d)), (Finset.univ : Finset (Fin d))) :=
      (ok_iff_cost_le _ _).mpr (by omega)
    by_cases htwo : 2 * d < b ∧ b ≤ 2 * d + 2 * (2 ^ d - 1) ∧ b % 2 = 0
    · simp only [htwo, and_self, ite_true]
      let k := (b - 2 * d) / 2
      have hk_lt : k < 2 ^ d := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      obtain ⟨S, hSsum⟩ := exists_diag_sum hk_lt
      have hScost : cost (S, S) = b := by
        rw [cost_diag_eq, hSsum]; omega
      have hSne : S ≠ Finset.univ := by
        intro h; subst h; rw [huniv_cost] at hScost; omega
      constructor
      · rintro ⟨H, hHr, hH⟩
        obtain ⟨h1, hh1H, _, hreach1⟩ := hH (S, S) ((ok_iff_cost_le _ _).mpr hScost.le)
        have hh1_eq : h1 = (S, S) := isolated_at_birth S h1 (hScost ▸ hreach1)
        subst hh1_eq
        obtain ⟨h2, hh2H, _, hreach2⟩ := hH (Finset.univ, Finset.univ) hok_univ
        have hh2_ne : h2 ≠ (S, S) := by
          intro hEq
          subst hEq
          have hrev : Relation.ReflTransGen (step b) (S, S) (Finset.univ, Finset.univ) :=
            reach_symm hreach2
          have := isolated_at_birth S (Finset.univ, Finset.univ) (hScost ▸ hrev)
          exact hSne (Prod.mk.inj this).1.symm
        have hsub : ({(S, S), h2} : Finset _) ⊆ H := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2le : 2 ≤ H.card := by
          have := Finset.card_le_card hsub
          rw [Finset.card_pair hh2_ne.symm] at this
          exact this
        omega
      · intro h2r
        refine ⟨{(S, S), (Finset.univ, Finset.univ)}, ?_, ?_⟩
        · have : ({(S, S), (Finset.univ, Finset.univ)} : Finset _).card ≤ 2 := Finset.card_le_two
          omega
        · intro z hz
          have hcz := (ok_iff_cost_le b z).mp hz
          have hcz1 : cost (z.1, z.1) ≤ b := (cost_left_le z).trans hcz
          have hst1 : step b z (z.1, z.1) := ⟨hz, (ok_iff_cost_le _ _).mpr hcz1, Or.inl rfl⟩
          by_cases hzS : z.1 = S
          · refine ⟨(S, S), by simp, (ok_iff_cost_le _ _).mpr hScost.le, ?_⟩
            rw [← hzS]
            exact Relation.ReflTransGen.single hst1
          · have hne_cost : cost (z.1, z.1) ≠ b := fun heq => hzS (cost_diag_inj (heq.trans hScost.symm))
            have hreach := reach_univ_of_slack (b := b) z.1 (by omega)
            exact ⟨(Finset.univ, Finset.univ), by simp, hok_univ, Relation.ReflTransGen.head hst1 hreach⟩
    · simp only [htwo, ite_false]
      constructor
      · rintro ⟨H, hHr, hH⟩
        obtain ⟨h, hhH, _, _⟩ := hH (Finset.univ, Finset.univ) hok_univ
        have hpos : 0 < H.card := Finset.card_pos.mpr ⟨h, hhH⟩
        omega
      · intro h1r
        refine ⟨{(Finset.univ, Finset.univ)}, by simp; omega, ?_⟩
        intro z hz
        have hcz := (ok_iff_cost_le b z).mp hz
        have hcz1 : cost (z.1, z.1) ≤ b := (cost_left_le z).trans hcz
        have hst1 : step b z (z.1, z.1) := ⟨hz, (ok_iff_cost_le _ _).mpr hcz1, Or.inl rfl⟩
        by_cases hzu : z.1 = Finset.univ
        · refine ⟨(Finset.univ, Finset.univ), by simp, hok_univ, ?_⟩
          rw [← hzu]; exact Relation.ReflTransGen.single hst1
        · have hne_cost : cost (z.1, z.1) ≠ b := by
            intro heq
            have hle_max : cost (z.1, z.1) ≤ 2 * d + 2 * (2 ^ d - 1) := by
              rw [cost_diag_eq]; have := sum_pow2_lt (Finset.univ \ z.1); omega
            have heven : cost (z.1, z.1) % 2 = 0 := by rw [cost_diag_eq]; omega
            have hgt : 2 * d < cost (z.1, z.1) := by
              have hne_u : cost (z.1, z.1) ≠ 2 * d := fun h0 => hzu (cost_diag_inj (h0.trans huniv_cost.symm))
              have hge := cost_ge_2d (z.1, z.1)
              omega
            exact htwo ⟨by omega, by omega, by omega⟩
          have hreach := reach_univ_of_slack (b := b) z.1 (by omega)
          exact ⟨(Finset.univ, Finset.univ), by simp, hok_univ, Relation.ReflTransGen.head hst1 hreach⟩

lemma part2 (d r : ℕ) :
    (∃ H : Finset (Finset (Fin d) × Finset (Fin d)), H.card ≤ r ∧ ∀ b, hits b H) ↔ 2 ^ d ≤ r := by
  let Dset : Finset (Finset (Fin d) × Finset (Fin d)) :=
    Finset.univ.image (fun S : Finset (Fin d) => (S, S))
  have hDcard : Dset.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  constructor
  · rintro ⟨H, hHr, hH⟩
    have hsub : Dset ⊆ H := by
      intro p hp
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨h, hhH, _, hreach⟩ := hH (cost (S, S)) (S, S) ((ok_iff_cost_le _ _).mpr (le_refl _))
      have := isolated_at_birth S h hreach
      subst this
      exact hhH
    have := Finset.card_le_card hsub
    omega
  · intro h2r
    refine ⟨Dset, by omega, fun b z hz => ?_⟩
    have hcz := (ok_iff_cost_le b z).mp hz
    have hcz1 : cost (z.1, z.1) ≤ b := (cost_left_le z).trans hcz
    refine ⟨(z.1, z.1), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (ok_iff_cost_le _ _).mpr hcz1, Relation.ReflTransGen.single ⟨hz, (ok_iff_cost_le _ _).mpr hcz1, Or.inl rfl⟩⟩

end PEqualNP.Outside.L_lib_1550

theorem PEqualNP.Outside.L_lib_1550 : (
letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ d : Nat,
let V := Fin d × Fin 3
let W := Finset (Fin d) × Finset (Fin d)
let w := fun (v : V) => if v.2 = 1 then 2 + 2 ^ (v.1.val + 1) else 1
let ok := fun (b : Nat) (z : W) =>
  ∃ C : Finset V, (∀ i : Fin d,
    ((i, 0) ∈ C ∨ (i, 1) ∈ C) ∧ ((i, 1) ∈ C ∨ (i, 2) ∈ C)) ∧
    C.sum w ≤ b ∧ (∀ i, i ∈ z.1 ↔ (i, 0) ∈ C) ∧
    (∀ i, i ∈ z.2 ↔ (i, 2) ∈ C)
let step := fun (b : Nat) (z y : W) =>
  ok b z ∧ ok b y ∧ (z.1 = y.1 ∨ z.2 = y.2)
let hits := fun (b : Nat) (H : Finset W) =>
  ∀ z, ok b z → ∃ h ∈ H, ok b h ∧ Relation.ReflTransGen (step b) z h
let count := fun (b : Nat) => if b < 2 * d then 0 else
  if 2 * d < b ∧ b ≤ 2 * d + 2 * (2 ^ d - 1) ∧ b % 2 = 0 then 2 else 1
(∀ b r : Nat, (∃ H : Finset W, H.card ≤ r ∧ hits b H) ↔ count b ≤ r) ∧
∀ r : Nat, (∃ H : Finset W, H.card ≤ r ∧ ∀ b, hits b H) ↔ 2 ^ d ≤ r) := by
  intro d
  have hwt : (fun v : Fin d × Fin 3 => if v.2 = 1 then 2 + 2 ^ (v.1.val + 1) else 1) =
      PEqualNP.Outside.L_lib_1550.wt := by
    funext v; simp only [PEqualNP.Outside.L_lib_1550.wt]
  have hstep : ∀ b, (fun z y : Finset (Fin d) × Finset (Fin d) =>
      (∃ C : Finset (Fin d × Fin 3), (∀ i : Fin d, ((i, 0) ∈ C ∨ (i, 1) ∈ C) ∧ ((i, 1) ∈ C ∨ (i, 2) ∈ C)) ∧
        C.sum (fun v : Fin d × Fin 3 => if v.2 = 1 then 2 + 2 ^ (v.1.val + 1) else 1) ≤ b ∧
        (∀ i, i ∈ z.1 ↔ (i, 0) ∈ C) ∧ (∀ i, i ∈ z.2 ↔ (i, 2) ∈ C)) ∧
      (∃ C : Finset (Fin d × Fin 3), (∀ i : Fin d, ((i, 0) ∈ C ∨ (i, 1) ∈ C) ∧ ((i, 1) ∈ C ∨ (i, 2) ∈ C)) ∧
        C.sum (fun v : Fin d × Fin 3 => if v.2 = 1 then 2 + 2 ^ (v.1.val + 1) else 1) ≤ b ∧
        (∀ i, i ∈ y.1 ↔ (i, 0) ∈ C) ∧ (∀ i, i ∈ y.2 ↔ (i, 2) ∈ C)) ∧
      (z.1 = y.1 ∨ z.2 = y.2)) = PEqualNP.Outside.L_lib_1550.step b := by
    intro b; funext z y; simp only [PEqualNP.Outside.L_lib_1550.step, PEqualNP.Outside.L_lib_1550.ok, ← hwt]
  refine ⟨?_, ?_⟩
  · intro b r
    have h1 := PEqualNP.Outside.L_lib_1550.part1 d b r
    convert h1 using 1
    · simp only [PEqualNP.Outside.L_lib_1550.hits, PEqualNP.Outside.L_lib_1550.ok, ← hwt, ← hstep]; congr!
    · dsimp only; split_ifs <;> rfl
  · intro r
    have h2 := PEqualNP.Outside.L_lib_1550.part2 d r
    convert h2 using 1
    simp only [PEqualNP.Outside.L_lib_1550.hits, PEqualNP.Outside.L_lib_1550.ok, ← hwt, ← hstep]; congr!
