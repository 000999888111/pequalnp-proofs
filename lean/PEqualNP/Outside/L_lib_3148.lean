import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3148_aux

noncomputable section

def cutPerm (q : ℕ) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) : ℕ :=
  letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
  (Finset.univ.filter (fun i : Fin q => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card

lemma cutPerm_pull (q : ℕ) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cutPerm q π S = cutPerm q 1 (Finset.univ.filter (fun i : Fin q => π i ∈ S)) := by
  classical
  unfold cutPerm
  congr 2
  ext i
  simp

private lemma finRotate_add_one {q : ℕ} (hq : 0 < q) (i : Fin q) :
    finRotate q i = ⟨(i.val + 1) % q, Nat.mod_lt _ hq⟩ := by
  rcases q with _ | q
  · omega
  · by_cases h : i.val < q
    · rw [finRotate_of_lt h]
      apply Fin.ext
      simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < q + 1)]
    · have hi : i = Fin.last q := Fin.ext (by have := i.isLt; simp [Fin.val_last]; omega)
      rw [hi, finRotate_last]
      apply Fin.ext
      simp

lemma two_le_cut_one {q : ℕ} (hq : 2 ≤ q) {S : Finset (Fin q)}
    (hne : S.Nonempty) (hnu : (Finset.univ \ S).Nonempty) :
    2 ≤ cutPerm q 1 S := by
  classical
  have hq0 : 0 < q := by omega
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨j₀, hj₀⟩ := hnu
  have hj₀' : j₀ ∉ S := (Finset.mem_sdiff.mp hj₀).2
  have h1 : ∃ a : Fin q, a ∈ S ∧ finRotate q a ∉ S := by
    by_contra h
    push Not at h
    have all : ∀ t : ℕ, (⟨(i₀.val + t) % q, Nat.mod_lt _ hq0⟩ : Fin q) ∈ S := by
      intro t
      induction t with
      | zero =>
        simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀
      | succ t ih =>
        have hr := h _ ih
        rw [finRotate_add_one hq0] at hr
        have eq : (((i₀.val + t) % q) + 1) % q = (i₀.val + (t + 1)) % q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [eq] using hr
    have hk := all (j₀.val + (q - i₀.val))
    have heq : (i₀.val + (j₀.val + (q - i₀.val))) % q = j₀.val := by
      have hi : i₀.val < q := i₀.isLt
      have hj : j₀.val < q := j₀.isLt
      rw [show i₀.val + (j₀.val + (q - i₀.val)) = q + j₀.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hj]
    have hmem : j₀ ∈ S := by
      have hidx : (⟨(i₀.val + (j₀.val + (q - i₀.val))) % q, Nat.mod_lt _ hq0⟩ : Fin q) = j₀ :=
        Fin.ext heq
      rwa [← hidx]
    exact hj₀' hmem
  have h2 : ∃ b : Fin q, b ∉ S ∧ finRotate q b ∈ S := by
    by_contra h
    push Not at h
    have all : ∀ t : ℕ, (⟨(j₀.val + t) % q, Nat.mod_lt _ hq0⟩ : Fin q) ∉ S := by
      intro t
      induction t with
      | zero =>
        simpa [Nat.mod_eq_of_lt j₀.isLt] using hj₀'
      | succ t ih =>
        have hr := h _ ih
        rw [finRotate_add_one hq0] at hr
        have eq : (((j₀.val + t) % q) + 1) % q = (j₀.val + (t + 1)) % q := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [eq] using hr
    have hk := all (i₀.val + (q - j₀.val))
    have heq : (j₀.val + (i₀.val + (q - j₀.val))) % q = i₀.val := by
      have hi : i₀.val < q := i₀.isLt
      have hj : j₀.val < q := j₀.isLt
      rw [show j₀.val + (i₀.val + (q - j₀.val)) = q + i₀.val by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hi]
    have hmem : i₀ ∉ S := by
      have hidx : (⟨(j₀.val + (i₀.val + (q - j₀.val))) % q, Nat.mod_lt _ hq0⟩ : Fin q) = i₀ :=
        Fin.ext heq
      rwa [← hidx]
    exact hmem hi₀
  obtain ⟨a, ha1, ha2⟩ := h1
  obtain ⟨b, hb1, hb2⟩ := h2
  have hab : a ≠ b := fun h => hb1 (h ▸ ha1)
  let F := Finset.univ.filter (fun i : Fin q => ¬ (i ∈ S ↔ finRotate q i ∈ S))
  have haF : a ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => ha2 (h.mp ha1)⟩
  have hbF : b ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hb1 (h.mpr hb2)⟩
  have hsub : ({a, b} : Finset (Fin q)) ⊆ F := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact haF
    · rw [Finset.mem_singleton.mp hx]; exact hbF
  calc
    2 = ({a, b} : Finset (Fin q)).card := (Finset.card_pair hab).symm
    _ ≤ F.card := Finset.card_le_card hsub
    _ = cutPerm q 1 S := by
      unfold cutPerm
      congr 2
      ext i
      simp [F]

lemma cutPerm_even {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    cutPerm q π S % 2 = 0 := by
  classical
  rw [cutPerm_pull]
  let T := Finset.univ.filter (fun i : Fin q => π i ∈ S)
  let A := Finset.univ.filter (fun i : Fin q => i ∈ T ∧ finRotate q i ∉ T)
  let B := Finset.univ.filter (fun i : Fin q => i ∉ T ∧ finRotate q i ∈ T)
  have hT1 : T.card = (T ∩ T.map (finRotate q).toEmbedding).card + A.card := by
    have hpart : T = T.filter (fun i => finRotate q i ∈ T) ∪ A := by
      ext i; simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hdis : Disjoint (T.filter (fun i => finRotate q i ∈ T)) A := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2.2 (Finset.mem_filter.mp hi1).2
    have hinj : (T.filter (fun i => finRotate q i ∈ T)).card =
        (T ∩ T.map (finRotate q).toEmbedding).card := by
      apply Finset.card_bij (fun i _ => finRotate q i)
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_inter.mpr ⟨hi.2, Finset.mem_map.mpr ⟨i, hi.1, rfl⟩⟩
      · intro i _ j _ h; exact (finRotate q).injective h
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h2
        exact ⟨i, Finset.mem_filter.mpr ⟨hi, h1⟩, rfl⟩
    rw [← hinj, ← Finset.card_union_of_disjoint hdis, ← hpart]
  have hT2 : T.card = (T ∩ T.map (finRotate q).toEmbedding).card + B.card := by
    have hpart : T = (T.map (finRotate q).toEmbedding ∩ T) ∪ B.map (finRotate q).toEmbedding := by
      ext j
      simp only [B, Finset.mem_union, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        obtain ⟨i, rfl⟩ := (finRotate q).surjective j
        by_cases hi : i ∈ T
        · left; exact ⟨⟨i, hi, rfl⟩, hj⟩
        · right; exact ⟨i, ⟨hi, hj⟩, rfl⟩
      · rintro (⟨_, hj⟩ | ⟨i, ⟨_, hj⟩, rfl⟩) <;> exact hj
    have hdis : Disjoint (T.map (finRotate q).toEmbedding ∩ T) (B.map (finRotate q).toEmbedding) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨h1, _⟩ := Finset.mem_inter.mp hj1
      obtain ⟨i₁, hi₁, hj_eq⟩ := Finset.mem_map.mp h1
      obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_map.mp hj2
      have h_eq : i₂ = i₁ := (finRotate q).injective (heq.trans hj_eq.symm)
      subst h_eq
      exact (Finset.mem_filter.mp hi₂).2.1 hi₁
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdis, Finset.card_map, Finset.inter_comm] at hc
    exact hc
  have hAB : A.card = B.card := by omega
  have hF : cutPerm q 1 T = A.card + B.card := by
    have hdis : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_filter.mp hi2).2.1 (Finset.mem_filter.mp hi1).2.1
    have hun : (Finset.univ.filter (fun i : Fin q => ¬ ((1 : Equiv.Perm (Fin q)) i ∈ T ↔
        (1 : Equiv.Perm (Fin q)) (finRotate q i) ∈ T))) = A ∪ B := by
      ext i
      simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.Perm.coe_one, id_eq]
      by_cases h1 : i ∈ T <;> by_cases h2 : finRotate q i ∈ T <;> simp [h1]
    have hcut : cutPerm q 1 T = (A ∪ B).card := by
      unfold cutPerm
      rw [← hun]
      congr 2
    rw [hcut, Finset.card_union_of_disjoint hdis]
  change cutPerm q 1 T % 2 = 0
  omega

private def bdry {q : ℕ} (T : Finset (Fin q)) : Finset (Fin q) :=
  Finset.univ.filter (fun i : Fin q => ¬ (i ∈ T ↔ finRotate q i ∈ T))

private lemma bdry_card_eq {q : ℕ} (T : Finset (Fin q)) :
    (bdry T).card = cutPerm q 1 T := by
  unfold bdry cutPerm
  congr 1
  ext i
  rw [@Finset.mem_filter (Fin q) _ (fun _ => Classical.propDecidable _) Finset.univ i]
  simp

private lemma bdry_inj {q : ℕ} (hq : 0 < q) (T₁ T₂ : Finset (Fin q))
    (h0 : (⟨0, hq⟩ : Fin q) ∈ T₁ ↔ (⟨0, hq⟩ : Fin q) ∈ T₂)
    (hb : bdry T₁ = bdry T₂) : T₁ = T₂ := by
  have step : ∀ k : ℕ, ∀ hk : k < q, (⟨k, hk⟩ : Fin q) ∈ T₁ ↔ (⟨k, hk⟩ : Fin q) ∈ T₂ := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have hk' : k < q := by omega
      have ihk := ih hk'
      have hmem : (⟨k, hk'⟩ ∈ bdry T₁ ↔ ⟨k, hk'⟩ ∈ bdry T₂) := by rw [hb]
      have hrot : finRotate q ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
        rw [finRotate_add_one hq]
        apply Fin.ext
        simp [Nat.mod_eq_of_lt hk]
      simp only [bdry, Finset.mem_filter, Finset.mem_univ, true_and, hrot] at hmem
      tauto
  ext i
  exact step i.val i.isLt

private lemma badCut_card_bound (q r : ℕ) (hq : 0 < q) (hr : r ≤ q) :
    31 ^ (q - r) * (Finset.univ.filter (fun T : Finset (Fin q) => cutPerm q 1 T ≤ r)).card ≤
      2 * 32 ^ q := by
  classical
  let Bad := Finset.univ.filter (fun T : Finset (Fin q) => cutPerm q 1 T ≤ r)
  let P := (Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Finset (Fin q)).powerset.filter (fun E => E.card ≤ r))
  have hinj : Bad.card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun T => (decide ((⟨0, hq⟩ : Fin q) ∈ T), bdry T))
    · intro T hT
      have hT' : cutPerm q 1 T ≤ r := (Finset.mem_filter.mp hT).2
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
      rw [bdry_card_eq]
      exact hT'
    · intro T₁ _ T₂ _ h
      have h0 : decide ((⟨0, hq⟩ : Fin q) ∈ T₁) = decide ((⟨0, hq⟩ : Fin q) ∈ T₂) := congrArg Prod.fst h
      have hb : bdry T₁ = bdry T₂ := congrArg Prod.snd h
      exact bdry_inj hq T₁ T₂ (by simpa [decide_eq_decide] using h0) hb
  have hP : P.card = 2 * ((Finset.univ : Finset (Fin q)).powerset.filter (fun E => E.card ≤ r)).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hsub : ((Finset.univ : Finset (Fin q)).powerset.filter (fun E => E.card ≤ r)) =
      (Finset.range (r + 1)).biUnion (fun j => (Finset.univ : Finset (Fin q)).powersetCard j) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    constructor
    · intro h; exact ⟨E.card, h, rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact hj
  have hsum : ((Finset.univ : Finset (Fin q)).powerset.filter (fun E => E.card ≤ r)).card =
      ∑ j ∈ Finset.range (r + 1), Nat.choose q j := by
    rw [hsub, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro j _
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro E hi hj
      rw [Finset.mem_powersetCard] at hi hj
      exact hij (hi.2.symm.trans hj.2)
  have hbin : 31 ^ (q - r) * (∑ j ∈ Finset.range (r + 1), Nat.choose q j) ≤ 32 ^ q := by
    calc
      31 ^ (q - r) * (∑ j ∈ Finset.range (r + 1), Nat.choose q j)
          = ∑ j ∈ Finset.range (r + 1), Nat.choose q j * 31 ^ (q - r) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => Nat.mul_comm _ _
      _ ≤ ∑ j ∈ Finset.range (r + 1), Nat.choose q j * 31 ^ (q - j) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_range] at hj
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ ∑ j ∈ Finset.range (q + 1), Nat.choose q j * 31 ^ (q - j) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro j hj
              rw [Finset.mem_range] at hj ⊢
              omega
            · intro _ _ _; omega
      _ = (1 + 31) ^ q := by
            rw [add_pow]
            apply Finset.sum_congr rfl
            intro j _
            simp [Nat.mul_comm]
      _ = 32 ^ q := by norm_num
  calc
    31 ^ (q - r) * Bad.card ≤ 31 ^ (q - r) * P.card := Nat.mul_le_mul_left _ hinj
    _ = 2 * (31 ^ (q - r) * ∑ j ∈ Finset.range (r + 1), Nat.choose q j) := by
          rw [hP, hsum]; ring
    _ ≤ 2 * 32 ^ q := Nat.mul_le_mul_left _ hbin

private lemma choose_3t_step (t : ℕ) (ht : 4 ≤ t) :
    6 * Nat.choose (3 * t) t ≤ Nat.choose (3 * t + 3) (t + 1) := by
  have h1 : (t + 1) * Nat.choose (3 * t + 3) (t + 1) = (3 * t + 3) * Nat.choose (3 * t + 2) t := by
    have := Nat.add_one_mul_choose_eq (3 * t + 2) t
    linarith
  have h2 : (2 * t + 2) * Nat.choose (3 * t + 2) t = (3 * t + 2) * Nat.choose (3 * t + 1) t := by
    have s1 := Nat.choose_succ_right_eq (3 * t + 2) t
    have s2 := Nat.add_one_mul_choose_eq (3 * t + 1) t
    rw [show 3 * t + 2 - t = 2 * t + 2 by omega] at s1
    linarith
  have h3 : (2 * t + 1) * Nat.choose (3 * t + 1) t = (3 * t + 1) * Nat.choose (3 * t) t := by
    have s1 := Nat.choose_succ_right_eq (3 * t + 1) t
    have s2 := Nat.add_one_mul_choose_eq (3 * t) t
    rw [show 3 * t + 1 - t = 2 * t + 1 by omega] at s1
    linarith
  have hmul : 2 * (t + 1) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1) =
      3 * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by
    have heq : (t + 1) * (2 * t + 2) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1) =
        (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by
      calc
        (t + 1) * (2 * t + 2) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1)
            = (2 * t + 2) * (2 * t + 1) * ((t + 1) * Nat.choose (3 * t + 3) (t + 1)) := by ring
        _ = (2 * t + 2) * (2 * t + 1) * ((3 * t + 3) * Nat.choose (3 * t + 2) t) := by rw [h1]
        _ = (3 * t + 3) * (2 * t + 1) * ((2 * t + 2) * Nat.choose (3 * t + 2) t) := by ring
        _ = (3 * t + 3) * (2 * t + 1) * ((3 * t + 2) * Nat.choose (3 * t + 1) t) := by rw [h2]
        _ = (3 * t + 3) * (3 * t + 2) * ((2 * t + 1) * Nat.choose (3 * t + 1) t) := by ring
        _ = (3 * t + 3) * (3 * t + 2) * ((3 * t + 1) * Nat.choose (3 * t) t) := by rw [h3]
        _ = (3 * t + 3) * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := by ring
    have heq2 : (t + 1) * (2 * (t + 1) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1)) =
        (t + 1) * (3 * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq2
  have hineq : 6 * (2 * (t + 1) * (2 * t + 1)) ≤ 3 * (3 * t + 2) * (3 * t + 1) := by
    nlinarith
  have hmul2 : 2 * (t + 1) * (2 * t + 1) * (6 * Nat.choose (3 * t) t) ≤
      2 * (t + 1) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1) := by
    calc
      2 * (t + 1) * (2 * t + 1) * (6 * Nat.choose (3 * t) t)
          = 6 * (2 * (t + 1) * (2 * t + 1)) * Nat.choose (3 * t) t := by ring
      _ ≤ 3 * (3 * t + 2) * (3 * t + 1) * Nat.choose (3 * t) t := Nat.mul_le_mul_right _ hineq
      _ = 2 * (t + 1) * (2 * t + 1) * Nat.choose (3 * t + 3) (t + 1) := hmul.symm
  exact Nat.le_of_mul_le_mul_left hmul2 (by positivity)

private lemma pow6_le_three_choose (t : ℕ) (ht : 4 ≤ t) :
    6 ^ t ≤ 3 * Nat.choose (3 * t) t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    calc
      6 ^ (t + 1) = 6 * 6 ^ t := by rw [pow_succ, Nat.mul_comm]
      _ ≤ 6 * (3 * Nat.choose (3 * t) t) := Nat.mul_le_mul_left _ ih
      _ = 3 * (6 * Nat.choose (3 * t) t) := by ring
      _ ≤ 3 * Nat.choose (3 * (t + 1)) (t + 1) := Nat.mul_le_mul_left _ (choose_3t_step t ht)

private lemma choose_unimodal {q a b : ℕ} (ha : a ≤ b) (hb : 2 * b ≤ q) :
    Nat.choose q a ≤ Nat.choose q b := by
  induction b, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    have ih' := ih (by omega)
    have hstep : Nat.choose q b ≤ Nat.choose q (b + 1) := by
      have h := Nat.choose_succ_right_eq q b
      have hle : b + 1 ≤ q - b := by omega
      have hm : (b + 1) * Nat.choose q (b + 1) = (q - b) * Nat.choose q b := by linarith
      have hm2 : (b + 1) * Nat.choose q b ≤ (b + 1) * Nat.choose q (b + 1) := by
        calc
          (b + 1) * Nat.choose q b ≤ (q - b) * Nat.choose q b := Nat.mul_le_mul_right _ hle
          _ = (b + 1) * Nat.choose q (b + 1) := hm.symm
      exact Nat.le_of_mul_le_mul_left hm2 (by omega)
    exact ih'.trans hstep

private lemma choose_bal_lower {q k : ℕ} (hq : 128 ≤ q) (hk1 : q ≤ 3 * k) (hk2 : q ≤ 3 * (q - k)) :
    6 ^ (q / 3) ≤ 3 * Nat.choose q k := by
  let t := q / 3
  have ht : 4 ≤ t := by dsimp [t]; omega
  have h3t : 3 * t ≤ q := by dsimp [t]; omega
  have htk : t ≤ k := by dsimp [t]; omega
  have htqk : t ≤ q - k := by dsimp [t]; omega
  have h1 : 6 ^ t ≤ 3 * Nat.choose (3 * t) t := pow6_le_three_choose t ht
  have h2 : Nat.choose (3 * t) t ≤ Nat.choose q t := Nat.choose_le_choose t h3t
  have h3 : Nat.choose q t ≤ Nat.choose q k := by
    by_cases hhalf : 2 * k ≤ q
    · exact choose_unimodal htk hhalf
    · rw [← Nat.choose_symm (by omega : k ≤ q)]
      exact choose_unimodal htqk (by omega)
  have h23 : Nat.choose (3 * t) t ≤ Nat.choose q k := h2.trans h3
  exact h1.trans (Nat.mul_le_mul_left 3 h23)

private def restrictPerm {q : ℕ} (T : Finset (Fin q)) (σ : Equiv.Perm (Fin q))
    (h : ∀ i : Fin q, σ i ∈ T ↔ i ∈ T) : Equiv.Perm ↥T where
  toFun x := ⟨σ x.1, (h x.1).mpr x.2⟩
  invFun x := ⟨σ.symm x.1, by
    have := (h (σ.symm x.1)).mp (by simp)
    exact this⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

private lemma perm_pull_card_le {q : ℕ} (S T : Finset (Fin q)) (hcard : S.card = T.card) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
      Finset.univ.filter (fun i : Fin q => π i ∈ S) = T)).card ≤
      Nat.factorial S.card * Nat.factorial (q - S.card) := by
  classical
  let M := Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
    Finset.univ.filter (fun i : Fin q => π i ∈ S) = T)
  by_cases hne : M.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hπ₀' : ∀ i : Fin q, π₀ i ∈ S ↔ i ∈ T := by
      intro i
      have h := Finset.ext_iff.mp (Finset.mem_filter.mp hπ₀).2 i
      simpa using h
    let P := Equiv.Perm ↥T × Equiv.Perm ↥(Finset.univ \ T)
    have hPcard : Fintype.card P = Nat.factorial S.card * Nat.factorial (q - S.card) := by
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcard]
    change M.card ≤ _
    rw [← hPcard, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn (fun π =>
      let σ := π₀⁻¹ * π
      if h : ∀ i : Fin q, σ i ∈ T ↔ i ∈ T then
        (restrictPerm T σ h,
         restrictPerm (Finset.univ \ T) σ (fun i => by simp [Finset.mem_sdiff, h i]))
      else (1, 1))
    · intro _ _; exact Finset.mem_univ _
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1 : ∀ i : Fin q, (π₀⁻¹ * π₁) i ∈ T ↔ i ∈ T := by
        intro i
        have h := Finset.ext_iff.mp (Finset.mem_filter.mp hπ₁).2 i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [Equiv.Perm.mul_apply, ← hπ₀', Equiv.Perm.inv_def, Equiv.apply_symm_apply, h]
      have h2 : ∀ i : Fin q, (π₀⁻¹ * π₂) i ∈ T ↔ i ∈ T := by
        intro i
        have h := Finset.ext_iff.mp (Finset.mem_filter.mp hπ₂).2 i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        rw [Equiv.Perm.mul_apply, ← hπ₀', Equiv.Perm.inv_def, Equiv.apply_symm_apply, h]
      dsimp only at heq
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at heq
      have hσ : π₀⁻¹ * π₁ = π₀⁻¹ * π₂ := by
        ext i
        by_cases hi : i ∈ T
        · have h := congrArg (fun (p : P) => (p.1 ⟨i, hi⟩).1.val) heq; simpa [restrictPerm, Equiv.Perm.mul_apply] using h
        · have hi' : i ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          have h := congrArg (fun (p : P) => (p.2 ⟨i, hi'⟩).1.val) heq; simpa [restrictPerm, Equiv.Perm.mul_apply] using h
      exact mul_left_cancel hσ
  · change M.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma arith_96_le_8000_pow (u : ℕ) (hu : 1 ≤ u) :
    96 * (32 * u + 31) ≤ 8000 ^ u := by
  induction u, hu using Nat.le_induction with
  | base => norm_num
  | succ u hu ih =>
    have h1 : 96 * (32 * (u + 1) + 31) ≤ 8000 * (96 * (32 * u + 31)) := by omega
    calc
      96 * (32 * (u + 1) + 31) ≤ 8000 * (96 * (32 * u + 31)) := h1
      _ ≤ 8000 * 8000 ^ u := Nat.mul_le_mul_left _ ih
      _ = 8000 ^ (u + 1) := by rw [pow_succ, Nat.mul_comm]

private lemma const_1024_31 : 1024 ^ 31 ≤ 8 * 961 ^ 31 := by norm_num
private lemma const_8000_1024 : 8000 * 1024 ^ 32 ≤ 31 ^ 62 * 6 ^ 10 := by norm_num

private lemma arith_expander_count (q k : ℕ) (hq : 128 ≤ q) (hk1 : q ≤ 3 * k) (hk2 : q ≤ 3 * (q - k))
    (badCard : ℕ) (hbad : 31 ^ (q - q / 32) * badCard ≤ 2 * 32 ^ q) :
    q * badCard ^ 2 < Nat.choose q k := by
  have hcho := choose_bal_lower hq hk1 hk2
  let u := q / 32
  let rem := q % 32
  have hu : 4 ≤ u := by dsimp [u]; omega
  have hrem : rem ≤ 31 := Nat.le_of_lt_succ (Nat.mod_lt q (by omega))
  have hq_eq : q = 32 * u + rem := by dsimp [u, rem]; omega
  have hqr : q - q / 32 = 31 * u + rem := by dsimp [u, rem]; omega
  have ht : 10 * u ≤ q / 3 := by dsimp [u]; omega
  have h1024_rem : 1024 ^ rem ≤ 8 * 961 ^ rem := by
    have h1 : 1024 ^ rem * 961 ^ (31 - rem) ≤ 1024 ^ 31 := by
      calc
        1024 ^ rem * 961 ^ (31 - rem) ≤ 1024 ^ rem * 1024 ^ (31 - rem) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 1024 ^ (rem + (31 - rem)) := (pow_add 1024 _ _).symm
        _ = 1024 ^ 31 := by rw [show rem + (31 - rem) = 31 by omega]
    have h2 : 1024 ^ rem * 961 ^ (31 - rem) ≤ (8 * 961 ^ rem) * 961 ^ (31 - rem) := by
      calc
        1024 ^ rem * 961 ^ (31 - rem) ≤ 1024 ^ 31 := h1
        _ ≤ 8 * 961 ^ 31 := const_1024_31
        _ = 8 * 961 ^ (rem + (31 - rem)) := by rw [show rem + (31 - rem) = 31 by omega]
        _ = (8 * 961 ^ rem) * 961 ^ (31 - rem) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have h961 : 961 ^ rem = 31 ^ (2 * rem) := by
    rw [show 961 = 31 ^ 2 by norm_num, ← pow_mul]
  have hmain : 12 * q * 1024 ^ q < 31 ^ (2 * (q - q / 32)) * 6 ^ (q / 3) := by
    have hb : 8000 ^ u * (1024 ^ 32) ^ u ≤ (31 ^ 62 * 6 ^ 10) ^ u := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left const_8000_1024 u
    have h96 : 12 * q * 8 < 8000 ^ u := by
      have ha' := arith_96_le_8000_pow (u - 1) (by omega)
      have hq1 : 12 * q * 8 ≤ 96 * (32 * u + 31) := by
        rw [hq_eq]; nlinarith
      have hstep : 96 * (32 * u + 31) < 8000 ^ u := by
        calc
          96 * (32 * u + 31) < 8000 * (96 * (32 * (u - 1) + 31)) := by omega
          _ ≤ 8000 * 8000 ^ (u - 1) := Nat.mul_le_mul_left _ ha'
          _ = 8000 ^ 1 * 8000 ^ (u - 1) := by simp
          _ = 8000 ^ (1 + (u - 1)) := (pow_add 8000 _ _).symm
          _ = 8000 ^ u := by rw [show 1 + (u - 1) = u by omega]
      exact lt_of_le_of_lt hq1 hstep
    calc
      12 * q * 1024 ^ q = 12 * q * (1024 ^ (32 * u) * 1024 ^ rem) := by rw [hq_eq, pow_add]
      _ ≤ 12 * q * ((1024 ^ 32) ^ u * (8 * 961 ^ rem)) := by
        rw [pow_mul]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1024_rem)
      _ = (12 * q * 8) * ((1024 ^ 32) ^ u * 31 ^ (2 * rem)) := by rw [h961]; ring
      _ < 8000 ^ u * ((1024 ^ 32) ^ u * 31 ^ (2 * rem)) := by
        exact Nat.mul_lt_mul_of_pos_right h96 (by positivity)
      _ = (8000 ^ u * (1024 ^ 32) ^ u) * 31 ^ (2 * rem) := by ring
      _ ≤ (31 ^ 62 * 6 ^ 10) ^ u * 31 ^ (2 * rem) := Nat.mul_le_mul_right _ hb
      _ = 31 ^ (62 * u + 2 * rem) * 6 ^ (10 * u) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
      _ ≤ 31 ^ (2 * (q - q / 32)) * 6 ^ (q / 3) := by
        rw [hqr, show 2 * (31 * u + rem) = 62 * u + 2 * rem by ring]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ht)
  have hleft : 3 * 31 ^ (2 * (q - q / 32)) * (q * badCard ^ 2) ≤ 12 * q * 1024 ^ q := by
    calc
      3 * 31 ^ (2 * (q - q / 32)) * (q * badCard ^ 2)
          = 3 * q * (31 ^ (q - q / 32) * badCard) ^ 2 := by rw [pow_mul']; ring
      _ ≤ 3 * q * (2 * 32 ^ q) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbad 2)
      _ = 12 * q * 1024 ^ q := by
        rw [mul_pow]
        have : (32 ^ q) ^ 2 = 1024 ^ q := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, show (32 ^ 2 : ℕ) = 1024 by norm_num]
        rw [this]; ring
  have hright : 31 ^ (2 * (q - q / 32)) * 6 ^ (q / 3) ≤
      3 * 31 ^ (2 * (q - q / 32)) * Nat.choose q k := by
    calc
      31 ^ (2 * (q - q / 32)) * 6 ^ (q / 3)
          ≤ 31 ^ (2 * (q - q / 32)) * (3 * Nat.choose q k) := Nat.mul_le_mul_left _ hcho
      _ = 3 * 31 ^ (2 * (q - q / 32)) * Nat.choose q k := by ring
  have hcomb := lt_of_le_of_lt hleft (lt_of_lt_of_le hmain hright)
  exact Nat.lt_of_mul_lt_mul_left hcomb

lemma exists_cut_expander (q : ℕ) (hq : 64 ≤ q) :
    ∃ π : Equiv.Perm (Fin q),
      ∀ S : Finset (Fin q), q ≤ 3 * S.card → q ≤ 3 * (q - S.card) →
        q / 32 < cutPerm q 1 S + cutPerm q π S := by
  classical
  by_cases hsmall : q < 128
  · refine ⟨1, fun S h1 h2 => ?_⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hnu : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega)
    have hc := two_le_cut_one (by omega) hne hnu
    omega
  · have hq128 : 128 ≤ q := by omega
    let r := q / 32
    let Bal := (Finset.univ : Finset (Finset (Fin q))).filter
      (fun S => q ≤ 3 * S.card ∧ q ≤ 3 * (q - S.card))
    let BadSet := (Finset.univ : Finset (Finset (Fin q))).filter (fun T => cutPerm q 1 T ≤ r)
    have hbadBound := badCut_card_bound q r (by omega) (by dsimp [r]; omega)
    let Fail := Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
      ∃ S ∈ Bal, cutPerm q 1 S + cutPerm q π S ≤ r)
    have hFail_sub : Fail ⊆ (Bal.filter (fun S => S ∈ BadSet)).biUnion (fun S =>
        (BadSet.filter (fun T => T.card = S.card)).biUnion (fun T =>
          Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
            Finset.univ.filter (fun i : Fin q => π i ∈ S) = T))) := by
      intro π hπ
      obtain ⟨S, hS, hcut⟩ := (Finset.mem_filter.mp hπ).2
      have hS1 : S ∈ BadSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      let T := Finset.univ.filter (fun i : Fin q => π i ∈ S)
      have hT1 : T ∈ BadSet := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← cutPerm_pull]
        omega
      have hTcard : T.card = S.card := by
        apply Finset.card_bij (fun i _ => π i)
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i _ j _ h; exact π.injective h
        · intro y hy; exact ⟨π.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩, by simp⟩
      exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨hS, hS1⟩,
        Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT1, hTcard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hFail_card : Fail.card < Nat.factorial q := by
      let BalK := (Finset.range (q + 1)).filter (fun k => q ≤ 3 * k ∧ q ≤ 3 * (q - k))
      have hperK : ∀ k ∈ BalK,
          (Bal.filter (fun S => S.card = k ∧ S ∈ BadSet)).card ≤ BadSet.card := by
        intro k _; exact Finset.card_le_card (fun S hS => (Finset.mem_filter.mp hS).2.2)
      have hsplit : (Bal.filter (fun S => S ∈ BadSet)) =
          BalK.biUnion (fun k => Bal.filter (fun S => S.card = k ∧ S ∈ BadSet)) := by
        ext S
        simp only [BalK, Bal, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨S.card, ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S), h1, h2⟩,
            ⟨h1, h2⟩, rfl, h3⟩
        · rintro ⟨k, ⟨_, h1, h2⟩, _, rfl, h3⟩
          exact ⟨⟨h1, h2⟩, h3⟩
      have hterm : ∀ S ∈ Bal.filter (fun S => S ∈ BadSet),
          ((BadSet.filter (fun T => T.card = S.card)).biUnion (fun T =>
            Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
              Finset.univ.filter (fun i : Fin q => π i ∈ S) = T))).card ≤
            BadSet.card * (Nat.factorial S.card * Nat.factorial (q - S.card)) := by
        intro S _
        refine Finset.card_biUnion_le.trans ?_
        calc
          ∑ T ∈ BadSet.filter (fun T => T.card = S.card),
              (Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
                Finset.univ.filter (fun i : Fin q => π i ∈ S) = T)).card
              ≤ ∑ _ ∈ BadSet.filter (fun T => T.card = S.card),
                  (Nat.factorial S.card * Nat.factorial (q - S.card)) := by
                apply Finset.sum_le_sum
                intro T hT
                exact perm_pull_card_le S T (Finset.mem_filter.mp hT).2.symm
          _ ≤ BadSet.card * (Nat.factorial S.card * Nat.factorial (q - S.card)) := by
                rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      have hsum_le : Fail.card ≤ ∑ k ∈ BalK,
          BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k)) := by
        calc
          Fail.card ≤ ((Bal.filter (fun S => S ∈ BadSet)).biUnion (fun S =>
              (BadSet.filter (fun T => T.card = S.card)).biUnion (fun T =>
                Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
                  Finset.univ.filter (fun i : Fin q => π i ∈ S) = T)))).card :=
            Finset.card_le_card hFail_sub
          _ ≤ ∑ S ∈ Bal.filter (fun S => S ∈ BadSet),
              ((BadSet.filter (fun T => T.card = S.card)).biUnion (fun T =>
                Finset.univ.filter (fun π : Equiv.Perm (Fin q) =>
                  Finset.univ.filter (fun i : Fin q => π i ∈ S) = T))).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ S ∈ Bal.filter (fun S => S ∈ BadSet),
              BadSet.card * (Nat.factorial S.card * Nat.factorial (q - S.card)) :=
            Finset.sum_le_sum hterm
          _ = ∑ k ∈ BalK, ∑ S ∈ Bal.filter (fun S => S.card = k ∧ S ∈ BadSet),
              BadSet.card * (Nat.factorial S.card * Nat.factorial (q - S.card)) := by
            rw [hsplit, Finset.sum_biUnion]
            intro i _ j _ hij
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro S hi hj
            exact hij ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
          _ ≤ ∑ k ∈ BalK, BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k)) := by
            apply Finset.sum_le_sum
            intro k hk
            calc
              ∑ S ∈ Bal.filter (fun S => S.card = k ∧ S ∈ BadSet),
                  BadSet.card * (Nat.factorial S.card * Nat.factorial (q - S.card))
                  = ∑ _ ∈ Bal.filter (fun S => S.card = k ∧ S ∈ BadSet),
                      BadSet.card * (Nat.factorial k * Nat.factorial (q - k)) := by
                    apply Finset.sum_congr rfl
                    intro S hS; rw [(Finset.mem_filter.mp hS).2.1]
              _ = (Bal.filter (fun S => S.card = k ∧ S ∈ BadSet)).card *
                    (BadSet.card * (Nat.factorial k * Nat.factorial (q - k))) := by
                    rw [Finset.sum_const, smul_eq_mul]
              _ ≤ BadSet.card * (BadSet.card * (Nat.factorial k * Nat.factorial (q - k))) :=
                    Nat.mul_le_mul_right _ (hperK k hk)
              _ = BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k)) := by ring
      have hBalK_card : BalK.card ≤ q := by
        have hsub : BalK ⊆ Finset.range q := by
          intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hlt_all : ∀ k ∈ BalK, q * (BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k))) <
          Nat.factorial q := by
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        have hlt := arith_expander_count q k hq128 hk'.1 hk'.2 BadSet.card hbadBound
        have hmul := Nat.mul_lt_mul_of_pos_right hlt
          (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (q - k)))
        have hqfac : Nat.choose q k * (Nat.factorial k * Nat.factorial (q - k)) = Nat.factorial q := by
          rw [← Nat.mul_assoc]
          exact Nat.choose_mul_factorial_mul_factorial (by omega)
        rw [hqfac] at hmul
        simpa [Nat.mul_assoc] using hmul
      by_cases hBalK_ne : BalK.Nonempty
      · have hsum_lt : q * (∑ k ∈ BalK, BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k))) <
            BalK.card * Nat.factorial q := by
          rw [Finset.mul_sum]
          have := Finset.sum_lt_sum_of_nonempty hBalK_ne hlt_all
          simpa [Finset.sum_const, smul_eq_mul] using this
        have : q * Fail.card < q * Nat.factorial q := by
          calc
            q * Fail.card ≤ q * ∑ k ∈ BalK, BadSet.card ^ 2 * (Nat.factorial k * Nat.factorial (q - k)) :=
              Nat.mul_le_mul_left _ hsum_le
            _ < BalK.card * Nat.factorial q := hsum_lt
            _ ≤ q * Nat.factorial q := Nat.mul_le_mul_right _ hBalK_card
        exact Nat.lt_of_mul_lt_mul_left this
      · rw [Finset.not_nonempty_iff_eq_empty.mp hBalK_ne, Finset.sum_empty] at hsum_le
        have : Fail.card = 0 := by omega
        rw [this]
        exact Nat.factorial_pos q
    have hnot : (Finset.univ \ Fail : Finset (Equiv.Perm (Fin q))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      omega
    obtain ⟨π, hπ⟩ := hnot
    refine ⟨π, fun S h1 h2 => ?_⟩
    have hπ' : π ∉ Fail := (Finset.mem_sdiff.mp hπ).2
    by_contra hle
    exact hπ' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by omega⟩)

section GraphGadgets

abbrev Lane := Fin 4

def laneA : Lane → Lane := ![0, 3, 2, 1]
def laneB : Lane → Lane := ![1, 0, 3, 2]
def laneJ : Lane → Lane := ![2, 3, 0, 1]

def selectLane (pick : Bool) (perm : Lane → Lane) (p : Lane) : Lane :=
  if pick then perm p else p

def blockLane (x y : Bool) (p : Lane) : Lane :=
  selectLane y laneB (selectLane x laneA (selectLane y laneB (selectLane x laneA p)))

lemma blockLane_eq : ∀ x y p, blockLane x y p = selectLane (x && y) laneJ p := by decide

lemma laneJ_inv : ∀ p, laneJ (laneJ p) = p := by decide
lemma laneA_inj : Function.Injective laneA := by decide
lemma laneB_inj : Function.Injective laneB := by decide

def shiftLane (count : ℕ) (p : Lane) : Lane := if count % 2 = 0 then p else laneJ p

lemma shiftLane_add (m n : ℕ) (p : Lane) : shiftLane m (shiftLane n p) = shiftLane (m + n) p := by
  unfold shiftLane
  split <;> split <;> split <;> first | omega | rfl | exact laneJ_inv p

lemma shiftLane_inv (n : ℕ) (p : Lane) : shiftLane n (shiftLane n p) = p := by
  unfold shiftLane
  split <;> simp [laneJ_inv]

lemma shiftLane_inj (n : ℕ) : Function.Injective (shiftLane n) :=
  Function.LeftInverse.injective (g := shiftLane n) (shiftLane_inv n)

lemma selectLane_eq_shift (pick : Bool) (p : Lane) :
    selectLane pick laneJ p = shiftLane pick.toNat p := by
  cases pick <;> rfl

abbrev Config (q : ℕ) := Fin q → Fin 4 → Bool

def edgePairX {q : ℕ} (π : Equiv.Perm (Fin q)) (k : Fin (2 * q)) : Fin q × Fin 4 :=
  if h : k.val < q then (⟨k.val, h⟩, 0) else (π ⟨k.val - q, by omega⟩, 2)

def edgePairY {q : ℕ} (π : Equiv.Perm (Fin q)) (k : Fin (2 * q)) : Fin q × Fin 4 :=
  if h : k.val < q then (finRotate q ⟨k.val, h⟩, 1)
  else (π (finRotate q ⟨k.val - q, by omega⟩), 3)

def layerOwner {q : ℕ} (π : Equiv.Perm (Fin q)) (t : Fin (8 * q)) : Fin q × Fin 4 :=
  let k : Fin (2 * q) := ⟨t.val / 4, by have := t.isLt; omega⟩
  if t.val % 2 = 0 then edgePairX π k else edgePairY π k

def witnessLayer {q : ℕ} (π : Equiv.Perm (Fin q)) (name : Fin q) (slot : Fin 4) :
    Fin (8 * q) :=
  match slot with
  | 0 => ⟨4 * name.val, by have := name.isLt; omega⟩
  | 1 => ⟨4 * ((finRotate q).symm name).val + 1, by have := ((finRotate q).symm name).isLt; omega⟩
  | 2 => ⟨4 * (q + (π.symm name).val), by have := (π.symm name).isLt; omega⟩
  | 3 => ⟨4 * (q + ((finRotate q).symm (π.symm name)).val) + 1,
          by have := ((finRotate q).symm (π.symm name)).isLt; omega⟩

lemma layerOwner_witness {q : ℕ} (π : Equiv.Perm (Fin q))
    (name : Fin q) (slot : Fin 4) :
    layerOwner π (witnessLayer π name slot) = (name, slot) := by
  fin_cases slot <;> dsimp [witnessLayer, layerOwner, edgePairX, edgePairY] <;> split_ifs <;> try omega
  · simp only [Nat.mul_div_right _ (by omega : 0 < 4), Fin.eta]
  · have hd : (4 * ((finRotate q).symm name).val + 1) / 4 = ((finRotate q).symm name).val := by omega
    simp only [hd, Fin.eta, Equiv.apply_symm_apply]
  · have hd : (4 * (q + (π.symm name).val)) / 4 = q + (π.symm name).val := by omega
    simp only [hd, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
  · have hd : (4 * (q + ((finRotate q).symm (π.symm name)).val) + 1) / 4 =
        q + ((finRotate q).symm (π.symm name)).val := by omega
    simp only [hd, Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]

lemma witnessLayer_mod2 {q : ℕ} (π : Equiv.Perm (Fin q))
    (name : Fin q) (slot : Fin 4) :
    (witnessLayer π name slot).val % 2 = if slot.val % 2 = 0 then 0 else 1 := by
  fin_cases slot <;> dsimp [witnessLayer] <;> omega

def switchStep {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (t : Fin (8 * q)) (p : Lane) : Lane :=
  let o := layerOwner π t
  selectLane (z o.1 o.2) (if t.val % 2 = 0 then laneA else laneB) p

lemma switchStep_inj {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (t : Fin (8 * q)) : Function.Injective (switchStep π z t) := by
  unfold switchStep selectLane
  dsimp only
  split_ifs <;> first | exact laneA_inj | exact laneB_inj | exact Function.injective_id

def travel {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) :
    ℕ → Lane → Lane
  | 0, p => p
  | t + 1, p =>
    if h : t < 8 * q then switchStep π z ⟨t, h⟩ (travel π z t p)
    else travel π z t p

lemma travel_inj {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) (t : ℕ) :
    Function.Injective (travel π z t) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    intro u v h
    dsimp [travel] at h
    split_ifs at h
    · exact ih (switchStep_inj π z _ h)
    · exact ih h

lemma travel_bij {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) (t : ℕ) :
    Function.Bijective (travel π z t) :=
  Finite.injective_iff_bijective.mp (travel_inj π z t)

def totalCount {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) : ℕ :=
  ∑ k : Fin (2 * q),
    (z (edgePairX π k).1 (edgePairX π k).2 &&
     z (edgePairY π k).1 (edgePairY π k).2).toNat

lemma travel_four {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (k : ℕ) (hk : k < 2 * q) (p : Lane) :
    travel π z (4 * (k + 1)) p =
      blockLane (z (edgePairX π ⟨k, hk⟩).1 (edgePairX π ⟨k, hk⟩).2)
                (z (edgePairY π ⟨k, hk⟩).1 (edgePairY π ⟨k, hk⟩).2)
                (travel π z (4 * k) p) := by
  have h0 : 4 * k < 8 * q := by omega
  have h1 : 4 * k + 1 < 8 * q := by omega
  have h2 : 4 * k + 2 < 8 * q := by omega
  have h3 : 4 * k + 3 < 8 * q := by omega
  have d0 : (4 * k) / 4 = k := by omega
  have d1 : (4 * k + 1) / 4 = k := by omega
  have d2 : (4 * k + 2) / 4 = k := by omega
  have d3 : (4 * k + 3) / 4 = k := by omega
  have m0 : (4 * k) % 2 = 0 := by omega
  have m1 : (4 * k + 1) % 2 ≠ 0 := by omega
  have m2 : (4 * k + 2) % 2 = 0 := by omega
  have m3 : (4 * k + 3) % 2 ≠ 0 := by omega
  rw [Nat.mul_add, Nat.mul_one]
  dsimp only [travel]
  rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h0)]
  dsimp only [switchStep, layerOwner]
  simp only [m0, m1, m2, m3, d0, d1, d2, d3, ite_true, ite_false]
  rfl

lemma travel_blocks {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (m : ℕ) (hm : m ≤ 2 * q) (p : Lane) :
    travel π z (4 * m) p =
      shiftLane (∑ k : Fin (2 * q), if k.val < m then
        (z (edgePairX π k).1 (edgePairX π k).2 &&
         z (edgePairY π k).1 (edgePairY π k).2).toNat else 0) p := by
  induction m with
  | zero =>
    simp [travel, shiftLane]
  | succ m ih =>
    have hm' : m < 2 * q := by omega
    rw [travel_four π z m hm', blockLane_eq, selectLane_eq_shift, ih (by omega), shiftLane_add]
    congr 1
    have hsplit : ∀ k : Fin (2 * q),
        (if k.val < m + 1 then (z (edgePairX π k).1 (edgePairX π k).2 &&
          z (edgePairY π k).1 (edgePairY π k).2).toNat else 0) =
        (if k.val < m then (z (edgePairX π k).1 (edgePairX π k).2 &&
          z (edgePairY π k).1 (edgePairY π k).2).toNat else 0) +
        (if k = ⟨m, hm'⟩ then (z (edgePairX π k).1 (edgePairX π k).2 &&
          z (edgePairY π k).1 (edgePairY π k).2).toNat else 0) := by
      intro k
      by_cases hkm : k.val < m
      · have hne : k ≠ ⟨m, hm'⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        simp [hkm, hne, show k.val < m + 1 by omega]
      · by_cases heq : k.val = m
        · have hk : k = ⟨m, hm'⟩ := Fin.ext heq
          simp [hk]
        · have hne : k ≠ ⟨m, hm'⟩ := fun h => heq (congrArg Fin.val h)
          simp [hkm, hne, show ¬ k.val < m + 1 by omega]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

lemma travel_all {q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) (p : Lane) :
    travel π z (8 * q) p = shiftLane (totalCount π z) p := by
  rw [show 8 * q = 4 * (2 * q) by ring, travel_blocks π z (2 * q) le_rfl]
  congr 1
  unfold totalCount
  apply Finset.sum_congr rfl
  intro k _
  simp [k.isLt]

end GraphGadgets

section VenuePaths

def edgeRel {V : Type*} (D : Finset (V × V)) (u v : V ⊕ V) : Prop :=
  ∃ e ∈ D, u = .inl e.1 ∧ v = .inr e.2

abbrev Connected {V : Type*} (D : Finset (V × V)) := Relation.EqvGen (edgeRel D)

def GoodPath {V : Type*} (D : Finset (V × V)) (s t : V) : Prop :=
  ∃ (c p : Fin 3) (l r : V → Fin 3), c ≠ p ∧ l s ≠ p ∧ r t ≠ p ∧
    (∀ i, l i ≠ c ∧ r i ≠ c) ∧ ∀ e ∈ D, l e.1 ≠ r e.2

private lemma opposite_col : ∀ (c p u v : Fin 3), c ≠ p → u ≠ c → v ≠ c →
    u ≠ v → (u = p ↔ v ≠ p) := by decide

lemma goodPath_iff {V : Type*} (D : Finset (V × V)) (s t : V) :
    GoodPath D s t ↔ ¬ Connected D (.inl s) (.inr t) := by
  classical
  constructor
  · rintro ⟨c, p, l, r, hcp, hs, ht, hc, hd⟩ h
    let phase : V ⊕ V → Prop := Sum.elim (fun u => l u = p) (fun v => r v ≠ p)
    have preserves {u v} (hv : Connected D u v) : phase u ↔ phase v := by
      induction hv with
      | rel u v e =>
        obtain ⟨⟨i, j⟩, he, rfl, rfl⟩ := e
        exact opposite_col c p (l i) (r j) hcp (hc i).1 (hc j).2 (hd _ he)
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    exact hs ((preserves h).mpr ht)
  · intro disconnected
    let reach := Connected D (.inl s)
    let l : V → Fin 3 := fun u => if reach (.inl u) then 2 else 1
    let r : V → Fin 3 := fun v => if reach (.inr v) then 1 else 2
    have here : reach (.inl s) := .refl _
    refine ⟨0, 1, l, r, by decide, by simp [l, here], by simp [r, reach, disconnected], ?_, ?_⟩
    · intro u
      constructor <;> simp [l, r] <;> split <;> decide
    · rintro ⟨i, j⟩ he
      have link : Connected D (.inl i) (.inr j) := .rel _ _ ⟨(i, j), he, rfl, rfl⟩
      have hiff : reach (.inl i) ↔ reach (.inr j) :=
        ⟨fun h => .trans _ _ _ h link, fun h => .trans _ _ _ h (.symm _ _ link)⟩
      unfold l r
      by_cases h : reach (.inl i) <;> simp_all

def Along {V : Type*} (u v : V ⊕ V) (e : V × V) : Prop :=
  (u = .inl e.1 ∧ v = .inr e.2) ∨ (u = .inr e.2 ∧ v = .inl e.1)

abbrev Dlen (q : ℕ) := 16 * q + 1
abbrev PathLength (D Q : ℕ) := 3 * D + 4 + 2 * Q
abbrev Venue (D Q : ℕ) :=
  (Lane × Fin (D + 1)) ⊕ (Fin (2 * Q + 1) ⊕ (Unit ⊕ Fin (2 * D + 3 + 2 * Q + 1)))

def capSeg {D Q : ℕ} (i : Fin (2 * Q + 1)) : Venue D Q := .inr (.inl i)
def capJoin {D Q : ℕ} : Venue D Q := .inr (.inr (.inl ()))
def tailSeg {D Q : ℕ} (i : Fin (2 * D + 3 + 2 * Q + 1)) : Venue D Q := .inr (.inr (.inr i))
def startPort {D Q : ℕ} (j : Fin 2) : Venue D Q :=
  if j = 0 then .inl (0, 0) else .inl (2, 0)
def endPort {D Q : ℕ} (j : Fin 2) : Venue D Q :=
  if j = 0 then tailSeg (Fin.last (2 * D + 3 + 2 * Q)) else .inl (3, Fin.last D)

def venuePosition {D Q : ℕ} (v : Venue D Q) : Fin 2 × ℕ :=
  match v with
  | .inl (p, r) => if p = 0 then (0, r.val) else if p = 1 then (0, 2 * D + 2 + 2 * Q - r.val)
      else if p = 2 then (1, r.val) else (0, 2 * D + 4 + 2 * Q + r.val)
  | .inr (.inl i) => (0, D + 1 + i.val)
  | .inr (.inr (.inl _)) => (0, 2 * D + 3 + 2 * Q)
  | .inr (.inr (.inr i)) => (1, D + 1 + i.val)

def venueWeave (D Q : ℕ) (z : Fin 2 × Fin (PathLength D Q + 1)) : Venue D Q :=
  let t := z.2.val
  if z.1 = 0 then
    if h : t ≤ D then .inl (0, ⟨t, by omega⟩)
    else if h : t ≤ D + 1 + 2 * Q then capSeg ⟨t - D - 1, by omega⟩
    else if h : t ≤ 2 * D + 2 + 2 * Q then .inl (1, ⟨2 * D + 2 + 2 * Q - t, by omega⟩)
    else if t = 2 * D + 3 + 2 * Q then capJoin
    else .inl (3, ⟨t - (2 * D + 4 + 2 * Q), by have ht := z.2.isLt; dsimp [t, PathLength] at *; omega⟩)
  else if h : t ≤ D then .inl (2, ⟨t, by omega⟩)
  else tailSeg ⟨t - D - 1, by have ht := z.2.isLt; dsimp [t, PathLength] at *; omega⟩

lemma venuePosition_weave (D Q : ℕ) (z : Fin 2 × Fin (PathLength D Q + 1)) :
    venuePosition (venueWeave D Q z) = (z.1, z.2.val) := by
  rcases z with ⟨p, t⟩
  fin_cases p <;> simp only [venueWeave] <;> split_ifs <;>
    simp_all [venuePosition, capSeg, capJoin, tailSeg, Fin.isValue] <;> omega

lemma venueWeave_inj (D Q : ℕ) : Function.Injective (venueWeave D Q) := by
  intro z w he
  have h := congrArg venuePosition he
  rw [venuePosition_weave, venuePosition_weave] at h
  exact Prod.ext (congrArg (fun x : Fin 2 × ℕ => x.1) h) (Fin.ext (congrArg (fun x : Fin 2 × ℕ => x.2) h))

lemma venueWeave_bij (D Q : ℕ) : Function.Bijective (venueWeave D Q) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨venueWeave_inj D Q, ?_⟩
  simp [Venue, Lane, PathLength]
  omega

lemma venuePosition_inj (D Q : ℕ) : Function.Injective (@venuePosition D Q) := by
  intro v w he
  obtain ⟨z, rfl⟩ := (venueWeave_bij D Q).2 v
  obtain ⟨u, rfl⟩ := (venueWeave_bij D Q).2 w
  rw [venuePosition_weave, venuePosition_weave] at he
  have hz : z = u := Prod.ext (congrArg (fun x : Fin 2 × ℕ => x.1) he) (Fin.ext (congrArg (fun x : Fin 2 × ℕ => x.2) he))
  rw [hz]

lemma venuePosition_bounded {D Q : ℕ} (v : Venue D Q) :
    (venuePosition v).2 ≤ PathLength D Q := by
  obtain ⟨z, rfl⟩ := (venueWeave_bij D Q).2 v
  rw [venuePosition_weave]
  exact Nat.le_of_lt_succ z.2.isLt

lemma venueWeave_starts (D Q : ℕ) :
    venueWeave D Q (0, 0) = startPort 0 ∧ venueWeave D Q (1, 0) = startPort 1 := by
  simp [venueWeave, startPort]

lemma venueWeave_ends (D Q : ℕ) :
    venueWeave D Q (0, Fin.last (PathLength D Q)) = endPort 1 ∧
      venueWeave D Q (1, Fin.last (PathLength D Q)) = endPort 0 := by
  constructor <;> apply venuePosition_inj <;> rw [venuePosition_weave] <;>
    simp [venuePosition, endPort, tailSeg, PathLength] <;> omega

lemma venuePosition_rail_parity {D Q : ℕ} (p : Lane) (i : Fin (D + 1)) :
    (venuePosition (.inl (p, i) : Venue D Q)).2 % 2 = i.val % 2 := by
  have hi := i.isLt
  fin_cases p <;> simp [venuePosition] <;> omega

lemma venueWeave_parity {D Q : ℕ} (z : Fin 2 × Fin (PathLength D Q + 1)) :
    (venuePosition (venueWeave D Q z)).2 % 2 = z.2.val % 2 := by
  rw [venuePosition_weave]

def venueNumber {D Q : ℕ} (odd : PathLength D Q % 2 = 1) (v : Venue D Q) : Fin (PathLength D Q + 1) :=
  ⟨2 * ((venuePosition v).2 / 2) + (venuePosition v).1.val,
    by have hb := venuePosition_bounded v; have hp := (venuePosition v).1.isLt; omega⟩

lemma venueNumber_inj_shore {D Q : ℕ} (odd : PathLength D Q % 2 = 1) {u v : Venue D Q}
    (hpar : (venuePosition u).2 % 2 = (venuePosition v).2 % 2)
    (he : venueNumber odd u = venueNumber odd v) : u = v := by
  apply venuePosition_inj
  have hc := congrArg Fin.val he
  have h1 := (venuePosition u).1.isLt
  have h2 := (venuePosition v).1.isLt
  change 2 * ((venuePosition u).2 / 2) + (venuePosition u).1.val =
    2 * ((venuePosition v).2 / 2) + (venuePosition v).1.val at hc
  exact Prod.ext (Fin.ext (by omega)) (by omega)

def venueLabel {D Q : ℕ} (odd : PathLength D Q % 2 = 1)
    (L R : Equiv.Perm (Fin (PathLength D Q + 1))) (v : Venue D Q) :
    Fin (PathLength D Q + 1) ⊕ Fin (PathLength D Q + 1) :=
  if (venuePosition v).2 % 2 = 0 then .inl (L (venueNumber odd v)) else .inr (R (venueNumber odd v))

lemma venueLabel_inj {D Q : ℕ} (odd : PathLength D Q % 2 = 1)
    (L R : Equiv.Perm (Fin (PathLength D Q + 1))) :
    Function.Injective (venueLabel odd L R) := by
  intro u v he
  unfold venueLabel at he
  split at he <;> split at he
  · exact venueNumber_inj_shore odd (by omega) (L.injective (Sum.inl.inj he))
  · cases he
  · cases he
  · exact venueNumber_inj_shore odd (by omega) (R.injective (Sum.inr.inj he))

def venueMove {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) :
    Venue (Dlen q) Q → Venue (Dlen q) Q
  | .inl (p, r) => .inl (travel π z (r.val / 2) (shiftLane (totalCount π z) p), r)
  | .inr u => .inr u

lemma venueMove_inj {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) :
    Function.Injective (@venueMove q Q π z) := by
  rintro (⟨p, r⟩ | u) (⟨p', r'⟩ | u') he <;> simp only [venueMove] at he
  · obtain ⟨hp, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
    have h1 := shiftLane_inj (totalCount π z) ((travel_inj π z (r.val / 2)) hp)
    rw [h1]
  · cases he
  · cases he
  · rw [Sum.inr.inj he]

lemma venueMove_parity {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (v : Venue (Dlen q) Q) :
    (venuePosition (venueMove π z v)).2 % 2 = (venuePosition v).2 % 2 := by
  rcases v with ⟨p, r⟩ | u
  · simp [venueMove, venuePosition_rail_parity]
  · rfl

lemma venueMove_first {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) (p : Lane) :
    @venueMove q Q π z (.inl (p, 0)) = .inl (shiftLane (totalCount π z) p, 0) := by
  simp [venueMove, travel]

lemma venueMove_last {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) (p : Lane) :
    @venueMove q Q π z (.inl (p, Fin.last (Dlen q))) = .inl (p, Fin.last (Dlen q)) := by
  have half : Dlen q / 2 = 8 * q := by dsimp [Dlen]; omega
  simp only [venueMove, Fin.val_last, half, travel_all, shiftLane_inv]

def assignTwo {n : ℕ} (a b c d : Fin n) : Equiv.Perm (Fin n) :=
  let s1 := Equiv.swap a c
  let s2 := Equiv.swap (s1 b) d
  s1.trans s2

lemma assignTwo_apply {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    assignTwo a b c d a = c ∧ assignTwo a b c d b = d := by
  dsimp [assignTwo]
  have hs1a : Equiv.swap a c a = c := Equiv.swap_apply_left a c
  have hs1b : Equiv.swap a c b ≠ c := by
    intro h
    have := (Equiv.swap a c).injective (h.trans hs1a.symm)
    exact hab this.symm
  constructor
  · rw [hs1a, Equiv.swap_apply_of_ne_of_ne hs1b.symm hcd]
  · rw [Equiv.swap_apply_left]

abbrev VenueEdge (D Q : ℕ) := Venue D Q × Venue D Q

def orderedVenueEdge {D Q : ℕ} (u v : Venue D Q) : VenueEdge D Q :=
  if (venuePosition u).2 % 2 = 0 then (u, v) else (v, u)

lemma orderedVenueEdge_symm {D Q : ℕ} {u v : Venue D Q}
    (h : (venuePosition u).2 % 2 ≠ (venuePosition v).2 % 2) :
    orderedVenueEdge u v = orderedVenueEdge v u := by
  unfold orderedVenueEdge
  split_ifs with h1 h2 <;> first | rfl | omega

def labelEdge {D Q : ℕ} (odd : PathLength D Q % 2 = 1)
    (L R : Equiv.Perm (Fin (PathLength D Q + 1)))
    (e : VenueEdge D Q) : Fin (PathLength D Q + 1) × Fin (PathLength D Q + 1) :=
  (L (venueNumber odd e.1), R (venueNumber odd e.2))

def dynVenueEdge {q Q : ℕ} (t : Fin (8 * q)) (p' p : Lane) : VenueEdge (Dlen q) Q :=
  (.inl (p', ⟨2 * t.val + 2, by have := t.isLt; dsimp [Dlen]; omega⟩),
   .inl (p, ⟨2 * t.val + 1, by have := t.isLt; dsimp [Dlen]; omega⟩))

lemma dynVenueEdge_inj {q Q : ℕ} {t₁ t₂ : Fin (8 * q)} {p₁' p₂' p₁ p₂ : Lane}
    (h : @dynVenueEdge q Q t₁ p₁' p₁ = dynVenueEdge t₂ p₂' p₂) :
    t₁ = t₂ ∧ p₁' = p₂' ∧ p₁ = p₂ := by
  have h1 := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).1)
  have h2 := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj h).2)
  have ht : t₁ = t₂ := Fin.ext (by
    have := congrArg Fin.val h2.2
    dsimp at this; omega)
  exact ⟨ht, h1.1, h2.1⟩

def fixedVenueEdges (q Q : ℕ) : Finset (VenueEdge (Dlen q) Q) :=
  ((Finset.univ : Finset (Fin (8 * q + 1) × Lane)).image (fun tp =>
      orderedVenueEdge (.inl (tp.2, ⟨2 * tp.1.val, by have := tp.1.isLt; change 2 * tp.1.val < 16 * q + 1 + 1; omega⟩))
                       (.inl (tp.2, ⟨2 * tp.1.val + 1, by have := tp.1.isLt; change 2 * tp.1.val + 1 < 16 * q + 1 + 1; omega⟩)))) ∪
  ({orderedVenueEdge (.inl (0, Fin.last (Dlen q))) (capSeg 0),
    orderedVenueEdge (.inl (1, Fin.last (Dlen q))) (capSeg (Fin.last (2 * Q))),
    orderedVenueEdge (.inl (1, 0)) capJoin,
    orderedVenueEdge (.inl (3, 0)) capJoin,
    orderedVenueEdge (.inl (2, Fin.last (Dlen q))) (tailSeg 0)} : Finset (VenueEdge (Dlen q) Q)) ∪
  ((Finset.univ : Finset (Fin (2 * Q))).image (fun i =>
    orderedVenueEdge (capSeg i.castSucc) (capSeg i.succ))) ∪
  ((Finset.univ : Finset (Fin (2 * Dlen q + 3 + 2 * Q))).image (fun i =>
    orderedVenueEdge (tailSeg i.castSucc) (tailSeg i.succ)))

lemma dyn_not_mem_fixed {q Q : ℕ} (t : Fin (8 * q)) (p' p : Lane) :
    @dynVenueEdge q Q t p' p ∉ fixedVenueEdges q Q := by
  intro hmem
  simp only [fixedVenueEdges, Finset.mem_union] at hmem
  rcases hmem with ((h1 | h2) | h3) | h4
  · obtain ⟨⟨t', q'⟩, _, he⟩ := Finset.mem_image.mp h1
    have hpar : (venuePosition (.inl (q', (⟨2 * t'.val, by have := t'.isLt; change 2 * t'.val < 16 * q + 1 + 1; omega⟩ : Fin (Dlen q + 1))) : Venue (Dlen q) Q)).2 % 2 = 0 := by
      rw [venuePosition_rail_parity]; simp
    dsimp only [orderedVenueEdge] at he
    simp only [hpar, ite_true] at he
    have ha := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj he).1)).2
    have hb := congrArg Fin.val (Prod.mk.inj (Sum.inl.inj (Prod.mk.inj he).2)).2
    dsimp [dynVenueEdge] at ha hb
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    have hd : (Dlen q) % 2 = 1 := by dsimp [Dlen]; omega
    rcases h2 with he | he | he | he | he
    · have hp : (venuePosition (.inl (0, Fin.last (Dlen q)) : Venue (Dlen q) Q)).2 % 2 ≠ 0 := by
        rw [venuePosition_rail_parity]; simp [Fin.val_last, hd]
      dsimp only [orderedVenueEdge] at he; simp only [hp, ite_false] at he
      have := (Prod.mk.inj he).1; cases this
    · have hp : (venuePosition (.inl (1, Fin.last (Dlen q)) : Venue (Dlen q) Q)).2 % 2 ≠ 0 := by
        rw [venuePosition_rail_parity]; simp [Fin.val_last, hd]
      dsimp only [orderedVenueEdge] at he; simp only [hp, ite_false] at he
      have := (Prod.mk.inj he).1; cases this
    · have hp : (venuePosition (.inl (1, 0) : Venue (Dlen q) Q)).2 % 2 = 0 := by
        rw [venuePosition_rail_parity]; simp
      dsimp only [orderedVenueEdge] at he; simp only [hp, ite_true] at he
      have := (Prod.mk.inj he).2; cases this
    · have hp : (venuePosition (.inl (3, 0) : Venue (Dlen q) Q)).2 % 2 = 0 := by
        rw [venuePosition_rail_parity]; simp
      dsimp only [orderedVenueEdge] at he; simp only [hp, ite_true] at he
      have := (Prod.mk.inj he).2; cases this
    · have hp : (venuePosition (.inl (2, Fin.last (Dlen q)) : Venue (Dlen q) Q)).2 % 2 ≠ 0 := by
        rw [venuePosition_rail_parity]; simp [Fin.val_last, hd]
      dsimp only [orderedVenueEdge] at he; simp only [hp, ite_false] at he
      have := (Prod.mk.inj he).1; cases this
  · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h3
    dsimp only [orderedVenueEdge] at he
    split_ifs at he <;> cases (Prod.mk.inj he).1
  · obtain ⟨i, _, he⟩ := Finset.mem_image.mp h4
    dsimp only [orderedVenueEdge] at he
    split_ifs at he <;> cases (Prod.mk.inj he).1

def buildVenueEdges {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) :
    Finset (VenueEdge (Dlen q) Q) :=
  fixedVenueEdges q Q ∪
    Finset.univ.image (fun tp : Fin (8 * q) × Lane =>
      dynVenueEdge tp.1 (switchStep π z tp.1 tp.2) tp.2)

lemma buildVenueEdges_card_le {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q) :
    (buildVenueEdges (Q := Q) π z).card ≤ 2 * PathLength (Dlen q) Q := by
  unfold buildVenueEdges fixedVenueEdges
  have ha := Finset.card_image_le (s := (Finset.univ : Finset (Fin (8 * q + 1) × Lane)))
    (f := fun tp => @orderedVenueEdge (Dlen q) Q (.inl (tp.2, ⟨2 * tp.1.val, by have := tp.1.isLt; change 2 * tp.1.val < 16 * q + 1 + 1; omega⟩))
                       (.inl (tp.2, ⟨2 * tp.1.val + 1, by have := tp.1.isLt; change 2 * tp.1.val + 1 < 16 * q + 1 + 1; omega⟩)))
  have hb : ({orderedVenueEdge (.inl (0, Fin.last (Dlen q))) (capSeg 0),
    orderedVenueEdge (.inl (1, Fin.last (Dlen q))) (capSeg (Fin.last (2 * Q))),
    orderedVenueEdge (.inl (1, 0)) capJoin,
    orderedVenueEdge (.inl (3, 0)) capJoin,
    orderedVenueEdge (.inl (2, Fin.last (Dlen q))) (tailSeg 0)} : Finset (VenueEdge (Dlen q) Q)).card ≤ 5 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  have hc := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2 * Q))))
    (f := fun i => @orderedVenueEdge (Dlen q) Q (capSeg i.castSucc) (capSeg i.succ))
  have hd := Finset.card_image_le (s := (Finset.univ : Finset (Fin (2 * Dlen q + 3 + 2 * Q))))
    (f := fun i => @orderedVenueEdge (Dlen q) Q (tailSeg i.castSucc) (tailSeg i.succ))
  have he := Finset.card_image_le (s := (Finset.univ : Finset (Fin (8 * q) × Lane)))
    (f := fun tp => dynVenueEdge (Q := Q) tp.1 (switchStep π z tp.1 tp.2) tp.2)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at ha hc hd he

  have h1 := (Finset.card_union_le _ _).trans (Nat.add_le_add
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)) hc)) hd)) he)
  have hf : Dlen q = 16 * q + 1 := rfl
  change _ ≤ 2 * (3 * (16 * q + 1) + 4 + 2 * Q)
  omega

lemma venueWeave_adjacent {D Q : ℕ} (Rel : Venue D Q → Venue D Q → Prop)
    (sym : ∀ {u v}, Rel u v → Rel v u)
    (track : ∀ (p : Lane) (i : Fin D), Rel (.inl (p, i.castSucc)) (.inl (p, i.succ)))
    (cap0 : Rel (.inl (0, Fin.last D)) (capSeg 0))
    (capMid : ∀ i : Fin (2 * Q), Rel (capSeg i.castSucc) (capSeg i.succ))
    (cap1 : Rel (.inl (1, Fin.last D)) (capSeg (Fin.last (2 * Q))))
    (capA : Rel (.inl (1, 0)) capJoin)
    (capB : Rel (.inl (3, 0)) capJoin)
    (tail0 : Rel (.inl (2, Fin.last D)) (tailSeg 0))
    (tail : ∀ i : Fin (2 * D + 3 + 2 * Q), Rel (tailSeg i.castSucc) (tailSeg i.succ))
    (p : Fin 2) (i : Fin (PathLength D Q)) :
    Rel (venueWeave D Q (p, i.castSucc)) (venueWeave D Q (p, i.succ)) := by
  fin_cases p
  · by_cases h1 : i.val < D
    · convert track 0 ⟨i.val, h1⟩ using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition])
    by_cases h2 : i.val = D
    · convert cap0 using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, capSeg]; omega)
    by_cases h3 : i.val < D + 1 + 2 * Q
    · convert capMid ⟨i.val - D - 1, by omega⟩ using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, capSeg]; omega)
    by_cases h4 : i.val = D + 1 + 2 * Q
    · convert sym cap1 using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, capSeg]; omega)
    by_cases h5 : i.val < 2 * D + 2 + 2 * Q
    · convert sym (track 1 ⟨2 * D + 1 + 2 * Q - i.val, by omega⟩) using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition]; omega)
    by_cases h6 : i.val = 2 * D + 2 + 2 * Q
    · convert capA using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, capJoin]; omega)
    by_cases h7 : i.val = 2 * D + 3 + 2 * Q
    · convert sym capB using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, capJoin]; omega)
    convert track 3 ⟨i.val - (2 * D + 4 + 2 * Q), by have := i.isLt; dsimp [PathLength] at *; omega⟩ using 1 <;>
      (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition]; omega)
  · by_cases h1 : i.val < D
    · convert track 2 ⟨i.val, h1⟩ using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition])
    by_cases h2 : i.val = D
    · convert tail0 using 1 <;>
        (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, tailSeg]; omega)
    convert tail ⟨i.val - (D + 1), by have := i.isLt; dsimp [PathLength] at *; omega⟩ using 1 <;>
      (apply venuePosition_inj; rw [venuePosition_weave]; simp [venuePosition, tailSeg]; omega)

lemma moved_edge_mem {q Q : ℕ} (π : Equiv.Perm (Fin q)) (z : Config q)
    (p : Fin 2) (i : Fin (PathLength (Dlen q) Q)) :
    orderedVenueEdge (venueMove π z (venueWeave (Dlen q) Q (p, i.castSucc)))
                     (venueMove π z (venueWeave (Dlen q) Q (p, i.succ))) ∈
      buildVenueEdges (Q := Q) π z := by
  have hadj := venueWeave_adjacent (fun u v =>
      (venuePosition u).2 % 2 ≠ (venuePosition v).2 % 2 ∧
      orderedVenueEdge (venueMove π z u) (venueMove π z v) ∈ buildVenueEdges π z)
    (fun {u v} h => ⟨h.1.symm, (@orderedVenueEdge_symm (Dlen q) Q (venueMove π z u) (venueMove π z v) (by
      rw [venueMove_parity, venueMove_parity]; exact h.1)).symm ▸ h.2⟩)
    (fun p i => by
      refine ⟨by rw [venuePosition_rail_parity, venuePosition_rail_parity]; simp; omega, ?_⟩
      by_cases heven : i.val % 2 = 0
      · have ht : i.val / 2 < 8 * q + 1 := by have := i.isLt; dsimp [Dlen] at *; omega
        let t : Fin (8 * q + 1) := ⟨i.val / 2, ht⟩
        have hc : i.castSucc.val / 2 = t.val := by simp [t]
        have hs : i.succ.val / 2 = t.val := by simp [t]; omega
        let q' := travel π z t.val (shiftLane (totalCount π z) p)
        have htval : t.val = i.val / 2 := rfl
        have hm1 : venueMove π z (.inl (p, i.castSucc)) =
            (.inl (q', ⟨2 * t.val, by have := t.isLt; change 2 * t.val < 16 * q + 1 + 1; omega⟩) : Venue (Dlen q) Q) := by
          dsimp only [venueMove]; rw [hc]; exact congrArg Sum.inl (Prod.ext (show travel π z t.val (shiftLane (totalCount π z) p) = q' from rfl) (Fin.ext (by simp [htval]; omega)))
        have hm2 : venueMove π z (.inl (p, i.succ)) =
            (.inl (q', ⟨2 * t.val + 1, by have := t.isLt; change 2 * t.val + 1 < 16 * q + 1 + 1; omega⟩) : Venue (Dlen q) Q) := by
          dsimp only [venueMove]; rw [hs]; exact congrArg Sum.inl (Prod.ext (show travel π z t.val (shiftLane (totalCount π z) p) = q' from rfl) (Fin.ext (by simp [htval]; omega)))
        rw [hm1, hm2]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, q'), Finset.mem_univ _, rfl⟩))))
      · have ht : i.val / 2 < 8 * q := by have := i.isLt; dsimp [Dlen] at *; omega
        let t : Fin (8 * q) := ⟨i.val / 2, ht⟩
        have hc : i.castSucc.val / 2 = t.val := by simp [t]
        have hs : i.succ.val / 2 = t.val + 1 := by simp [t]; omega
        let q' := travel π z t.val (shiftLane (totalCount π z) p)
        have hstep : travel π z (t.val + 1) (shiftLane (totalCount π z) p) =
            switchStep π z t q' := by
          simp [travel, ht, q', t]
        have htval : t.val = i.val / 2 := rfl
        have hm1 : venueMove π z (.inl (p, i.castSucc)) =
            (.inl (q', ⟨2 * t.val + 1, by have := t.isLt; change 2 * t.val + 1 < 16 * q + 1 + 1; omega⟩) : Venue (Dlen q) Q) := by
          dsimp only [venueMove]; rw [hc]; exact congrArg Sum.inl (Prod.ext (show travel π z t.val (shiftLane (totalCount π z) p) = q' from rfl) (Fin.ext (by simp [htval]; omega)))
        have hm2 : venueMove π z (.inl (p, i.succ)) =
            (.inl (switchStep π z t q', ⟨2 * t.val + 2, by have := t.isLt; change 2 * t.val + 2 < 16 * q + 1 + 1; omega⟩) : Venue (Dlen q) Q) := by
          dsimp only [venueMove]; rw [hs]; exact congrArg Sum.inl (Prod.ext (by simp [hstep]) (Fin.ext (by simp [htval]; omega)))
        have hpar : (venuePosition (.inl (q', (⟨2 * t.val + 1, by have := t.isLt; dsimp [Dlen]; omega⟩ : Fin (Dlen q + 1))) : Venue (Dlen q) Q)).2 % 2 ≠ 0 := by
          rw [venuePosition_rail_parity]; simp
        rw [hm1, hm2]
        dsimp only [orderedVenueEdge]
        simp only [hpar, ite_false]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(t, q'), Finset.mem_univ _, rfl⟩))
    (by
      have hd : (Dlen q) % 2 = 1 := by dsimp [Dlen]; omega
      refine ⟨?_, ?_⟩
      · rw [venuePosition_rail_parity]; simp [venuePosition, capSeg, Fin.val_last, hd]; omega
      · rw [venueMove_last]; change orderedVenueEdge (.inl (0, Fin.last (Dlen q))) (capSeg 0) ∈ _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (by simp)))))
    (fun i => by
      refine ⟨by simp [venuePosition, capSeg]; omega, ?_⟩
      change orderedVenueEdge (capSeg i.castSucc) (capSeg i.succ) ∈ _
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))))
    (by
      have hd : (Dlen q) % 2 = 1 := by dsimp [Dlen]; omega
      refine ⟨?_, ?_⟩
      · rw [venuePosition_rail_parity]; simp [venuePosition, capSeg, Fin.val_last, hd]; omega
      · rw [venueMove_last]; change orderedVenueEdge (.inl (1, Fin.last (Dlen q))) (capSeg (Fin.last (2 * Q))) ∈ _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (by simp)))))
    (by
      refine ⟨?_, ?_⟩
      · rw [venuePosition_rail_parity]; simp [venuePosition, capJoin]
      · have htot : shiftLane (totalCount π z) 1 = 1 ∨ shiftLane (totalCount π z) 1 = 3 := by
          unfold shiftLane; split_ifs <;> decide
        rw [venueMove_first]; change orderedVenueEdge _ capJoin ∈ _
        rcases htot with h | h <;> rw [h] <;>
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (by simp)))))
    (by
      refine ⟨?_, ?_⟩
      · rw [venuePosition_rail_parity]; simp [venuePosition, capJoin]
      · have htot : shiftLane (totalCount π z) 3 = 1 ∨ shiftLane (totalCount π z) 3 = 3 := by
          unfold shiftLane; split_ifs <;> decide
        rw [venueMove_first]; change orderedVenueEdge _ capJoin ∈ _
        rcases htot with h | h <;> rw [h] <;>
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (by simp)))))
    (by
      have hd : (Dlen q) % 2 = 1 := by dsimp [Dlen]; omega
      refine ⟨?_, ?_⟩
      · rw [venuePosition_rail_parity]; simp [venuePosition, tailSeg, Fin.val_last, hd]; omega
      · rw [venueMove_last]; change orderedVenueEdge (.inl (2, Fin.last (Dlen q))) (tailSeg 0) ∈ _
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (by simp)))))
    (fun i => by
      refine ⟨by simp [venuePosition, tailSeg]; omega, ?_⟩
      change orderedVenueEdge (tailSeg i.castSucc) (tailSeg i.succ) ∈ _
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    p i
  exact hadj.2

end VenuePaths

private structure Paths (V : Type*) (L : ℕ) where
  walk : Fin 2 × Fin (L + 1) → V ⊕ V
  unique : Function.Injective walk
  step : Fin 2 × Fin L → V × V
  joins : ∀ (p : Fin 2) (i : Fin L), Along (walk (p, i.castSucc)) (walk (p, i.succ)) (step (p, i))

section BuildGraph

private lemma paths_endpoints {V : Type*} {u v u' v' : V ⊕ V} {e : V × V}
    (h : Along u v e) (h' : Along u' v' e) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

private lemma paths_step_inj {V : Type*} {L : ℕ} (P : Paths V L) :
    Function.Injective P.step := by
  rintro ⟨p, i⟩ ⟨q, j⟩ h
  have h1 := P.joins p i
  rw [h] at h1
  rcases paths_endpoints h1 (P.joins q j) with ⟨l, r⟩ | ⟨l, r⟩
  · have eq := P.unique l
    simp only [Prod.mk.injEq] at eq
    exact Prod.ext eq.1 (Fin.ext (by simpa using congrArg Fin.val eq.2))
  · have one := congrArg (fun z : Fin 2 × Fin (L + 1) => z.2.val) (P.unique l)
    have two := congrArg (fun z : Fin 2 × Fin (L + 1) => z.2.val) (P.unique r)
    simp at one two
    omega

private lemma paths_card_edges {V : Type*} [DecidableEq V] {L : ℕ} (P : Paths V L) :
    (Finset.univ.image P.step).card = 2 * L := by
  classical
  rw [Finset.card_image_of_injective _ (paths_step_inj P), Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private lemma paths_connected_iff {V : Type*} [DecidableEq V] {L : ℕ} (P : Paths V L)
    (p q : Fin 2) (i j : Fin (L + 1)) :
    Connected (Finset.univ.image P.step) (P.walk (p, i)) (P.walk (q, j)) ↔ p = q := by
  classical
  let E := Finset.univ.image P.step
  have adj (r : Fin 2) (k : Fin L) :
      Connected E (P.walk (r, k.castSucc)) (P.walk (r, k.succ)) := by
    have hmem : P.step (r, k) ∈ E := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have link : Connected E (.inl (P.step (r, k)).1) (.inr (P.step (r, k)).2) :=
      .rel _ _ ⟨_, hmem, rfl, rfl⟩
    rcases P.joins r k with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · exact link
    · exact .symm _ _ link
  have from_zero (r : Fin 2) (idx : Fin (L + 1)) :
      Connected E (P.walk (r, 0)) (P.walk (r, idx)) := by
    induction idx using Fin.induction with
    | zero => exact .refl _
    | succ k ih => exact .trans _ _ _ ih (adj r k)
  constructor
  · intro h
    let onPath : V ⊕ V → Prop := fun u => ∃ z : Fin (L + 1), P.walk (p, z) = u
    have edge_preserves {v w} (hvw : edgeRel E v w) : onPath v ↔ onPath w := by
      obtain ⟨e, he, rfl, rfl⟩ := hvw
      obtain ⟨⟨r, k⟩, _, rfl⟩ := Finset.mem_image.mp he
      have eqPath (a b : Fin (L + 1)) : onPath (P.walk (r, a)) ↔ onPath (P.walk (r, b)) := by
        constructor <;> rintro ⟨z, hz⟩
        · have hpr : p = r := congrArg Prod.fst (P.unique hz)
          exact ⟨b, by rw [hpr]⟩
        · have hpr : p = r := congrArg Prod.fst (P.unique hz)
          exact ⟨a, by rw [hpr]⟩
      rcases P.joins r k with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [← ha, ← hb] <;> apply eqPath
    have stable {u v} (hc : Connected E u v) : onPath u ↔ onPath v := by
      induction hc with
      | rel _ _ he => exact edge_preserves he
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
    obtain ⟨z, hz⟩ := (stable h).mp ⟨i, rfl⟩
    exact congrArg Prod.fst (P.unique hz)
  · rintro rfl
    exact .trans _ _ _ (.symm _ _ (from_zero p i)) (from_zero p j)

private lemma paths_good_endpoints {V : Type*} [DecidableEq V] {L : ℕ} (P : Paths V L)
    (s t : V) (p q : Fin 2) (i j : Fin (L + 1))
    (hs : P.walk (p, i) = .inl s) (ht : P.walk (q, j) = .inr t) :
    GoodPath (Finset.univ.image P.step) s t ↔ p ≠ q := by
  rw [goodPath_iff, ← hs, ← ht, paths_connected_iff]

def buildLabel {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (v : Venue (Dlen q) Q) :
    Fin (2 * m + 2) ⊕ Fin (2 * m + 2) :=
  let n := 2 * m + 2
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let num : Fin n := ⟨(venueNumber odd v).val, by have := (venueNumber odd v).isLt; omega⟩
  if (venuePosition v).2 % 2 = 0 then .inl (L num) else .inr (R num)

def buildEdge {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (e : VenueEdge (Dlen q) Q) :
    Fin (2 * m + 2) × Fin (2 * m + 2) :=
  let n := 2 * m + 2
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let num1 : Fin n := ⟨(venueNumber odd e.1).val, by have := (venueNumber odd e.1).isLt; omega⟩
  let num2 : Fin n := ⟨(venueNumber odd e.2).val, by have := (venueNumber odd e.2).isLt; omega⟩
  (L num1, R num2)

lemma buildLabel_inj {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) :
    Function.Injective (buildLabel Q hLen L R) := by
  intro u v he
  unfold buildLabel at he
  dsimp only at he
  split at he <;> split at he
  · have hL := L.injective (Sum.inl.inj he)
    have hnum : venueNumber (by omega) u = venueNumber (by omega) v := by
      apply Fin.ext; simpa using congrArg Fin.val hL
    exact venueNumber_inj_shore _ (by omega) hnum
  · cases he
  · cases he
  · have hR := R.injective (Sum.inr.inj he)
    have hnum : venueNumber (by omega) u = venueNumber (by omega) v := by
      apply Fin.ext; simpa using congrArg Fin.val hR
    exact venueNumber_inj_shore _ (by omega) hnum

lemma buildEdge_inj_even_odd {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) {e₁ e₂ : VenueEdge (Dlen q) Q}
    (hp1 : (venuePosition e₁.1).2 % 2 = 0 ∧ (venuePosition e₁.2).2 % 2 ≠ 0)
    (hp2 : (venuePosition e₂.1).2 % 2 = 0 ∧ (venuePosition e₂.2).2 % 2 ≠ 0)
    (he : buildEdge Q hLen L R e₁ = buildEdge Q hLen L R e₂) :
    e₁ = e₂ := by
  unfold buildEdge at he
  dsimp only at he
  have h1 := L.injective (Prod.mk.inj he).1
  have h2 := R.injective (Prod.mk.inj he).2
  have hn1 : venueNumber (by omega) e₁.1 = venueNumber (by omega) e₂.1 := by
    apply Fin.ext; simpa using congrArg Fin.val h1
  have hn2 : venueNumber (by omega) e₁.2 = venueNumber (by omega) e₂.2 := by
    apply Fin.ext; simpa using congrArg Fin.val h2
  have he1 := venueNumber_inj_shore _ (by omega) hn1
  have he2 := venueNumber_inj_shore _ (by omega) hn2
  exact Prod.ext he1 he2

lemma fixedVenueEdges_parity {q Q : ℕ} {e : VenueEdge (Dlen q) Q}
    (he : e ∈ fixedVenueEdges q Q) :
    (venuePosition e.1).2 % 2 = 0 ∧ (venuePosition e.2).2 % 2 ≠ 0 := by
  have check_ord : ∀ u v : Venue (Dlen q) Q,
      (venuePosition u).2 % 2 ≠ (venuePosition v).2 % 2 →
      (venuePosition (orderedVenueEdge u v).1).2 % 2 = 0 ∧
      (venuePosition (orderedVenueEdge u v).2).2 % 2 ≠ 0 := by
    intro u v hne
    unfold orderedVenueEdge
    split_ifs with h
    · exact ⟨h, fun hw => hne (h.trans hw.symm)⟩
    · refine ⟨?_, h⟩
      rcases Nat.mod_two_eq_zero_or_one (venuePosition u).2 with hu | hu <;>
        rcases Nat.mod_two_eq_zero_or_one (venuePosition v).2 with hv | hv <;> omega
  simp only [fixedVenueEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at he
  have hd : Dlen q % 2 = 1 := by dsimp [Dlen]; omega
  rcases he with ((⟨⟨t, p⟩, rfl⟩ | h2) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · apply check_ord
    rw [venuePosition_rail_parity, venuePosition_rail_parity]; simp
  · rcases h2 with rfl | rfl | rfl | rfl | rfl
    · apply check_ord; rw [venuePosition_rail_parity]; simp [venuePosition, capSeg, Fin.val_last, hd]; omega
    · apply check_ord; rw [venuePosition_rail_parity]; simp [venuePosition, capSeg, Fin.val_last, hd]; omega
    · apply check_ord; rw [venuePosition_rail_parity]; simp [venuePosition, capJoin]
    · apply check_ord; rw [venuePosition_rail_parity]; simp [venuePosition, capJoin]
    · apply check_ord; rw [venuePosition_rail_parity]; simp [venuePosition, tailSeg, Fin.val_last, hd]; omega
  · apply check_ord; simp [venuePosition, capSeg]; omega
  · apply check_ord; simp [venuePosition, tailSeg]; omega

lemma dynVenueEdge_parity {q Q : ℕ} (t : Fin (8 * q)) (p' p : Lane) :
    (venuePosition (@dynVenueEdge q Q t p' p).1).2 % 2 = 0 ∧
    (venuePosition (@dynVenueEdge q Q t p' p).2).2 % 2 ≠ 0 := by
  dsimp [dynVenueEdge]
  rw [venuePosition_rail_parity, venuePosition_rail_parity]
  simp

lemma buildGraph_realize {m q : ℕ} (π : Equiv.Perm (Fin q))
    (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (s l t r : Fin (2 * m + 2))
    (L R : Equiv.Perm (Fin (2 * m + 2)))
    (hs : buildLabel Q hLen L R (startPort 0) = .inl s)
    (hl : buildLabel Q hLen L R (startPort 1) = .inl l)
    (ht : buildLabel Q hLen L R (endPort 0) = .inr t)
    (hr : buildLabel Q hLen L R (endPort 1) = .inr r)
    (z : Config q) :
    let len := 2 * m + 1
    let D := (buildVenueEdges (Q := Q) π z).image (buildEdge Q hLen L R)
    D.card = 2 * len ∧
    (∃ f : (Fin 2 × Fin (len + 1)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)),
      f (0, 0) = .inl s ∧ f (1, 0) = .inl l ∧
      ((f (0, Fin.last len) = .inr t ∧ f (1, Fin.last len) = .inr r) ∨
       (f (0, Fin.last len) = .inr r ∧ f (1, Fin.last len) = .inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j, i.castSucc) = .inl e.1 ∧ f (j, i.succ) = .inr e.2) ∨
        (f (j, i.castSucc) = .inr e.2 ∧ f (j, i.succ) = .inl e.1)) ∧
    (GoodPath D s t ↔ totalCount π z % 2 = 0) := by
  classical
  dsimp only
  let len := 2 * m + 1
  let move := @venueMove q Q π z
  let lbl := buildLabel Q hLen L R
  let lab := buildEdge Q hLen L R
  let D := (buildVenueEdges (Q := Q) π z).image lab
  let castLen : Fin (len + 1) ≃ Fin (PathLength (Dlen q) Q + 1) := finCongr (by omega)
  let fBase : Fin 2 × Fin (len + 1) → Venue (Dlen q) Q :=
    fun p => move (venueWeave (Dlen q) Q (p.1, castLen p.2))
  have hfBase_inj : Function.Injective fBase := by
    intro a b hab
    have hab' := (venueWeave_inj (Dlen q) Q) ((venueMove_inj π z) hab)
    have h1 := congrArg (fun x : Fin 2 × Fin (PathLength (Dlen q) Q + 1) => x.1) hab'
    have h2 := congrArg (fun x : Fin 2 × Fin (PathLength (Dlen q) Q + 1) => x.2) hab'
    exact Prod.ext h1 (castLen.injective h2)
  have hpar (p : Fin 2 × Fin (len + 1)) : (venuePosition (fBase p)).2 % 2 = p.2.val % 2 := by
    change (venuePosition (move (venueWeave (Dlen q) Q (p.1, castLen p.2)))).2 % 2 = p.2.val % 2
    rw [venueMove_parity, venuePosition_weave]
    simp [castLen]
  let P : Paths (Fin (2 * m + 2)) len :=
    { walk := lbl ∘ fBase
      unique := (buildLabel_inj Q hLen L R).comp hfBase_inj
      step := fun p =>
        lab (orderedVenueEdge (fBase (p.1, p.2.castSucc)) (fBase (p.1, p.2.succ)))
      joins := by
        intro j i
        have h0 := hpar (j, i.castSucc)
        have h1 := hpar (j, i.succ)
        by_cases hi : i.val % 2 = 0
        · have hj : (i.val + 1) % 2 ≠ 0 := by omega
          simp [Along, lbl, lab, buildLabel, buildEdge, orderedVenueEdge, h0, h1, hi, hj]
        · have hj : (i.val + 1) % 2 = 0 := by omega
          simp [Along, lbl, lab, buildLabel, buildEdge, orderedVenueEdge, h0, h1, hi, hj] }
  have hP_sub : Finset.univ.image P.step ⊆ D := by
    intro e he
    obtain ⟨⟨j, i⟩, _, rfl⟩ := Finset.mem_image.mp he
    let i' : Fin (PathLength (Dlen q) Q) := ⟨i.val, by rw [hLen]; exact i.isLt⟩
    have hc : castLen i.castSucc = i'.castSucc := by ext; rfl
    have hsc : castLen i.succ = i'.succ := by ext; rfl
    have hm := moved_edge_mem (Q := Q) π z j i'
    refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
    simpa only [fBase, hc, hsc] using hm
  have hD_card : D.card ≤ 2 * len := by
    calc
      D.card ≤ (buildVenueEdges (Q := Q) π z).card := Finset.card_image_le
      _ ≤ 2 * PathLength (Dlen q) Q := buildVenueEdges_card_le π z
      _ = 2 * len := by rw [hLen]
  have hP_eq : Finset.univ.image P.step = D :=
    Finset.eq_of_subset_of_card_le hP_sub (by rw [paths_card_edges P]; exact hD_card)
  have hwalk_bij : Function.Bijective P.walk :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨P.unique, by simp [Fintype.card_sum, Fintype.card_prod, len]; omega⟩
  let W : (Fin 2 × Fin (len + 1)) ≃ (Fin (2 * m + 2) ⊕ Fin (2 * m + 2)) :=
    Equiv.ofBijective P.walk hwalk_bij
  have h0s : castLen 0 = 0 := by ext; rfl
  have hls : castLen (Fin.last len) = Fin.last (PathLength (Dlen q) Q) := by
    ext; simp [castLen, Fin.val_last, hLen]
  have hend0 : P.walk (0, Fin.last len) = .inr r := by
    change lbl (move (venueWeave (Dlen q) Q (0, castLen (Fin.last len)))) = .inr r
    rw [hls, (venueWeave_ends (Dlen q) Q).1]
    simpa [move, endPort, venueMove_last] using hr
  have hend1 : P.walk (1, Fin.last len) = .inr t := by
    change lbl (move (venueWeave (Dlen q) Q (1, castLen (Fin.last len)))) = .inr t
    rw [hls, (venueWeave_ends (Dlen q) Q).2, ← ht]
    rfl
  have hst0 : fBase (0, 0) = .inl (shiftLane (totalCount π z) 0, 0) := by
    change move (venueWeave (Dlen q) Q (0, castLen 0)) = _
    rw [h0s, (venueWeave_starts (Dlen q) Q).1]
    exact venueMove_first π z 0
  have hst1 : fBase (1, 0) = .inl (shiftLane (totalCount π z) 2, 0) := by
    change move (venueWeave (Dlen q) Q (1, castLen 0)) = _
    rw [h0s, (venueWeave_starts (Dlen q) Q).2]
    exact venueMove_first π z 2
  refine ⟨by change D.card = 2 * len; rw [← hP_eq]; exact paths_card_edges P, ?_, ?_⟩
  · by_cases he : totalCount π z % 2 = 0
    · have ha0 : P.walk (0, 0) = .inl s := by
        change lbl (fBase (0, 0)) = .inl s
        rw [hst0]; simp [shiftLane, he, ← hs, startPort]; rfl
      have ha1 : P.walk (1, 0) = .inl l := by
        change lbl (fBase (1, 0)) = .inl l
        rw [hst1]; simp [shiftLane, he, ← hl, startPort]; rfl
      exact ⟨W, ha0, ha1, Or.inr ⟨hend0, hend1⟩, fun j i =>
        ⟨P.step (j, i), by change P.step (j, i) ∈ D; rw [← hP_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), P.joins j i⟩⟩
    · have ha0 : P.walk (1, 0) = .inl s := by
        change lbl (fBase (1, 0)) = .inl s
        rw [hst1]; simp [shiftLane, he, laneJ, ← hs, startPort]; rfl
      have ha1 : P.walk (0, 0) = .inl l := by
        change lbl (fBase (0, 0)) = .inl l
        rw [hst0]; simp [shiftLane, he, laneJ, ← hl, startPort]; rfl
      let sw := Equiv.swap (0 : Fin 2) (1 : Fin 2)
      let W' := (Equiv.prodCongr sw (Equiv.refl _)).trans W
      refine ⟨W', ?_, ?_, Or.inl ⟨?_, ?_⟩, fun j i => ?_⟩
      · change P.walk (sw 0, 0) = .inl s; simpa [sw] using ha0
      · change P.walk (sw 1, 0) = .inl l; simpa [sw] using ha1
      · change P.walk (sw 0, Fin.last len) = .inr t; simpa [sw] using hend1
      · change P.walk (sw 1, Fin.last len) = .inr r; simpa [sw] using hend0
      · refine ⟨P.step (sw j, i), by change P.step (sw j, i) ∈ D; rw [← hP_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        change Along (P.walk (sw j, i.castSucc)) (P.walk (sw j, i.succ)) (P.step (sw j, i))
        exact P.joins (sw j) i
  · by_cases he : totalCount π z % 2 = 0
    · have ha0 : P.walk (0, 0) = .inl s := by
        change lbl (fBase (0, 0)) = .inl s
        rw [hst0]; simp [shiftLane, he, ← hs, startPort]; rfl
      change GoodPath D s t ↔ _
      rw [← hP_eq, paths_good_endpoints P s t 0 1 0 (Fin.last len) ha0 hend1]
      simp [he]
    · have ha0 : P.walk (1, 0) = .inl s := by
        change lbl (fBase (1, 0)) = .inl s
        rw [hst1]; simp [shiftLane, he, laneJ, ← hs, startPort]; rfl
      change GoodPath D s t ↔ _
      rw [← hP_eq, paths_good_endpoints P s t 1 1 0 (Fin.last len) ha0 hend1]
      simp [he]

end BuildGraph

section BankAndLinearity

def buildL {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (s l : Fin (2 * m + 2)) : Equiv.Perm (Fin (2 * m + 2)) :=
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let a0 : Fin (2 * m + 2) := ⟨(venueNumber odd (startPort 0)).val, by have := (venueNumber odd (startPort 0)).isLt; omega⟩
  let a1 : Fin (2 * m + 2) := ⟨(venueNumber odd (startPort 1)).val, by have := (venueNumber odd (startPort 1)).isLt; omega⟩
  assignTwo a0 a1 s l

def buildR {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (t r : Fin (2 * m + 2)) : Equiv.Perm (Fin (2 * m + 2)) :=
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let b0 : Fin (2 * m + 2) := ⟨(venueNumber odd (endPort 0)).val, by have := (venueNumber odd (endPort 0)).isLt; omega⟩
  let b1 : Fin (2 * m + 2) := ⟨(venueNumber odd (endPort 1)).val, by have := (venueNumber odd (endPort 1)).isLt; omega⟩
  assignTwo b0 b1 t r

lemma buildL_starts {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    {s l : Fin (2 * m + 2)} (hsl : s ≠ l) (R : Equiv.Perm (Fin (2 * m + 2))) :
    buildLabel Q hLen (buildL Q hLen s l) R (startPort 0) = .inl s ∧
    buildLabel Q hLen (buildL Q hLen s l) R (startPort 1) = .inl l := by
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let a0 : Fin (2 * m + 2) := ⟨(venueNumber odd (startPort 0)).val, by have := (venueNumber odd (startPort 0)).isLt; omega⟩
  let a1 : Fin (2 * m + 2) := ⟨(venueNumber odd (startPort 1)).val, by have := (venueNumber odd (startPort 1)).isLt; omega⟩
  have ha01 : a0 ≠ a1 := by
    intro h
    have hnum : venueNumber odd (startPort (D := Dlen q) (Q := Q) 0) = venueNumber odd (startPort 1) :=
      Fin.ext (by simpa [a0, a1] using congrArg Fin.val h)
    have hp0 : (venuePosition (startPort (D := Dlen q) (Q := Q) 0)).2 % 2 = 0 := by
      simp [startPort, venuePosition]
    have hp1 : (venuePosition (startPort (D := Dlen q) (Q := Q) 1)).2 % 2 = 0 := by
      simp [startPort, venuePosition]
    have heq := venueNumber_inj_shore odd (hp0.trans hp1.symm) hnum
    simp [startPort] at heq
  have hass := assignTwo_apply a0 a1 s l ha01 hsl
  have hp0 : (venuePosition (startPort (D := Dlen q) (Q := Q) 0)).2 % 2 = 0 := by
    simp [startPort, venuePosition]
  have hp1 : (venuePosition (startPort (D := Dlen q) (Q := Q) 1)).2 % 2 = 0 := by
    simp [startPort, venuePosition]
  constructor
  · dsimp only [buildLabel, buildL]
    simp only [hp0, ite_true]
    exact congrArg Sum.inl hass.1
  · dsimp only [buildLabel, buildL]
    simp only [hp1, ite_true]
    exact congrArg Sum.inl hass.2

lemma buildR_ends {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    {t r : Fin (2 * m + 2)} (htr : t ≠ r) (L : Equiv.Perm (Fin (2 * m + 2))) :
    buildLabel Q hLen L (buildR Q hLen t r) (endPort 0) = .inr t ∧
    buildLabel Q hLen L (buildR Q hLen t r) (endPort 1) = .inr r := by
  have odd : PathLength (Dlen q) Q % 2 = 1 := by omega
  let b0 : Fin (2 * m + 2) := ⟨(venueNumber odd (endPort 0)).val, by have := (venueNumber odd (endPort 0)).isLt; omega⟩
  let b1 : Fin (2 * m + 2) := ⟨(venueNumber odd (endPort 1)).val, by have := (venueNumber odd (endPort 1)).isLt; omega⟩
  have hd : Dlen q % 2 = 1 := by dsimp [Dlen]; omega
  have hp0 : (venuePosition (endPort (D := Dlen q) (Q := Q) 0)).2 % 2 = 1 := by
    simp [endPort, tailSeg, venuePosition, Fin.val_last]
    omega
  have hp1 : (venuePosition (endPort (D := Dlen q) (Q := Q) 1)).2 % 2 = 1 := by
    simp [endPort, venuePosition, Fin.val_last]
    omega
  have hp0' : (venuePosition (endPort (D := Dlen q) (Q := Q) 0)).2 % 2 ≠ 0 := by omega
  have hp1' : (venuePosition (endPort (D := Dlen q) (Q := Q) 1)).2 % 2 ≠ 0 := by omega
  have hb01 : b0 ≠ b1 := by
    intro h
    have hnum : venueNumber odd (endPort (D := Dlen q) (Q := Q) 0) = venueNumber odd (endPort 1) :=
      Fin.ext (by simpa [b0, b1] using congrArg Fin.val h)
    have hpar : (venuePosition (endPort (D := Dlen q) (Q := Q) 0)).2 % 2 =
        (venuePosition (endPort (D := Dlen q) (Q := Q) 1)).2 % 2 := hp0.trans hp1.symm
    have heq := venueNumber_inj_shore odd hpar hnum
    simp [endPort, tailSeg] at heq
  have hass := assignTwo_apply b0 b1 t r hb01 htr
  constructor
  · dsimp only [buildLabel, buildR]
    simp only [hp0', ite_false]
    exact congrArg Sum.inr hass.1
  · dsimp only [buildLabel, buildR]
    simp only [hp1', ite_false]
    exact congrArg Sum.inr hass.2

def dynEdge {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (t : Fin (8 * q)) (p' p : Lane) :
    Fin (2 * m + 2) × Fin (2 * m + 2) :=
  buildEdge Q hLen L R (dynVenueEdge t p' p)

lemma dynEdge_inj {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) {t₁ t₂ : Fin (8 * q)} {p₁' p₂' p₁ p₂ : Lane}
    (h : dynEdge Q hLen L R t₁ p₁' p₁ = dynEdge Q hLen L R t₂ p₂' p₂) :
    t₁ = t₂ ∧ p₁' = p₂' ∧ p₁ = p₂ :=
  dynVenueEdge_inj (buildEdge_inj_even_odd Q hLen L R (dynVenueEdge_parity t₁ p₁' p₁)
    (dynVenueEdge_parity t₂ p₂' p₂) h)

lemma dynEdge_not_mem_fixed {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (t : Fin (8 * q)) (p' p : Lane) :
    dynEdge Q hLen L R t p' p ∉ (fixedVenueEdges q Q).image (buildEdge Q hLen L R) := by
  intro h
  obtain ⟨e, he, heq⟩ := Finset.mem_image.mp h
  have h1 := buildEdge_inj_even_odd Q hLen L R (fixedVenueEdges_parity he)
    (dynVenueEdge_parity t p' p) heq
  exact dyn_not_mem_fixed t p' p (h1 ▸ he)

def graphOf {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (z : Config q) :
    Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
  (buildVenueEdges (Q := Q) π z).image (buildEdge Q hLen L R)

lemma dynEdge_mem_graphOf {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (z : Config q)
    (t : Fin (8 * q)) (p' p : Lane) :
    dynEdge Q hLen L R t p' p ∈ graphOf Q hLen L R π z ↔ p' = switchStep π z t p := by
  classical
  dsimp only [graphOf, buildVenueEdges]
  rw [Finset.image_union, Finset.mem_union]
  constructor
  · rintro (h | h)
    · exact False.elim (dynEdge_not_mem_fixed Q hLen L R t p' p h)
    · obtain ⟨e', he', he⟩ := Finset.mem_image.mp h
      obtain ⟨⟨t', q'⟩, _, rfl⟩ := Finset.mem_image.mp he'
      obtain ⟨rfl, hp', rfl⟩ := dynEdge_inj Q hLen L R he
      exact hp'.symm
  · intro hp
    right
    exact Finset.mem_image.mpr ⟨dynVenueEdge t p' p,
      Finset.mem_image.mpr ⟨(t, p), Finset.mem_univ _, by simp [hp]⟩, rfl⟩

def bankOf {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (e : Fin (2 * m + 2) × Fin (2 * m + 2)) : Fin q :=
  if h : ∃ (t : Fin (8 * q)) (p' p : Lane), e = dynEdge Q hLen L R t p' p then
    (layerOwner π (Classical.choose h)).1
  else
    ⟨(e.1.val * (2 * m + 2) + e.2.val) % q, Nat.mod_lt _ hq⟩

lemma bankOf_dynEdge {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (t : Fin (8 * q)) (p' p : Lane) :
    bankOf hq Q hLen L R π (dynEdge Q hLen L R t p' p) = (layerOwner π t).1 := by
  have hex : ∃ (t' : Fin (8 * q)) (p'' p''' : Lane),
      dynEdge Q hLen L R t p' p = dynEdge Q hLen L R t' p'' p''' := ⟨t, p', p, rfl⟩
  dsimp only [bankOf]
  simp only [hex, dite_true]
  obtain ⟨p'', p''', hp⟩ := Classical.choose_spec hex
  have ht := (dynEdge_inj Q hLen L R hp).1
  exact congrArg (fun x => (layerOwner π x).1) ht.symm

def witnessEdge {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (name : Fin q) (slot : Fin 4) : Fin (2 * m + 2) × Fin (2 * m + 2) :=
  let t := witnessLayer π name slot
  if slot.val % 2 = 0 then dynEdge Q hLen L R t 3 1 else dynEdge Q hLen L R t 1 0

lemma bankOf_witnessEdge {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (name : Fin q) (slot : Fin 4) :
    bankOf hq Q hLen L R π (witnessEdge Q hLen L R π name slot) = name := by
  dsimp only [witnessEdge]
  split_ifs
  · rw [bankOf_dynEdge, layerOwner_witness]
  · rw [bankOf_dynEdge, layerOwner_witness]

lemma witnessEdge_mem_graphOf {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (z : Config q)
    (name : Fin q) (slot : Fin 4) :
    witnessEdge Q hLen L R π name slot ∈ graphOf Q hLen L R π z ↔ z name slot = true := by
  dsimp only [witnessEdge]
  have hown := layerOwner_witness π name slot
  have hmod := witnessLayer_mod2 π name slot
  split_ifs with hs
  · rw [dynEdge_mem_graphOf]
    dsimp only [switchStep, selectLane]
    rw [hown]
    have hm : (witnessLayer π name slot).val % 2 = 0 := by simp [hmod, hs]
    simp only [hm, ite_true]
    cases z name slot <;> decide
  · rw [dynEdge_mem_graphOf]
    dsimp only [switchStep, selectLane]
    rw [hown]
    have hm : (witnessLayer π name slot).val % 2 ≠ 0 := by simp [hmod, hs]
    simp only [hm, ite_false]
    cases z name slot <;> decide

lemma graphOf_inj {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) :
    Function.Injective (graphOf Q hLen L R π) := by
  intro z₁ z₂ h
  ext name slot
  have hiff : witnessEdge Q hLen L R π name slot ∈ graphOf Q hLen L R π z₁ ↔
      witnessEdge Q hLen L R π name slot ∈ graphOf Q hLen L R π z₂ := by rw [h]
  rw [witnessEdge_mem_graphOf, witnessEdge_mem_graphOf] at hiff
  exact Bool.eq_iff_iff.mpr hiff

lemma graphOf_card {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) :
    (Finset.univ.image (graphOf Q hLen L R π)).card = 16 ^ q := by
  classical
  rw [Finset.card_image_of_injective _ (graphOf_inj Q hLen L R π), Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, pow_mul, show (2 ^ 4 : ℕ) = 16 by norm_num]

lemma bank_image_16 {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (name : Fin q) :
    ((Finset.univ.image (graphOf Q hLen L R π)).image
      (fun D => D.filter (fun e => bankOf hq Q hLen L R π e = name))).card = 16 := by
  classical
  let bank := bankOf hq Q hLen L R π
  let fixF := ((fixedVenueEdges q Q).image (buildEdge Q hLen L R)).filter (fun e => bank e = name)
  let layers := Finset.univ.filter (fun tp : Fin (8 * q) × Lane => (layerOwner π tp.1).1 = name)
  let slice := fun v : Fin 4 → Bool =>
    fixF ∪ layers.image (fun tp =>
      dynEdge Q hLen L R tp.1
        (selectLane (v (layerOwner π tp.1).2) (if tp.1.val % 2 = 0 then laneA else laneB) tp.2) tp.2)
  have hslice_eq : ∀ z : Config q,
      (graphOf Q hLen L R π z).filter (fun e => bank e = name) = slice (z name) := by
    intro z
    ext e
    simp only [slice, fixF, layers, graphOf, buildVenueEdges, Finset.image_union, Finset.mem_filter,
      Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hfix | ⟨e', ⟨⟨t, p⟩, rfl⟩, rfl⟩, hbank⟩
      · left; exact ⟨hfix, hbank⟩
      · right
        have hown : (layerOwner π t).1 = name := by
          dsimp only [bank] at hbank
          change bankOf hq Q hLen L R π (dynEdge Q hLen L R t _ p) = name at hbank
          rwa [bankOf_dynEdge] at hbank
        refine ⟨(t, p), hown, ?_⟩
        simp [dynEdge, switchStep, hown]
    · rintro (⟨hfix, hbank⟩ | ⟨⟨t, p⟩, hown, he⟩)
      · exact ⟨Or.inl hfix, hbank⟩
      · refine ⟨Or.inr ⟨dynVenueEdge t (switchStep π z t p) p, ⟨(t, p), rfl⟩, ?_⟩, ?_⟩
        · simpa [dynEdge, switchStep, hown] using he
        · rw [← he]; dsimp only [bank]; rw [bankOf_dynEdge, hown]
  have hslice_inj : Function.Injective slice := by
    intro v₁ v₂ h
    ext slot
    have hw_mem : ∀ v : Fin 4 → Bool, witnessEdge Q hLen L R π name slot ∈ slice v ↔ v slot = true := by
      intro v
      let z : Config q := fun b s => if b = name then v s else false
      have hzv : z name = v := by ext s; simp [z]
      rw [← hzv, ← hslice_eq z, Finset.mem_filter, witnessEdge_mem_graphOf]
      simp [bank, bankOf_witnessEdge, z]
    have hiff : witnessEdge Q hLen L R π name slot ∈ slice v₁ ↔
        witnessEdge Q hLen L R π name slot ∈ slice v₂ := by rw [h]
    rw [hw_mem, hw_mem] at hiff
    exact Bool.eq_iff_iff.mpr hiff
  have himg : (Finset.univ.image (graphOf Q hLen L R π)).image (fun D => D.filter (fun e => bank e = name)) =
      Finset.univ.image slice := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨D, ⟨z, rfl⟩, rfl⟩
      exact ⟨z name, (hslice_eq z).symm⟩
    · rintro ⟨v, rfl⟩
      let z : Config q := fun b s => if b = name then v s else false
      have hzv : z name = v := by ext s; simp [z]
      exact ⟨graphOf Q hLen L R π z, ⟨z, rfl⟩, by rw [hslice_eq, hzv]⟩
  rw [himg, Finset.card_image_of_injective _ hslice_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  decide

lemma bank_size_bound {m q : ℕ} (hq : 64 ≤ q) (hbig : 48 * q + 8 ≤ 2 * m + 2)
    (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (name : Fin q) :
    (2 * m + 2) * (2 * m + 2) ≤
      2 * q * (Finset.univ.filter (fun e : Fin (2 * m + 2) × Fin (2 * m + 2) =>
        bankOf (by omega) Q hLen L R π e = name)).card := by
  classical
  let n := 2 * m + 2
  let Dyn := Finset.univ.image (fun tpp : Fin (8 * q) × Lane × Lane =>
    dynEdge Q hLen L R tpp.1 tpp.2.1 tpp.2.2)
  have hDyn : Dyn.card ≤ 128 * q := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    omega
  let Mod := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun e => (e.1.val * n + e.2.val) % q = name.val)
  have hMod : (n * n) / q ≤ Mod.card := by
    let f : Fin ((n * n) / q) → Fin n × Fin n := fun k =>
      let x := k.val * q + name.val
      have hx : x < n * n := by
        have hk : k.val + 1 ≤ (n * n) / q := k.isLt
        have hname : name.val < q := name.isLt
        have hm1 : (k.val + 1) * q ≤ ((n * n) / q) * q := Nat.mul_le_mul_right q hk
        have hm2 : (k.val + 1) * q = k.val * q + q := by ring
        have hdiv : ((n * n) / q) * q ≤ n * n := Nat.div_mul_le_self _ _
        dsimp [x]
        omega
      (⟨x / n, (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).2 (by simpa [Nat.mul_comm] using hx)⟩,
       ⟨x % n, Nat.mod_lt _ (by omega)⟩)
    have hfinj : Function.Injective f := by
      intro k₁ k₂ h
      have h1 := congrArg (fun p : Fin n × Fin n => p.1.val) h
      have h2 := congrArg (fun p : Fin n × Fin n => p.2.val) h
      dsimp [f] at h1 h2
      have hx12 : k₁.val * q + name.val = k₂.val * q + name.val := by
        rw [← Nat.div_add_mod (k₁.val * q + name.val) n, ← Nat.div_add_mod (k₂.val * q + name.val) n,
          h1, h2]
      exact Fin.ext (by nlinarith [show 0 < q by omega])
    rw [← Fintype.card_fin ((n * n) / q), ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn f
    · intro k _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp [f]
      rw [Nat.div_add_mod']
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt name.isLt]
    · intro k₁ _ k₂ _ h; exact hfinj h
  have hsub : Mod \ Dyn ⊆ Finset.univ.filter (fun e : Fin n × Fin n =>
      bankOf (by omega) Q hLen L R π e = name) := by
    intro e he
    obtain ⟨hm, hnd⟩ := Finset.mem_sdiff.mp he
    have hnot : ¬ ∃ (t : Fin (8 * q)) (p' p : Lane), e = dynEdge Q hLen L R t p' p := by
      rintro ⟨t, p', p, rfl⟩
      exact hnd (Finset.mem_image.mpr ⟨(t, p', p), Finset.mem_univ _, rfl⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    dsimp only [bankOf]
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
    exact Fin.ext (Finset.mem_filter.mp hm).2
  have hcard : (n * n) / q - 128 * q ≤
      (Finset.univ.filter (fun e : Fin n × Fin n =>
        bankOf (by omega) Q hLen L R π e = name)).card := by
    have hs := Finset.card_le_card hsub
    have hadd := Finset.card_le_card_sdiff_add_card (s := Mod) (t := Dyn)
    omega
  have hdiv : n * n < q * ((n * n) / q + 1) := by
    have := Nat.lt_div_mul_add (a := n * n) (b := q) (by omega : 0 < q)
    linarith
  have hn_ge : 48 * q + 8 ≤ n := hbig
  have hn_sq : n * n ≥ 256 * q * q + 2 * q := by nlinarith
  have hcard' : (n * n) / q ≤ (Finset.univ.filter (fun e : Fin n × Fin n =>
        bankOf (by omega) Q hLen L R π e = name)).card + 128 * q := by omega
  change n * n ≤ _
  nlinarith

lemma graphOf_edge_affine {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (e : Fin (2 * m + 2) × Fin (2 * m + 2)) :
    ∃ (c₀ : ZMod 2) (coef : Fin q → Fin 4 → ZMod 2), ∀ z : Config q,
      (if e ∈ graphOf Q hLen L R π z then (1 : ZMod 2) else 0) =
        c₀ + ∑ b : Fin q, ∑ r : Fin 4, coef b r * (if z b r then (1 : ZMod 2) else 0) := by
  by_cases h : ∃ (t : Fin (8 * q)) (p' p : Lane), e = dynEdge Q hLen L R t p' p
  · obtain ⟨t, p', p, rfl⟩ := h
    let o := layerOwner π t
    let perm := if t.val % 2 = 0 then laneA else laneB
    let a0 : ZMod 2 := if p' = p then 1 else 0
    let a1 : ZMod 2 := if p' = perm p then 1 else 0
    refine ⟨a0, fun b r => if (b, r) = o then a1 - a0 else 0, fun z => ?_⟩
    simp only [dynEdge_mem_graphOf]
    have hsum : ∑ b : Fin q, ∑ r : Fin 4,
        (if (b, r) = o then a1 - a0 else 0) * (if z b r then (1 : ZMod 2) else 0) =
        (a1 - a0) * (if z o.1 o.2 then (1 : ZMod 2) else 0) := by
      have h1 : ∀ b : Fin q, ∑ r : Fin 4,
          (if (b, r) = o then a1 - a0 else 0) * (if z b r then (1 : ZMod 2) else 0) =
          if b = o.1 then (a1 - a0) * (if z o.1 o.2 then (1 : ZMod 2) else 0) else 0 := by
        intro b
        by_cases hb : b = o.1
        · subst hb
          have h2 : ∀ r : Fin 4,
              (if (o.1, r) = o then a1 - a0 else 0) * (if z o.1 r then (1 : ZMod 2) else 0) =
              if r = o.2 then (a1 - a0) * (if z o.1 o.2 then (1 : ZMod 2) else 0) else 0 := by
            intro r
            by_cases hr : r = o.2
            · subst hr; simp
            · simp [hr, show (o.1, r) ≠ o from fun h => hr (congrArg Prod.snd h)]
          simp_rw [h2]; simp
        · simp [hb, show ∀ r, (b, r) ≠ o from fun r h => hb (congrArg Prod.fst h)]
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    dsimp only [switchStep, selectLane]
    change (if p' = if z o.1 o.2 then perm p else p then (1 : ZMod 2) else 0) = _
    cases z o.1 o.2 <;> simp [a0, a1]
  · refine ⟨if e ∈ (fixedVenueEdges q Q).image (buildEdge Q hLen L R) then 1 else 0,
      fun _ _ => 0, fun z => ?_⟩
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    congr 1
    dsimp only [graphOf, buildVenueEdges]
    rw [Finset.image_union, Finset.mem_union]
    apply propext
    constructor
    · rintro (hf | hd)
      · exact hf
      · obtain ⟨e', he', he⟩ := Finset.mem_image.mp hd
        obtain ⟨⟨t, p⟩, _, rfl⟩ := Finset.mem_image.mp he'
        exact False.elim (h ⟨t, switchStep π z t p, p, he.symm⟩)
    · exact Or.inl

lemma graphOf_query_affine {m q : ℕ} (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q))
    (M : Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) :
    ∃ (c₀ : ZMod 2) (coef : Fin q → Fin 4 → ZMod 2), ∀ z : Config q,
      (if (M ∩ graphOf Q hLen L R π z).card % 2 = 1 then (1 : ZMod 2) else 0) =
        c₀ + ∑ b : Fin q, ∑ r : Fin 4, coef b r * (if z b r then (1 : ZMod 2) else 0) := by
  classical
  have hedge := fun e : Fin (2 * m + 2) × Fin (2 * m + 2) => graphOf_edge_affine Q hLen L R π e
  choose ce cfe hfe using hedge
  refine ⟨∑ e ∈ M, ce e, fun b r => ∑ e ∈ M, cfe e b r, fun z => ?_⟩
  have hcard : ((M ∩ graphOf Q hLen L R π z).card : ZMod 2) =
      if (M ∩ graphOf Q hLen L R π z).card % 2 = 1 then 1 else 0 := by
    rcases Nat.mod_two_eq_zero_or_one (M ∩ graphOf Q hLen L R π z).card with h0 | h1
    · simp only [show ¬ ((M ∩ graphOf Q hLen L R π z).card % 2 = 1) by omega, ite_false]
      rw [← Nat.div_add_mod (M ∩ graphOf Q hLen L R π z).card 2, h0]
      push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
    · simp only [h1, ite_true]
      rw [← Nat.div_add_mod (M ∩ graphOf Q hLen L R π z).card 2, h1]
      push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [← hcard]
  have hsum : ((M ∩ graphOf Q hLen L R π z).card : ZMod 2) =
      ∑ e ∈ M, (if e ∈ graphOf Q hLen L R π z then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_filter (p := fun e => e ∈ graphOf Q hLen L R π z) (f := fun _ => (1 : ZMod 2))]
    simp [Finset.filter_mem_eq_inter]
  rw [hsum]
  simp_rw [hfe]
  simp only [Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

end BankAndLinearity

section RankLowerBound

lemma gram_schmidt_basis {A : Type*} [Fintype A] (k : ℕ) (g : Fin k → A → ℝ) :
    ∃ e : Fin k → A → ℝ,
      (∀ i, (∑ a : A, e i a ^ 2 = 1) ∨ (∀ a, e i a = 0)) ∧
      (∀ i j, i ≠ j → ∑ a : A, e i a * e j a = 0) ∧
      (∀ j, ∃ c : Fin k → ℝ, ∀ a, g j a = ∑ i, c i * e i a) := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  | succ k ih =>
    obtain ⟨e₀, hnorm, horth, hspan⟩ := ih (fun j => g j.castSucc)
    let gLast := g (Fin.last k)
    let coeff : Fin k → ℝ := fun i => ∑ x : A, gLast x * e₀ i x
    let r : A → ℝ := fun a => gLast a - ∑ i : Fin k, coeff i * e₀ i a
    let nrm : ℝ := ∑ a : A, r a ^ 2
    let eLast : A → ℝ := fun a => if nrm = 0 then 0 else r a / Real.sqrt nrm
    let e : Fin (k + 1) → A → ℝ := Fin.snoc e₀ eLast
    have hr_orth : ∀ i : Fin k, ∑ a : A, r a * e₀ i a = 0 := by
      intro i
      dsimp [r]
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
      conv_lhs =>
        rhs
        rw [Finset.sum_comm]
      have hterm : ∀ j : Fin k, ∑ a : A, coeff j * (e₀ j a * e₀ i a) =
          if j = i then coeff i * (∑ a : A, e₀ i a ^ 2) else 0 := by
        intro j
        rw [← Finset.mul_sum]
        by_cases hji : j = i
        · subst hji; simp [sq]
        · simp [hji, horth j i hji]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rcases hnorm i with h1 | h0
      · rw [h1, mul_one]; dsimp [coeff]; ring
      · simp [h0]
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · by_cases hn : nrm = 0
        · right; intro a; simp [e, eLast, hn]
        · left
          have hpos : 0 < nrm := lt_of_le_of_ne
            (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hn)
          have hsq : (Real.sqrt nrm) ^ 2 = nrm := Real.sq_sqrt hpos.le
          have heq : ∀ a, e (Fin.last k) a ^ 2 = r a ^ 2 / nrm := by
            intro a
            simp only [e, Fin.snoc_last, eLast, hn, ite_false, div_pow, hsq]
          simp_rw [heq, ← Finset.sum_div]
          change nrm / nrm = 1
          exact div_self hn
      · simpa [e] using hnorm j
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro hij; exact False.elim (hij rfl)
      · intro _
        have h0 : ∀ a, e (Fin.last k) a * e j'.castSucc a =
            if nrm = 0 then 0 else (r a * e₀ j' a) / Real.sqrt nrm := by
          intro a
          by_cases hn : nrm = 0
          · simp [e, eLast, hn]
          · simp [e, eLast, hn, div_mul_eq_mul_div]
        simp_rw [h0]
        by_cases hn : nrm = 0
        · simp [hn]
        · simp only [hn, ite_false, ← Finset.sum_div, hr_orth j', zero_div]
      · intro _
        have h0 : ∀ a, e i'.castSucc a * e (Fin.last k) a =
            if nrm = 0 then 0 else (r a * e₀ i' a) / Real.sqrt nrm := by
          intro a
          by_cases hn : nrm = 0
          · simp [e, eLast, hn]
          · simp [e, eLast, hn, div_mul_eq_mul_div, mul_comm (e₀ i' a)]
        simp_rw [h0]
        by_cases hn : nrm = 0
        · simp [hn]
        · simp only [hn, ite_false, ← Finset.sum_div, hr_orth i', zero_div]
      · intro hij
        have hij' : i' ≠ j' := fun h => hij (congrArg Fin.castSucc h)
        simpa [e] using horth i' j' hij'
    · intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · by_cases hn : nrm = 0
        · have hr0 : ∀ a : A, r a = 0 := by
            intro a
            have hs : ∑ x : A, r x ^ 2 = 0 := hn
            rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hs
            exact sq_eq_zero_iff.mp (hs a (Finset.mem_univ _))
          refine ⟨Fin.snoc coeff 0, fun a => ?_⟩
          have hgl := hr0 a
          dsimp [r] at hgl
          have hgl' : g (Fin.last k) a = ∑ i : Fin k, coeff i * e₀ i a := sub_eq_zero.mp hgl
          rw [hgl', Fin.sum_univ_castSucc]
          simp [e]
        · refine ⟨Fin.snoc coeff (Real.sqrt nrm), fun a => ?_⟩
          have hpos : 0 < nrm := lt_of_le_of_ne
            (Finset.sum_nonneg fun a _ => sq_nonneg _) (Ne.symm hn)
          have hsn : Real.sqrt nrm ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, e, eLast, hn, ite_false]
          rw [mul_div_cancel₀ _ hsn]
          dsimp [r, gLast]
          ring
      · obtain ⟨c₀, hc₀⟩ := hspan j'
        refine ⟨Fin.snoc c₀ 0, fun a => ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp [e, hc₀ a]

lemma gram_schmidt_approx {A B : Type*} [Fintype A] [Fintype B]
    (M : A → B → ℝ) (hM : ∀ a b, M a b ^ 2 = 1) (rowBound : ℝ) (hrow0 : 0 ≤ rowBound)
    (hrow : ∀ a₁ : A, ∑ a₂ : A, |∑ b : B, M a₁ b * M a₂ b| ≤ rowBound)
    (k : ℕ) (g : Fin k → A → ℝ) (h : Fin k → B → ℝ) :
    (Fintype.card A : ℝ) * Fintype.card B - k * rowBound ≤
      ∑ a : A, ∑ b : B, (M a b - ∑ j : Fin k, g j a * h j b) ^ 2 := by
  obtain ⟨e, hnorm, horth, hspan⟩ := gram_schmidt_basis k g
  choose c hc using hspan
  let h' : Fin k → B → ℝ := fun i b => ∑ j : Fin k, c j i * h j b
  have hrep : ∀ a b, ∑ j : Fin k, g j a * h j b = ∑ i : Fin k, e i a * h' i b := by
    intro a b
    calc
      ∑ j : Fin k, g j a * h j b
          = ∑ j : Fin k, (∑ i : Fin k, c j i * e i a) * h j b := by
            apply Finset.sum_congr rfl; intro j _; rw [hc j a]
      _ = ∑ j : Fin k, ∑ i : Fin k, e i a * (c j i * h j b) := by
            apply Finset.sum_congr rfl; intro j _
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      _ = ∑ i : Fin k, ∑ j : Fin k, e i a * (c j i * h j b) := Finset.sum_comm
      _ = ∑ i : Fin k, e i a * h' i b := by
            apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
  let α : Fin k → B → ℝ := fun i b => ∑ a : A, M a b * e i a
  have hcol : ∀ b : B, (Fintype.card A : ℝ) - ∑ i : Fin k, α i b ^ 2 ≤
      ∑ a : A, (M a b - ∑ i : Fin k, e i a * h' i b) ^ 2 := by
    intro b
    have hexp : ∀ a : A, (M a b - ∑ i : Fin k, e i a * h' i b) ^ 2 =
        1 - 2 * ∑ i : Fin k, (M a b * e i a) * h' i b +
        ∑ i₁ : Fin k, ∑ i₂ : Fin k, (h' i₁ b * h' i₂ b) * (e i₁ a * e i₂ a) := by
      intro a
      rw [sub_sq, hM a b]
      have ha1 : 2 * M a b * ∑ i : Fin k, e i a * h' i b =
          2 * ∑ i : Fin k, (M a b * e i a) * h' i b := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro i _; ring
      have ha2 : (∑ i : Fin k, e i a * h' i b) ^ 2 =
          ∑ i₁ : Fin k, ∑ i₂ : Fin k, (h' i₁ b * h' i₂ b) * (e i₁ a * e i₂ a) := by
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i₂ _; ring
      rw [ha1, ha2]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ _a : A, (1 : ℝ) = Fintype.card A := by simp
    have h2 : ∑ a : A, 2 * ∑ i : Fin k, (M a b * e i a) * h' i b =
        2 * ∑ i : Fin k, α i b * h' i b := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_mul]
    have h3 : ∑ a : A, ∑ i₁ : Fin k, ∑ i₂ : Fin k, (h' i₁ b * h' i₂ b) * (e i₁ a * e i₂ a) =
        ∑ i : Fin k, h' i b ^ 2 * ∑ a : A, e i a ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i₁ _
      rw [Finset.sum_comm]
      have hterm : ∀ i₂ : Fin k, ∑ a : A, (h' i₁ b * h' i₂ b) * (e i₁ a * e i₂ a) =
          if i₂ = i₁ then h' i₁ b ^ 2 * ∑ a : A, e i₁ a ^ 2 else 0 := by
        intro i₂
        rw [← Finset.mul_sum]
        by_cases h12 : i₂ = i₁
        · subst h12; simp [sq]
        · simp [h12, horth i₁ i₂ (Ne.symm h12)]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [h1, h2, h3]
    have hdiff : ∑ i : Fin k, (h' i b ^ 2 * ∑ a : A, e i a ^ 2 - 2 * (α i b * h' i b)) ≥
        - ∑ i : Fin k, α i b ^ 2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro i _
      rcases hnorm i with hn | hz
      · rw [hn, mul_one]
        nlinarith [sq_nonneg (h' i b - α i b)]
      · have hα0 : α i b = 0 := by simp [α, hz]
        have hs0 : ∑ a : A, e i a ^ 2 = 0 := by simp [hz]
        rw [hα0, hs0]
        simp
    linarith [show (Fintype.card A : ℝ) - 2 * ∑ i : Fin k, α i b * h' i b +
        ∑ i : Fin k, h' i b ^ 2 * ∑ a : A, e i a ^ 2 =
        (Fintype.card A : ℝ) + ∑ i : Fin k, (h' i b ^ 2 * ∑ a : A, e i a ^ 2 - 2 * (α i b * h' i b)) by
          simp [Finset.sum_sub_distrib, Finset.mul_sum]; ring]
  have hschur : ∀ i : Fin k, ∑ b : B, α i b ^ 2 ≤ rowBound := by
    intro i
    have hexp : ∑ b : B, α i b ^ 2 =
        ∑ a₁ : A, ∑ a₂ : A, (e i a₁ * e i a₂) * ∑ b : B, M a₁ b * M a₂ b := by
      have hb : ∀ b : B, α i b ^ 2 = ∑ a₁ : A, ∑ a₂ : A, (e i a₁ * e i a₂) * (M a₁ b * M a₂ b) := by
        intro b
        dsimp [α]
        rw [sq, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a₁ _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a₂ _; ring
      simp_rw [hb]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a₂ _
      rw [← Finset.mul_sum]
    have habs : ∑ a₁ : A, ∑ a₂ : A, (e i a₁ * e i a₂) * ∑ b : B, M a₁ b * M a₂ b ≤
        ∑ a₁ : A, ∑ a₂ : A, (e i a₁ ^ 2 / 2 + e i a₂ ^ 2 / 2) * |∑ b : B, M a₁ b * M a₂ b| := by
      apply Finset.sum_le_sum; intro a₁ _
      apply Finset.sum_le_sum; intro a₂ _
      have hle1 : (e i a₁ * e i a₂) * ∑ b : B, M a₁ b * M a₂ b ≤
          |e i a₁| * |e i a₂| * |∑ b : B, M a₁ b * M a₂ b| := by
        refine (le_abs_self _).trans_eq ?_
        rw [abs_mul, abs_mul]
      have hle2 : |e i a₁| * |e i a₂| ≤ e i a₁ ^ 2 / 2 + e i a₂ ^ 2 / 2 := by
        nlinarith [sq_nonneg (|e i a₁| - |e i a₂|), sq_abs (e i a₁), sq_abs (e i a₂)]
      exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (abs_nonneg _))
    have hsplit : ∑ a₁ : A, ∑ a₂ : A, (e i a₁ ^ 2 / 2 + e i a₂ ^ 2 / 2) * |∑ b : B, M a₁ b * M a₂ b| =
        (∑ a₁ : A, (e i a₁ ^ 2 / 2) * ∑ a₂ : A, |∑ b : B, M a₁ b * M a₂ b|) +
        (∑ a₂ : A, (e i a₂ ^ 2 / 2) * ∑ a₁ : A, |∑ b : B, M a₂ b * M a₁ b|) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro a₁ _; rw [← Finset.mul_sum]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro a₂ _
        rw [← Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro a₁ _
        congr 1; apply Finset.sum_congr rfl; intro b _; ring
    have hle_row : (∑ a₁ : A, (e i a₁ ^ 2 / 2) * ∑ a₂ : A, |∑ b : B, M a₁ b * M a₂ b|) +
        (∑ a₂ : A, (e i a₂ ^ 2 / 2) * ∑ a₁ : A, |∑ b : B, M a₂ b * M a₁ b|) ≤
        (∑ a : A, e i a ^ 2) * rowBound := by
      have hb1 : ∑ a₁ : A, (e i a₁ ^ 2 / 2) * ∑ a₂ : A, |∑ b : B, M a₁ b * M a₂ b| ≤
          (∑ a₁ : A, e i a₁ ^ 2 / 2) * rowBound := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left (hrow a₁) (by positivity)
      have hb2 : ∑ a₂ : A, (e i a₂ ^ 2 / 2) * ∑ a₁ : A, |∑ b : B, M a₂ b * M a₁ b| ≤
          (∑ a₂ : A, e i a₂ ^ 2 / 2) * rowBound := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left (hrow a₂) (by positivity)
      have hhalf : ∑ a : A, e i a ^ 2 / 2 + ∑ a : A, e i a ^ 2 / 2 = ∑ a : A, e i a ^ 2 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; ring
      exact (add_le_add hb1 hb2).trans_eq (by rw [← add_mul, hhalf])
    have hnorm1 : ∑ a : A, e i a ^ 2 ≤ 1 := by
      rcases hnorm i with hn | hz
      · exact hn.le
      · simp [hz]
    exact (hexp.trans_le (habs.trans (hsplit.trans_le hle_row))).trans
      (mul_le_of_le_one_left hrow0 hnorm1)
  have hsum_col := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset B)) => hcol b)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_col
  have hsum_k : ∑ b : B, ∑ i : Fin k, α i b ^ 2 ≤ k * rowBound := by
    rw [Finset.sum_comm]
    calc
      ∑ i : Fin k, ∑ b : B, α i b ^ 2 ≤ ∑ _i : Fin k, rowBound := Finset.sum_le_sum fun i _ => hschur i
      _ = k * rowBound := by simp
  calc
    (Fintype.card A : ℝ) * Fintype.card B - k * rowBound
        ≤ (Fintype.card B : ℝ) * Fintype.card A - ∑ b : B, ∑ i : Fin k, α i b ^ 2 := by linarith
    _ ≤ ∑ b : B, ∑ a : A, (M a b - ∑ i : Fin k, e i a * h' i b) ^ 2 := hsum_col
    _ = ∑ a : A, ∑ b : B, (M a b - ∑ j : Fin k, g j a * h j b) ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      rw [hrep a b]

abbrev LeftCfg {q : ℕ} (S : Finset (Fin q)) := {b : Fin q // b ∈ S} → Fin 4 → ZMod 2
abbrev RightCfg {q : ℕ} (S : Finset (Fin q)) := {b : Fin q // b ∉ S} → Fin 4 → ZMod 2

lemma neg_one_pow_sq (n : ℕ) : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : x.val = 0 ∨ x.val = 1 := by have := ZMod.val_lt x; omega
  rcases h with h0 | h1
  · left; rw [← ZMod.natCast_zmod_val x, h0]; rfl
  · right; rw [← ZMod.natCast_zmod_val x, h1]; rfl

lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl

def joinCfg {q : ℕ} (S : Finset (Fin q)) (u : LeftCfg S) (v : RightCfg S) : Config q :=
  fun b r => if hb : b ∈ S then decide (u ⟨b, hb⟩ r = 1) else decide (v ⟨b, hb⟩ r = 1)

def splitCfg {q : ℕ} (S : Finset (Fin q)) (z : Config q) : LeftCfg S × RightCfg S :=
  (fun b r => if z b.1 r then 1 else 0, fun b r => if z b.1 r then 1 else 0)

lemma joinCfg_splitCfg {q : ℕ} (S : Finset (Fin q)) (z : Config q) :
    joinCfg S (splitCfg S z).1 (splitCfg S z).2 = z := by
  ext b r
  dsimp [joinCfg, splitCfg]
  split_ifs <;> simp_all

lemma splitCfg_joinCfg {q : ℕ} (S : Finset (Fin q)) (u : LeftCfg S) (v : RightCfg S) :
    splitCfg S (joinCfg S u v) = (u, v) := by
  ext b r <;> dsimp [splitCfg, joinCfg]
  · simp only [b.2, dite_true]
    rcases zmod2_cases (u b r) with h | h <;> simp [h]
  · simp only [b.2, dite_false]
    rcases zmod2_cases (v b r) with h | h <;> simp [h]

def joinCfgEquiv {q : ℕ} (S : Finset (Fin q)) :
    (LeftCfg S × RightCfg S) ≃ Config q where
  toFun p := joinCfg S p.1 p.2
  invFun z := splitCfg S z
  left_inv p := splitCfg_joinCfg S p.1 p.2
  right_inv z := joinCfg_splitCfg S z

lemma first_graphOf_indep {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (u : LeftCfg S) (v₁ v₂ : RightCfg S) :
    (graphOf Q hLen L R π (joinCfg S u v₁)).filter (fun e => bankOf hq Q hLen L R π e ∈ S) =
    (graphOf Q hLen L R π (joinCfg S u v₂)).filter (fun e => bankOf hq Q hLen L R π e ∈ S) := by
  classical
  ext e
  simp only [Finset.mem_filter]
  by_cases hdyn : ∃ (t : Fin (8 * q)) (p' p : Lane), e = dynEdge Q hLen L R t p' p
  · obtain ⟨t, p', p, rfl⟩ := hdyn
    rw [bankOf_dynEdge, dynEdge_mem_graphOf, dynEdge_mem_graphOf]
    by_cases ho : (layerOwner π t).1 ∈ S
    · simp [ho, switchStep, joinCfg]
    · simp [ho]
  · have hmem : ∀ v, e ∈ graphOf Q hLen L R π (joinCfg S u v) ↔
        e ∈ (fixedVenueEdges q Q).image (buildEdge Q hLen L R) := by
      intro v
      dsimp only [graphOf, buildVenueEdges]
      rw [Finset.image_union, Finset.mem_union]
      constructor
      · rintro (hf | hd)
        · exact hf
        · obtain ⟨e', he', he⟩ := Finset.mem_image.mp hd
          obtain ⟨⟨t, p⟩, _, rfl⟩ := Finset.mem_image.mp he'
          exact False.elim (hdyn ⟨t, switchStep π _ t p, p, he.symm⟩)
      · exact Or.inl
    simp [hmem]

lemma second_graphOf_indep {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (u₁ u₂ : LeftCfg S) (v : RightCfg S) :
    (graphOf Q hLen L R π (joinCfg S u₁ v)).filter (fun e => bankOf hq Q hLen L R π e ∉ S) =
    (graphOf Q hLen L R π (joinCfg S u₂ v)).filter (fun e => bankOf hq Q hLen L R π e ∉ S) := by
  classical
  ext e
  simp only [Finset.mem_filter]
  by_cases hdyn : ∃ (t : Fin (8 * q)) (p' p : Lane), e = dynEdge Q hLen L R t p' p
  · obtain ⟨t, p', p, rfl⟩ := hdyn
    rw [bankOf_dynEdge, dynEdge_mem_graphOf, dynEdge_mem_graphOf]
    by_cases ho : (layerOwner π t).1 ∈ S
    · simp [ho]
    · simp [ho, switchStep, joinCfg]
  · have hmem : ∀ u, e ∈ graphOf Q hLen L R π (joinCfg S u v) ↔
        e ∈ (fixedVenueEdges q Q).image (buildEdge Q hLen L R) := by
      intro u
      dsimp only [graphOf, buildVenueEdges]
      rw [Finset.image_union, Finset.mem_union]
      constructor
      · rintro (hf | hd)
        · exact hf
        · obtain ⟨e', he', he⟩ := Finset.mem_image.mp hd
          obtain ⟨⟨t, p⟩, _, rfl⟩ := Finset.mem_image.mp he'
          exact False.elim (hdyn ⟨t, switchStep π _ t p, p, he.symm⟩)
      · exact Or.inl
    simp [hmem]

abbrev Cross (q : ℕ) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :=
  {i : Fin q // ¬ (i ∈ S ↔ finRotate q i ∈ S)} ⊕
  {i : Fin q // ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S)}

lemma cross_card {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Fintype.card (Cross q π S) = cutPerm q 1 S + cutPerm q π S := by
  classical
  rw [Fintype.card_sum]
  congr 1
  · unfold cutPerm
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext i; simp)
  · unfold cutPerm
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext i; simp)

def crossToK {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Cross q π S → Fin (2 * q)
  | .inl i => ⟨i.1.val, by have := i.1.isLt; omega⟩
  | .inr i => ⟨q + i.1.val, by have := i.1.isLt; omega⟩

lemma crossToK_inj {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Function.Injective (crossToK π S) := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h
  · exact congrArg Sum.inl (Subtype.ext (Fin.ext (by
      have hv := congrArg Fin.val h
      change i.val = j.val at hv
      exact hv)))
  · exfalso
    have hv := congrArg Fin.val h
    change i.val = q + j.val at hv
    have := i.isLt
    omega
  · exfalso
    have hv := congrArg Fin.val h
    change q + i.val = j.val at hv
    have := j.isLt
    omega
  · exact congrArg Sum.inr (Subtype.ext (Fin.ext (by
      have hv := congrArg Fin.val h
      change q + i.val = q + j.val at hv
      exact Nat.add_left_cancel hv)))

lemma crossToK_mem {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) (e : Cross q π S) :
    ¬ ((edgePairX π (crossToK π S e)).1 ∈ S ↔ (edgePairY π (crossToK π S e)).1 ∈ S) := by
  rcases e with ⟨i, hi⟩ | ⟨i, hi⟩
  · have hlt : i.val < q := i.isLt
    dsimp only [crossToK, edgePairX, edgePairY]
    simp only [hlt, dite_true, Fin.eta]
    exact hi
  · have hlt : ¬ (q + i.val < q) := by omega
    dsimp only [crossToK, edgePairX, edgePairY]
    simp only [hlt, dite_false, Nat.add_sub_cancel_left, Fin.eta]
    exact hi

lemma crossToK_surj {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) (k : Fin (2 * q))
    (hk : ¬ ((edgePairX π k).1 ∈ S ↔ (edgePairY π k).1 ∈ S)) :
    ∃ e : Cross q π S, crossToK π S e = k := by
  by_cases h : k.val < q
  · let i : Fin q := ⟨k.val, h⟩
    have hi : ¬ (i ∈ S ↔ finRotate q i ∈ S) := by
      dsimp only [edgePairX, edgePairY] at hk
      simp only [h, dite_true] at hk
      exact hk
    exact ⟨.inl ⟨i, hi⟩, Fin.ext rfl⟩
  · let i : Fin q := ⟨k.val - q, by omega⟩
    have hi : ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S) := by
      dsimp only [edgePairX, edgePairY] at hk
      simp only [h, dite_false] at hk
      exact hk
    exact ⟨.inr ⟨i, hi⟩, Fin.ext (by change q + (k.val - q) = k.val; omega)⟩

def crossLeft {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) (e : Cross q π S) :
    {b : Fin q // b ∈ S} × Fin 4 :=
  let k := crossToK π S e
  if h : (edgePairX π k).1 ∈ S then (⟨(edgePairX π k).1, h⟩, (edgePairX π k).2)
  else (⟨(edgePairY π k).1, by have := crossToK_mem π S e; tauto⟩, (edgePairY π k).2)

def crossRight {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) (e : Cross q π S) :
    {b : Fin q // b ∉ S} × Fin 4 :=
  let k := crossToK π S e
  if h : (edgePairX π k).1 ∈ S then (⟨(edgePairY π k).1, by have := crossToK_mem π S e; tauto⟩, (edgePairY π k).2)
  else (⟨(edgePairX π k).1, h⟩, (edgePairX π k).2)

lemma crossLeft_inj {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Function.Injective (crossLeft π S) := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h <;>
    dsimp only [crossLeft, crossToK, edgePairX, edgePairY] at h <;>
    simp only [i.isLt, j.isLt, dite_true, show ¬ (q + i.val < q) by omega,
      show ¬ (q + j.val < q) by omega, dite_false, Nat.add_sub_cancel_left, Fin.eta] at h
  · by_cases ha : i ∈ S <;> by_cases hb : j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p => p.1.1) h))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · exact congrArg Sum.inl (Subtype.ext ((finRotate q).injective (congrArg (fun p => p.1.1) h)))
  · by_cases ha : i ∈ S <;> by_cases hb : π j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h <;>
      (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
  · by_cases ha : π i ∈ S <;> by_cases hb : j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h <;>
      (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
  · by_cases ha : π i ∈ S <;> by_cases hb : π j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h
    · exact congrArg Sum.inr (Subtype.ext (π.injective (congrArg (fun p => p.1.1) h)))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · exact congrArg Sum.inr (Subtype.ext ((finRotate q).injective (π.injective (congrArg (fun p => p.1.1) h))))

lemma crossRight_inj {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    Function.Injective (crossRight π S) := by
  rintro (⟨i, hi⟩ | ⟨i, hi⟩) (⟨j, hj⟩ | ⟨j, hj⟩) h <;>
    dsimp only [crossRight, crossToK, edgePairX, edgePairY] at h <;>
    simp only [i.isLt, j.isLt, dite_true, show ¬ (q + i.val < q) by omega,
      show ¬ (q + j.val < q) by omega, dite_false, Nat.add_sub_cancel_left, Fin.eta] at h
  · by_cases ha : i ∈ S <;> by_cases hb : j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h
    · exact congrArg Sum.inl (Subtype.ext ((finRotate q).injective (congrArg (fun p => p.1.1) h)))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun p => p.1.1) h))
  · by_cases ha : i ∈ S <;> by_cases hb : π j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h <;>
      (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
  · by_cases ha : π i ∈ S <;> by_cases hb : j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h <;>
      (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
  · by_cases ha : π i ∈ S <;> by_cases hb : π j ∈ S <;> simp only [ha, hb, dite_true, dite_false] at h
    · exact congrArg Sum.inr (Subtype.ext ((finRotate q).injective (π.injective (congrArg (fun p => p.1.1) h))))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · (have hs := congrArg Prod.snd h; dsimp only at hs; exact absurd hs (by decide))
    · exact congrArg Sum.inr (Subtype.ext (π.injective (congrArg (fun p => p.1.1) h)))

lemma target_factor {q : ℕ} (π : Equiv.Perm (Fin q)) (S : Finset (Fin q)) :
    ∃ (sL : LeftCfg S → ℝ) (sR : RightCfg S → ℝ),
      (∀ u, sL u ^ 2 = 1) ∧ (∀ v, sR v ^ 2 = 1) ∧
      ∀ (u : LeftCfg S) (v : RightCfg S),
        (if totalCount π (joinCfg S u v) % 2 = 0 then (-1 : ℝ) else 1) =
          sL u * sR v * (-1 : ℝ) ^ (∑ e : Cross q π S,
            (u (crossLeft π S e).1 (crossLeft π S e).2 *
             v (crossRight π S e).1 (crossRight π S e).2).val) := by
  classical
  let term := fun (u : LeftCfg S) (v : RightCfg S) (k : Fin (2 * q)) =>
    (joinCfg S u v (edgePairX π k).1 (edgePairX π k).2 &&
     joinCfg S u v (edgePairY π k).1 (edgePairY π k).2).toNat
  let inL := (Finset.univ : Finset (Fin (2 * q))).filter
    (fun k => (edgePairX π k).1 ∈ S ∧ (edgePairY π k).1 ∈ S)
  let inR := (Finset.univ : Finset (Fin (2 * q))).filter
    (fun k => (edgePairX π k).1 ∉ S ∧ (edgePairY π k).1 ∉ S)
  let inC := (Finset.univ : Finset (Fin (2 * q))).filter
    (fun k => ¬ ((edgePairX π k).1 ∈ S ↔ (edgePairY π k).1 ∈ S))
  let sL : LeftCfg S → ℝ := fun u =>
    - ∏ k ∈ inL, (-1 : ℝ) ^ ((joinCfg S u (fun _ _ => 0) (edgePairX π k).1 (edgePairX π k).2 &&
      joinCfg S u (fun _ _ => 0) (edgePairY π k).1 (edgePairY π k).2).toNat)
  let sR : RightCfg S → ℝ := fun v =>
    ∏ k ∈ inR, (-1 : ℝ) ^ ((joinCfg S (fun _ _ => 0) v (edgePairX π k).1 (edgePairX π k).2 &&
      joinCfg S (fun _ _ => 0) v (edgePairY π k).1 (edgePairY π k).2).toNat)
  refine ⟨sL, sR, ?_, ?_, ?_⟩
  · intro u; dsimp [sL]; rw [neg_sq, Finset.prod_pow_eq_pow_sum, neg_one_pow_sq]
  · intro v; dsimp [sR]; rw [Finset.prod_pow_eq_pow_sum, neg_one_pow_sq]
  · intro u v
    have hneg : (if totalCount π (joinCfg S u v) % 2 = 0 then (-1 : ℝ) else 1) =
        - (-1 : ℝ) ^ (totalCount π (joinCfg S u v)) := by
      rcases Nat.mod_two_eq_zero_or_one (totalCount π (joinCfg S u v)) with h0 | h1
      · have he : Even (totalCount π (joinCfg S u v)) := Nat.even_iff.mpr h0
        simp only [h0, ite_true, he.neg_one_pow]
      · have ho : Odd (totalCount π (joinCfg S u v)) := Nat.odd_iff.mpr h1
        have hne : totalCount π (joinCfg S u v) % 2 ≠ 0 := by omega
        simp only [hne, ite_false, ho.neg_one_pow]
        norm_num
    rw [hneg]
    have hsplit : (Finset.univ : Finset (Fin (2 * q))) = inL ∪ inR ∪ inC := by
      ext k; simp only [inL, inR, inC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    have hdisLR : Disjoint inL inR := by
      rw [Finset.disjoint_left]; intro k h1 h2
      exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hdisLRC : Disjoint (inL ∪ inR) inC := by
      rw [Finset.disjoint_left]; intro k h1 h2
      have h2' := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1 | h1 <;> have h1' := (Finset.mem_filter.mp h1).2 <;> tauto
    have hpow : (-1 : ℝ) ^ (totalCount π (joinCfg S u v)) =
        (∏ k ∈ inL, (-1 : ℝ) ^ term u v k) *
        (∏ k ∈ inR, (-1 : ℝ) ^ term u v k) *
        (∏ k ∈ inC, (-1 : ℝ) ^ term u v k) := by
      unfold totalCount
      change (-1 : ℝ) ^ (∑ k : Fin (2 * q), term u v k) = _
      rw [hsplit, Finset.sum_union hdisLRC, Finset.sum_union hdisLR, pow_add, pow_add]
      simp [Finset.prod_pow_eq_pow_sum]
    have hL_eq : ∏ k ∈ inL, (-1 : ℝ) ^ term u v k = - sL u := by
      dsimp [sL]; rw [neg_neg]
      apply Finset.prod_congr rfl; intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      simp [term, joinCfg, hk'.1, hk'.2]
    have hR_eq : ∏ k ∈ inR, (-1 : ℝ) ^ term u v k = sR v := by
      apply Finset.prod_congr rfl; intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      simp [term, joinCfg, hk'.1, hk'.2]
    have hC_eq : ∏ k ∈ inC, (-1 : ℝ) ^ term u v k =
        (-1 : ℝ) ^ (∑ e : Cross q π S,
          (u (crossLeft π S e).1 (crossLeft π S e).2 *
           v (crossRight π S e).1 (crossRight π S e).2).val) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      symm
      apply Finset.prod_bij (fun e _ => crossToK π S e)
      · intro e _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, crossToK_mem π S e⟩
      · intro e₁ _ e₂ _ h; exact crossToK_inj π S h
      · intro k hk
        obtain ⟨e, he⟩ := crossToK_surj π S k (Finset.mem_filter.mp hk).2
        exact ⟨e, Finset.mem_univ _, he⟩
      · intro e _
        dsimp [term, crossLeft, crossRight]
        have hmem := crossToK_mem π S e
        by_cases hx : (edgePairX π (crossToK π S e)).1 ∈ S
        · have hy : (edgePairY π (crossToK π S e)).1 ∉ S := by tauto
          simp only [hx, hy, dite_true, dite_false, joinCfg]
          rcases zmod2_cases (u ⟨(edgePairX π (crossToK π S e)).1, hx⟩ (edgePairX π (crossToK π S e)).2) with ua | ua <;>
            rcases zmod2_cases (v ⟨(edgePairY π (crossToK π S e)).1, hy⟩ (edgePairY π (crossToK π S e)).2) with vb | vb <;>
            simp [ua, vb, zmod2_val_one]
        · have hy : (edgePairY π (crossToK π S e)).1 ∈ S := by tauto
          simp only [hx, hy, dite_true, dite_false, joinCfg]
          rcases zmod2_cases (u ⟨(edgePairY π (crossToK π S e)).1, hy⟩ (edgePairY π (crossToK π S e)).2) with ua | ua <;>
            rcases zmod2_cases (v ⟨(edgePairX π (crossToK π S e)).1, hx⟩ (edgePairX π (crossToK π S e)).2) with vb | vb <;>
            simp [ua, vb, zmod2_val_one]
    rw [hpow, hL_eq, hR_eq, hC_eq]
    ring

def zmodDot {α : Type*} [Fintype α] (a b : α → ZMod 2) : ZMod 2 := ∑ i : α, a i * b i

lemma zmodDot_add_left {α : Type*} [Fintype α] (a₁ a₂ b : α → ZMod 2) :
    zmodDot (a₁ + a₂) b = zmodDot a₁ b + zmodDot a₂ b := by
  simp [zmodDot, add_mul, Finset.sum_add_distrib]

lemma zmodDot_add_right {α : Type*} [Fintype α] (a b₁ b₂ : α → ZMod 2) :
    zmodDot a (b₁ + b₂) = zmodDot a b₁ + zmodDot a b₂ := by
  simp [zmodDot, mul_add, Finset.sum_add_distrib]

lemma neg_one_pow_zmod_add (x y : ZMod 2) :
    (-1 : ℝ) ^ (x + y).val = (-1 : ℝ) ^ x.val * (-1 : ℝ) ^ y.val := by
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_cases x with h | h <;> rcases zmod2_cases y with g | g <;> subst_vars <;>
    simp [zmod2_val_one, h11]

lemma linear_fiber_card_le {U W : Type*} [Fintype U] [Fintype W] [AddCommGroup U] [AddCommGroup W]
    [DecidableEq U] [DecidableEq W] (φ : U →+ W) (w : W) :
    ((Finset.univ : Finset U).filter (fun u => φ u = w)).card ≤
      ((Finset.univ : Finset U).filter (fun u => φ u = 0)).card := by
  by_cases hne : ((Finset.univ : Finset U).filter (fun u => φ u = w)).Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hu₀' : φ u₀ = w := (Finset.mem_filter.mp hu₀).2
    apply Finset.card_le_card_of_injOn (fun u => u - u₀)
    · intro u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_sub, (Finset.mem_filter.mp hu).2, hu₀', sub_self]
    · intro u₁ _ u₂ _ h; exact sub_left_inj.mp h
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

lemma linear_fiber_card_eq {U W : Type*} [Fintype U] [Fintype W] [AddCommGroup U] [AddCommGroup W]
    [DecidableEq U] [DecidableEq W] (φ : U →+ W) {w : W}
    (hne : ((Finset.univ : Finset U).filter (fun u => φ u = w)).Nonempty) :
    ((Finset.univ : Finset U).filter (fun u => φ u = w)).card =
      ((Finset.univ : Finset U).filter (fun u => φ u = 0)).card := by
  apply le_antisymm (linear_fiber_card_le φ w)
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀' : φ u₀ = w := (Finset.mem_filter.mp hu₀).2
  apply Finset.card_le_card_of_injOn (fun u => u₀ + u)
  · intro u hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, hu₀', (Finset.mem_filter.mp hu).2, add_zero]
  · intro u₁ _ u₂ _ h; exact add_left_cancel h

lemma linear_ker_card_bound {U W : Type*} [Fintype U] [Fintype W] [AddCommGroup U] [AddCommGroup W]
    [DecidableEq U] [DecidableEq W] (φ : U →+ W) :
    Fintype.card U ≤ Fintype.card W * ((Finset.univ : Finset U).filter (fun u => φ u = 0)).card := by
  have huniv : (Finset.univ : Finset U) =
      (Finset.univ : Finset W).biUnion (fun w => (Finset.univ : Finset U).filter (fun u => φ u = w)) := by
    ext u; simp
  calc
    Fintype.card U = (Finset.univ : Finset U).card := Finset.card_univ.symm
    _ ≤ ∑ w : W, ((Finset.univ : Finset U).filter (fun u => φ u = w)).card := by
      conv_lhs => rw [huniv]
      exact Finset.card_biUnion_le (s := (Finset.univ : Finset W))
        (t := fun w => (Finset.univ : Finset U).filter (fun u => φ u = w))
    _ ≤ ∑ _w : W, ((Finset.univ : Finset U).filter (fun u => φ u = 0)).card :=
      Finset.sum_le_sum fun w _ => linear_fiber_card_le φ w
    _ = Fintype.card W * ((Finset.univ : Finset U).filter (fun u => φ u = 0)).card := by
      simp [Finset.sum_const, smul_eq_mul]

lemma linear_image_ker_card {U A : Type*} [Fintype U] [Fintype A] [AddCommGroup U] [AddCommGroup A]
    [DecidableEq U] [DecidableEq A] (K : Finset U)
    (_hK0 : 0 ∈ K) (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hKneg : ∀ x ∈ K, -x ∈ K)
    (π : U →+ A) :
    K.card = (K.image π).card * (K.filter (fun u => π u = 0)).card := by
  let kerK := K.filter (fun u => π u = 0)
  have hpart : K = (K.image π).biUnion (fun a => K.filter (fun u => π u = a)) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hu; exact ⟨π u, ⟨u, hu, rfl⟩, hu, rfl⟩
    · rintro ⟨_, _, hu, _⟩; exact hu
  have hdis : ∀ a₁ ∈ K.image π, ∀ a₂ ∈ K.image π, a₁ ≠ a₂ →
      Disjoint (K.filter (fun u => π u = a₁)) (K.filter (fun u => π u = a₂)) := by
    intro a₁ _ a₂ _ hne
    rw [Finset.disjoint_left]
    intro u h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib : ∀ a ∈ K.image π, (K.filter (fun u => π u = a)).card = kerK.card := by
    intro a ha
    obtain ⟨u₀, hu₀K, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.card_bij (fun u _ => u - u₀)
    · intro u hu
      obtain ⟨huK, hua⟩ := Finset.mem_filter.mp hu
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [sub_eq_add_neg]; exact hKadd u huK (-u₀) (hKneg u₀ hu₀K)
      · rw [map_sub, hua, sub_self]
    · intro u₁ _ u₂ _ h; exact sub_left_inj.mp h
    · intro k hk
      obtain ⟨hkK, hk0⟩ := Finset.mem_filter.mp hk
      refine ⟨k + u₀, Finset.mem_filter.mpr ⟨hKadd k hkK u₀ hu₀K, ?_⟩, by simp⟩
      rw [map_add, hk0, zero_add]
  calc
    K.card = ∑ a ∈ K.image π, (K.filter (fun u => π u = a)).card := by
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdis
    _ = ∑ _a ∈ K.image π, kerK.card := Finset.sum_congr rfl hfib
    _ = (K.image π).card * kerK.card := by simp [Finset.sum_const, smul_eq_mul]

lemma zmod_subspace_perp_card {α : Type*} [Fintype α] [DecidableEq α]
    (B₀ : Finset (α → ZMod 2)) (hB0 : 0 ∈ B₀)
    (hBadd : ∀ x ∈ B₀, ∀ y ∈ B₀, x + y ∈ B₀) :
    ((Finset.univ : Finset (α → ZMod 2)).filter (fun δ => ∀ b ∈ B₀, zmodDot δ b = 0)).card * B₀.card =
      2 ^ Fintype.card α := by
  let Bperp := (Finset.univ : Finset (α → ZMod 2)).filter (fun δ => ∀ b ∈ B₀, zmodDot δ b = 0)
  let S := ∑ δ : α → ZMod 2, ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val
  have hLHS : S = (Bperp.card : ℝ) * B₀.card := by
    have hterm : ∀ δ : α → ZMod 2, ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val =
        if δ ∈ Bperp then (B₀.card : ℝ) else 0 := by
      intro δ
      by_cases hδ : δ ∈ Bperp
      · simp only [hδ, ite_true]
        have h1 : ∀ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val = 1 := by
          intro b hb
          rw [(Finset.mem_filter.mp hδ).2 b hb]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      · simp only [hδ, ite_false]
        have hex : ∃ b₁ ∈ B₀, zmodDot δ b₁ ≠ 0 := by
          by_contra h
          push Not at h
          exact hδ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        obtain ⟨b₁, hb₁, hnz⟩ := hex
        have hdot1 : zmodDot δ b₁ = 1 := by
          rcases zmod2_cases (zmodDot δ b₁) with h0 | h1
          · exact False.elim (hnz h0)
          · exact h1
        have hneg : ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val =
            - ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val := by
          calc
            ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val
                = ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ (b + b₁)).val := by
                  symm
                  apply Finset.sum_bij (fun b _ => b + b₁)
                  · intro b hb; exact hBadd b hb b₁ hb₁
                  · intro x₁ _ x₂ _ h; exact add_right_cancel h
                  · intro y hy
                    refine ⟨y + b₁, hBadd y hy b₁ hb₁, ?_⟩
                    rw [add_assoc]
                    have hb12 : b₁ + b₁ = 0 := by ext i; exact CharTwo.add_self_eq_zero _
                    rw [hb12, add_zero]
                  · intro _ _; rfl
            _ = ∑ b ∈ B₀, (-1 : ℝ) * (-1 : ℝ) ^ (zmodDot δ b).val := by
                  apply Finset.sum_congr rfl; intro b _
                  rw [zmodDot_add_right, neg_one_pow_zmod_add, hdot1, zmod2_val_one]
                  ring
            _ = - ∑ b ∈ B₀, (-1 : ℝ) ^ (zmodDot δ b).val := by
                  rw [← Finset.mul_sum]; ring
        linarith
    dsimp [S]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hRHS : S = (2 ^ Fintype.card α : ℝ) := by
    dsimp [S]
    rw [Finset.sum_comm]
    have hterm : ∀ b ∈ B₀, ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ b).val =
        if b = 0 then (2 ^ Fintype.card α : ℝ) else 0 := by
      intro b _
      by_cases hb0 : b = 0
      · simp only [hb0, ite_true]
        have h1 : ∀ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ 0).val = 1 := by
          intro δ; simp [zmodDot]
        simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
      · simp only [hb0, ite_false]
        have hex : ∃ i₀ : α, b i₀ ≠ 0 := by
          by_contra h; push Not at h; exact hb0 (funext h)
        obtain ⟨i₀, hi₀⟩ := hex
        have hbi : b i₀ = 1 := by
          rcases zmod2_cases (b i₀) with h0 | h1
          · exact False.elim (hi₀ h0)
          · exact h1
        let δ₁ : α → ZMod 2 := fun i => if i = i₀ then 1 else 0
        have hdot1 : zmodDot δ₁ b = 1 := by
          dsimp [zmodDot, δ₁]
          have : ∀ i : α, (if i = i₀ then (1 : ZMod 2) else 0) * b i = if i = i₀ then 1 else 0 := by
            intro i; by_cases hi : i = i₀ <;> simp [hi, hbi]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hneg : ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ b).val =
            - ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ b).val := by
          calc
            ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ b).val
                = ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot (δ + δ₁) b).val := by
                  symm
                  apply Finset.sum_bij (fun δ _ => δ + δ₁)
                  · intro _ _; exact Finset.mem_univ _
                  · intro x₁ _ x₂ _ h; exact add_right_cancel h
                  · intro y _
                    refine ⟨y + δ₁, Finset.mem_univ _, ?_⟩
                    rw [add_assoc]
                    have h12 : δ₁ + δ₁ = 0 := by ext i; exact CharTwo.add_self_eq_zero _
                    rw [h12, add_zero]
                  · intro _ _; rfl
            _ = ∑ δ : α → ZMod 2, (-1 : ℝ) * (-1 : ℝ) ^ (zmodDot δ b).val := by
                  apply Finset.sum_congr rfl; intro δ _
                  rw [zmodDot_add_left, neg_one_pow_zmod_add, hdot1, zmod2_val_one]
                  ring
            _ = - ∑ δ : α → ZMod 2, (-1 : ℝ) ^ (zmodDot δ b).val := by
                  rw [← Finset.mul_sum]; ring
        linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [hB0]
  have heq : ((Bperp.card * B₀.card : ℕ) : ℝ) = ((2 ^ Fintype.card α : ℕ) : ℝ) := by
    push_cast; rw [← hLHS, hRHS]
  exact_mod_cast heq

lemma cross_rect_approx {Cross U₀ V₀ : Type*} [Fintype Cross] [Fintype U₀] [Fintype V₀]
    [AddCommGroup U₀] [AddCommGroup V₀] [DecidableEq Cross] [DecidableEq U₀] [DecidableEq V₀]
    (h2U : ∀ u : U₀, u + u = 0) (h2V : ∀ v : V₀, v + v = 0)
    (πA : U₀ →+ (Cross → ZMod 2)) (πB : V₀ →+ (Cross → ZMod 2))
    (hU_fib : Fintype.card U₀ = 2 ^ Fintype.card Cross * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card)
    (hV_fib : Fintype.card V₀ = 2 ^ Fintype.card Cross * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card)
    {d : ℕ} (φ : U₀ →+ (Fin d → ZMod 2)) (ψ : V₀ →+ (Fin d → ZMod 2))
    (w w' : Fin d → ZMod 2)
    (sL : U₀ → ℝ) (sR : V₀ → ℝ) (hsL : ∀ u, sL u ^ 2 = 1) (hsR : ∀ v, sR v ^ 2 = 1)
    (hd : 2 * d ≤ Fintype.card Cross) (k : ℕ)
    (g : Fin k → U₀ → ℝ) (h : Fin k → V₀ → ℝ) :
    let U := (Finset.univ : Finset U₀).filter (fun u => φ u = w)
    let V := (Finset.univ : Finset V₀).filter (fun v => ψ v = w')
    (U.card : ℝ) * V.card * (1 - (k : ℝ) / (2 ^ (Fintype.card Cross - 2 * d) : ℝ)) ≤
      ∑ u ∈ U, ∑ v ∈ V, (sL u * sR v * (-1 : ℝ) ^ (zmodDot (πA u) (πB v)).val -
        ∑ j : Fin k, g j u * h j v) ^ 2 := by
  intro U V
  by_cases hneU : U.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hneU]; simp
  by_cases hneV : V.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hneV]; simp
  let C := Fintype.card Cross
  let KU := (Finset.univ : Finset U₀).filter (fun u => φ u = 0)
  let KV := (Finset.univ : Finset V₀).filter (fun v => ψ v = 0)
  have hUcard : U.card = KU.card := linear_fiber_card_eq φ hneU
  have hVcard : V.card = KV.card := linear_fiber_card_eq ψ hneV
  have hKU_lb : Fintype.card U₀ ≤ 2 ^ d * KU.card := by
    simpa [Fintype.card_fun, ZMod.card] using linear_ker_card_bound φ
  have hKV_lb : Fintype.card V₀ ≤ 2 ^ d * KV.card := by
    simpa [Fintype.card_fun, ZMod.card] using linear_ker_card_bound ψ
  let A₀ := KU.image πA
  let B₀ := KV.image πB
  have hKU_eq : KU.card = A₀.card * (KU.filter (fun u => πA u = 0)).card :=
    linear_image_ker_card KU (Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩)
      (fun x hx y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, add_zero]⟩)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_neg, (Finset.mem_filter.mp hx).2, neg_zero]⟩) πA
  have hKV_eq : KV.card = B₀.card * (KV.filter (fun v => πB v = 0)).card :=
    linear_image_ker_card KV (Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩)
      (fun x hx y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_add, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, add_zero]⟩)
      (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [map_neg, (Finset.mem_filter.mp hx).2, neg_zero]⟩) πB
  have hkerA_le : (KU.filter (fun u => πA u = 0)).card ≤
      ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card :=
    Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
  have hkerB_le : (KV.filter (fun v => πB v = 0)).card ≤
      ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card :=
    Finset.card_le_card (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
  have hA₀_pos : 0 < A₀.card := Finset.card_pos.mpr ⟨πA 0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩, rfl⟩⟩
  have hB₀_pos : 0 < B₀.card := Finset.card_pos.mpr ⟨πB 0, Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩, rfl⟩⟩
  have hkerA_pos : 0 < ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩⟩
  have hkerB_pos : 0 < ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩⟩
  have h2C_A : 2 ^ C ≤ 2 ^ d * A₀.card := by
    have h1 : 2 ^ C * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card ≤
        (2 ^ d * A₀.card) * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card := by
      calc
        2 ^ C * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card = Fintype.card U₀ := hU_fib.symm
        _ ≤ 2 ^ d * KU.card := hKU_lb
        _ = 2 ^ d * (A₀.card * (KU.filter (fun u => πA u = 0)).card) := by rw [hKU_eq]
        _ ≤ 2 ^ d * (A₀.card * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkerA_le)
        _ = (2 ^ d * A₀.card) * ((Finset.univ : Finset U₀).filter (fun u => πA u = 0)).card := by ring
    exact Nat.le_of_mul_le_mul_right h1 hkerA_pos
  have h2C_B : 2 ^ C ≤ 2 ^ d * B₀.card := by
    have h1 : 2 ^ C * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card ≤
        (2 ^ d * B₀.card) * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card := by
      calc
        2 ^ C * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card = Fintype.card V₀ := hV_fib.symm
        _ ≤ 2 ^ d * KV.card := hKV_lb
        _ = 2 ^ d * (B₀.card * (KV.filter (fun v => πB v = 0)).card) := by rw [hKV_eq]
        _ ≤ 2 ^ d * (B₀.card * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hkerB_le)
        _ = (2 ^ d * B₀.card) * ((Finset.univ : Finset V₀).filter (fun v => πB v = 0)).card := by ring
    exact Nat.le_of_mul_le_mul_right h1 hkerB_pos
  let Bperp := (Finset.univ : Finset (Cross → ZMod 2)).filter (fun δ => ∀ b ∈ B₀, zmodDot δ b = 0)
  have hBperp : Bperp.card * B₀.card = 2 ^ C :=
    zmod_subspace_perp_card B₀
      (Finset.mem_image.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩, map_zero _⟩)
      (fun x hx y hy => by
        obtain ⟨vx, hvx, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨vy, hvy, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image.mpr ⟨vx + vy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, (Finset.mem_filter.mp hvx).2, (Finset.mem_filter.mp hvy).2, add_zero]⟩, map_add _ _ _⟩)
  have hBperp_le : Bperp.card ≤ 2 ^ d :=
    Nat.le_of_mul_le_mul_right (hBperp.symm ▸ h2C_B) hB₀_pos
  obtain ⟨u₀, hu₀⟩ := hneU
  obtain ⟨v₀, hv₀⟩ := hneV
  let M : ↥U → ↥V → ℝ := fun u v => (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v.1)).val
  have hM : ∀ u v, M u v ^ 2 = 1 := fun u v => neg_one_pow_sq _
  let rowBound : ℝ := (U.card : ℝ) * V.card / (2 ^ (C - 2 * d) : ℝ)
  have hrow0 : 0 ≤ rowBound := by positivity
  have hrow : ∀ u₁ : ↥U, ∑ u₂ : ↥U, |∑ v : ↥V, M u₁ v * M u₂ v| ≤ rowBound := by
    intro u₁
    have hcol : ∀ u₂ : ↥U, |∑ v : ↥V, M u₁ v * M u₂ v| =
        if πA (u₁.1 - u₂.1) ∈ Bperp then (V.card : ℝ) else 0 := by
      intro u₂
      let δ := πA (u₁.1 - u₂.1)
      have hterm : ∀ v : ↥V, M u₁ v * M u₂ v = (-1 : ℝ) ^ (zmodDot δ (πB v.1)).val := by
        intro v
        dsimp [M]
        rw [← neg_one_pow_zmod_add, ← zmodDot_add_left]
        congr 2
        have hsum : πA u₁.1 + πA u₂.1 = δ := by
          dsimp [δ]
          rw [map_sub, sub_eq_add_neg, ← map_neg]
          congr 1
          rw [show -u₂.1 = u₂.1 from add_eq_zero_iff_neg_eq.mp (h2U u₂.1)]
        rw [hsum]
      simp_rw [hterm]
      have hv0' : ψ v₀ = w' := (Finset.mem_filter.mp hv₀).2
      have hshift : ∑ v : ↥V, (-1 : ℝ) ^ (zmodDot δ (πB v.1)).val =
          (-1 : ℝ) ^ (zmodDot δ (πB v₀)).val * ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val := by
        rw [Finset.mul_sum]
        symm
        apply Finset.sum_bij (fun y hy => ⟨v₀ + y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, hv0', (Finset.mem_filter.mp hy).2, add_zero]⟩⟩)
        · intro _ _; exact Finset.mem_univ _
        · intro y₁ _ y₂ _ h; exact add_left_cancel (congrArg Subtype.val h)
        · intro v _
          refine ⟨v.1 - v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_sub, (Finset.mem_filter.mp v.2).2, hv0', sub_self]⟩, Subtype.ext (by simp)⟩
        · intro y _; dsimp only; rw [map_add, zmodDot_add_right, neg_one_pow_zmod_add]
      rw [hshift, abs_mul, show |(-1 : ℝ) ^ (zmodDot δ (πB v₀)).val| = 1 by
        rcases neg_one_pow_eq_or ℝ (zmodDot δ (πB v₀)).val with h1 | h1 <;> simp [h1], one_mul]
      by_cases hδ : δ ∈ Bperp
      · have hδ' : πA (u₁.1 - u₂.1) ∈ Bperp := hδ
        simp only [hδ', ite_true]
        have h1 : ∀ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val = 1 := by
          intro y hy
          rw [(Finset.mem_filter.mp hδ).2 _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, hVcard, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hδ' : πA (u₁.1 - u₂.1) ∉ Bperp := hδ
        simp only [hδ', ite_false]
        have hex : ∃ y₁ ∈ KV, zmodDot δ (πB y₁) ≠ 0 := by
          by_contra h
          push Not at h
          apply hδ
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b hb => ?_⟩
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
          exact h y hy
        obtain ⟨y₁, hy₁, hnz⟩ := hex
        have hdot1 : zmodDot δ (πB y₁) = 1 := by
          rcases zmod2_cases (zmodDot δ (πB y₁)) with h0 | h1
          · exact False.elim (hnz h0)
          · exact h1
        have hKV_add : ∀ a ∈ KV, ∀ b ∈ KV, a + b ∈ KV := fun a ha b hb =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_add, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, add_zero]⟩
        have hneg : ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val =
            - ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val := by
          calc
            ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val
                = ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB (y + y₁))).val := by
                  symm
                  apply Finset.sum_bij (fun y _ => y + y₁)
                  · intro y hy; exact hKV_add y hy y₁ hy₁
                  · intro x₁ _ x₂ _ h; exact add_right_cancel h
                  · intro y hy
                    refine ⟨y + y₁, hKV_add y hy y₁ hy₁, ?_⟩
                    rw [add_assoc, h2V y₁, add_zero]
                  · intro _ _; rfl
            _ = ∑ y ∈ KV, (-1 : ℝ) * (-1 : ℝ) ^ (zmodDot δ (πB y)).val := by
                  apply Finset.sum_congr rfl; intro y _
                  rw [map_add, zmodDot_add_right, neg_one_pow_zmod_add, hdot1, zmod2_val_one]
                  ring
            _ = - ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val := by
                  rw [← Finset.mul_sum]; ring
        have hzero : ∑ y ∈ KV, (-1 : ℝ) ^ (zmodDot δ (πB y)).val = 0 := by linarith
        rw [hzero, abs_zero]
    have hsum_col : ∑ u₂ : ↥U, |∑ v : ↥V, M u₁ v * M u₂ v| =
        ((U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card : ℝ) * V.card := by
      rw [Finset.sum_congr rfl (fun u₂ _ => hcol u₂)]
      rw [Finset.univ_eq_attach, Finset.sum_attach U (fun u => if πA (u₁.1 - u) ∈ Bperp then (V.card : ℝ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_col]
    have hsub1 : (U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card ≤
        (KU.filter (fun x => πA x ∈ Bperp)).card := by
      apply Finset.card_le_card_of_injOn (fun u₂ => u₁.1 - u₂)
      · intro u₂ hu₂
        obtain ⟨hu₂U, hu₂p⟩ := Finset.mem_filter.mp hu₂
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hu₂p⟩
        rw [map_sub, (Finset.mem_filter.mp u₁.2).2, (Finset.mem_filter.mp hu₂U).2, sub_self]
      · intro a _ b _ h; exact sub_right_inj.mp h
    have hsub2 : (KU.filter (fun x => πA x ∈ Bperp)).card ≤
        Bperp.card * (KU.filter (fun u => πA u = 0)).card := by
      have hcov : KU.filter (fun x => πA x ∈ Bperp) ⊆
          Bperp.biUnion (fun a => KU.filter (fun x => πA x = a)) := by
        intro x hx
        obtain ⟨hxK, hxB⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_biUnion.mpr ⟨πA x, hxB, Finset.mem_filter.mpr ⟨hxK, rfl⟩⟩
      calc
        (KU.filter (fun x => πA x ∈ Bperp)).card
            ≤ ∑ a ∈ Bperp, (KU.filter (fun x => πA x = a)).card :=
              (Finset.card_le_card hcov).trans Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ Bperp, (KU.filter (fun u => πA u = 0)).card := by
              apply Finset.sum_le_sum; intro a _
              by_cases hne_a : (KU.filter (fun x => πA x = a)).Nonempty
              · obtain ⟨x₀, hx₀⟩ := hne_a
                obtain ⟨hx₀K, hx₀a⟩ := Finset.mem_filter.mp hx₀
                apply Finset.card_le_card_of_injOn (fun x => x - x₀)
                · intro x hx
                  obtain ⟨hxK, hxa⟩ := Finset.mem_filter.mp hx
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · rw [map_sub, (Finset.mem_filter.mp hxK).2, (Finset.mem_filter.mp hx₀K).2, sub_self]
                  · rw [map_sub, hxa, hx₀a, sub_self]
                · intro x₁ _ x₂ _ h; exact sub_left_inj.mp h
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne_a, Finset.card_empty]
                exact Nat.zero_le _
        _ = Bperp.card * (KU.filter (fun u => πA u = 0)).card := by
              simp [Finset.sum_const, smul_eq_mul]
    have hnat : 2 ^ (C - 2 * d) * (U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card * V.card ≤
        U.card * V.card := by
      have h2Cd : 2 ^ (C - d) ≤ A₀.card := by
        have hm : 2 ^ (C - d) * 2 ^ d ≤ A₀.card * 2 ^ d := by
          rw [← pow_add, show C - d + d = C by omega, Nat.mul_comm A₀.card]
          exact h2C_A
        exact Nat.le_of_mul_le_mul_right hm (by positivity)
      have hmul : 2 ^ (C - 2 * d) * Bperp.card ≤ A₀.card := by
        calc
          2 ^ (C - 2 * d) * Bperp.card ≤ 2 ^ (C - 2 * d) * 2 ^ d :=
            Nat.mul_le_mul_left _ hBperp_le
          _ = 2 ^ (C - 2 * d + d) := (pow_add 2 _ _).symm
          _ = 2 ^ (C - d) := by rw [show C - 2 * d + d = C - d by omega]
          _ ≤ A₀.card := h2Cd
      have hfin : 2 ^ (C - 2 * d) * (U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card ≤ U.card := by
        calc
          2 ^ (C - 2 * d) * (U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card
              ≤ 2 ^ (C - 2 * d) * (Bperp.card * (KU.filter (fun u => πA u = 0)).card) :=
                Nat.mul_le_mul_left _ (hsub1.trans hsub2)
          _ = (2 ^ (C - 2 * d) * Bperp.card) * (KU.filter (fun u => πA u = 0)).card := by ring
          _ ≤ A₀.card * (KU.filter (fun u => πA u = 0)).card := Nat.mul_le_mul_right _ hmul
          _ = KU.card := hKU_eq.symm
          _ = U.card := hUcard.symm
      exact Nat.mul_le_mul_right V.card hfin
    have hreal : (2 ^ (C - 2 * d) : ℝ) * ((U.filter (fun u₂ => πA (u₁.1 - u₂) ∈ Bperp)).card : ℝ) * V.card ≤
        (U.card : ℝ) * V.card := by exact_mod_cast hnat
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 ^ (C - 2 * d) : ℝ))]
    linarith [hreal]
  have hgs := gram_schmidt_approx M hM rowBound hrow0 hrow k
    (fun j u => sL u.1 * g j u.1) (fun j v => sR v.1 * h j v.1)
  have hcoe : ((Fintype.card ↥U : ℝ) * Fintype.card ↥V - k * rowBound) =
      (U.card : ℝ) * V.card * (1 - (k : ℝ) / (2 ^ (C - 2 * d) : ℝ)) := by
    simp only [Fintype.card_coe, rowBound]
    ring
  rw [hcoe] at hgs
  refine hgs.trans_eq ?_
  have hid_eq : ∑ u : ↥U, ∑ v : ↥V, (M u v - ∑ j : Fin k, (sL u.1 * g j u.1) * (sR v.1 * h j v.1)) ^ 2 =
      ∑ u : ↥U, ∑ v : ↥V, (sL u.1 * sR v.1 * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v.1)).val -
        ∑ j : Fin k, g j u.1 * h j v.1) ^ 2 := by
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    have hsq : (sL u.1 * sR v.1) ^ 2 = 1 := by rw [mul_pow, hsL, hsR, one_mul]
    have hmul : sL u.1 * sR v.1 * (M u v - ∑ j : Fin k, (sL u.1 * g j u.1) * (sR v.1 * h j v.1)) =
        sL u.1 * sR v.1 * M u v - ∑ j : Fin k, g j u.1 * h j v.1 := by
      rw [mul_sub, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      calc
        sL u.1 * sR v.1 * ((sL u.1 * g j u.1) * (sR v.1 * h j v.1))
            = (sL u.1 ^ 2) * (sR v.1 ^ 2) * (g j u.1 * h j v.1) := by ring
        _ = g j u.1 * h j v.1 := by rw [hsL, hsR]; ring
    have hpow : (sL u.1 * sR v.1 * M u v - ∑ j : Fin k, g j u.1 * h j v.1) ^ 2 =
        (M u v - ∑ j : Fin k, (sL u.1 * g j u.1) * (sR v.1 * h j v.1)) ^ 2 := by
      rw [← hmul, mul_pow, hsq, one_mul]
    exact hpow.symm
  rw [hid_eq]
  have h1 : ∀ u : ↥U, ∑ v ∈ (Finset.univ : Finset ↥V),
      (sL u.1 * sR v.1 * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v.1)).val - ∑ j : Fin k, g j u.1 * h j v.1) ^ 2 =
      ∑ v ∈ V, (sL u.1 * sR v * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v)).val - ∑ j : Fin k, g j u.1 * h j v) ^ 2 := by
    intro u
    rw [Finset.univ_eq_attach (s := V)]
    exact Finset.sum_attach V (fun v =>
      (sL u.1 * sR v * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v)).val - ∑ j : Fin k, g j u.1 * h j v) ^ 2)
  calc
    ∑ u ∈ (Finset.univ : Finset ↥U), ∑ v ∈ (Finset.univ : Finset ↥V),
        (sL u.1 * sR v.1 * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v.1)).val - ∑ j : Fin k, g j u.1 * h j v.1) ^ 2
        = ∑ u ∈ (Finset.univ : Finset ↥U), ∑ v ∈ V,
            (sL u.1 * sR v * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v)).val - ∑ j : Fin k, g j u.1 * h j v) ^ 2 :=
          Finset.sum_congr rfl fun u _ => h1 u
    _ = ∑ u ∈ U.attach, ∑ v ∈ V,
            (sL u.1 * sR v * (-1 : ℝ) ^ (zmodDot (πA u.1) (πB v)).val - ∑ j : Fin k, g j u.1 * h j v) ^ 2 := by
          rw [Finset.univ_eq_attach (s := U)]
    _ = ∑ u ∈ U, ∑ v ∈ V,
            (sL u * sR v * (-1 : ℝ) ^ (zmodDot (πA u) (πB v)).val - ∑ j : Fin k, g j u * h j v) ^ 2 :=
          Finset.sum_attach U (fun u => ∑ v ∈ V,
            (sL u * sR v * (-1 : ℝ) ^ (zmodDot (πA u) (πB v)).val - ∑ j : Fin k, g j u * h j v) ^ 2)

lemma precomp_ker_card {Cross A : Type*} [Fintype Cross] [Fintype A] [DecidableEq Cross] [DecidableEq A]
    (f : Cross → A) (hf : Function.Injective f) :
    let π : (A → ZMod 2) →+ (Cross → ZMod 2) :=
      { toFun := fun u e => u (f e)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    Fintype.card (A → ZMod 2) = 2 ^ Fintype.card Cross *
      ((Finset.univ : Finset (A → ZMod 2)).filter (fun u => π u = 0)).card := by
  classical
  intro π
  have himg : (Finset.univ : Finset (A → ZMod 2)).image π = Finset.univ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun a => if h : ∃ e, f e = a then y (Classical.choose h) else 0, ?_⟩
    ext e
    have hex : ∃ e', f e' = f e := ⟨e, rfl⟩
    dsimp [π]
    simp only [hex, dite_true]
    exact congrArg y (hf (Classical.choose_spec hex))
  have hcard := linear_image_ker_card (Finset.univ : Finset (A → ZMod 2))
    (Finset.mem_univ _) (fun _ _ _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) π
  rw [Finset.card_univ, himg, Finset.card_univ] at hcard
  conv_rhs at hcard => rw [Fintype.card_fun, ZMod.card]
  exact hcard

lemma leftCfg_fiber_card {q : ℕ} {S : Finset (Fin q)} {Cross : Type*}
    [Fintype Cross] [DecidableEq Cross]
    (f : Cross → {b : Fin q // b ∈ S} × Fin 4) (hf : Function.Injective f) (ξ : Cross → ZMod 2) :
    2 ^ Fintype.card Cross *
      ((Finset.univ : Finset (LeftCfg S)).filter (fun u => (fun e => u (f e).1 (f e).2) = ξ)).card =
      Fintype.card (LeftCfg S) := by
  classical
  let eL : LeftCfg S ≃+ (({b : Fin q // b ∈ S} × Fin 4) → ZMod 2) :=
    { toFun := fun u p => u p.1 p.2
      invFun := fun g b r => g (b, r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let π : (({b : Fin q // b ∈ S} × Fin 4) → ZMod 2) →+ (Cross → ZMod 2) :=
    { toFun := fun u e => u (f e)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hker := precomp_ker_card f hf
  have hsurj : ((Finset.univ : Finset (({b : Fin q // b ∈ S} × Fin 4) → ZMod 2)).filter
      (fun u => π u = ξ)).Nonempty := by
    refine ⟨fun p => if h : ∃ e, f e = p then ξ (Classical.choose h) else 0,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    ext e
    have hex : ∃ e', f e' = f e := ⟨e, rfl⟩
    dsimp [π]
    simp only [hex, dite_true]
    exact congrArg ξ (hf (Classical.choose_spec hex))
  have hfib_eq := linear_fiber_card_eq π hsurj
  have hbij : ((Finset.univ : Finset (LeftCfg S)).filter (fun u => (fun e => u (f e).1 (f e).2) = ξ)).card =
      ((Finset.univ : Finset (({b : Fin q // b ∈ S} × Fin 4) → ZMod 2)).filter (fun u => π u = ξ)).card := by
    apply Finset.card_bij (fun u _ => eL u)
    · intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
    · intro u₁ _ u₂ _ h; exact eL.injective h
    · intro g hg
      exact ⟨eL.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩,
        eL.apply_symm_apply g⟩
  rw [Fintype.card_congr eL.toEquiv, hbij, hfib_eq]
  exact hker.symm

lemma rightCfg_ker_card {q : ℕ} {S : Finset (Fin q)} {Cross : Type*} [Fintype Cross] [DecidableEq Cross]
    (f : Cross → {b : Fin q // b ∉ S} × Fin 4) (hf : Function.Injective f) :
    Fintype.card (RightCfg S) = 2 ^ Fintype.card Cross *
      ((Finset.univ : Finset (RightCfg S)).filter (fun v => (fun e => v (f e).1 (f e).2) = 0)).card := by
  classical
  let eR : RightCfg S ≃+ (({b : Fin q // b ∉ S} × Fin 4) → ZMod 2) :=
    { toFun := fun v p => v p.1 p.2
      invFun := fun g b r => g (b, r)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have hker := precomp_ker_card f hf
  have hbij : ((Finset.univ : Finset (RightCfg S)).filter (fun v => (fun e => v (f e).1 (f e).2) = 0)).card =
      ((Finset.univ : Finset (({b : Fin q // b ∉ S} × Fin 4) → ZMod 2)).filter
        (fun v => (fun e => v (f e)) = 0)).card := by
    apply Finset.card_bij (fun v _ => eR v)
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · intro v₁ _ v₂ _ h; exact eR.injective h
    · intro g hg
      exact ⟨eR.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩,
        eR.apply_symm_apply g⟩
  rw [Fintype.card_congr eR.toEquiv, hbij]
  exact hker

def runAsk {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E) (d : ℕ) : List Bool :=
  (List.range d).foldl (fun prev i => (decide (((ask i prev ∩ D).card % 2) = 1)) :: prev) []

lemma runAsk_succ {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E) (i : ℕ) :
    runAsk ask D (i + 1) = (decide (((ask i (runAsk ask D i) ∩ D).card % 2) = 1)) :: runAsk ask D i := by
  simp only [runAsk, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

def treeList : ∀ (d : ℕ), (Fin d → Bool) → List Bool
  | 0, _ => []
  | d + 1, τ => τ (Fin.last d) :: treeList d (fun j => τ j.castSucc)

def bitsOf {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E) : ∀ d : ℕ, Fin d → Bool
  | 0 => Fin.elim0
  | d + 1 => Fin.snoc (α := fun _ => Bool) (bitsOf ask D d)
      (decide (((ask d (runAsk ask D d) ∩ D).card % 2) = 1))

lemma bitsOf_eq_of_le {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E) :
    ∀ {m d : ℕ} (h : m ≤ d) (j : Fin m),
      bitsOf ask D d ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ = bitsOf ask D m j
  | m, 0, h, j => by have := Nat.eq_zero_of_le_zero h; subst this; rfl
  | m, d + 1, h, j => by
    by_cases hmd : m = d + 1
    · subst hmd; rfl
    · have hmd' : m ≤ d := by omega
      change Fin.snoc (α := fun _ => Bool) (bitsOf ask D d) _
        (Fin.castSucc ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmd'⟩) = bitsOf ask D m j
      rw [Fin.snoc_castSucc]
      exact bitsOf_eq_of_le ask D hmd' j

lemma treeList_bitsOf {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E) (d : ℕ) :
    treeList d (bitsOf ask D d) = runAsk ask D d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [runAsk_succ]
    dsimp only [treeList, bitsOf]
    rw [Fin.snoc_last]
    congr 1
    have hcast : (fun j : Fin d => Fin.snoc (α := fun _ => Bool) (bitsOf ask D d)
        (decide (((ask d (runAsk ask D d) ∩ D).card % 2) = 1)) j.castSucc) = bitsOf ask D d := by
      ext j; exact Fin.snoc_castSucc _ _ _
    rw [hcast, ih]

def prefixList {d : ℕ} (τ : Fin d → Bool) (i : Fin d) : List Bool :=
  treeList i.val (fun j => τ ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)

lemma bitsOf_eq_iff {E : Type*} [DecidableEq E] (ask : ℕ → List Bool → Finset E) (D : Finset E)
    (d : ℕ) (τ : Fin d → Bool) :
    bitsOf ask D d = τ ↔
      ∀ i : Fin d, decide (((ask i.val (prefixList τ i) ∩ D).card % 2) = 1) = τ i := by
  constructor
  · rintro rfl i
    dsimp only [prefixList]
    have hpre : (fun j : Fin i.val => bitsOf ask D d ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
        bitsOf ask D i.val := by
      ext j; exact bitsOf_eq_of_le ask D (Nat.le_of_lt i.isLt) j
    simp only [hpre, treeList_bitsOf]
    have hstep := bitsOf_eq_of_le ask D i.isLt (Fin.last i.val)
    dsimp only [bitsOf] at hstep
    rw [Fin.snoc_last] at hstep
    exact hstep.symm
  · intro hall
    have hm : ∀ (m : ℕ) (hm_le : m ≤ d) (j : Fin m),
        bitsOf ask D m j = τ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm_le⟩ := by
      intro m
      induction m with
      | zero => intro _ j; exact j.elim0
      | succ m ih =>
        intro hm_le j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · dsimp only [bitsOf]
          rw [Fin.snoc_last]
          have htree : runAsk ask D m = prefixList τ ⟨m, hm_le⟩ := by
            rw [← treeList_bitsOf ask D m]
            dsimp only [prefixList]
            congr 1
            ext r
            exact ih (Nat.le_of_lt hm_le) r
          simp only [htree]
          exact hall ⟨m, hm_le⟩
        · change Fin.snoc (α := fun _ => Bool) (bitsOf ask D m) _ j'.castSucc = _
          rw [Fin.snoc_castSucc]
          exact ih (Nat.le_of_lt hm_le) j'
    ext j
    exact hm d le_rfl j

lemma sum_split_sub {q : ℕ} (S : Finset (Fin q)) (f : Fin q → ZMod 2) :
    ∑ b : Fin q, f b = (∑ b : {b : Fin q // b ∈ S}, f b.1) + (∑ b : {b : Fin q // b ∉ S}, f b.1) := by
  classical
  have hs := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin q)) (· ∈ S) f).symm
  rw [hs]
  have h1 : ∑ b : {b : Fin q // b ∈ S}, f b.1 = ∑ b ∈ Finset.univ.filter (· ∈ S), f b := by
    apply Finset.sum_bij (fun b _ => b.1)
    · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have h2 : ∑ b : {b : Fin q // b ∉ S}, f b.1 = ∑ b ∈ Finset.univ.filter (· ∉ S), f b := by
    apply Finset.sum_bij (fun b _ => b.1)
    · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro b hb; exact ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [h1, h2]

lemma zmod2_eq_ite_iff (P : Prop) [Decidable P] (b : Bool) :
    (if P then (1 : ZMod 2) else 0) = (if b then (1 : ZMod 2) else 0) ↔ decide P = b := by
  by_cases hp : P <;> cases b <;> simp [hp]

lemma neg_one_pow_prod_zmod {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    ∏ x ∈ s, (-1 : ℝ) ^ (f x).val = (-1 : ℝ) ^ (∑ x ∈ s, f x).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_one_pow_zmod_add]

lemma neg_one_pow_sum_val_eq {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    (-1 : ℝ) ^ (∑ x ∈ s, (f x).val) = (-1 : ℝ) ^ (∑ x ∈ s, f x).val := by
  rw [← Finset.prod_pow_eq_pow_sum, neg_one_pow_prod_zmod]

lemma loss_lower_bound {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (d k : ℕ)
    (H : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))))
    (hH : H = (Finset.univ : Finset (Config q)).image (graphOf Q hLen L R π))
    (first second : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (hfirst : ∀ D, first D = D.filter (fun e => bankOf hq Q hLen L R π e ∈ S))
    (hsecond : ∀ D, second D = D.filter (fun e => bankOf hq Q hLen L R π e ∉ S))
    (target : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → ℝ)
    (htarget : ∀ z : Config q, target (graphOf Q hLen L R π z) =
      if totalCount π z % 2 = 0 then (-1 : ℝ) else 1)
    (ask : ℕ → List Bool → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (g h : Fin k → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → List Bool → ℝ)
    (decE : DecidableEq (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (decNat : ∀ a b : ℕ, Decidable (a = b)) :
    ((2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d) - k : ℕ) : ℝ) ≤
      ((2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d) : ℕ) : ℝ) *
      ((∑ D ∈ H,
        (target D - ∑ j : Fin k,
          g j (first D) ((List.range d).foldl (fun prev i =>
            (@decide (((@min (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (@Finset.instMin _ decE)
              (ask i prev) D).card % 2) = 1) (decNat _ _)) :: prev) []) *
          h j (second D) ((List.range d).foldl (fun prev i =>
            (@decide (((@min (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (@Finset.instMin _ decE)
              (ask i prev) D).card % 2) = 1) (decNat _ _)) :: prev) [])) ^ 2) /
        (H.card : ℝ)) := by
  have hde : decE = instDecidableEqProd := Subsingleton.elim _ _
  subst hde
  classical
  let width : ℕ := 2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d)
  have hdec_tr : ∀ D, (List.range d).foldl (fun prev i =>
      (@decide (((ask i prev ∩ D).card % 2) = 1) (decNat _ _)) :: prev) [] = runAsk ask D d := by
    intro D; dsimp only [runAsk]; congr 2; funext prev i; congr 1
    exact congrArg (@decide _) (Subsingleton.elim _ _)
  simp only [hdec_tr]
  set loss := (∑ D ∈ H,
    (target D - ∑ j : Fin k, g j (first D) (runAsk ask D d) * h j (second D) (runAsk ask D d)) ^ 2) /
    (H.card : ℝ)
  have hHcard : H.card = 16 ^ q := by
    rw [hH]; convert graphOf_card Q hLen L R π
  have hHpos : (0 : ℝ) < H.card := by rw [hHcard]; positivity
  by_cases hwk : width ≤ k
  · have hsub : ((width - k : ℕ) : ℝ) = 0 := by
      have : width - k = 0 := Nat.sub_eq_zero_of_le hwk
      rw [this]; rfl
    rw [hsub]
    dsimp only [loss]
    positivity
  have hkw : k < width := Nat.lt_of_not_ge hwk
  by_cases hk0 : k = 0
  · subst hk0
    have hloss1 : loss = 1 := by
      dsimp only [loss]
      have hterm : ∀ D ∈ H, (target D - ∑ j : Fin 0,
          g j (first D) (runAsk ask D d) *
          h j (second D) (runAsk ask D d)) ^ 2 = 1 := by
        intro D hD
        rw [hH] at hD; obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hD
        simp only [Fin.sum_univ_zero, sub_zero, htarget z]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, div_self hHpos.ne']
    rw [hloss1, mul_one, Nat.sub_zero]
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have h2_le_w : 2 ≤ width := by omega
  have hpos_exp : 0 < cutPerm q 1 S + cutPerm q π S - 2 * d := by
    by_contra hc
    have h0 : cutPerm q 1 S + cutPerm q π S - 2 * d = 0 := by omega
    have hw1 : width = 1 := by dsimp [width]; rw [h0]; norm_num
    omega
  have hd : 2 * d ≤ Fintype.card (Cross q π S) := by
    rw [cross_card]; omega
  have hC_sub : Fintype.card (Cross q π S) - 2 * d = cutPerm q 1 S + cutPerm q π S - 2 * d := by
    rw [cross_card]
  let πA : LeftCfg S →+ (Cross q π S → ZMod 2) :=
    { toFun := fun u e => u (crossLeft π S e).1 (crossLeft π S e).2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let πB : RightCfg S →+ (Cross q π S → ZMod 2) :=
    { toFun := fun v e => v (crossRight π S e).1 (crossRight π S e).2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hU_fib : Fintype.card (LeftCfg S) = 2 ^ Fintype.card (Cross q π S) *
      ((Finset.univ : Finset (LeftCfg S)).filter (fun u => πA u = 0)).card :=
    (leftCfg_fiber_card (crossLeft π S) (crossLeft_inj π S) 0).symm
  have hV_fib : Fintype.card (RightCfg S) = 2 ^ Fintype.card (Cross q π S) *
      ((Finset.univ : Finset (RightCfg S)).filter (fun v => πB v = 0)).card :=
    rightCfg_ker_card (crossRight π S) (crossRight_inj π S)
  have h2U : ∀ u : LeftCfg S, u + u = 0 := fun u => by ext b r; exact CharTwo.add_self_eq_zero _
  have h2V : ∀ v : RightCfg S, v + v = 0 := fun v => by ext b r; exact CharTwo.add_self_eq_zero _
  obtain ⟨sL, sR, hsL, hsR, hfac⟩ := target_factor π S
  let firstU : LeftCfg S → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
    fun u => first (graphOf Q hLen L R π (joinCfg S u (fun _ _ => 0)))
  let secondV : RightCfg S → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) :=
    fun v => second (graphOf Q hLen L R π (joinCfg S (fun _ _ => 0) v))
  have hfirst_eq : ∀ u v, first (graphOf Q hLen L R π (joinCfg S u v)) = firstU u := by
    intro u v
    dsimp only [firstU]
    rw [hfirst, hfirst]
    exact first_graphOf_indep hq Q hLen L R π S u v (fun _ _ => 0)
  have hsecond_eq : ∀ u v, second (graphOf Q hLen L R π (joinCfg S u v)) = secondV v := by
    intro u v
    dsimp only [secondV]
    rw [hsecond, hsecond]
    exact second_graphOf_indep hq Q hLen L R π S u (fun _ _ => 0) v
  let errUV : LeftCfg S → RightCfg S → ℝ := fun u v =>
    let D := graphOf Q hLen L R π (joinCfg S u v)
    let tr := runAsk ask D d
    (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2
  have hleaf : ∀ τ : Fin d → Bool,
      ∃ (φ : LeftCfg S →+ (Fin d → ZMod 2)) (ψ : RightCfg S →+ (Fin d → ZMod 2)) (cVec : Fin d → ZMod 2),
        ∀ u v, bitsOf ask (graphOf Q hLen L R π (joinCfg S u v)) d = τ ↔ φ u + ψ v = cVec := by
    intro τ
    have hq_aff := fun i : Fin d => graphOf_query_affine Q hLen L R π (ask i.val (prefixList τ i))
    choose c₀ coef haff using hq_aff
    let φ : LeftCfg S →+ (Fin d → ZMod 2) :=
      { toFun := fun u i => ∑ b : {b : Fin q // b ∈ S}, ∑ r : Fin 4, coef i b.1 r * u b r
        map_zero' := by ext i; simp
        map_add' := by
          intro u₁ u₂; ext i
          simp [mul_add, Finset.sum_add_distrib] }
    let ψ : RightCfg S →+ (Fin d → ZMod 2) :=
      { toFun := fun v i => ∑ b : {b : Fin q // b ∉ S}, ∑ r : Fin 4, coef i b.1 r * v b r
        map_zero' := by ext i; simp
        map_add' := by
          intro v₁ v₂; ext i
          simp [mul_add, Finset.sum_add_distrib] }
    let cVec : Fin d → ZMod 2 := fun i => (if τ i then (1 : ZMod 2) else 0) - c₀ i
    refine ⟨φ, ψ, cVec, fun u v => ?_⟩
    rw [bitsOf_eq_iff, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← @zmod2_eq_ite_iff _ (instDecidableEqNat _ _)]
    rw [haff i (joinCfg S u v)]
    have hsum_split : (∑ b : Fin q, ∑ r : Fin 4, coef i b r *
          (if joinCfg S u v b r then (1 : ZMod 2) else 0)) = φ u i + ψ v i := by
      rw [sum_split_sub S]
      congr 1
      · apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro r _
        dsimp only [joinCfg]
        simp only [b.2, dite_true]
        rcases zmod2_cases (u b r) with hu | hu <;> simp [hu]
      · apply Finset.sum_congr rfl; intro b _
        apply Finset.sum_congr rfl; intro r _
        dsimp only [joinCfg]
        simp only [b.2, dite_false]
        rcases zmod2_cases (v b r) with hv | hv <;> simp [hv]
    rw [hsum_split]
    dsimp only [cVec, Pi.add_apply]
    constructor
    · intro h
      rw [← h]; ring
    · intro h
      calc
        c₀ i + (φ u i + ψ v i) = c₀ i + ((if τ i then (1 : ZMod 2) else 0) - c₀ i) := by rw [h]
        _ = if τ i then (1 : ZMod 2) else 0 := by ring
  choose φT ψT cT hleaf_iff using hleaf
  have hpart_any : ∀ F : LeftCfg S → RightCfg S → ℝ,
      (∑ p : LeftCfg S × RightCfg S, F p.1 p.2) =
      ∑ τ : Fin d → Bool, ∑ w : Fin d → ZMod 2,
        ∑ u ∈ (Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w),
        ∑ v ∈ (Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w),
          F u v := by
    intro F
    rw [← Finset.sum_fiberwise Finset.univ
      (fun p : LeftCfg S × RightCfg S => bitsOf ask (graphOf Q hLen L R π (joinCfg S p.1 p.2)) d)
      (fun p => F p.1 p.2)]
    apply Finset.sum_congr rfl; intro τ _
    have hflt : (Finset.univ : Finset (LeftCfg S × RightCfg S)).filter
        (fun p => bitsOf ask (graphOf Q hLen L R π (joinCfg S p.1 p.2)) d = τ) =
        (Finset.univ : Finset (LeftCfg S × RightCfg S)).filter
          (fun p => φT τ p.1 + ψT τ p.2 = cT τ) :=
      Finset.filter_congr fun p _ => hleaf_iff τ p.1 p.2
    rw [hflt, ← Finset.sum_fiberwise
      ((Finset.univ : Finset (LeftCfg S × RightCfg S)).filter (fun p => φT τ p.1 + ψT τ p.2 = cT τ))
      (fun p => φT τ p.1) (fun p => F p.1 p.2)]
    apply Finset.sum_congr rfl; intro w _
    have hrect : ((Finset.univ : Finset (LeftCfg S × RightCfg S)).filter
        (fun p => φT τ p.1 + ψT τ p.2 = cT τ)).filter (fun p => φT τ p.1 = w) =
        ((Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w)) ×ˢ
        ((Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w)) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hadd, hu⟩
        refine ⟨hu, ?_⟩
        rw [← hadd, hu]; ring
      · rintro ⟨hu, hv⟩
        refine ⟨?_, hu⟩
        rw [hu, hv]; ring
    rw [hrect, Finset.sum_product]
  have hsum_err : ∑ D ∈ H,
      (let transcript := runAsk ask D d
       (target D - ∑ j : Fin k, g j (first D) transcript * h j (second D) transcript) ^ 2) =
      ∑ τ : Fin d → Bool, ∑ w : Fin d → ZMod 2,
        ∑ u ∈ (Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w),
        ∑ v ∈ (Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w),
          errUV u v := by
    have h1 : (∑ D ∈ H,
        (let transcript := runAsk ask D d
         (target D - ∑ j : Fin k, g j (first D) transcript * h j (second D) transcript) ^ 2)) =
        ∑ z : Config q,
          (let D := graphOf Q hLen L R π z
           let tr := runAsk ask D d
           (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2) := by
      rw [hH]; exact Finset.sum_image (fun x _ y _ hxy => graphOf_inj Q hLen L R π hxy)
    have h2 : (∑ z : Config q,
          (let D := graphOf Q hLen L R π z
           let tr := runAsk ask D d
           (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2)) =
        ∑ p : LeftCfg S × RightCfg S, errUV p.1 p.2 :=
      (Equiv.sum_comp (joinCfgEquiv S) (fun z =>
        let D := graphOf Q hLen L R π z
        let tr := runAsk ask D d
        (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2)).symm
    rw [h1, h2]
    exact hpart_any errUV
  have hsum_card : (H.card : ℝ) =
      ∑ τ : Fin d → Bool, ∑ w : Fin d → ZMod 2,
        (((Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w)).card : ℝ) *
        (((Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w)).card : ℝ) := by
    have hcard_eq : (H.card : ℝ) = ∑ _p : LeftCfg S × RightCfg S, (1 : ℝ) := by
      rw [hHcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        Fintype.card_congr (joinCfgEquiv S)]
      simp
    rw [hcard_eq, hpart_any (fun _ _ => (1 : ℝ))]
    apply Finset.sum_congr rfl; intro τ _
    apply Finset.sum_congr rfl; intro w _
    simp [Finset.sum_const, nsmul_eq_mul]
  have hbound_rect : ∀ (τ : Fin d → Bool) (w : Fin d → ZMod 2),
      (((Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w)).card : ℝ) *
        (((Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w)).card : ℝ) *
        (1 - (k : ℝ) / (width : ℝ)) ≤
      ∑ u ∈ (Finset.univ : Finset (LeftCfg S)).filter (fun u => φT τ u = w),
      ∑ v ∈ (Finset.univ : Finset (RightCfg S)).filter (fun v => ψT τ v = cT τ - w),
        errUV u v := by
    intro τ w
    have hcr := cross_rect_approx h2U h2V πA πB hU_fib hV_fib (φT τ) (ψT τ) w (cT τ - w)
      sL sR hsL hsR hd k (fun j u => g j (firstU u) (treeList d τ))
      (fun j v => h j (secondV v) (treeList d τ))
    dsimp only [width]
    rw [← hC_sub]
    push_cast at hcr ⊢
    refine hcr.trans_eq ?_
    apply Finset.sum_congr rfl; intro u hu
    apply Finset.sum_congr rfl; intro v hv
    have hu' : φT τ u = w := (Finset.mem_filter.mp hu).2
    have hv' : ψT τ v = cT τ - w := (Finset.mem_filter.mp hv).2
    have hbits : bitsOf ask (graphOf Q hLen L R π (joinCfg S u v)) d = τ :=
      (hleaf_iff τ u v).mpr (by rw [hu', hv']; ring)
    have htr : runAsk ask (graphOf Q hLen L R π (joinCfg S u v)) d = treeList d τ := by
      rw [← treeList_bitsOf, hbits]
    dsimp only [errUV]
    rw [htr, hfirst_eq u v, hsecond_eq u v, htarget (joinCfg S u v), hfac u v]
    simp only [πA, πB, zmodDot, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [neg_one_pow_sum_val_eq]
  have htotal : (H.card : ℝ) * (1 - (k : ℝ) / (width : ℝ)) ≤ (H.card : ℝ) * loss := by
    have hsum1 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → Bool))) fun τ _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → ZMod 2))) fun w _ => hbound_rect τ w
    simp_rw [← Finset.sum_mul] at hsum1
    rw [← hsum_card, ← hsum_err] at hsum1
    have hloss_mul : (H.card : ℝ) * loss = ∑ D ∈ H,
        let transcript := runAsk ask D d
        (target D - ∑ j : Fin k, g j (first D) transcript * h j (second D) transcript) ^ 2 := by
      dsimp only [loss]
      exact mul_div_cancel₀ _ hHpos.ne'
    rw [hloss_mul]
    exact hsum1
  have hdiv : 1 - (k : ℝ) / (width : ℝ) ≤ loss := le_of_mul_le_mul_left htotal hHpos
  have hwpos : (0 : ℝ) < width := by positivity
  have hmul := mul_le_mul_of_nonneg_left hdiv hwpos.le
  have hcast : (width : ℝ) * (1 - (k : ℝ) / (width : ℝ)) = ((width - k : ℕ) : ℝ) := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hwpos.ne', Nat.cast_sub (le_of_lt hkw)]
  linarith [hmul, hcast]

end RankLowerBound

section ProbesUpperBound

lemma zmod2_pair_split (x₀ x₁ y₀ y₁ t : ZMod 2) (ht : t = x₀ + y₁) :
    x₀ * y₀ + x₁ * y₁ = (t * x₁ + x₀ * x₁) + (t * y₀ + y₀ * y₁) := by
  rcases zmod2_cases x₀ with rfl | rfl <;>
    rcases zmod2_cases x₁ with rfl | rfl <;>
    rcases zmod2_cases y₀ with rfl | rfl <;>
    rcases zmod2_cases y₁ with rfl | rfl <;>
    subst ht <;> decide

def getNth : List Bool → ℕ → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => getNth bs n

lemma getNth_append_left (l₁ l₂ : List Bool) {n : ℕ} (hn : n < l₁.length) :
    getNth (l₁ ++ l₂) n = getNth l₁ n := by
  induction l₁ generalizing n with
  | nil => simp at hn
  | cons a l₁ ih =>
    cases n with
    | zero => rfl
    | succ n =>
      dsimp only [List.cons_append, getNth]
      exact ih (by simp at hn; omega)

lemma getNth_append_right (l : List Bool) (x : Bool) :
    getNth (l ++ [x]) l.length = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

lemma runAsk_const_length {E : Type*} [DecidableEq E] (probes : ℕ → Finset E) (D : Finset E) (d : ℕ) :
    (runAsk (fun j _ => probes j) D d).reverse.length = d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [runAsk_succ, List.reverse_cons, List.length_append, ih]
    rfl

lemma runAsk_const_getNth {E : Type*} [DecidableEq E] (probes : ℕ → Finset E) (D : Finset E) :
    ∀ (d i : ℕ), i < d →
      getNth (runAsk (fun j _ => probes j) D d).reverse i =
        decide (((probes i ∩ D).card % 2) = 1)
  | 0, _, hi => by omega
  | d + 1, i, hi => by
    rw [runAsk_succ, List.reverse_cons]
    by_cases hid : i < d
    · rw [getNth_append_left _ _ (by rw [runAsk_const_length]; exact hid)]
      exact runAsk_const_getNth probes D d i hid
    · have hieq : i = d := by omega
      subst hieq
      conv_lhs => arg 2; rw [← runAsk_const_length probes D i]
      exact getNth_append_right _ _

def pairRemEquiv (C d' : ℕ) (hd : 2 * d' ≤ C) :
    (Fin d' × Fin 2) ⊕ Fin (C - 2 * d') ≃ Fin C where
  toFun
    | .inl (i, p) => ⟨2 * i.val + p.val, by have := i.isLt; have := p.isLt; omega⟩
    | .inr r => ⟨2 * d' + r.val, by have := r.isLt; omega⟩
  invFun j :=
    if hj : j.val < 2 * d' then
      .inl (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
    else
      .inr ⟨j.val - 2 * d', by have := j.isLt; omega⟩
  left_inv
    | .inl (i, p) => by
      have h1 : 2 * i.val + p.val < 2 * d' := by have := i.isLt; have := p.isLt; omega
      simp only [h1, dite_true]
      congr 1
      ext <;> simp <;> have := p.isLt <;> omega
    | .inr r => by
      have h1 : ¬ (2 * d' + r.val < 2 * d') := by omega
      simp only [h1, dite_false]
      congr 1
      ext; simp
  right_inv j := by
    by_cases hj : j.val < 2 * d'
    · simp only [hj, dite_true]
      ext; simp; omega
    · simp only [hj, dite_false]
      ext; simp; omega

lemma sum_pair_rem {C d' : ℕ} (hd : 2 * d' ≤ C) (f : Fin C → ZMod 2) :
    ∑ j : Fin C, f j =
      (∑ i : Fin d', (f ⟨2 * i.val, by omega⟩ + f ⟨2 * i.val + 1, by omega⟩)) +
      (∑ r : Fin (C - 2 * d'), f ⟨2 * d' + r.val, by omega⟩) := by
  rw [← Equiv.sum_comp (pairRemEquiv C d' hd) f, Fintype.sum_sum_type]
  congr 1
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Fin.sum_univ_two]
    rfl

lemma loss_upper_bound {m q : ℕ} (hq : 0 < q) (Q : ℕ) (hLen : PathLength (Dlen q) Q = 2 * m + 1)
    (L R : Equiv.Perm (Fin (2 * m + 2))) (π : Equiv.Perm (Fin q)) (S : Finset (Fin q))
    (d k : ℕ)
    (H : Finset (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))))
    (hH : H = (Finset.univ : Finset (Config q)).image (graphOf Q hLen L R π))
    (first second : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (hfirst : ∀ D, first D = D.filter (fun e => bankOf hq Q hLen L R π e ∈ S))
    (hsecond : ∀ D, second D = D.filter (fun e => bankOf hq Q hLen L R π e ∉ S))
    (target : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → ℝ)
    (htarget : ∀ z : Config q, target (graphOf Q hLen L R π z) =
      if totalCount π z % 2 = 0 then (-1 : ℝ) else 1)
    (decE : DecidableEq (Fin (2 * m + 2) × Fin (2 * m + 2)))
    (decNat : ∀ a b : ℕ, Decidable (a = b)) :
    ∃ probes : ℕ → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)),
      (∀ i, (first (probes i)).card ≤ 1 ∧ (second (probes i)).card ≤ 1) ∧
      ∃ (g h : Fin k → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → List Bool → ℝ),
        ((2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d) : ℕ) : ℝ) *
        ((∑ D ∈ H,
          (target D - ∑ j : Fin k,
            g j (first D) ((List.range d).foldl (fun prev i =>
              (@decide (((@min (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (@Finset.instMin _ decE)
                (probes i) D).card % 2) = 1) (decNat _ _)) :: prev) []) *
            h j (second D) ((List.range d).foldl (fun prev i =>
              (@decide (((@min (Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) (@Finset.instMin _ decE)
                (probes i) D).card % 2) = 1) (decNat _ _)) :: prev) [])) ^ 2) /
          (H.card : ℝ)) =
        ((2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d) - k : ℕ) : ℝ) := by
  have hde : decE = instDecidableEqProd := Subsingleton.elim _ _
  subst hde
  classical
  let width : ℕ := 2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d)
  have hdec_tr : ∀ (probes : ℕ → Finset (Fin (2 * m + 2) × Fin (2 * m + 2))) D,
      (List.range d).foldl (fun prev i =>
        (@decide (((probes i ∩ D).card % 2) = 1) (decNat _ _)) :: prev) [] =
        runAsk (fun j _ => probes j) D d := by
    intro probes D; dsimp only [runAsk]; congr 2; funext prev i; congr 1
    exact congrArg (@decide _) (Subsingleton.elim _ _)
  let C := Fintype.card (Cross q π S)
  have hC_eq : C = cutPerm q 1 S + cutPerm q π S := cross_card π S
  have hC_even : C % 2 = 0 := by
    rw [hC_eq, Nat.add_mod, cutPerm_even 1 S, cutPerm_even π S]
  let d' := min d (C / 2)
  have hd'_le_d : d' ≤ d := min_le_left _ _
  have h2d'_le_C : 2 * d' ≤ C := by dsimp [d']; omega
  let mRem := C - 2 * d'
  have hmRem_eq : mRem = cutPerm q 1 S + cutPerm q π S - 2 * d := by
    rw [← hC_eq]; dsimp only [mRem, d']; omega
  have hw_eq : width = 2 ^ mRem := by dsimp only [width]; rw [hmRem_eq]
  let eEquiv : Fin C ≃ Cross q π S :=
    (Fintype.equivFin (Cross q π S)).symm
  let eRem : Fin mRem → Cross q π S := fun r => eEquiv ⟨2 * d' + r.val, by omega⟩
  have heRem_inj : Function.Injective eRem := by
    intro r₁ r₂ hr
    have := congrArg Fin.val (eEquiv.injective hr)
    exact Fin.ext (by dsimp at this; omega)
  let edgeL : Fin d' → Fin (2 * m + 2) × Fin (2 * m + 2) := fun i =>
    let e := eEquiv ⟨2 * i.val, by have := i.isLt; omega⟩
    witnessEdge Q hLen L R π (crossLeft π S e).1.1 (crossLeft π S e).2
  let edgeR : Fin d' → Fin (2 * m + 2) × Fin (2 * m + 2) := fun i =>
    let e := eEquiv ⟨2 * i.val + 1, by have := i.isLt; omega⟩
    witnessEdge Q hLen L R π (crossRight π S e).1.1 (crossRight π S e).2
  let probes : ℕ → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) := fun i =>
    if hi : i < d' then {edgeL ⟨i, hi⟩, edgeR ⟨i, hi⟩} else ∅
  refine ⟨probes, ?_, ?_⟩
  · intro i
    by_cases hi : i < d'
    · have hbankL : bankOf hq Q hLen L R π (edgeL ⟨i, hi⟩) ∈ S := by
        dsimp only [edgeL]
        rw [bankOf_witnessEdge]
        exact (crossLeft π S _).1.2
      have hbankR : bankOf hq Q hLen L R π (edgeR ⟨i, hi⟩) ∉ S := by
        dsimp only [edgeR]
        rw [bankOf_witnessEdge]
        exact (crossRight π S _).1.2
      have hfst : first (probes i) = {edgeL ⟨i, hi⟩} := by
        rw [hfirst]
        ext e
        simp only [probes, hi, dite_true, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hb⟩
          · rfl
          · exact False.elim (hbankR hb)
        · rintro rfl
          exact ⟨Or.inl rfl, hbankL⟩
      have hsnd : second (probes i) = {edgeR ⟨i, hi⟩} := by
        rw [hsecond]
        ext e
        simp only [probes, hi, dite_true, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hb⟩
          · exact False.elim (hb hbankL)
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, hbankR⟩
      rw [hfst, hsnd]
      simp
    · rw [hfirst, hsecond]
      simp [probes, hi]
  · obtain ⟨sL, sR, hsL, hsR, hfac⟩ := target_factor π S
    let trBit : List Bool → Fin d' → ZMod 2 := fun tr i =>
      if getNth tr.reverse i.val then 1 else 0
    let aL : LeftCfg S → Fin d' → ZMod 2 := fun u i =>
      let e := eEquiv ⟨2 * i.val, by have := i.isLt; omega⟩
      u (crossLeft π S e).1 (crossLeft π S e).2
    let aL1 : LeftCfg S → Fin d' → ZMod 2 := fun u i =>
      let e := eEquiv ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      u (crossLeft π S e).1 (crossLeft π S e).2
    let bR : RightCfg S → Fin d' → ZMod 2 := fun v i =>
      let e := eEquiv ⟨2 * i.val, by have := i.isLt; omega⟩
      v (crossRight π S e).1 (crossRight π S e).2
    let bR1 : RightCfg S → Fin d' → ZMod 2 := fun v i =>
      let e := eEquiv ⟨2 * i.val + 1, by have := i.isLt; omega⟩
      v (crossRight π S e).1 (crossRight π S e).2
    let signL : LeftCfg S → List Bool → ℝ := fun u tr =>
      sL u * (-1 : ℝ) ^ (∑ i : Fin d', (trBit tr i * aL1 u i + aL u i * aL1 u i).val)
    let signR : RightCfg S → List Bool → ℝ := fun v tr =>
      sR v * (-1 : ℝ) ^ (∑ i : Fin d', (trBit tr i * bR v i + bR v i * bR1 v i).val)
    have hsignL_sq : ∀ u tr, signL u tr ^ 2 = 1 := fun u tr => by
      dsimp only [signL]; rw [mul_pow, hsL, neg_one_pow_sq, one_mul]
    have hsignR_sq : ∀ v tr, signR v tr ^ 2 = 1 := fun v tr => by
      dsimp only [signR]; rw [mul_pow, hsR, neg_one_pow_sq, one_mul]
    let recoverL : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → LeftCfg S :=
      fun F b r => if witnessEdge Q hLen L R π b.1 r ∈ F then 1 else 0
    let recoverR : Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → RightCfg S :=
      fun G b r => if witnessEdge Q hLen L R π b.1 r ∈ G then 1 else 0
    have hrecL : ∀ u v, recoverL (first (graphOf Q hLen L R π (joinCfg S u v))) = u := by
      intro u v; ext b r
      dsimp only [recoverL]
      simp only [hfirst, Finset.mem_filter, bankOf_witnessEdge, b.2, and_true,
        witnessEdge_mem_graphOf, joinCfg, dite_true]
      rcases zmod2_cases (u b r) with h | h <;> simp [h]
    have hrecR : ∀ u v, recoverR (second (graphOf Q hLen L R π (joinCfg S u v))) = v := by
      intro u v; ext b r
      dsimp only [recoverR]
      simp only [hsecond, Finset.mem_filter, bankOf_witnessEdge, b.2,
        witnessEdge_mem_graphOf, joinCfg, dite_false]
      rcases zmod2_cases (v b r) with h | h <;> simp [h]
    have hvec_card : Fintype.card (Fin mRem → ZMod 2) = width := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hw_eq]
    let vecEquiv : Fin width ≃ (Fin mRem → ZMod 2) :=
      (finCongr hvec_card.symm).trans (Fintype.equivFin (Fin mRem → ZMod 2)).symm
    let aVec : LeftCfg S → Fin mRem → ZMod 2 := fun u r =>
      u (crossLeft π S (eRem r)).1 (crossLeft π S (eRem r)).2
    let bVec : RightCfg S → Fin mRem → ZMod 2 := fun v r =>
      v (crossRight π S (eRem r)).1 (crossRight π S (eRem r)).2
    let g : Fin k → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → List Bool → ℝ := fun j F tr =>
      if hj : j.val < width then
        signL (recoverL F) tr * (if aVec (recoverL F) = vecEquiv ⟨j.val, hj⟩ then 1 else 0)
      else 0
    let h : Fin k → Finset (Fin (2 * m + 2) × Fin (2 * m + 2)) → List Bool → ℝ := fun j G tr =>
      if hj : j.val < width then
        signR (recoverR G) tr *
          (-1 : ℝ) ^ (zmodDot (vecEquiv ⟨j.val, hj⟩) (bVec (recoverR G))).val
      else 0
    refine ⟨g, h, ?_⟩
    have htr_bit : ∀ u v (i : Fin d'),
        trBit (runAsk (fun j _ => probes j)
          (graphOf Q hLen L R π (joinCfg S u v)) d) i = aL u i + bR1 v i := by
      intro u v i
      dsimp only [trBit]
      rw [runAsk_const_getNth probes _ d i.val (lt_of_lt_of_le i.isLt hd'_le_d)]
      have hne_LR : edgeL i ≠ edgeR i := by
        intro heq
        have h1 : bankOf hq Q hLen L R π (edgeL i) ∈ S := by
          dsimp only [edgeL]; rw [bankOf_witnessEdge]; exact (crossLeft π S _).1.2
        have h2 : bankOf hq Q hLen L R π (edgeR i) ∉ S := by
          dsimp only [edgeR]; rw [bankOf_witnessEdge]; exact (crossRight π S _).1.2
        rw [heq] at h1; exact h2 h1
      have hmemL : edgeL i ∈ graphOf Q hLen L R π (joinCfg S u v) ↔ aL u i = 1 := by
        dsimp only [edgeL, aL]
        rw [witnessEdge_mem_graphOf]
        dsimp only [joinCfg]
        simp only [(crossLeft π S _).1.2, dite_true]
        rcases zmod2_cases (u _ _) with ha | ha <;> rw [ha] <;> decide
      have hmemR : edgeR i ∈ graphOf Q hLen L R π (joinCfg S u v) ↔ bR1 v i = 1 := by
        dsimp only [edgeR, bR1]
        rw [witnessEdge_mem_graphOf]
        dsimp only [joinCfg]
        simp only [(crossRight π S _).1.2, dite_false]
        rcases zmod2_cases (v _ _) with hb | hb <;> rw [hb] <;> decide
      have hid : probes i.val = {edgeL i, edgeR i} := by
        dsimp only [probes]; simp only [i.isLt, dite_true]
      rw [hid]
      rcases zmod2_cases (aL u i) with ha | ha <;>
        rcases zmod2_cases (bR1 v i) with hb | hb
      · have hL : edgeL i ∉ graphOf Q hLen L R π (joinCfg S u v) := by
          rw [hmemL, ha]; decide
        have hR : edgeR i ∉ graphOf Q hLen L R π (joinCfg S u v) := by
          rw [hmemR, hb]; decide
        have hem : ({edgeL i, edgeR i} ∩ graphOf Q hLen L R π (joinCfg S u v)) = ∅ := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
            Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> assumption
        simp [hem, ha, hb]
      · have hL : edgeL i ∉ graphOf Q hLen L R π (joinCfg S u v) := by
          rw [hmemL, ha]; decide
        have hR : edgeR i ∈ graphOf Q hLen L R π (joinCfg S u v) := hmemR.mpr hb
        have hsng : ({edgeL i, edgeR i} ∩ graphOf Q hLen L R π (joinCfg S u v)) = {edgeR i} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, he⟩
            · exact False.elim (hL he)
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, hR⟩
        simp [hsng, ha, hb]
      · have hL : edgeL i ∈ graphOf Q hLen L R π (joinCfg S u v) := hmemL.mpr ha
        have hR : edgeR i ∉ graphOf Q hLen L R π (joinCfg S u v) := by
          rw [hmemR, hb]; decide
        have hsng : ({edgeL i, edgeR i} ∩ graphOf Q hLen L R π (joinCfg S u v)) = {edgeL i} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, he⟩
            · rfl
            · exact False.elim (hR he)
          · rintro rfl; exact ⟨Or.inl rfl, hL⟩
        simp [hsng, ha, hb]
      · have hL : edgeL i ∈ graphOf Q hLen L R π (joinCfg S u v) := hmemL.mpr ha
        have hR : edgeR i ∈ graphOf Q hLen L R π (joinCfg S u v) := hmemR.mpr hb
        have hpair : ({edgeL i, edgeR i} ∩ graphOf Q hLen L R π (joinCfg S u v)) =
            {edgeL i, edgeR i} := by
          ext e; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · exact fun x => x.1
          · rintro (rfl | rfl) <;> [exact ⟨Or.inl rfl, hL⟩; exact ⟨Or.inr rfl, hR⟩]
        rw [hpair, Finset.card_pair hne_LR, ha, hb]
        have h11 : (1 + 1 : ZMod 2) = 0 := rfl
        simp [h11]
    have htarget_split : ∀ u v,
        let D := graphOf Q hLen L R π (joinCfg S u v)
        let tr := runAsk (fun j _ => probes j) D d
        target D = signL u tr * signR v tr *
          (-1 : ℝ) ^ (zmodDot (aVec u) (bVec v)).val := by
      intro u v D tr
      rw [htarget, hfac u v]
      have hdot_eq : (-1 : ℝ) ^ (∑ e : Cross q π S,
          (u (crossLeft π S e).1 (crossLeft π S e).2 *
           v (crossRight π S e).1 (crossRight π S e).2).val) =
          (-1 : ℝ) ^ (∑ i : Fin d', (trBit tr i * aL1 u i + aL u i * aL1 u i).val) *
          (-1 : ℝ) ^ (∑ i : Fin d', (trBit tr i * bR v i + bR v i * bR1 v i).val) *
          (-1 : ℝ) ^ (zmodDot (aVec u) (bVec v)).val := by
        rw [neg_one_pow_sum_val_eq, neg_one_pow_sum_val_eq, neg_one_pow_sum_val_eq]
        rw [← neg_one_pow_zmod_add, ← neg_one_pow_zmod_add]
        congr 2
        rw [← Equiv.sum_comp eEquiv, sum_pair_rem h2d'_le_C]
        dsimp only [zmodDot]
        rw [← Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        exact zmod2_pair_split (aL u i) (aL1 u i) (bR v i) (bR1 v i) (trBit tr i) (htr_bit u v i)
      rw [hdot_eq]
      dsimp only [signL, signR]
      ring
    have herr_UV : ∀ u v,
        let D := graphOf Q hLen L R π (joinCfg S u v)
        let tr := runAsk (fun j _ => probes j) D d
        (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2 =
          if (vecEquiv.symm (aVec u)).val < k then 0 else 1 := by
      intro u v D tr
      have hrecL' : recoverL (first D) = u := hrecL u v
      have hrecR' : recoverR (second D) = v := hrecR u v
      let i₀ := vecEquiv.symm (aVec u)
      have hsum_eq : ∑ j : Fin k, g j (first D) tr * h j (second D) tr =
          if hi₀ : i₀.val < k then
            signL u tr * signR v tr * (-1 : ℝ) ^ (zmodDot (aVec u) (bVec v)).val
          else 0 := by
        by_cases hi₀ : i₀.val < k
        · simp only [hi₀, dite_true]
          let j₀ : Fin k := ⟨i₀.val, hi₀⟩
          rw [Finset.sum_eq_single j₀]
          · dsimp only [g, h, j₀]
            simp only [i₀.isLt, dite_true, hrecL', hrecR']
            have hxi : vecEquiv ⟨i₀.val, i₀.isLt⟩ = aVec u := by
              change vecEquiv i₀ = aVec u
              exact vecEquiv.apply_symm_apply _
            rw [hxi]; simp
            ring
          · intro j _ hj
            dsimp only [g, h]
            by_cases hjw : j.val < width
            · simp only [hjw, dite_true, hrecL']
              have hne : aVec u ≠ vecEquiv ⟨j.val, hjw⟩ := by
                intro heq
                have := congrArg vecEquiv.symm heq
                rw [vecEquiv.symm_apply_apply] at this
                exact hj (Fin.ext (show j.val = j₀.val from (congrArg Fin.val this).symm))
              simp [hne]
            · simp [hjw]
          · intro hj; exact False.elim (hj (Finset.mem_univ _))
        · simp only [hi₀, dite_false]
          apply Finset.sum_eq_zero; intro j _
          dsimp only [g, h]
          by_cases hjw : j.val < width
          · simp only [hjw, dite_true, hrecL']
            have hne : aVec u ≠ vecEquiv ⟨j.val, hjw⟩ := by
              intro heq
              have := congrArg vecEquiv.symm heq
              rw [vecEquiv.symm_apply_apply] at this
              have hlt : i₀.val = j.val := congrArg Fin.val this
              exact hi₀ (hlt ▸ j.isLt)
            simp [hne]
          · simp [hjw]
      dsimp only [tr, D, i₀] at hsum_eq ⊢
      rw [hsum_eq, htarget_split u v]
      by_cases hi₀ : (vecEquiv.symm (aVec u)).val < k
      · simp [hi₀]
      · simp only [hi₀, dite_false, ite_false, sub_zero]
        rw [mul_pow, mul_pow, hsignL_sq, hsignR_sq, neg_one_pow_sq]
        norm_num
    have hHcard : H.card = 16 ^ q := by rw [hH]; convert graphOf_card Q hLen L R π
    have hHpos : (0 : ℝ) < H.card := by rw [hHcard]; positivity
    have hsum_H : (∑ D ∈ H,
        let tr := runAsk (fun j _ => probes j) D d
        (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2) =
        ∑ p : LeftCfg S × RightCfg S,
          (if (vecEquiv.symm (aVec p.1)).val < k then (0 : ℝ) else 1) := by
      have h1 : (∑ D ∈ H,
          let tr := runAsk (fun j _ => probes j) D d
          (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2) =
          ∑ z : Config q,
            let D := graphOf Q hLen L R π z
            let tr := runAsk (fun j _ => probes j) D d
            (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2 := by
        rw [hH]; exact Finset.sum_image (fun x _ y _ hxy => graphOf_inj Q hLen L R π hxy)
      have h2 : (∑ z : Config q,
            let D := graphOf Q hLen L R π z
            let tr := runAsk (fun j _ => probes j) D d
            (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2) =
          ∑ p : LeftCfg S × RightCfg S,
            let D := graphOf Q hLen L R π (joinCfg S p.1 p.2)
            let tr := runAsk (fun j _ => probes j) D d
            (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2 :=
        (Equiv.sum_comp (joinCfgEquiv S) (fun z =>
          let D := graphOf Q hLen L R π z
          let tr := runAsk (fun j _ => probes j) D d
          (target D - ∑ j : Fin k, g j (first D) tr * h j (second D) tr) ^ 2)).symm
      rw [h1, h2]
      apply Finset.sum_congr rfl; intro p _
      exact herr_UV p.1 p.2
    have hmul_sum : (width : ℝ) * (∑ p : LeftCfg S × RightCfg S,
          if (vecEquiv.symm (aVec p.1)).val < k then (0 : ℝ) else 1) =
        ((width - k : ℕ) : ℝ) * H.card := by
      rw [Fintype.sum_prod_type]
      have hconstR : ∀ u : LeftCfg S,
          (∑ _v : RightCfg S,
            if (vecEquiv.symm (aVec u)).val < k then (0 : ℝ) else 1) =
          if (vecEquiv.symm (aVec u)).val < k then 0 else (Fintype.card (RightCfg S) : ℝ) := by
        intro u
        split_ifs <;> simp
      simp_rw [hconstR]
      rw [← Finset.sum_fiberwise Finset.univ (fun u : LeftCfg S => vecEquiv.symm (aVec u))]
      have hfib_sum : ∀ i : Fin width,
          (width : ℝ) * (∑ _u ∈ Finset.univ.filter (fun u : LeftCfg S =>
              vecEquiv.symm (aVec u) = i),
            if (vecEquiv.symm (aVec _u)).val < k then 0 else (Fintype.card (RightCfg S) : ℝ)) =
          if i.val < k then 0 else (H.card : ℝ) := by
        intro i
        have hflt : Finset.univ.filter (fun u : LeftCfg S => vecEquiv.symm (aVec u) = i) =
            Finset.univ.filter (fun u : LeftCfg S => aVec u = vecEquiv i) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact vecEquiv.symm_apply_eq
        have hterm_eq : ∀ u ∈ Finset.univ.filter (fun u : LeftCfg S =>
            vecEquiv.symm (aVec u) = i),
            (if (vecEquiv.symm (aVec u)).val < k then (0 : ℝ) else (Fintype.card (RightCfg S) : ℝ)) =
            if i.val < k then 0 else (Fintype.card (RightCfg S) : ℝ) := by
          intro u hu
          rw [(Finset.mem_filter.mp hu).2]
        rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, hflt]
        by_cases hik : i.val < k
        · simp [hik]
        · simp only [hik, ite_false]
          have hfib_L := leftCfg_fiber_card
            (fun r => crossLeft π S (eRem r))
            ((crossLeft_inj π S).comp heRem_inj)
            (vecEquiv i)
          have hfib_L' : width * (Finset.univ.filter (fun u : LeftCfg S =>
              aVec u = vecEquiv i)).card = Fintype.card (LeftCfg S) := by
            simpa [Fintype.card_fin, hw_eq, aVec] using hfib_L
          have hfib_real : (width : ℝ) * (Finset.univ.filter (fun u : LeftCfg S =>
              aVec u = vecEquiv i)).card = (Fintype.card (LeftCfg S) : ℝ) := by
            exact_mod_cast hfib_L'
          have hH_prod : (H.card : ℝ) =
              (Fintype.card (LeftCfg S) : ℝ) *
              (Fintype.card (RightCfg S) : ℝ) := by
            rw [hHcard]
            have hc := Fintype.card_congr (joinCfgEquiv S)
            rw [Fintype.card_prod] at hc
            have hcfg : Fintype.card (Config q) = 16 ^ q := by
              simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
              rw [← pow_mul, pow_mul, show (2 ^ 4 : ℕ) = 16 by norm_num]
            rw [hcfg] at hc
            exact_mod_cast hc.symm
          calc
            (width : ℝ) * ((Finset.univ.filter (fun u : LeftCfg S =>
                aVec u = vecEquiv i)).card * (Fintype.card (RightCfg S) : ℝ))
                = ((width : ℝ) * (Finset.univ.filter (fun u : LeftCfg S =>
                    aVec u = vecEquiv i)).card) * (Fintype.card (RightCfg S) : ℝ) := by ring
            _ = (Fintype.card (LeftCfg S) : ℝ) *
                  (Fintype.card (RightCfg S) : ℝ) := by rw [hfib_real]
            _ = H.card := hH_prod.symm
      rw [Finset.mul_sum]
      simp_rw [hfib_sum]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
      congr 1
      congr 1
      rw [← Fintype.card_fin (width - k), ← Finset.card_univ]
      apply Finset.card_bij (fun i hi => ⟨i.val - k, by have hi' := (Finset.mem_filter.mp hi).2; have := i.isLt; omega⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : ¬ i₁.val < k := (Finset.mem_filter.mp hi₁).2
        have hi₂' : ¬ i₂.val < k := (Finset.mem_filter.mp hi₂).2
        have hv := congrArg Fin.val heq
        dsimp at hv
        exact Fin.ext (by omega)
      · intro r _
        refine ⟨⟨k + r.val, by have := r.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
        ext; dsimp; omega
    change (width : ℝ) * ((∑ D ∈ H,
        (target D - ∑ j : Fin k, g j (first D) ((List.range d).foldl (fun prev i =>
          (@decide (((probes i ∩ D).card % 2) = 1) (decNat _ _)) :: prev) []) *
        h j (second D) ((List.range d).foldl (fun prev i =>
          (@decide (((probes i ∩ D).card % 2) = 1) (decNat _ _)) :: prev) [])) ^ 2) / (H.card : ℝ)) =
      ((width - k : ℕ) : ℝ)
    simp only [hdec_tr]
    rw [hsum_H, ← mul_div_assoc, hmul_sum, mul_div_cancel_right₀ _ hHpos.ne']

end ProbesUpperBound

end

end PEqualNP.Outside.L_lib_3148_aux

theorem PEqualNP.Outside.L_lib_3148 : (letI : ∀ Z : Prop, Decidable Z := Classical.propDecidable
∀ m : ℕ,
  let len := 2*m+1
  let n := len+1
  let V := Fin n
  let E := V × V
  ∀ s l t r : V, s ≠ l → t ≠ r →
  let F := Finset.univ.filter (fun D : Finset E =>
    D.card = 2*len ∧ ∃ f : (Fin 2 × Fin (len+1)) ≃ (V ⊕ V),
      f (0,0) = Sum.inl s ∧ f (1,0) = Sum.inl l ∧
      ((f (0,Fin.last len) = Sum.inr t ∧ f (1,Fin.last len) = Sum.inr r) ∨
       (f (0,Fin.last len) = Sum.inr r ∧ f (1,Fin.last len) = Sum.inr t)) ∧
      ∀ (j : Fin 2) (i : Fin len), ∃ e ∈ D,
        (f (j,i.castSucc) = Sum.inl e.1 ∧ f (j,i.succ) = Sum.inr e.2) ∨
        (f (j,i.castSucc) = Sum.inr e.2 ∧ f (j,i.succ) = Sum.inl e.1))
  let good := fun D : Finset E =>
    ∃ (c p : Fin 3) (left right : V → Fin 3), c ≠ p ∧ left s ≠ p ∧ right t ≠ p ∧
      (∀ i, left i ≠ c ∧ right i ≠ c) ∧ ∀ e ∈ D, left e.1 ≠ right e.2
  ∀ q : ℕ, 64 ≤ q → 48*q+8 ≤ n →
    let B := Fin q
    let cut := fun (π : Equiv.Perm B) (S : Finset B) => (Finset.univ.filter
      (fun i : B => ¬ (π i ∈ S ↔ π (finRotate q i) ∈ S))).card
    ∃ (π : Equiv.Perm B) (bank : E → B) (H : Finset (Finset E)),
      H ⊆ F ∧ H.card = 16^q ∧
      (∀ name, n*n ≤ 2*q*(Finset.univ.filter (fun e : E => bank e = name)).card) ∧
      (∀ name, (H.image (fun D => D.filter (fun e => bank e = name))).card = 16) ∧
      (∀ S : Finset B, q ≤ 3*S.card → q ≤ 3*(q-S.card) → q/32 < cut 1 S + cut π S) ∧
      ∀ (S : Finset B) (d k : ℕ),
        let first := fun D : Finset E => D.filter (fun e => bank e ∈ S)
        let second := fun D : Finset E => D.filter (fun e => bank e ∉ S)
        let target := fun D : Finset E => if good D then (-1:ℝ) else 1
        let width := 2^(cut 1 S + cut π S - 2*d)
        let Q := ℕ → List Bool → Finset E
        let Features := Fin k → Finset E → List Bool → ℝ
        let loss := fun (ask : Q) (g h : Features) => (∑ D ∈ H,
          let transcript := (List.range d).foldl (fun prev i =>
            (decide (((ask i prev ∩ D).card % 2) = 1)) :: prev) []
          (target D - ∑ j : Fin k,
            g j (first D) transcript * h j (second D) transcript)^2) / (H.card : ℝ)
        (∀ ask g h, ((width-k : ℕ) : ℝ) ≤ (width : ℝ)*loss ask g h) ∧
        ∃ probes : ℕ → Finset E,
          (∀ i, (first (probes i)).card ≤ 1 ∧ (second (probes i)).card ≤ 1) ∧
          ∃ g h, (width : ℝ)*loss (fun i _ => probes i) g h = ((width-k : ℕ) : ℝ)) := by
  intro m len n V E s l t r hsl htr F good q hq hbig B cut
  open PEqualNP.Outside.L_lib_3148_aux in
  obtain ⟨Q, hLen⟩ : ∃ Q : ℕ, PathLength (Dlen q) Q = 2 * m + 1 := by
    refine ⟨(len - (3 * Dlen q + 4)) / 2, ?_⟩
    dsimp [PathLength, Dlen, len]
    have : 48 * q + 8 ≤ 2 * m + 2 := hbig
    omega
  obtain ⟨π, hπ⟩ := exists_cut_expander q hq
  obtain ⟨L, R, hs_lbl, hl_lbl, ht_lbl, hr_lbl⟩ :
      ∃ L R : Equiv.Perm (Fin (2 * m + 2)),
        buildLabel Q hLen L R (startPort 0) = .inl s ∧
        buildLabel Q hLen L R (startPort 1) = .inl l ∧
        buildLabel Q hLen L R (endPort 0) = .inr t ∧
        buildLabel Q hLen L R (endPort 1) = .inr r :=
    ⟨buildL Q hLen s l, buildR Q hLen t r,
      (buildL_starts Q hLen hsl _).1, (buildL_starts Q hLen hsl _).2,
      (buildR_ends Q hLen htr _).1, (buildR_ends Q hLen htr _).2⟩
  let bank := bankOf (by omega : 0 < q) Q hLen L R π
  let H := (Finset.univ : Finset (Config q)).image (graphOf Q hLen L R π)
  refine ⟨π, bank, H, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro D hD
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨hc, hf, _⟩ := buildGraph_realize π Q hLen s l t r L R hs_lbl hl_lbl ht_lbl hr_lbl z
    dsimp only [F]
    rw [@Finset.mem_filter _ _ (fun a => Classical.propDecidable _)]
    exact ⟨Finset.mem_univ _, hc, hf⟩
  · exact graphOf_card Q hLen L R π
  · intro name
    have hb := bank_size_bound hq hbig Q hLen L R π name
    dsimp only [n, len]
    convert hb
  · intro name
    have hb := bank_image_16 (by omega : 0 < q) Q hLen L R π name
    convert hb
  · intro S hS1 hS2
    have hcut_eq : ∀ ρ : Equiv.Perm B, cut ρ S = cutPerm q ρ S := fun ρ => rfl
    rw [hcut_eq 1, hcut_eq π]
    exact hπ S hS1 hS2
  · intro S d k first second target width Q' Features loss
    have hcut_eq : ∀ ρ : Equiv.Perm B, cut ρ S = cutPerm q ρ S := fun ρ => rfl
    have hwidth : width = 2 ^ (cutPerm q 1 S + cutPerm q π S - 2 * d) := by
      dsimp only [width]; rw [hcut_eq 1, hcut_eq π]
    have hfirst : ∀ D, first D = D.filter (fun e => bankOf (by omega : 0 < q) Q hLen L R π e ∈ S) := by
      intro D; ext e; simp [first, bank]
    have hsecond : ∀ D, second D = D.filter (fun e => bankOf (by omega : 0 < q) Q hLen L R π e ∉ S) := by
      intro D; ext e; simp [second, bank]
    have htarget : ∀ z : Config q, target (graphOf Q hLen L R π z) =
        if totalCount π z % 2 = 0 then (-1 : ℝ) else 1 := by
      intro z
      have hg := (buildGraph_realize π Q hLen s l t r L R hs_lbl hl_lbl ht_lbl hr_lbl z).2.2
      by_cases hgood : good (graphOf Q hLen L R π z)
      · have htot : totalCount π z % 2 = 0 := hg.mp hgood
        dsimp only [target]
        simp only [hgood, ite_true, htot]
      · have htot : totalCount π z % 2 ≠ 0 := fun h => hgood (hg.mpr h)
        dsimp only [target]
        simp only [hgood, ite_false, htot]
    have hH_eq : H = (Finset.univ : Finset (Config q)).image (graphOf Q hLen L R π) := by
      ext D; simp only [H, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro ask g h
      rw [hwidth]
      dsimp only [loss]
      exact loss_lower_bound (by omega : 0 < q) Q hLen L R π S d k H hH_eq first second hfirst hsecond
        target htarget ask g h (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b))
    · rw [hwidth]
      dsimp only [loss]
      obtain ⟨probes, hprobes, g, h, hloss⟩ := loss_upper_bound (by omega : 0 < q) Q hLen L R π S d k
        H hH_eq first second hfirst hsecond target htarget
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b))
      exact ⟨probes, hprobes, g, h, hloss⟩
