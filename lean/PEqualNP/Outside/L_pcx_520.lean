import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_520

set_option maxHeartbeats 800000 in
lemma ring_of_sets_cubes {α : Type*} [DecidableEq α] (O : Finset α) (sz : α → ℕ)
    (hsz : ∀ o ∈ O, 2 ≤ sz o) (q e k : ℕ) (he : e ≤ 1) (hk : 1 ≤ k) (hkq : k ≤ q)
    (hsum : O.sum sz ≤ 2 * q + e)
    (L : Finset (Finset α)) (hLsub : ∀ X ∈ L, X ⊆ O)
    (hLinter : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L)
    (hLunion : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L)
    (hLcard : 2 ^ (q - k) < L.card) :
    (L.filter fun X => ¬ ∃ (F : Finset α), F ⊆ O ∧ (∀ o ∈ F, sz o = 2) ∧
      q ≤ F.card + 6 * k + e ∧ ∀ Z ⊆ F, (X \ F) ∪ Z ∈ L).card ≤ 2 ^ (q - k) := by
  classical
  let O2 := O.filter fun o => sz o = 2
  let O3 := O.filter fun o => 3 ≤ sz o
  have hO_part : O = O2 ∪ O3 := by
    ext o
    simp only [O2, O3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ho
      have := hsz o ho
      by_cases h2 : sz o = 2
      · exact Or.inl ⟨ho, h2⟩
      · exact Or.inr ⟨ho, by omega⟩
    · rintro (⟨ho, _⟩ | ⟨ho, _⟩) <;> exact ho
  have hO_disj : Disjoint O2 O3 := by
    rw [Finset.disjoint_left]
    intro o h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hcard_O : 2 * O2.card + 3 * O3.card ≤ 2 * q + e := by
    have h1 : 2 * O2.card ≤ O2.sum sz := by
      have : O2.sum sz = O2.sum (fun _ => 2) := Finset.sum_congr rfl fun o ho => (Finset.mem_filter.mp ho).2
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : 3 * O3.card ≤ O3.sum sz := by
      have := Finset.sum_le_sum (s := O3) (f := fun _ => 3) (g := sz) fun o ho => (Finset.mem_filter.mp ho).2
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
    have h3 : O2.sum sz + O3.sum sz = O.sum sz := by
      rw [hO_part, Finset.sum_union hO_disj]
    omega
  let comp (o1 o2 : α) : Prop :=
    (∀ X ∈ L, o1 ∈ X → o2 ∈ X) ∨ (∀ X ∈ L, o2 ∈ X → o1 ∈ X)
  let validM (M : Finset (Finset α)) : Prop :=
    (∀ P ∈ M, P ⊆ O2 ∧ P.card = 2 ∧ ∃ o1 o2, o1 ≠ o2 ∧ P = {o1, o2} ∧ comp o1 o2) ∧
    (∀ P ∈ M, ∀ Q ∈ M, P ≠ Q → Disjoint P Q)
  let allM := O2.powerset.powerset.filter validM
  have hemptyM : (∅ : Finset (Finset α)) ∈ allM := by
    simp only [allM, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and, validM]
    exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image allM Finset.card ⟨∅, hemptyM⟩
  have hM_valid : validM M := (Finset.mem_filter.mp hM_mem).2
  let m := M.card
  let BM := M.biUnion id
  have hBM_sub : BM ⊆ O2 := by
    intro o ho
    obtain ⟨P, hPM, hoP⟩ := Finset.mem_biUnion.mp ho
    exact (hM_valid.1 P hPM).1 hoP
  have hBM_card : BM.card = 2 * m := by
    dsimp only [BM]
    rw [Finset.card_biUnion (s := M) (t := id) (fun P hP Q hQ hne => hM_valid.2 P hP Q hQ hne)]
    have : M.sum (fun P => (id P).card) = M.sum (fun _ => 2) :=
      Finset.sum_congr rfl fun P hP => (hM_valid.1 P hP).2.1
    simpa [m, Finset.sum_const, smul_eq_mul, mul_comm] using this
  let B := BM ∪ O3
  have hBM_O3_disj : Disjoint BM O3 := Disjoint.mono_left hBM_sub hO_disj
  let R := O2 \ BM
  have hR_card : R.card = O2.card - 2 * m := by
    rw [Finset.card_sdiff_of_subset hBM_sub, hBM_card]
  have h2m_le : 2 * m ≤ O2.card := by
    rw [← hBM_card]; exact Finset.card_le_card hBM_sub
  have hO_eq_BR : O = B ∪ R := by
    rw [hO_part]
    ext o
    simp only [B, R, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · by_cases hbm : o ∈ BM
        · exact Or.inl (Or.inl hbm)
        · exact Or.inr ⟨h, hbm⟩
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | ⟨h, _⟩)
      · exact Or.inl (hBM_sub h)
      · exact Or.inr h
      · exact Or.inl h
  have hBR_disj : Disjoint B R := by
    rw [Finset.disjoint_left]
    intro o hB hR
    have ⟨ho2, hnbm⟩ := Finset.mem_sdiff.mp hR
    rcases Finset.mem_union.mp hB with hbm | ho3
    · exact hnbm hbm
    · exact Finset.disjoint_left.mp hO_disj ho2 ho3
  have hR_incomp : ∀ o1 ∈ R, ∀ o2 ∈ R, o1 ≠ o2 → ¬ comp o1 o2 := by
    intro o1 ho1 o2 ho2 hne hcomp
    let P : Finset α := {o1, o2}
    have hPsub : P ⊆ O2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (Finset.mem_sdiff.mp ho1).1
      · rw [Finset.mem_singleton.mp hx]; exact (Finset.mem_sdiff.mp ho2).1
    have hPcard : P.card = 2 := Finset.card_pair hne
    have hPdisj : ∀ Q ∈ M, Disjoint P Q := by
      intro Q hQM
      rw [Finset.disjoint_left]
      intro x hxP hxQ
      have hxBM : x ∈ BM := Finset.mem_biUnion.mpr ⟨Q, hQM, hxQ⟩
      rcases Finset.mem_insert.mp hxP with rfl | hx
      · exact (Finset.mem_sdiff.mp ho1).2 hxBM
      · rw [Finset.mem_singleton.mp hx] at hxBM; exact (Finset.mem_sdiff.mp ho2).2 hxBM
    have hPnotM : P ∉ M := by
      intro hPM
      have h1 : o1 ∈ BM := Finset.mem_biUnion.mpr ⟨P, hPM, Finset.mem_insert_self _ _⟩
      exact (Finset.mem_sdiff.mp ho1).2 h1
    have hM'mem : insert P M ∈ allM := by
      simp only [allM, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_, ?_⟩
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQM
        · exact Finset.mem_powerset.mpr hPsub
        · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1) hQM
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQM
        · exact ⟨hPsub, hPcard, o1, o2, hne, rfl, hcomp⟩
        · exact hM_valid.1 Q hQM
      · intro Q1 hQ1 Q2 hQ2 hQne
        rcases Finset.mem_insert.mp hQ1 with rfl | h1
        · rcases Finset.mem_insert.mp hQ2 with rfl | h2
          · exact (hQne rfl).elim
          · exact hPdisj Q2 h2
        · rcases Finset.mem_insert.mp hQ2 with rfl | h2
          · exact (hPdisj Q1 h1).symm
          · exact hM_valid.2 Q1 h1 Q2 h2 hQne
    have hle := hM_max (insert P M) hM'mem
    rw [Finset.card_insert_of_notMem hPnotM] at hle
    omega
  let projB : Finset (Finset α) := L.image (· ∩ B)
  have hprojB_card : projB.card ≤ 3 ^ m * 2 ^ O3.card := by
    let f : Finset α → (∀ P : { P // P ∈ M }, Finset α) × Finset α :=
      fun Y => (fun P => Y ∩ P.1, Y ∩ O3)
    have hf_inj : Set.InjOn f projB := by
      intro Y1 hY1 Y2 hY2 heq
      have h1 : Y1 ⊆ B := by
        obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hY1
        exact Finset.inter_subset_right
      have h2 : Y2 ⊆ B := by
        obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hY2
        exact Finset.inter_subset_right
      ext o
      by_cases hoB : o ∈ B
      · rcases Finset.mem_union.mp hoB with hoBM | ho3
        · obtain ⟨P, hPM, hoP⟩ := Finset.mem_biUnion.mp hoBM
          have hPeq := congrFun (congrArg Prod.fst heq) ⟨P, hPM⟩
          have h1 := Finset.ext_iff.mp hPeq o
          simp only [f, Finset.mem_inter] at h1
          exact ⟨fun h => (h1.mp ⟨h, hoP⟩).1, fun h => (h1.mpr ⟨h, hoP⟩).1⟩
        · have hO3eq := congrArg Prod.snd heq
          have h1 := Finset.ext_iff.mp hO3eq o
          simp only [f, Finset.mem_inter, ho3, and_true] at h1
          exact h1
      · constructor
        · intro h; exact (hoB (h1 h)).elim
        · intro h; exact (hoB (h2 h)).elim
    let allowedP (P : { P // P ∈ M }) : Finset (Finset α) :=
      (L.image (· ∩ P.1))
    have hallow_card : ∀ P : { P // P ∈ M }, (allowedP P).card ≤ 3 := by
      intro ⟨P, hPM⟩
      obtain ⟨_, _, o1, o2, hne, hPeq, hcomp⟩ := hM_valid.1 P hPM
      have hsub : allowedP ⟨P, hPM⟩ ⊆ P.powerset := by
        intro Z hZ
        obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hZ
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      have hPcard4 : P.powerset.card = 4 := by
        rw [Finset.card_powerset, hPeq, Finset.card_pair hne]; norm_num
      rcases hcomp with h12 | h21
      · have hnot : ({o1} : Finset α) ∉ allowedP ⟨P, hPM⟩ := by
          intro hmem
          obtain ⟨X, hXL, hXeq⟩ := Finset.mem_image.mp hmem
          have ho1X : o1 ∈ X := (Finset.mem_inter.mp (hXeq.symm ▸ Finset.mem_singleton_self o1)).1
          have ho2X : o2 ∈ X := h12 X hXL ho1X
          have ho2P : o2 ∈ P := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self o2)
          have : o2 ∈ ({o1} : Finset α) := hXeq ▸ Finset.mem_inter.mpr ⟨ho2X, ho2P⟩
          exact hne (Finset.mem_singleton.mp this).symm
        have hmem4 : ({o1} : Finset α) ∈ P.powerset := by
          rw [Finset.mem_powerset, hPeq]; intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self _ _
        have hlt : (allowedP ⟨P, hPM⟩).card < P.powerset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hmem4)⟩)
        omega
      · have hnot : ({o2} : Finset α) ∉ allowedP ⟨P, hPM⟩ := by
          intro hmem
          obtain ⟨X, hXL, hXeq⟩ := Finset.mem_image.mp hmem
          have ho2X : o2 ∈ X := (Finset.mem_inter.mp (hXeq.symm ▸ Finset.mem_singleton_self o2)).1
          have ho1X : o1 ∈ X := h21 X hXL ho2X
          have ho1P : o1 ∈ P := hPeq ▸ Finset.mem_insert_self _ _
          have : o1 ∈ ({o2} : Finset α) := hXeq ▸ Finset.mem_inter.mpr ⟨ho1X, ho1P⟩
          exact hne (Finset.mem_singleton.mp this)
        have hmem4 : ({o2} : Finset α) ∈ P.powerset := by
          rw [Finset.mem_powerset, hPeq]; intro x hx; rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hlt : (allowedP ⟨P, hPM⟩).card < P.powerset.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hmem4)⟩)
        omega
    let target := (Fintype.piFinset allowedP) ×ˢ O3.powerset
    have hf_maps : ∀ Y ∈ projB, f Y ∈ target := by
      intro Y hY
      obtain ⟨X, hXL, rfl⟩ := Finset.mem_image.mp hY
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun P => ?_, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      have hPsubB : P.1 ⊆ B := fun o ho => Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨P.1, P.2, ho⟩)
      have heq : (X ∩ B) ∩ P.1 = X ∩ P.1 := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hPsubB]
      exact Finset.mem_image.mpr ⟨X, hXL, heq.symm⟩
    calc projB.card
        ≤ target.card := Finset.card_le_card_of_injOn f hf_maps hf_inj
      _ = (∏ P : { P // P ∈ M }, (allowedP P).card) * O3.powerset.card := by
          rw [Finset.card_product, Fintype.card_piFinset]
      _ ≤ (∏ _P : { P // P ∈ M }, 3) * 2 ^ O3.card := by
          rw [Finset.card_powerset]
          exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun P _ => hallow_card P)
      _ = 3 ^ m * 2 ^ O3.card := by
          simp [m, Finset.prod_const]
  have hL_le : L.card ≤ 3 ^ m * 2 ^ O3.card * 2 ^ R.card := by
    have hfib : L.card = ∑ Y ∈ projB, (L.filter fun X => X ∩ B = Y).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext X
        simp only [Finset.mem_biUnion, Finset.mem_filter, projB, Finset.mem_image]
        exact ⟨fun h => ⟨X ∩ B, ⟨X, h, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
      · intro Y1 _ Y2 _ hne
        show Disjoint _ _
        rw [Finset.disjoint_left]
        intro X h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hfib_le : ∀ Y ∈ projB, (L.filter fun X => X ∩ B = Y).card ≤ 2 ^ R.card := by
      intro Y _
      have hinj : Set.InjOn (· ∩ R) (L.filter fun X => X ∩ B = Y) := by
        intro X1 h1 X2 h2 heq
        have hX1sub := hLsub X1 (Finset.mem_filter.mp h1).1
        have hX2sub := hLsub X2 (Finset.mem_filter.mp h2).1
        have hB1 := (Finset.mem_filter.mp h1).2
        have hB2 := (Finset.mem_filter.mp h2).2
        ext o
        by_cases hoO : o ∈ O
        · rw [hO_eq_BR] at hoO
          rcases Finset.mem_union.mp hoO with hoB | hoR
          · have := Finset.ext_iff.mp (hB1.trans hB2.symm) o; simpa [hoB] using this
          · have := Finset.ext_iff.mp heq o; simpa [hoR] using this
        · exact ⟨fun h => (hoO (hX1sub h)).elim, fun h => (hoO (hX2sub h)).elim⟩
      have hmaps : ∀ X ∈ L.filter (fun X => X ∩ B = Y), X ∩ R ∈ R.powerset :=
        fun _ _ => Finset.mem_powerset.mpr Finset.inter_subset_right
      calc (L.filter fun X => X ∩ B = Y).card
          ≤ R.powerset.card := Finset.card_le_card_of_injOn (· ∩ R) hmaps hinj
        _ = 2 ^ R.card := Finset.card_powerset R
    calc L.card
        = ∑ Y ∈ projB, (L.filter fun X => X ∩ B = Y).card := hfib
      _ ≤ ∑ _Y ∈ projB, 2 ^ R.card := Finset.sum_le_sum hfib_le
      _ = projB.card * 2 ^ R.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 3 ^ m * 2 ^ O3.card * 2 ^ R.card := Nat.mul_le_mul_right _ hprojB_card
  have hprojB_bound : 3 ^ m * 2 ^ O3.card ≤ 2 ^ (5 * k + e) := by
    have hgt : 2 ^ (q - k) < 3 ^ m * 2 ^ O3.card * 2 ^ R.card := lt_of_lt_of_le hLcard hL_le
    have hpow_comb : 2 ^ O3.card * 2 ^ R.card = 2 ^ (O3.card + R.card) := (pow_add 2 _ _).symm
    rw [mul_assoc, hpow_comb] at hgt
    have hsq : (2 ^ (q - k)) ^ 2 < (3 ^ m * 2 ^ (O3.card + R.card)) ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
    have h2exp : 2 * (O3.card + R.card) + (O3.card + 4 * m) ≤ 2 * q + e := by omega
    have hLHS : (3 ^ m * 2 ^ (O3.card + R.card)) ^ 2 * 2 ^ (O3.card + 4 * m) ≤ 9 ^ m * 2 ^ (2 * q + e) := by
      have h1 : (3 ^ m * 2 ^ (O3.card + R.card)) ^ 2 = 9 ^ m * 2 ^ (2 * (O3.card + R.card)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, show 3 ^ 2 = 9 by norm_num, mul_comm (O3.card + R.card) 2]
      rw [h1, mul_assoc, ← pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h2exp)
    have hRHS : (2 ^ (q - k)) ^ 2 * 2 ^ (2 * k) = 2 ^ (2 * q) := by
      rw [← pow_mul, ← pow_add, show (q - k) * 2 + 2 * k = 2 * q by omega]
    have hstrict : 2 ^ (2 * q) * 2 ^ (O3.card + 4 * m) < 9 ^ m * 2 ^ (2 * q + e) * 2 ^ (2 * k) := by
      have h1 : (2 ^ (q - k)) ^ 2 * 2 ^ (O3.card + 4 * m) < 9 ^ m * 2 ^ (2 * q + e) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hsq (by positivity)) hLHS
      have h2 := Nat.mul_lt_mul_of_pos_right h1 (by positivity : 0 < 2 ^ (2 * k))
      calc 2 ^ (2 * q) * 2 ^ (O3.card + 4 * m)
          = (2 ^ (q - k)) ^ 2 * 2 ^ (O3.card + 4 * m) * 2 ^ (2 * k) := by
            rw [← hRHS]; ring
        _ < 9 ^ m * 2 ^ (2 * q + e) * 2 ^ (2 * k) := h2
    have hkey : 16 ^ m * 2 ^ O3.card < 9 ^ m * 2 ^ (2 * k + e) := by
      have h2q_pos : 0 < 2 ^ (2 * q) := by positivity
      have h1 : 2 ^ (2 * q) * (16 ^ m * 2 ^ O3.card) < 2 ^ (2 * q) * (9 ^ m * 2 ^ (2 * k + e)) := by
        have hL1 : 2 ^ (2 * q) * (16 ^ m * 2 ^ O3.card) = 2 ^ (2 * q) * 2 ^ (O3.card + 4 * m) := by
          rw [pow_add, show 2 ^ (4 * m) = 16 ^ m by rw [pow_mul]; norm_num]; ring
        have hR1 : 2 ^ (2 * q) * (9 ^ m * 2 ^ (2 * k + e)) = 9 ^ m * 2 ^ (2 * q + e) * 2 ^ (2 * k) := by
          rw [pow_add, pow_add]; ring
        rw [hL1, hR1]; exact hstrict
      exact Nat.lt_of_mul_lt_mul_left h1
    have hkey2 : (16 ^ m * 2 ^ O3.card) ^ 2 < (9 ^ m * 2 ^ (2 * k + e)) ^ 2 :=
      Nat.pow_lt_pow_left hkey (by norm_num)
    have h3_le : (3 ^ m * 2 ^ O3.card) * (9 ^ m) ^ 2 ≤ (16 ^ m * 2 ^ O3.card) ^ 2 := by
      have h1 : (3 ^ m * 2 ^ O3.card) * (9 ^ m) ^ 2 = (3 * 81) ^ m * 2 ^ O3.card := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, show 9 ^ 2 = 81 by norm_num]; ring
      have h2 : (16 ^ m * 2 ^ O3.card) ^ 2 = 256 ^ m * (2 ^ O3.card) ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, show 16 ^ 2 = 256 by norm_num]
      rw [h1, h2]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) m) (by nlinarith [Nat.one_le_pow O3.card 2 (by norm_num)])
    have hfin : (3 ^ m * 2 ^ O3.card) * (9 ^ m) ^ 2 < (2 ^ (2 * k + e)) ^ 2 * (9 ^ m) ^ 2 := by
      calc (3 ^ m * 2 ^ O3.card) * (9 ^ m) ^ 2
          ≤ (16 ^ m * 2 ^ O3.card) ^ 2 := h3_le
        _ < (9 ^ m * 2 ^ (2 * k + e)) ^ 2 := hkey2
        _ = (2 ^ (2 * k + e)) ^ 2 * (9 ^ m) ^ 2 := by rw [mul_pow, mul_comm]
    have h9pos : 0 < (9 ^ m) ^ 2 := by positivity
    have hlt2 := Nat.lt_of_mul_lt_mul_right hfin
    have hpow2 : (2 ^ (2 * k + e)) ^ 2 ≤ 2 ^ (5 * k + e) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_of_lt (lt_of_lt_of_le hlt2 hpow2)
  have hfib_cube : ∀ Y ∈ projB, ∃ (Xmin F : Finset α), F ⊆ R ∧
      (L.filter fun X => X ∩ B = Y) = F.powerset.image (fun Z => Xmin ∪ Z) ∧
      Disjoint Xmin F := by
    intro Y hY
    let LY := L.filter fun X => X ∩ B = Y
    have hLY_ne : LY.Nonempty := by
      obtain ⟨X, hXL, hXB⟩ := Finset.mem_image.mp hY
      exact ⟨X, Finset.mem_filter.mpr ⟨hXL, hXB⟩⟩
    have hLY_inter : ∀ X1 ∈ LY, ∀ X2 ∈ LY, X1 ∩ X2 ∈ LY := by
      intro X1 h1 X2 h2
      refine Finset.mem_filter.mpr ⟨hLinter X1 (Finset.mem_filter.mp h1).1 X2 (Finset.mem_filter.mp h2).1, ?_⟩
      ext o
      have h1o := Finset.ext_iff.mp (Finset.mem_filter.mp h1).2 o
      have h2o := Finset.ext_iff.mp (Finset.mem_filter.mp h2).2 o
      simp only [Finset.mem_inter] at h1o h2o ⊢
      tauto
    have hLY_union : ∀ X1 ∈ LY, ∀ X2 ∈ LY, X1 ∪ X2 ∈ LY := by
      intro X1 h1 X2 h2
      refine Finset.mem_filter.mpr ⟨hLunion X1 (Finset.mem_filter.mp h1).1 X2 (Finset.mem_filter.mp h2).1, ?_⟩
      rw [Finset.union_inter_distrib_right, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, Finset.union_self]
    have hmin_ex : ∃ Xmin ∈ LY, ∀ X ∈ LY, Xmin ⊆ X := by
      obtain ⟨Xmin, hXmin, hmin⟩ := Finset.exists_min_image LY Finset.card hLY_ne
      refine ⟨Xmin, hXmin, fun X hX => ?_⟩
      have hi := hLY_inter Xmin hXmin X hX
      have hcard_le := hmin (Xmin ∩ X) hi
      have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcard_le
      rw [← heq]; exact Finset.inter_subset_right
    have hmax_ex : ∃ Xmax ∈ LY, ∀ X ∈ LY, X ⊆ Xmax := by
      obtain ⟨Xmax, hXmax, hmax⟩ := Finset.exists_max_image LY Finset.card hLY_ne
      refine ⟨Xmax, hXmax, fun X hX => ?_⟩
      have hu := hLY_union Xmax hXmax X hX
      have hcard_le := hmax (Xmax ∪ X) hu
      have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left hcard_le
      rw [heq]; exact Finset.subset_union_right
    obtain ⟨Xmin, hXmin, hmin_le⟩ := hmin_ex
    obtain ⟨Xmax, hXmax, hmax_ge⟩ := hmax_ex
    let F := Xmax \ Xmin
    have hFsub : F ⊆ R := by
      intro o ho
      have ⟨hoMax, hoMin⟩ := Finset.mem_sdiff.mp ho
      have hoO : o ∈ O := hLsub Xmax (Finset.mem_filter.mp hXmax).1 hoMax
      rw [hO_eq_BR] at hoO
      rcases Finset.mem_union.mp hoO with hoB | hoR
      · have : o ∈ Y := (Finset.mem_filter.mp hXmax).2 ▸ Finset.mem_inter.mpr ⟨hoMax, hoB⟩
        have : o ∈ Xmin ∩ B := (Finset.mem_filter.mp hXmin).2.symm ▸ this
        exact (hoMin (Finset.mem_inter.mp this).1).elim
      · exact hoR
    have hdisj : Disjoint Xmin F := Finset.disjoint_sdiff
    have hsing : ∀ o ∈ F, Xmin ∪ {o} ∈ LY := by
      intro o hoF
      have hsep : ∀ o' ∈ F.erase o, ∃ W ∈ L, o ∈ W ∧ o' ∉ W := by
        intro o' ho'
        have ⟨hne, ho'F⟩ := Finset.mem_erase.mp ho'
        have hnc := hR_incomp o (hFsub hoF) o' (hFsub ho'F) hne.symm
        simp only [comp, not_or, not_forall] at hnc
        obtain ⟨W, hWL, hoW, ho'W⟩ := hnc.1
        exact ⟨W, hWL, hoW, ho'W⟩
      have hgen : ∀ S ⊆ F.erase o, ∃ W ∈ LY, o ∈ W ∧ Disjoint W S := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          intro _
          exact ⟨Xmax, hXmax, (Finset.mem_sdiff.mp hoF).1, Finset.disjoint_empty_right _⟩
        | @insert o' S ho'S ih =>
          intro hSsub
          obtain ⟨W1, hW1, hoW1, hdisj1⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hSsub)
          obtain ⟨W2, hW2L, hoW2, ho'W2⟩ := hsep o' (hSsub (Finset.mem_insert_self _ _))
          let W := Xmin ∪ (W1 ∩ W2)
          have hW_L : W ∈ L := hLunion Xmin (Finset.mem_filter.mp hXmin).1 _
            (hLinter W1 (Finset.mem_filter.mp hW1).1 W2 hW2L)
          have hW_LY : W ∈ LY := by
            refine Finset.mem_filter.mpr ⟨hW_L, ?_⟩
            apply Finset.Subset.antisymm
            · rw [Finset.union_inter_distrib_right, (Finset.mem_filter.mp hXmin).2]
              refine Finset.union_subset (Finset.Subset.refl Y) ?_
              have h1 : (W1 ∩ W2) ∩ B ⊆ W1 ∩ B := Finset.inter_subset_inter_right Finset.inter_subset_left
              rwa [(Finset.mem_filter.mp hW1).2] at h1
            · rw [← (Finset.mem_filter.mp hXmin).2]
              exact Finset.inter_subset_inter_right Finset.subset_union_left
          refine ⟨W, hW_LY, Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hoW1, hoW2⟩), ?_⟩
          rw [Finset.disjoint_right]
          intro x hxS hxW
          rcases Finset.mem_insert.mp hxS with rfl | hxS'
          · rcases Finset.mem_union.mp hxW with hxMin | hx12
            · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hSsub (Finset.mem_insert_self _ _))).2).2 hxMin
            · exact ho'W2 (Finset.mem_inter.mp hx12).2
          · rcases Finset.mem_union.mp hxW with hxMin | hx12
            · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hSsub (Finset.mem_insert_of_mem hxS'))).2).2 hxMin
            · exact Finset.disjoint_right.mp hdisj1 hxS' (Finset.mem_inter.mp hx12).1
      obtain ⟨W, hWLY, hoW, hdisjW⟩ := hgen (F.erase o) (Finset.Subset.refl _)
      have hWeq : W = Xmin ∪ {o} := by
        apply Finset.Subset.antisymm
        · intro x hxW
          by_cases hxMin : x ∈ Xmin
          · exact Finset.mem_union_left _ hxMin
          · have hxF : x ∈ F := Finset.mem_sdiff.mpr ⟨hmax_ge W hWLY hxW, hxMin⟩
            by_cases hxo : x = o
            · subst hxo; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
            · exact (Finset.disjoint_right.mp hdisjW (Finset.mem_erase.mpr ⟨hxo, hxF⟩) hxW).elim
        · exact Finset.union_subset (hmin_le W hWLY) (Finset.singleton_subset_iff.mpr hoW)
      rwa [← hWeq]
    refine ⟨Xmin, F, hFsub, ?_, hdisj⟩
    ext X
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro hXLY
      refine ⟨X \ Xmin, Finset.sdiff_subset_sdiff (hmax_ge X hXLY) (Finset.Subset.refl _), ?_⟩
      exact Finset.union_sdiff_of_subset (hmin_le X hXLY)
    · rintro ⟨Z, hZF, rfl⟩
      induction Z using Finset.induction_on with
      | empty => rw [Finset.union_empty]; exact hXmin
      | @insert o Z hoZ ih =>
        have h1 := ih (Finset.Subset.trans (Finset.subset_insert _ _) hZF)
        have h2 := hsing o (hZF (Finset.mem_insert_self _ _))
        have heq : Xmin ∪ insert o Z = (Xmin ∪ Z) ∪ (Xmin ∪ {o}) := by
          ext x; simp
        rw [heq]; exact hLY_union _ h1 _ h2
  let bad := L.filter fun X => ¬ ∃ (F : Finset α), F ⊆ O ∧ (∀ o ∈ F, sz o = 2) ∧
    q ≤ F.card + 6 * k + e ∧ ∀ Z ⊆ F, (X \ F) ∪ Z ∈ L
  have hbad_sum : bad.card = ∑ Y ∈ projB, (bad.filter fun X => X ∩ B = Y).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext X
      simp only [Finset.mem_biUnion, Finset.mem_filter, projB, Finset.mem_image]
      exact ⟨fun h => ⟨X ∩ B, ⟨X, (Finset.mem_filter.mp h).1, rfl⟩, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    · intro Y1 _ Y2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro X h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbad_fib : ∀ Y ∈ projB, (bad.filter fun X => X ∩ B = Y).card ≤ 2 ^ (q - 6 * k - e) := by
    intro Y hY
    obtain ⟨Xmin, F, hFsub, hLY_eq, hdisj⟩ := hfib_cube Y hY
    by_cases hbig : q ≤ F.card + 6 * k + e
    · have hempty : (bad.filter fun X => X ∩ B = Y) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hXbad hXB
        have hXLY : X ∈ L.filter (fun X => X ∩ B = Y) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hXbad).1, hXB⟩
        rw [hLY_eq] at hXLY
        obtain ⟨Z0, hZ0F, rfl⟩ := Finset.mem_image.mp hXLY
        have hnotgood := (Finset.mem_filter.mp hXbad).2
        apply hnotgood
        refine ⟨F, Finset.Subset.trans hFsub (Finset.Subset.trans Finset.sdiff_subset (hO_part ▸ Finset.subset_union_left)),
          fun o ho => (Finset.mem_filter.mp (Finset.sdiff_subset (hFsub ho))).2, hbig, fun Z hZF => ?_⟩
        have hsdiff : (Xmin ∪ Z0) \ F = Xmin := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hnx⟩
            · exact hx
            · exact (hnx (Finset.mem_powerset.mp hZ0F hx)).elim
          · intro hx
            exact ⟨Or.inl hx, fun hxF => Finset.disjoint_left.mp hdisj hx hxF⟩
        rw [hsdiff]
        have hmem : Xmin ∪ Z ∈ L.filter (fun X => X ∩ B = Y) := by
          rw [hLY_eq]; exact Finset.mem_image.mpr ⟨Z, Finset.mem_powerset.mpr hZF, rfl⟩
        exact (Finset.mem_filter.mp hmem).1
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hsub : bad.filter (fun X => X ∩ B = Y) ⊆ L.filter (fun X => X ∩ B = Y) :=
        fun X hX => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hX).1).1, (Finset.mem_filter.mp hX).2⟩
      calc (bad.filter fun X => X ∩ B = Y).card
          ≤ (L.filter fun X => X ∩ B = Y).card := Finset.card_le_card hsub
        _ = (F.powerset.image (fun Z => Xmin ∪ Z)).card := by rw [hLY_eq]
        _ ≤ F.powerset.card := Finset.card_image_le
        _ = 2 ^ F.card := Finset.card_powerset F
        _ ≤ 2 ^ (q - 6 * k - e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  by_cases hqsmall : q < 6 * k + e
  · have hzero : ∀ Y ∈ projB, (bad.filter fun X => X ∩ B = Y).card = 0 := by
      intro Y hY
      obtain ⟨Xmin, F, hFsub, hLY_eq, hdisj⟩ := hfib_cube Y hY
      have hbig : q ≤ F.card + 6 * k + e := by omega
      have hempty : (bad.filter fun X => X ∩ B = Y) = ∅ := by
        ext X
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hXbad hXB
        have hXLY : X ∈ L.filter (fun X => X ∩ B = Y) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hXbad).1, hXB⟩
        rw [hLY_eq] at hXLY
        obtain ⟨Z0, hZ0F, rfl⟩ := Finset.mem_image.mp hXLY
        apply (Finset.mem_filter.mp hXbad).2
        refine ⟨F, Finset.Subset.trans hFsub (Finset.Subset.trans Finset.sdiff_subset (hO_part ▸ Finset.subset_union_left)),
          fun o ho => (Finset.mem_filter.mp (Finset.sdiff_subset (hFsub ho))).2, hbig, fun Z hZF => ?_⟩
        have hsdiff : (Xmin ∪ Z0) \ F = Xmin := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx | hx, hnx⟩
            · exact hx
            · exact (hnx (Finset.mem_powerset.mp hZ0F hx)).elim
          · intro hx
            exact ⟨Or.inl hx, fun hxF => Finset.disjoint_left.mp hdisj hx hxF⟩
        rw [hsdiff]
        have hmem : Xmin ∪ Z ∈ L.filter (fun X => X ∩ B = Y) := by
          rw [hLY_eq]; exact Finset.mem_image.mpr ⟨Z, Finset.mem_powerset.mpr hZF, rfl⟩
        exact (Finset.mem_filter.mp hmem).1
      rw [hempty, Finset.card_empty]
    rw [hbad_sum, Finset.sum_eq_zero hzero]; exact Nat.zero_le _
  · calc bad.card
        = ∑ Y ∈ projB, (bad.filter fun X => X ∩ B = Y).card := hbad_sum
      _ ≤ ∑ _Y ∈ projB, 2 ^ (q - 6 * k - e) := Finset.sum_le_sum hbad_fib
      _ = projB.card * 2 ^ (q - 6 * k - e) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ (5 * k + e) * 2 ^ (q - 6 * k - e) :=
          Nat.mul_le_mul_right _ (le_trans hprojB_card hprojB_bound)
      _ = 2 ^ (5 * k + e + (q - 6 * k - e)) := (pow_add 2 _ _).symm
      _ = 2 ^ (q - k) := by congr 1; omega

set_option maxHeartbeats 800000 in
lemma fiber_bound (n N k : ℕ) (G : Finset (Fin N × Fin N)) (w : Fin N → ℕ)
    (p : Fin n → Fin n → Fin N) (D S I O : Finset (Fin N))
    (hbip : ∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S))
    (hread_ex : ∀ C : Finset (Fin N),
      (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧ (∀ B : Finset (Fin N), (∀ e ∈ G, e.1 ∈ B ∨ e.2 ∈ B) → C.sum w ≤ B.sum w) ∧
      I ⊆ C ∧ Disjoint O C → ∃ σ : Equiv.Perm (Fin n), ∀ i j, p i j ∈ C ↔ σ i = j)
    (A : Finset (Fin N)) :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    let good := fun (σ : Equiv.Perm (Fin n)) =>
      ∃ (A : Finset (Fin N)) (t : ℕ) (a : (Fin t × Bool) ↪ Fin n),
        n / 2 ≤ t + 6 * k + n % 2 ∧ ∀ b : Fin t → Bool,
          ∃ C, sel C ∧ C ∩ D = A ∧
            (∀ i, (∀ z, a z ≠ i) → ∀ j, p i j ∈ C ↔ σ i = j) ∧
            ∀ h u j, p (a (h, u)) j ∈ C ↔ σ (a (h, if b h then !u else u)) = j
    2 ^ k * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ).card) ≤ 2 ^ (n / 2) := by
  classical
  intro cov sel reads good
  let FA := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ
  let badFA := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ
  have hbad_sub : badFA ⊆ FA := fun σ hσ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.1⟩
  let q := n / 2
  let e := n % 2
  have hqe : 2 * q + e = n := by omega
  have he : e ≤ 1 := by omega
  by_cases hkq : q < k
  · have hempty : badFA = ∅ := by
      ext σ
      simp only [badFA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_not]
      rintro ⟨C, hsel, hCD, hread⟩
      let a0 : (Fin 0 × Bool) ↪ Fin n := ⟨fun z => z.1.elim0, fun z => z.1.elim0⟩
      refine ⟨A, 0, a0, by omega, fun _ => ⟨C, hsel, by convert hCD, fun i _ j => hread i j, fun h => h.elim0⟩⟩
    have hres : 2 ^ k * badFA.card ≤ 2 ^ q := by
      rw [hempty, Finset.card_empty, mul_zero]; exact Nat.zero_le _
    convert hres
  push Not at hkq
  by_cases hsmall : FA.card ≤ 2 ^ (q - k)
  · have hres : 2 ^ k * badFA.card ≤ 2 ^ q := by
      calc 2 ^ k * badFA.card
          ≤ 2 ^ k * FA.card := Nat.mul_le_mul_left _ (Finset.card_le_card hbad_sub)
        _ ≤ 2 ^ k * 2 ^ (q - k) := Nat.mul_le_mul_left _ hsmall
        _ = 2 ^ (k + (q - k)) := (pow_add 2 _ _).symm
        _ = 2 ^ q := by congr 1; omega
    convert hres
  push Not at hsmall
  have hFA_ne : FA.Nonempty := Finset.card_pos.mp (lt_trans (by positivity) hsmall)
  have hmix : ∀ C1 C2 : Finset (Fin N), sel C1 → C1 ∩ D = A → sel C2 → C2 ∩ D = A →
      let Cm := A ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ ((C1 ∪ C2) ∩ ((Finset.univ \ S) \ D))
      let Cj := A ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ ((C1 ∩ C2) ∩ ((Finset.univ \ S) \ D))
      sel Cm ∧ Cm ∩ D = A ∧ sel Cj ∧ Cj ∩ D = A := by
    intro C1 C2 hsel1 hD1 hsel2 hD2 Cm Cj
    have hmem_m : ∀ x : Fin N, x ∈ Cm ↔
        (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ x ∈ C1 ∧ x ∈ C2) ∨ (x ∉ D ∧ x ∉ S ∧ (x ∈ C1 ∨ x ∈ C2)) := by
      intro x
      simp only [Cm, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ((hA | ⟨⟨h1, h2⟩, hS, hnD⟩) | ⟨h12, hnS, hnD⟩)
        · exact Or.inl ⟨hAD x hA, hA⟩
        · exact Or.inr (Or.inl ⟨hnD, hS, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hnD, hnS, h12⟩)
      · rintro (⟨_, hA⟩ | ⟨hnD, hS, h1, h2⟩ | ⟨hnD, hnS, h12⟩)
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hS, hnD⟩)
        · exact Or.inr ⟨h12, hnS, hnD⟩
    have hmem_j : ∀ x : Fin N, x ∈ Cj ↔
        (x ∈ D ∧ x ∈ A) ∨ (x ∉ D ∧ x ∈ S ∧ (x ∈ C1 ∨ x ∈ C2)) ∨ (x ∉ D ∧ x ∉ S ∧ x ∈ C1 ∧ x ∈ C2) := by
      intro x
      simp only [Cj, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ((hA | ⟨h12, hS, hnD⟩) | ⟨⟨h1, h2⟩, hnS, hnD⟩)
        · exact Or.inl ⟨hAD x hA, hA⟩
        · exact Or.inr (Or.inl ⟨hnD, hS, h12⟩)
        · exact Or.inr (Or.inr ⟨hnD, hnS, h1, h2⟩)
      · rintro (⟨_, hA⟩ | ⟨hnD, hS, h12⟩ | ⟨hnD, hnS, h1, h2⟩)
        · exact Or.inl (Or.inl hA)
        · exact Or.inl (Or.inr ⟨h12, hS, hnD⟩)
        · exact Or.inr ⟨⟨h1, h2⟩, hnS, hnD⟩
    have hcov_m : cov Cm := by
      intro ed hed
      have h1 := hsel1.1 ed hed
      have h2 := hsel2.1 ed hed
      by_cases h1D : ed.1 ∈ D
      · by_cases h1A : ed.1 ∈ A
        · exact Or.inl ((hmem_m ed.1).mpr (Or.inl ⟨h1D, h1A⟩))
        · have hn1 : ed.1 ∉ C1 := fun h => h1A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have hn2 : ed.1 ∉ C2 := fun h => h1A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h21 : ed.2 ∈ C1 := h1.resolve_left hn1
          have h22 : ed.2 ∈ C2 := h2.resolve_left hn2
          by_cases h2D : ed.2 ∈ D
          · exact Or.inr ((hmem_m ed.2).mpr (Or.inl ⟨h2D, hD1 ▸ Finset.mem_inter.mpr ⟨h21, h2D⟩⟩))
          · by_cases h2S : ed.2 ∈ S
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, h21, h22⟩)))
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2S, Or.inl h21⟩)))
      · by_cases h2D : ed.2 ∈ D
        · by_cases h2A : ed.2 ∈ A
          · exact Or.inr ((hmem_m ed.2).mpr (Or.inl ⟨h2D, h2A⟩))
          · have hn1 : ed.2 ∉ C1 := fun h => h2A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have hn2 : ed.2 ∉ C2 := fun h => h2A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h11 : ed.1 ∈ C1 := h1.resolve_right hn1
            have h12 : ed.1 ∈ C2 := h2.resolve_right hn2
            by_cases h1S : ed.1 ∈ S
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, h11, h12⟩)))
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inl h11⟩)))
        · have hb := hbip ed hed h1D h2D
          by_cases h1S : ed.1 ∈ S
          · have h2nS : ed.2 ∉ S := hb.mp h1S
            by_cases h11 : ed.1 ∈ C1
            · by_cases h12 : ed.1 ∈ C2
              · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, h11, h12⟩)))
              · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, Or.inr (h2.resolve_left h12)⟩)))
            · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, Or.inl (h1.resolve_left h11)⟩)))
          · have h2S : ed.2 ∈ S := by_contra fun h => h1S (hb.mpr h)
            by_cases h21 : ed.2 ∈ C1
            · by_cases h22 : ed.2 ∈ C2
              · exact Or.inr ((hmem_m ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, h21, h22⟩)))
              · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inr (h2.resolve_right h22)⟩)))
            · exact Or.inl ((hmem_m ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, Or.inl (h1.resolve_right h21)⟩)))
    have hcov_j : cov Cj := by
      intro ed hed
      have h1 := hsel1.1 ed hed
      have h2 := hsel2.1 ed hed
      by_cases h1D : ed.1 ∈ D
      · by_cases h1A : ed.1 ∈ A
        · exact Or.inl ((hmem_j ed.1).mpr (Or.inl ⟨h1D, h1A⟩))
        · have hn1 : ed.1 ∉ C1 := fun h => h1A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have hn2 : ed.1 ∉ C2 := fun h => h1A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h1D⟩)
          have h21 : ed.2 ∈ C1 := h1.resolve_left hn1
          have h22 : ed.2 ∈ C2 := h2.resolve_left hn2
          by_cases h2D : ed.2 ∈ D
          · exact Or.inr ((hmem_j ed.2).mpr (Or.inl ⟨h2D, hD1 ▸ Finset.mem_inter.mpr ⟨h21, h2D⟩⟩))
          · by_cases h2S : ed.2 ∈ S
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inl h21⟩)))
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2S, h21, h22⟩)))
      · by_cases h2D : ed.2 ∈ D
        · by_cases h2A : ed.2 ∈ A
          · exact Or.inr ((hmem_j ed.2).mpr (Or.inl ⟨h2D, h2A⟩))
          · have hn1 : ed.2 ∉ C1 := fun h => h2A (hD1 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have hn2 : ed.2 ∉ C2 := fun h => h2A (hD2 ▸ Finset.mem_inter.mpr ⟨h, h2D⟩)
            have h11 : ed.1 ∈ C1 := h1.resolve_right hn1
            have h12 : ed.1 ∈ C2 := h2.resolve_right hn2
            by_cases h1S : ed.1 ∈ S
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inl h11⟩)))
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, h11, h12⟩)))
        · have hb := hbip ed hed h1D h2D
          by_cases h1S : ed.1 ∈ S
          · have h2nS : ed.2 ∉ S := hb.mp h1S
            by_cases h21 : ed.2 ∈ C1
            · by_cases h22 : ed.2 ∈ C2
              · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inr ⟨h2D, h2nS, h21, h22⟩)))
              · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inr (h2.resolve_right h22)⟩)))
            · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inl ⟨h1D, h1S, Or.inl (h1.resolve_right h21)⟩)))
          · have h2S : ed.2 ∈ S := by_contra fun h => h1S (hb.mpr h)
            by_cases h11 : ed.1 ∈ C1
            · by_cases h12 : ed.1 ∈ C2
              · exact Or.inl ((hmem_j ed.1).mpr (Or.inr (Or.inr ⟨h1D, h1S, h11, h12⟩)))
              · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inr (h2.resolve_left h12)⟩)))
            · exact Or.inr ((hmem_j ed.2).mpr (Or.inr (Or.inl ⟨h2D, h2S, Or.inl (h1.resolve_left h11)⟩)))
    have hsum_eq : Cm.sum w + Cj.sum w = C1.sum w + C2.sum w := by
      have hite : ∀ C : Finset (Fin N), C.sum w = ∑ x : Fin N, if x ∈ C then w x else 0 :=
        fun C => by rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hite Cm, hite Cj, hite C1, hite C2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxD : x ∈ D
      · have h1 : x ∈ C1 ↔ x ∈ A := by rw [← hD1]; simp [hxD]
        have h2 : x ∈ C2 ↔ x ∈ A := by rw [← hD2]; simp [hxD]
        have hm : x ∈ Cm ↔ x ∈ A := by rw [hmem_m]; simp [hxD]
        have hj : x ∈ Cj ↔ x ∈ A := by rw [hmem_j]; simp [hxD]
        by_cases hxA : x ∈ A <;> simp [h1, h2, hm, hj, hxA]
      · by_cases hxS : x ∈ S
        · have hm : x ∈ Cm ↔ x ∈ C1 ∧ x ∈ C2 := by rw [hmem_m]; simp [hxD, hxS]
          have hj : x ∈ Cj ↔ x ∈ C1 ∨ x ∈ C2 := by rw [hmem_j]; simp [hxD, hxS]
          by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hm, hj, h1, h2]
        · have hm : x ∈ Cm ↔ x ∈ C1 ∨ x ∈ C2 := by rw [hmem_m]; simp [hxD, hxS]
          have hj : x ∈ Cj ↔ x ∈ C1 ∧ x ∈ C2 := by rw [hmem_j]; simp [hxD, hxS]
          by_cases h1 : x ∈ C1 <;> by_cases h2 : x ∈ C2 <;> simp [hm, hj, h1, h2]
    have hmin1 := hsel1.2.1
    have hmin2 := hsel2.2.1
    have hCm_min : ∀ B, cov B → Cm.sum w ≤ B.sum w := fun B hB => by
      have := hmin1 Cm hcov_m
      have := hmin1 Cj hcov_j
      have := hmin2 Cm hcov_m
      have := hmin2 Cj hcov_j
      have := hmin1 B hB
      omega
    have hCj_min : ∀ B, cov B → Cj.sum w ≤ B.sum w := fun B hB => by
      have := hmin1 Cm hcov_m
      have := hmin1 Cj hcov_j
      have := hmin2 Cm hcov_m
      have := hmin2 Cj hcov_j
      have := hmin1 B hB
      omega
    have hICm : I ⊆ Cm := fun x hx => by
      have h1 := hsel1.2.2.1 hx; have h2 := hsel2.2.2.1 hx
      rw [hmem_m]
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hD1 ▸ Finset.mem_inter.mpr ⟨h1, hxD⟩⟩
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl ⟨hxD, hxS, h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hxD, hxS, Or.inl h1⟩)
    have hICj : I ⊆ Cj := fun x hx => by
      have h1 := hsel1.2.2.1 hx; have h2 := hsel2.2.2.1 hx
      rw [hmem_j]
      by_cases hxD : x ∈ D
      · exact Or.inl ⟨hxD, hD1 ▸ Finset.mem_inter.mpr ⟨h1, hxD⟩⟩
      · by_cases hxS : x ∈ S
        · exact Or.inr (Or.inl ⟨hxD, hxS, Or.inl h1⟩)
        · exact Or.inr (Or.inr ⟨hxD, hxS, h1, h2⟩)
    have hOCm : Disjoint O Cm := by
      rw [Finset.disjoint_left]; intro x hxO hxCm
      have hn1 := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      rcases (hmem_m x).mp hxCm with ⟨_, hA⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1 | h2⟩
      · exact hn1 (Finset.mem_inter.mp (hD1.symm ▸ hA)).1
      · exact hn1 h1
      · exact hn1 h1
      · exact hn2 h2
    have hOCj : Disjoint O Cj := by
      rw [Finset.disjoint_left]; intro x hxO hxCj
      have hn1 := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have hn2 := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      rcases (hmem_j x).mp hxCj with ⟨_, hA⟩ | ⟨_, _, h1 | h2⟩ | ⟨_, _, h1, _⟩
      · exact hn1 (Finset.mem_inter.mp (hD1.symm ▸ hA)).1
      · exact hn1 h1
      · exact hn2 h2
      · exact hn1 h1
    have hDm : Cm ∩ D = A := by
      ext x; simp only [Finset.mem_inter, hmem_m]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ⟨⟨_, hA⟩ | ⟨hnD, _⟩ | ⟨hnD, _⟩, hxD⟩
        · exact hA
        · exact (hnD hxD).elim
        · exact (hnD hxD).elim
      · intro hA; exact ⟨Or.inl ⟨hAD x hA, hA⟩, hAD x hA⟩
    have hDj : Cj ∩ D = A := by
      ext x; simp only [Finset.mem_inter, hmem_j]
      have hAD : ∀ y ∈ A, y ∈ D := fun y hy => (Finset.mem_inter.mp (hD1.symm ▸ hy)).2
      constructor
      · rintro ⟨⟨_, hA⟩ | ⟨hnD, _⟩ | ⟨hnD, _⟩, hxD⟩
        · exact hA
        · exact (hnD hxD).elim
        · exact (hnD hxD).elim
      · intro hA; exact ⟨Or.inl ⟨hAD x hA, hA⟩, hAD x hA⟩
    exact ⟨⟨hcov_m, hCm_min, hICm, hOCm⟩, hDm, ⟨hcov_j, hCj_min, hICj, hOCj⟩, hDj⟩
  let pos (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
    Finset.univ.filter fun i => p i (σ i) ∈ S \ D
  have hFA_op : ∀ σ1 ∈ FA, ∀ σ2 ∈ FA,
      (∀ i, σ1 i ≠ σ2 i → (p i (σ1 i) ∈ S \ D ↔ p i (σ2 i) ∉ S \ D) ∧ p i (σ1 i) ∉ D ∧ p i (σ2 i) ∉ D) ∧
      (∃ τ ∈ FA, pos τ = pos σ1 ∩ pos σ2) ∧
      (∃ ρ ∈ FA, pos ρ = pos σ1 ∪ pos σ2) := by
    intro σ1 h1 σ2 h2
    obtain ⟨C1, hsel1, hD1, hread1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨C2, hsel2, hD2, hread2⟩ := (Finset.mem_filter.mp h2).2
    let Cm := A ∪ ((C1 ∩ C2) ∩ (S \ D)) ∪ ((C1 ∪ C2) ∩ ((Finset.univ \ S) \ D))
    let Cj := A ∪ ((C1 ∪ C2) ∩ (S \ D)) ∪ ((C1 ∩ C2) ∩ ((Finset.univ \ S) \ D))
    obtain ⟨hselm, hDm, hselj, hDj⟩ := hmix C1 C2 hsel1 hD1 hsel2 hD2
    obtain ⟨τ, hreadm⟩ := hread_ex Cm hselm
    obtain ⟨ρ, hreadj⟩ := hread_ex Cj hselj
    have hτFA : τ ∈ FA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cm, hselm, hDm, hreadm⟩
    have hρFA : ρ ∈ FA := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cj, hselj, hDj, hreadj⟩
    have hdiff : ∀ i, σ1 i ≠ σ2 i →
        (p i (σ1 i) ∈ S \ D ↔ p i (σ2 i) ∉ S \ D) ∧ p i (σ1 i) ∉ D ∧ p i (σ2 i) ∉ D := by
      intro i hne
      have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
      have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
      have hn1D : p i (σ1 i) ∉ D := by
        intro hD
        have : p i (σ1 i) ∈ C2 := (Finset.mem_inter.mp (hD2.symm ▸ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))).1
        exact hne ((hread2 i (σ1 i)).mp this).symm
      have hn2D : p i (σ2 i) ∉ D := by
        intro hD
        have : p i (σ2 i) ∈ C1 := (Finset.mem_inter.mp (hD1.symm ▸ (hD2 ▸ Finset.mem_inter.mpr ⟨h2in, hD⟩))).1
        exact hne ((hread1 i (σ2 i)).mp this)
      refine ⟨?_, hn1D, hn2D⟩
      simp only [Finset.mem_sdiff, hn1D, hn2D, not_false_eq_true, and_true]
      constructor
      · intro h1S h2S
        have h1j : p i (σ1 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, Finset.mem_sdiff.mpr ⟨h1S, hn1D⟩⟩))
        have h2j : p i (σ2 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in, Finset.mem_sdiff.mpr ⟨h2S, hn2D⟩⟩))
        exact hne (((hreadj i (σ1 i)).mp h1j).symm.trans ((hreadj i (σ2 i)).mp h2j))
      · intro hn2S
        by_contra hn1S
        have h1m : p i (σ1 i) ∈ Cm := Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn1S⟩, hn1D⟩⟩)
        have h2m : p i (σ2 i) ∈ Cm := Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in,
            Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn2S⟩, hn2D⟩⟩)
        exact hne (((hreadm i (σ1 i)).mp h1m).symm.trans ((hreadm i (σ2 i)).mp h2m))
    have hτpos : pos τ = pos σ1 ∩ pos σ2 := by
      ext i
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      by_cases heq : σ1 i = σ2 i
      · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
        have h2in : p i (σ1 i) ∈ C2 := (hread2 i (σ1 i)).mpr heq.symm
        have hm_in : p i (σ1 i) ∈ Cm := by
          by_cases hD : p i (σ1 i) ∈ D
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))
          · by_cases hS : p i (σ1 i) ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1in, h2in⟩, Finset.mem_sdiff.mpr ⟨hS, hD⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩, hD⟩⟩)
        have hτi : τ i = σ1 i := (hreadm i (σ1 i)).mp hm_in
        rw [hτi, heq]; simp
      · obtain ⟨hflip, hn1D, hn2D⟩ := hdiff i heq
        by_cases h1SD : p i (σ1 i) ∈ S \ D
        · have h2nSD : p i (σ2 i) ∉ S \ D := hflip.mp h1SD
          have h2nS : p i (σ2 i) ∉ S := fun hS => h2nSD (Finset.mem_sdiff.mpr ⟨hS, hn2D⟩)
          have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
          have hm_in : p i (σ2 i) ∈ Cm := Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in,
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2nS⟩, hn2D⟩⟩)
          have hτi : τ i = σ2 i := (hreadm i (σ2 i)).mp hm_in
          rw [hτi]; simp [h2nSD]
        · have h1nS : p i (σ1 i) ∉ S := fun hS => h1SD (Finset.mem_sdiff.mpr ⟨hS, hn1D⟩)
          have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
          have hm_in : p i (σ1 i) ∈ Cm := Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in,
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1nS⟩, hn1D⟩⟩)
          have hτi : τ i = σ1 i := (hreadm i (σ1 i)).mp hm_in
          rw [hτi]; simp [h1SD]
    have hρpos : pos ρ = pos σ1 ∪ pos σ2 := by
      ext i
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases heq : σ1 i = σ2 i
      · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
        have h2in : p i (σ1 i) ∈ C2 := (hread2 i (σ1 i)).mpr heq.symm
        have hj_in : p i (σ1 i) ∈ Cj := by
          by_cases hD : p i (σ1 i) ∈ D
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hD1 ▸ Finset.mem_inter.mpr ⟨h1in, hD⟩))
          · by_cases hS : p i (σ1 i) ∈ S
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, Finset.mem_sdiff.mpr ⟨hS, hD⟩⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨h1in, h2in⟩,
                Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hS⟩, hD⟩⟩)
        have hρi : ρ i = σ1 i := (hreadj i (σ1 i)).mp hj_in
        rw [hρi, heq]; simp
      · obtain ⟨hflip, hn1D, hn2D⟩ := hdiff i heq
        by_cases h1SD : p i (σ1 i) ∈ S \ D
        · have h1in : p i (σ1 i) ∈ C1 := (hread1 i (σ1 i)).mpr rfl
          have hj_in : p i (σ1 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_left _ h1in, h1SD⟩))
          have hρi : ρ i = σ1 i := (hreadj i (σ1 i)).mp hj_in
          rw [hρi]; simp [h1SD]
        · have h2SD : p i (σ2 i) ∈ S \ D := by_contra fun h => h1SD (hflip.mpr h)
          have h2in : p i (σ2 i) ∈ C2 := (hread2 i (σ2 i)).mpr rfl
          have hj_in : p i (σ2 i) ∈ Cj := Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h2in, h2SD⟩))
          have hρi : ρ i = σ2 i := (hreadj i (σ2 i)).mp hj_in
          rw [hρi]; simp [h2SD]
    exact ⟨hdiff, ⟨τ, hτFA, hτpos⟩, ⟨ρ, hρFA, hρpos⟩⟩
  have hpos_inj : Set.InjOn pos FA := by
    intro σ1 h1 σ2 h2 heq
    apply Equiv.ext
    intro i
    by_contra hne
    have hflip := ((hFA_op σ1 h1 σ2 h2).1 i hne).1
    have hi := Finset.ext_iff.mp heq i
    simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    tauto
  obtain ⟨σmin, hσmin, hmin_card⟩ := Finset.exists_min_image FA (fun σ => (pos σ).card) hFA_ne
  obtain ⟨σmax, hσmax, hmax_card⟩ := Finset.exists_max_image FA (fun σ => (pos σ).card) hFA_ne
  have hmin_sub : ∀ σ ∈ FA, pos σmin ⊆ pos σ := by
    intro σ hσ
    obtain ⟨τ, hτ, hτpos⟩ := (hFA_op σmin hσmin σ hσ).2.1
    have hle := hmin_card τ hτ
    rw [hτpos] at hle
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hle
    rw [← heq]; exact Finset.inter_subset_right
  have hmax_sup : ∀ σ ∈ FA, pos σ ⊆ pos σmax := by
    intro σ hσ
    obtain ⟨ρ, hρ, hρpos⟩ := (hFA_op σmax hσmax σ hσ).2.2
    have hle := hmax_card ρ hρ
    rw [hρpos] at hle
    have heq := Finset.eq_of_subset_of_card_le Finset.subset_union_left hle
    rw [heq]; exact Finset.subset_union_right
  let π : Equiv.Perm (Fin n) := σmin.symm * σmax
  have hσ_eq : ∀ σ ∈ FA, ∀ i, σ i = if i ∈ pos σ \ pos σmin then σmax i else σmin i := by
    intro σ hσ i
    by_cases hi : i ∈ pos σ \ pos σmin
    · rw [if_pos hi]
      have h1 : i ∈ pos σ := (Finset.mem_sdiff.mp hi).1
      have h2 : i ∈ pos σmax := hmax_sup σ hσ h1
      by_contra hne
      have hflip := ((hFA_op σ hσ σmax hσmax).1 i hne).1
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hflip.mp h1 h2
    · rw [if_neg hi]
      have h1 : i ∈ pos σ ↔ i ∈ pos σmin := by
        constructor
        · intro h; by_contra hn; exact hi (Finset.mem_sdiff.mpr ⟨h, hn⟩)
        · exact fun h => hmin_sub σ hσ h
      by_contra hne
      have hflip := ((hFA_op σ hσ σmin hσmin).1 i hne).1
      simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      tauto
  have hπ_inv : ∀ σ ∈ FA, ∀ i, i ∈ pos σ \ pos σmin ↔ π i ∈ pos σ \ pos σmin := by
    intro σ hσ
    let U := pos σ \ pos σmin
    have hmap : U.image π ⊆ U := by
      intro j hj
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hj
      by_contra hnot
      have h1 : σ (π i) = σmin (π i) := by rw [hσ_eq σ hσ (π i), if_neg hnot]
      have h2 : σmin (π i) = σmax i := by simp [π]
      have h3 : σ i = σmax i := by rw [hσ_eq σ hσ i, if_pos hiU]
      have heq : π i = i := σ.injective (h1.trans (h2.trans h3.symm))
      rw [heq] at hnot
      exact hnot hiU
    have hcard : (U.image π).card = U.card := Finset.card_image_of_injective U π.injective
    have heq : U.image π = U := Finset.eq_of_subset_of_card_le hmap (le_of_eq hcard.symm)
    intro i
    change i ∈ U ↔ π i ∈ U
    constructor
    · intro hi; rw [← heq]; exact Finset.mem_image_of_mem π hi
    · intro hpi
      rw [← heq] at hpi
      obtain ⟨i', hi', hEq⟩ := Finset.mem_image.mp hpi
      exact π.injective hEq ▸ hi'
  let orb (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => ∃ m : ℕ, (π ^ m) i = j
  have horb_self : ∀ i, i ∈ orb i := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
  have horb_step : ∀ i j, j ∈ orb i → π j ∈ orb i := by
    intro i j hj
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, m + 1, by rw [pow_succ']; rfl⟩
  have horb_eq : ∀ i j, j ∈ orb i → orb j = orb i := by
    intro i j hj
    obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2
    have hsub : orb ((π ^ m) i) ⊆ orb i := by
      intro x hx
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r + m, by rw [pow_add]; rfl⟩
    have hinj : Function.Injective (π ^ m) := (π ^ m).injective
    have hcard : (orb i).card ≤ (orb ((π ^ m) i)).card := by
      have hmaps : ∀ x ∈ orb i, (π ^ m) x ∈ orb ((π ^ m) i) := by
        intro x hx
        obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ?_⟩
        show ((π ^ r) * (π ^ m)) i = ((π ^ m) * (π ^ r)) i
        rw [← pow_add, ← pow_add, add_comm]
      exact Finset.card_le_card_of_injOn (fun x => (π ^ m) x) hmaps (fun _ _ _ _ h => hinj h)
    exact Finset.eq_of_subset_of_card_le hsub hcard
  let O_orb : Finset (Finset (Fin n)) := (Finset.univ.image orb).filter fun o => 2 ≤ o.card
  have hO_disj : ∀ o1 ∈ O_orb, ∀ o2 ∈ O_orb, o1 ≠ o2 → Disjoint o1 o2 := by
    intro o1 h1 o2 h2 hne
    obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
    obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hne ((horb_eq i1 x hx1).symm.trans (horb_eq i2 x hx2))
  have hO_sum : O_orb.sum Finset.card ≤ 2 * q + e := by
    rw [← Finset.card_biUnion hO_disj, hqe]
    simpa using Finset.card_le_univ (O_orb.biUnion fun x => x)
  let toL (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
    O_orb.filter fun o => o ⊆ pos σ \ pos σmin
  have htoL_mem : ∀ σ ∈ FA, ∀ i, i ∈ pos σ \ pos σmin ↔ orb i ∈ toL σ := by
    intro σ hσ i
    have hpow : ∀ m : ℕ, (π ^ m) i ∈ pos σ \ pos σmin ↔ i ∈ pos σ \ pos σmin := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ']; exact (hπ_inv σ hσ _).symm.trans ih
    constructor
    · intro hi
      have hsub : orb i ⊆ pos σ \ pos σmin := by
        intro j hj; obtain ⟨m, rfl⟩ := (Finset.mem_filter.mp hj).2; exact (hpow m).mpr hi
      have hne : π i ≠ i := by
        intro hpi
        have h1 : σmax i = σmin i := by
          have := congrArg σmin hpi; simpa [π] using this
        have h2 : i ∈ pos σmax := hmax_sup σ hσ (Finset.mem_sdiff.mp hi).1
        have h3 : i ∉ pos σmin := (Finset.mem_sdiff.mp hi).2
        simp only [pos, Finset.mem_filter, Finset.mem_univ, true_and, h1] at h2 h3
        exact h3 h2
      have hcard2 : 2 ≤ (orb i).card := by
        have hsub2 : ({i, π i} : Finset (Fin n)) ⊆ orb i := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact horb_self x
          · rw [Finset.mem_singleton.mp hx]; exact horb_step i i (horb_self i)
        calc 2 = ({i, π i} : Finset (Fin n)).card := (Finset.card_pair hne.symm).symm
          _ ≤ (orb i).card := Finset.card_le_card hsub2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem orb (Finset.mem_univ i), hcard2⟩, hsub⟩
    · intro horb
      exact (Finset.mem_filter.mp horb).2 (horb_self i)
  let L := FA.image toL
  have htoL_inj : Set.InjOn toL FA := by
    intro σ1 h1 σ2 h2 heq
    apply hpos_inj h1 h2
    ext i
    have hsub1 := hmin_sub σ1 h1
    have hsub2 := hmin_sub σ2 h2
    have h1i := htoL_mem σ1 h1 i
    have h2i := htoL_mem σ2 h2 i
    rw [heq] at h1i
    have hiff := h1i.trans h2i.symm
    simp only [Finset.mem_sdiff] at hiff
    by_cases hmin : i ∈ pos σmin
    · exact ⟨fun _ => hsub2 hmin, fun _ => hsub1 hmin⟩
    · tauto
  have hLcard : L.card = FA.card := Finset.card_image_of_injOn htoL_inj
  by_cases hk0 : k = 0
  · subst hk0
    have hO_le : O_orb.card ≤ q := by
      have h1 : 2 * O_orb.card ≤ O_orb.sum Finset.card := by
        have := Finset.sum_le_sum (s := O_orb) (f := fun _ => 2) (g := Finset.card) fun o ho =>
          (Finset.mem_filter.mp ho).2
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using this
      omega
    have hLsub : L ⊆ O_orb.powerset := fun X hX => by
      obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hX
      exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hFA_le : FA.card ≤ 2 ^ q := by
      calc FA.card = L.card := hLcard.symm
        _ ≤ O_orb.powerset.card := Finset.card_le_card hLsub
        _ = 2 ^ O_orb.card := Finset.card_powerset O_orb
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hO_le
    simp only [Nat.sub_zero] at hsmall
    omega
  have hk1 : 1 ≤ k := by omega
  have hLsub : ∀ X ∈ L, X ⊆ O_orb := fun X hX => by
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hX
    exact Finset.filter_subset _ _
  have hLinter : ∀ X ∈ L, ∀ Y ∈ L, X ∩ Y ∈ L := by
    intro X hX Y hY
    obtain ⟨σ1, h1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σ2, h2, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨τ, hτ, hτpos⟩ := (hFA_op σ1 h1 σ2 h2).2.1
    refine Finset.mem_image.mpr ⟨τ, hτ, ?_⟩
    ext o
    simp only [toL, Finset.mem_filter, Finset.mem_inter, hτpos]
    constructor
    · intro ⟨ho, hsub⟩
      exact ⟨⟨ho, Finset.Subset.trans hsub (Finset.sdiff_subset_sdiff Finset.inter_subset_left (Finset.Subset.refl _))⟩,
        ⟨ho, Finset.Subset.trans hsub (Finset.sdiff_subset_sdiff Finset.inter_subset_right (Finset.Subset.refl _))⟩⟩
    · intro ⟨⟨ho, hsub1⟩, ⟨_, hsub2⟩⟩
      refine ⟨ho, fun x hx => ?_⟩
      have hx1 := Finset.mem_sdiff.mp (hsub1 hx)
      have hx2 := Finset.mem_sdiff.mp (hsub2 hx)
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx1.1, hx2.1⟩, hx1.2⟩
  have hLunion : ∀ X ∈ L, ∀ Y ∈ L, X ∪ Y ∈ L := by
    intro X hX Y hY
    obtain ⟨σ1, h1, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨σ2, h2, rfl⟩ := Finset.mem_image.mp hY
    obtain ⟨ρ, hρ, hρpos⟩ := (hFA_op σ1 h1 σ2 h2).2.2
    refine Finset.mem_image.mpr ⟨ρ, hρ, ?_⟩
    ext o
    simp only [toL, Finset.mem_filter, Finset.mem_union, hρpos]
    constructor
    · intro ⟨ho, hsub⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ho).1
      have hi := Finset.mem_sdiff.mp (hsub (horb_self i))
      rcases Finset.mem_union.mp hi.1 with hi1 | hi2
      · left; exact Finset.mem_filter.mp ((htoL_mem σ1 h1 i).mp (Finset.mem_sdiff.mpr ⟨hi1, hi.2⟩))
      · right; exact Finset.mem_filter.mp ((htoL_mem σ2 h2 i).mp (Finset.mem_sdiff.mpr ⟨hi2, hi.2⟩))
    · rintro (⟨ho, hsub1⟩ | ⟨ho, hsub2⟩)
      · exact ⟨ho, Finset.Subset.trans hsub1 (Finset.sdiff_subset_sdiff Finset.subset_union_left (Finset.Subset.refl _))⟩
      · exact ⟨ho, Finset.Subset.trans hsub2 (Finset.sdiff_subset_sdiff Finset.subset_union_right (Finset.Subset.refl _))⟩
  have hcube_bound := ring_of_sets_cubes O_orb Finset.card (fun o ho => (Finset.mem_filter.mp ho).2)
    q e k he hk1 hkq hO_sum L hLsub hLinter hLunion (hLcard ▸ hsmall)
  have hbad_maps : ∀ σ ∈ badFA, toL σ ∈ L.filter fun X => ¬ ∃ (F : Finset (Finset (Fin n))),
      F ⊆ O_orb ∧ (∀ o ∈ F, o.card = 2) ∧ q ≤ F.card + 6 * k + e ∧ ∀ Z ⊆ F, (X \ F) ∪ Z ∈ L := by
    intro σ hσbad
    have hσFA : σ ∈ FA := hbad_sub hσbad
    have hnotgood : ¬ good σ := (Finset.mem_filter.mp hσbad).2.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem toL hσFA, ?_⟩
    rintro ⟨F, hFO, hF2, hFbig, hFcube⟩
    apply hnotgood
    let eF : F ≃ Fin F.card := F.equivFin
    have hpair : ∀ h : Fin F.card, ∃ u : Fin n, (eF.symm h).1 = {u, π u} ∧ u ≠ π u ∧ π (π u) = u := by
      intro h
      have hoO : (eF.symm h).1 ∈ O_orb := hFO (eF.symm h).2
      obtain ⟨u, _, hu_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hoO).1
      have hcard2 : (orb u).card = 2 := hu_eq ▸ hF2 (eF.symm h).1 (eF.symm h).2
      have hne : u ≠ π u := by
        intro heq
        have horb1 : orb u = {u} := by
          ext x; simp only [orb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨m, rfl⟩
            induction m with
            | zero => rfl
            | succ m ih => rw [pow_succ']; exact (congrArg π ih).trans heq.symm
          · rintro rfl; exact ⟨0, rfl⟩
        rw [horb1, Finset.card_singleton] at hcard2; omega
      have hsub2 : ({u, π u} : Finset (Fin n)) ⊆ orb u := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact horb_self x
        · rw [Finset.mem_singleton.mp hx]; exact horb_step u u (horb_self u)
      have heq2 : ({u, π u} : Finset (Fin n)) = orb u :=
        Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hne, hcard2])
      have hpp : π (π u) = u := by
        have hmem : π (π u) ∈ ({u, π u} : Finset (Fin n)) :=
          heq2.symm ▸ horb_step u (π u) (horb_step u u (horb_self u))
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact h1
        · exact (hne (π.injective (Finset.mem_singleton.mp h2)).symm).elim
      exact ⟨u, hu_eq.symm.trans heq2.symm, hne, hpp⟩
    choose rep hrep_eq hrep_ne hrep_inv using hpair
    let afun : Fin F.card × Bool → Fin n := fun z => if z.2 then π (rep z.1) else rep z.1
    have hafun_inj : Function.Injective afun := by
      rintro ⟨h1, u1⟩ ⟨h2, u2⟩ heq
      have hmem1 : afun (h1, u1) ∈ (eF.symm h1).1 := by
        rw [hrep_eq h1]; cases u1 <;> simp [afun]
      have hmem2 : afun (h2, u2) ∈ (eF.symm h2).1 := by
        rw [hrep_eq h2]; cases u2 <;> simp [afun]
      have hh : h1 = h2 := by
        by_contra hne
        have hdisj := hO_disj (eF.symm h1).1 (hFO (eF.symm h1).2) (eF.symm h2).1 (hFO (eF.symm h2).2)
          (fun h => hne (eF.symm.injective (Subtype.ext h)))
        exact Finset.disjoint_left.mp hdisj hmem1 (heq ▸ hmem2)
      subst hh
      cases u1 <;> cases u2
      · rfl
      · exact (hrep_ne h1 (by simpa [afun] using heq)).elim
      · exact (hrep_ne h1 (by simpa [afun] using heq.symm)).elim
      · rfl
    refine ⟨A, F.card, ⟨afun, hafun_inj⟩, hFbig, fun b => ?_⟩
    let Z : Finset (Finset (Fin n)) := F.filter fun o =>
      if ho : o ∈ F then (if b (eF ⟨o, ho⟩) then o ∉ toL σ else o ∈ toL σ) else False
    have hZF : Z ⊆ F := Finset.filter_subset _ _
    obtain ⟨σ', hσ'FA, hσ'L⟩ := Finset.mem_image.mp (hFcube Z hZF)
    obtain ⟨C', hsel', hD', hread'⟩ := (Finset.mem_filter.mp hσ'FA).2
    refine ⟨C', hsel', by convert hD', ?_, ?_⟩
    · intro i hi j
      rw [hread' i j]
      have hsame : σ' i = σ i := by
        rw [hσ_eq σ' hσ'FA i, hσ_eq σ hσFA i]
        have horb_notF : orb i ∉ F := by
          intro horbF
          let h := eF ⟨orb i, horbF⟩
          have hmem : i ∈ (eF.symm h).1 := by simp [h, horb_self]
          rw [hrep_eq h] at hmem
          rcases Finset.mem_insert.mp hmem with h1 | hmem
          · exact hi (h, false) (by simpa [afun] using h1.symm)
          · exact hi (h, true) (by simpa [afun] using (Finset.mem_singleton.mp hmem).symm)
        have hiff : i ∈ pos σ' \ pos σmin ↔ i ∈ pos σ \ pos σmin := by
          rw [htoL_mem σ' hσ'FA i, htoL_mem σ hσFA i, hσ'L]
          simp only [Finset.mem_union, Finset.mem_sdiff, horb_notF, not_false_eq_true, and_true]
          exact ⟨fun h => h.resolve_right (fun hZ => horb_notF (hZF hZ)), Or.inl⟩
        by_cases h1 : i ∈ pos σ \ pos σmin
        · rw [if_pos (hiff.mpr h1), if_pos h1]
        · rw [if_neg (fun h => h1 (hiff.mp h)), if_neg h1]
      rw [hsame]
    · intro h u j
      dsimp only [Function.Embedding.coeFn_mk]
      rw [hread' (afun (h, u)) j]
      have hswap : σ' (afun (h, u)) = σ (afun (h, if b h then !u else u)) := by
        have horb_eq_h : orb (afun (h, u)) = (eF.symm h).1 := by
          have hoO := hFO (eF.symm h).2
          obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hoO).1
          have hmem : afun (h, u) ∈ orb v := by
            rw [hv, hrep_eq h]; cases u <;> simp [afun]
          exact (horb_eq v _ hmem).trans hv
        have horb_F : orb (afun (h, u)) ∈ F := horb_eq_h ▸ (eF.symm h).2
        have hflip_mem : afun (h, u) ∈ pos σ' \ pos σmin ↔
            if b h then afun (h, u) ∉ pos σ \ pos σmin else afun (h, u) ∈ pos σ \ pos σmin := by
          rw [htoL_mem σ' hσ'FA, htoL_mem σ hσFA, hσ'L]
          simp only [Finset.mem_union, Finset.mem_sdiff, horb_F, not_true_eq_false, and_false, false_or]
          simp only [Z, Finset.mem_filter, horb_F, true_and, dite_true]
          have heq_eF : eF ⟨orb (afun (h, u)), horb_F⟩ = h := by
            have : (⟨orb (afun (h, u)), horb_F⟩ : F) = eF.symm h := Subtype.ext horb_eq_h
            rw [this, Equiv.apply_symm_apply]
          rw [heq_eF]
        have hπ_afun : π (afun (h, u)) = afun (h, !u) := by
          cases u <;> simp [afun, hrep_inv h]
        have hsame_orb : afun (h, !u) ∈ pos σ \ pos σmin ↔ afun (h, u) ∈ pos σ \ pos σmin := by
          rw [← hπ_afun]; exact (hπ_inv σ hσFA _).symm
        have hσmax_swap : σmax (afun (h, u)) = σmin (afun (h, !u)) := by
          rw [← hπ_afun]; simp [π]
        have hσmin_swap : σmin (afun (h, u)) = σmax (afun (h, !u)) := by
          have h1 : π (afun (h, !u)) = afun (h, u) := by
            cases u <;> simp [afun, hrep_inv h]
          rw [← h1]; simp [π]
        rw [hσ_eq σ' hσ'FA, hσ_eq σ hσFA]
        cases hb : b h
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hflip_mem ⊢
          by_cases hm : afun (h, u) ∈ pos σ \ pos σmin
          · rw [if_pos (hflip_mem.mpr hm), if_pos hm]
          · rw [if_neg (fun h => hm (hflip_mem.mp h)), if_neg hm]
        · simp only [hb, ↓reduceIte] at hflip_mem ⊢
          by_cases hm : afun (h, u) ∈ pos σ \ pos σmin
          · rw [if_neg (fun h => hflip_mem.mp h hm), if_pos (hsame_orb.mpr hm), hσmin_swap]
          · rw [if_pos (hflip_mem.mpr hm), if_neg (fun h => hm (hsame_orb.mp h)), hσmax_swap]
      rw [hswap]; congr!
  have hbad_le : badFA.card ≤ 2 ^ (q - k) := by
    calc badFA.card
        ≤ (L.filter fun X => ¬ ∃ (F : Finset (Finset (Fin n))),
            F ⊆ O_orb ∧ (∀ o ∈ F, o.card = 2) ∧ q ≤ F.card + 6 * k + e ∧ ∀ Z ⊆ F, (X \ F) ∪ Z ∈ L).card :=
          Finset.card_le_card_of_injOn toL hbad_maps (Set.InjOn.mono hbad_sub htoL_inj)
      _ ≤ 2 ^ (q - k) := by convert hcube_bound
  have hres : 2 ^ k * badFA.card ≤ 2 ^ q := by
    calc 2 ^ k * badFA.card
        ≤ 2 ^ k * 2 ^ (q - k) := Nat.mul_le_mul_left _ hbad_le
      _ = 2 ^ (k + (q - k)) := (pow_add 2 _ _).symm
      _ = 2 ^ q := by congr 1; omega
  convert hres

end PEqualNP.Outside.L_pcx_520

theorem PEqualNP.Outside.L_pcx_520 : letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ n N k : Nat,
  let V := Fin n
  ∀ (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    (∀ C, sel C → ∃ σ, reads C σ) →
    (∀ σ, ∃ C, sel C ∧ reads C σ) →
    let patterns := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    let good := fun (σ : Equiv.Perm V) =>
      ∃ (A : Finset (Fin N)) (t : Nat) (a : (Fin t × Bool) ↪ V),
        n/2 ≤ t+6*k+n % 2 ∧ ∀ b : Fin t → Bool,
          ∃ C, sel C ∧ C ∩ D = A ∧
            (∀ i, (∀ z, a z ≠ i) → ∀ j, p i j ∈ C ↔ σ i = j) ∧
            ∀ h u j, p (a (h,u)) j ∈ C ↔ σ (a (h, if b h then !u else u)) = j
    2^k * (Finset.univ.filter (fun σ => ¬good σ)).card ≤ patterns.card * 2^(n/2) := by
  classical
  intro n N k
  dsimp only
  intro G w p D S I O hbip hread_ex hsurj
  let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
  let sel := fun (C : Finset (Fin N)) =>
    cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
  let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm (Fin n)) =>
    ∀ i j, p i j ∈ C ↔ σ i = j
  let patterns := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
  let good := fun (σ : Equiv.Perm (Fin n)) =>
    ∃ (A : Finset (Fin N)) (t : Nat) (a : (Fin t × Bool) ↪ Fin n),
      n / 2 ≤ t + 6 * k + n % 2 ∧ ∀ b : Fin t → Bool,
        ∃ C, sel C ∧ C ∩ D = A ∧
          (∀ i, (∀ z, a z ≠ i) → ∀ j, p i j ∈ C ↔ σ i = j) ∧
          ∀ h u j, p (a (h, u)) j ∈ C ↔ σ (a (h, if b h then !u else u)) = j
  have hcover : Finset.univ.filter (fun σ => ¬ good σ) ⊆
      patterns.biUnion (fun A => Finset.univ.filter (fun σ =>
        (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ)) := by
    intro σ hσ
    obtain ⟨C, hsel, hread⟩ := hsurj σ
    refine Finset.mem_biUnion.mpr ⟨C ∩ D, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, C, hsel, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨C, hsel, rfl, hread⟩, (Finset.mem_filter.mp hσ).2⟩
  have hcard_le : (Finset.univ.filter (fun σ => ¬ good σ)).card ≤
      ∑ A ∈ patterns, (Finset.univ.filter (fun σ =>
        (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ)).card :=
    le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
  have hres : 2 ^ k * (Finset.univ.filter (fun σ => ¬ good σ)).card ≤ patterns.card * 2 ^ (n / 2) := by
    calc 2 ^ k * (Finset.univ.filter (fun σ => ¬ good σ)).card
        ≤ 2 ^ k * ∑ A ∈ patterns, (Finset.univ.filter (fun σ =>
            (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ)).card := Nat.mul_le_mul_left _ hcard_le
      _ = ∑ A ∈ patterns, 2 ^ k * (Finset.univ.filter (fun σ =>
            (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ∧ ¬ good σ)).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _A ∈ patterns, 2 ^ (n / 2) := Finset.sum_le_sum fun A _ => by
          convert PEqualNP.Outside.L_pcx_520.fiber_bound n N k G w p D S I O hbip hread_ex A
          all_goals (dsimp only [good, sel, cov, reads]; congr!)
      _ = patterns.card * 2 ^ (n / 2) := by rw [Finset.sum_const, smul_eq_mul]
  convert hres

