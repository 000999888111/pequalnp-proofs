import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1584

open Finset

private lemma sum_inter_add_sdiff {α : Type*} [DecidableEq α] (C A : Finset α) (w : α → ℕ) :
    (C ∩ A).sum w + (C \ A).sum w = C.sum w := by
  have hd : Disjoint (C ∩ A) (C \ A) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hu : C ∩ A ∪ C \ A = C := by
    ext x; by_cases hx : x ∈ A <;> simp
  rw [← Finset.sum_union hd, hu]

private lemma exists_nonzero_ortho {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (s : Finset α) (g : Fin m → α → ℚ), m < s.card →
      ∃ v : α → ℚ, (∃ y ∈ s, v y ≠ 0) ∧ (∀ y, y ∉ s → v y = 0) ∧
        ∀ a : Fin m, ∑ y ∈ s, g a y * v y = 0 := by
  intro m
  induction m with
  | zero =>
    intro s g hs
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hs
    refine ⟨fun y => if y = y0 then 1 else 0, ⟨y0, hy0, by simp⟩, ?_, fun a => Fin.elim0 a⟩
    intro y hy
    simp [(ne_of_mem_of_not_mem hy0 hy).symm]
  | succ m ih =>
    intro s g hs
    by_cases h0 : ∀ y ∈ s, g 0 y = 0
    · obtain ⟨v, hv1, hv2, hv3⟩ := ih s (fun a => g a.succ) (Nat.lt_of_succ_lt hs)
      refine ⟨v, hv1, hv2, fun a => ?_⟩
      refine Fin.cases ?_ (fun b => hv3 b) a
      exact Finset.sum_eq_zero fun y hy => by rw [h0 y hy, zero_mul]
    · push Not at h0
      obtain ⟨y0, hy0s, hgy0⟩ := h0
      let s' := s.erase y0
      have hs'card : m < s'.card := by
        have h1 : s'.card + 1 = s.card := Finset.card_erase_add_one hy0s
        omega
      let g' : Fin m → α → ℚ := fun a y => g a.succ y - (g a.succ y0 / g 0 y0) * g 0 y
      obtain ⟨v', ⟨y1, hy1s', hv'1⟩, hv'out, hv'ortho⟩ := ih s' g' hs'card
      let c0 : ℚ := -(∑ z ∈ s', g 0 z * v' z) / g 0 y0
      let v : α → ℚ := fun y => if y = y0 then c0 else v' y
      have hy1ne : y1 ≠ y0 := (Finset.mem_erase.mp hy1s').1
      have hy1s : y1 ∈ s := (Finset.mem_erase.mp hy1s').2
      refine ⟨v, ⟨y1, hy1s, by simp [v, hy1ne, hv'1]⟩, ?_, ?_⟩
      · intro y hy
        have hyne : y ≠ y0 := fun h => hy (h ▸ hy0s)
        have hys' : y ∉ s' := fun h => hy (Finset.mem_erase.mp h).2
        simp [v, hyne, hv'out y hys']
      · intro a
        have hsplit : ∀ f : α → ℚ, ∑ y ∈ s, f y * v y = f y0 * c0 + ∑ z ∈ s', f z * v' z := by
          intro f
          rw [← Finset.add_sum_erase s (fun y => f y * v y) hy0s]
          congr 1
          · simp [v]
          · apply Finset.sum_congr rfl
            intro z hz
            simp [v, (Finset.mem_erase.mp hz).1]
        refine Fin.cases ?_ (fun b => ?_) a
        · rw [hsplit (g 0)]
          simp only [c0]
          field_simp [hgy0]
          ring
        · rw [hsplit (g b.succ)]
          have hb := hv'ortho b
          simp only [g'] at hb
          have hcalc : g b.succ y0 * c0 + ∑ z ∈ s', g b.succ z * v' z =
              ∑ z ∈ s', (g b.succ z - g b.succ y0 / g 0 y0 * g 0 z) * v' z := by
            simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, c0]
            field_simp [hgy0]
            ring
          rw [hcalc, hb]

private lemma nonempty_subsets_vanish {k : ℕ} (v : Finset (Fin k) → ℚ)
    (hv0 : v ∅ = 0)
    (hsum : ∀ X : Finset (Fin k), ∑ Y : Finset (Fin k), (if Disjoint X Y then (0 : ℚ) else 1) * v Y = 0) :
    ∀ Y : Finset (Fin k), v Y = 0 := by
  have htot : ∑ Y : Finset (Fin k), v Y = 0 := by
    have h := hsum Finset.univ
    have hdisj : ∀ Y : Finset (Fin k), (if Disjoint Finset.univ Y then (0 : ℚ) else 1) * v Y = v Y := by
      intro Y
      by_cases hY : Y = ∅
      · subst hY; simp [hv0]
      · have hnd : ¬ Disjoint (Finset.univ : Finset (Fin k)) Y := by
          intro hd
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hY
          exact Finset.disjoint_left.mp hd (Finset.mem_univ a) ha
        simp [hnd]
    simp_rw [hdisj] at h
    exact h
  have hsub : ∀ Z : Finset (Fin k), ∑ Y ∈ Finset.univ.filter (fun Y => Y ⊆ Z), v Y = 0 := by
    intro Z
    have h := hsum Zᶜ
    have hrew : ∀ Y : Finset (Fin k),
        (if Disjoint Zᶜ Y then (0 : ℚ) else 1) * v Y = v Y - (if Y ⊆ Z then v Y else 0) := by
      intro Y
      have hiff : Disjoint Zᶜ Y ↔ Y ⊆ Z := by
        rw [Finset.disjoint_left, Finset.subset_iff]
        constructor
        · intro h x hx; by_contra hxZ; exact h (Finset.mem_compl.mpr hxZ) hx
        · intro h x hxZc hxY; exact (Finset.mem_compl.mp hxZc) (h hxY)
      by_cases hYZ : Y ⊆ Z
      · have hd : Disjoint Zᶜ Y := hiff.mpr hYZ
        simp [hd, hYZ]
      · have hnd : ¬ Disjoint Zᶜ Y := fun hd => hYZ (hiff.mp hd)
        simp [hnd, hYZ]
    simp_rw [hrew, Finset.sum_sub_distrib, htot, zero_sub, neg_eq_zero, Finset.sum_ite,
      Finset.sum_const_zero, add_zero] at h
    exact h
  have hind : ∀ m : ℕ, ∀ Z : Finset (Fin k), Z.card = m → v Z = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro Z hZc
      have h := hsub Z
      have hmem : Z ∈ Finset.univ.filter (fun Y => Y ⊆ Z) := by simp
      rw [← Finset.add_sum_erase _ _ hmem] at h
      have hrest : ∑ Y ∈ (Finset.univ.filter (fun Y => Y ⊆ Z)).erase Z, v Y = 0 := by
        apply Finset.sum_eq_zero
        intro Y hY
        rw [Finset.mem_erase, Finset.mem_filter] at hY
        have hlt : Y.card < m := hZc ▸ Finset.card_lt_card (lt_of_le_of_ne hY.2.2 hY.1)
        exact ih Y.card hlt Y rfl
      rw [hrest, add_zero] at h
      exact h
  intro Y
  exact hind Y.card Y rfl

private lemma trunc_ie {α : Type*} [DecidableEq α] (t : ℕ) (S : Finset α) (hSt : S.card ≤ t) :
    ∑ F ∈ S.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t), (-1 : ℚ) ^ (F.card - 1) =
      if S.Nonempty then 1 else 0 := by
  have hfilt : S.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t) = S.powerset.erase ∅ := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
    constructor
    · rintro ⟨hFS, h1, _⟩
      exact ⟨fun h => by subst h; simp at h1, hFS⟩
    · rintro ⟨hne, hFS⟩
      exact ⟨hFS, Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)),
        (Finset.card_le_card hFS).trans hSt⟩
  rw [hfilt]
  by_cases hS : S.Nonempty
  · simp only [hS, ite_true]
    have hpow : ∑ F ∈ S.powerset, (-1 : ℚ) ^ F.card = 0 := by
      have hbin : ∑ F ∈ S.powerset, (-1 : ℚ) ^ F.card =
          ∑ m ∈ Finset.range (S.card + 1), (-1 : ℚ) ^ m * (S.card.choose m : ℚ) := by
        have h1 := Finset.sum_powerset_apply_card (x := S) (f := fun j => (-1 : ℚ) ^ j)
        rw [h1]
        apply Finset.sum_congr rfl
        intro m _
        rw [nsmul_eq_mul, mul_comm]
      rw [hbin]
      have hadd := add_pow (-1 : ℚ) (1 : ℚ) S.card
      simp only [neg_add_cancel, zero_pow (Finset.card_ne_zero.mpr hS), one_pow, mul_one] at hadd
      exact hadd.symm
    have hmem0 : (∅ : Finset α) ∈ S.powerset := Finset.empty_mem_powerset S
    rw [← Finset.add_sum_erase _ _ hmem0] at hpow
    simp only [Finset.card_empty, pow_zero] at hpow
    have hneg : ∑ F ∈ S.powerset.erase ∅, (-1 : ℚ) ^ (F.card - 1) =
        -(∑ F ∈ S.powerset.erase ∅, (-1 : ℚ) ^ F.card) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro F hF
      have hpos : 1 ≤ F.card := Nat.one_le_iff_ne_zero.mpr
        (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hF).1))
      have hpow1 : (-1 : ℚ) ^ F.card = (-1 : ℚ) * (-1 : ℚ) ^ (F.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [hpow1]; ring
    rw [hneg]
    linarith
  · simp only [hS, ite_false]
    have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst hSe
    simp

private lemma card_powerset_Icc {α : Type*} [DecidableEq α] (P : Finset α) (t : ℕ) :
    (P.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t)).card =
      ∑ j ∈ Finset.Icc 1 t, Nat.choose P.card j := by
  have hdisj : P.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t) =
      (Finset.Icc 1 t).biUnion (fun j => P.powersetCard j) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hFP, h1, h2⟩
      exact ⟨F.card, ⟨h1, h2⟩, hFP, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, hFP, rfl⟩
      exact ⟨hFP, h1, h2⟩
  rw [hdisj, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_powersetCard j P
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hFi hFj
    rw [Finset.mem_powersetCard] at hFi hFj
    exact hij (hFi.2.symm.trans hFj.2)

private lemma choose_mono_left {a b j : ℕ} (hab : a ≤ b) : Nat.choose a j ≤ Nat.choose b j := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    exact ih.trans (Nat.choose_le_succ m j)

private def GoodSpec (k h cap : ℕ) : Prop :=
  ∃ (n c : ℕ) (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = 1) ∧
    (∀ i, q i ∉ A ∧ q i ∉ D ∧ w (q i) = 1) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    ∀ X Y : Finset (Fin k),
      let price := c + (if Disjoint X Y then 1 else 0)
      let fits := fun (C : Finset (Fin n)) => I ⊆ C ∧ Disjoint C O ∧
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
      (∀ C, fits C → price ≤ C.sum w) ∧
      let m := (Finset.univ.filter (fun C => fits C ∧ C.sum w = price)).card
      1 ≤ m ∧ m ≤ cap

private lemma part1 {k h t : ℕ} (hgood : GoodSpec k h t) :
    k ≤ 2 ^ h ∧ 2 ^ k ≤ ∑ j ∈ Finset.range (t + 1), Nat.choose (2 ^ h) j := by
  classical
  obtain ⟨n, c, G, w, D, A, I, O, p, q, hDcard, _, _, hpA, hqA, hGcut, hXY⟩ := hgood
  let fits : Finset (Fin k) → Finset (Fin k) → Finset (Fin n) → Prop :=
    fun X Y C => I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
  let R : Finset (Fin n) → Finset (Fin k) → Finset (Fin k) → Prop :=
    fun S X Y => ∃ C : Finset (Fin n), fits X Y C ∧ C.sum w = c ∧ C ∩ D = S
  have hR_not_disj : ∀ S X Y, R S X Y → ¬ Disjoint X Y := by
    rintro S X Y ⟨C, hCfits, hCw, _⟩ hd
    have hge := (hXY X Y).1 C hCfits
    simp only [hd, ite_true] at hge
    omega
  have hR_rect : ∀ S X1 Y1 X2 Y2, R S X1 Y1 → R S X2 Y2 → R S X1 Y2 := by
    rintro S X1 Y1 X2 Y2 ⟨C1, hC1, hw1, hD1⟩ ⟨C2, hC2, hw2, hD2⟩
    let C12 : Finset (Fin n) := (C1 ∩ A) ∪ (C2 \ A)
    let C21 : Finset (Fin n) := (C2 ∩ A) ∪ (C1 \ A)
    have hmem12_D : ∀ x ∈ D, x ∈ C12 ↔ x ∈ S := by
      intro x hxD
      have h1 : x ∈ C1 ↔ x ∈ S := by rw [← hD1, Finset.mem_inter]; exact ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
      have h2 : x ∈ C2 ↔ x ∈ S := by rw [← hD2, Finset.mem_inter]; exact ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
      by_cases hxA : x ∈ A
      · simp [C12, hxA, h1]
      · simp [C12, hxA, h2]
    have hfits_mix : ∀ (X Y Ya Xb : Finset (Fin k)) (U V : Finset (Fin n)),
        fits X Ya U → U ∩ D = S → fits Xb Y V → V ∩ D = S → fits X Y ((U ∩ A) ∪ (V \ A)) := by
      intro X Y Ya Xb U V hU hUD hV hVD
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hxI
        by_cases hxA : x ∈ A
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hU.1 hxI, hxA⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hV.1 hxI, hxA⟩)
      · rw [Finset.disjoint_union_left]
        exact ⟨hU.2.1.mono_left Finset.inter_subset_left, hV.2.1.mono_left Finset.sdiff_subset⟩
      · intro e heG
        have hUD_iff : ∀ x ∈ D, x ∈ U ↔ x ∈ V := fun x hxD => by
          have a : x ∈ U ↔ x ∈ S := by rw [← hUD, Finset.mem_inter]; exact ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
          have b : x ∈ V ↔ x ∈ S := by rw [← hVD, Finset.mem_inter]; exact ⟨fun h => ⟨h, hxD⟩, fun h => h.1⟩
          exact a.trans b.symm
        have hmem_UV : ∀ x, (x ∈ (U ∩ A) ∪ (V \ A) ↔ (if x ∈ A then x ∈ U else x ∈ V)) := by
          intro x; by_cases hxA : x ∈ A <;> simp [hxA]
        rw [hmem_UV e.1, hmem_UV e.2]
        by_cases h1D : e.1 ∈ D
        · by_cases h2A : e.2 ∈ A
          · simp only [h2A, ite_true]
            rcases hU.2.2.1 e heG with h1 | h2
            · left; by_cases h1A : e.1 ∈ A <;> simp [h1A, h1, (hUD_iff e.1 h1D).mp]
            · exact Or.inr h2
          · simp only [h2A, ite_false]
            rcases hV.2.2.1 e heG with h1 | h2
            · left; by_cases h1A : e.1 ∈ A <;> simp [h1A, h1, (hUD_iff e.1 h1D).mpr]
            · exact Or.inr h2
        · by_cases h2D : e.2 ∈ D
          · by_cases h1A : e.1 ∈ A
            · simp only [h1A, ite_true]
              rcases hU.2.2.1 e heG with h1 | h2
              · exact Or.inl h1
              · right; by_cases h2A : e.2 ∈ A <;> simp [h2A, h2, (hUD_iff e.2 h2D).mp]
            · simp only [h1A, ite_false]
              rcases hV.2.2.1 e heG with h1 | h2
              · exact Or.inl h1
              · right; by_cases h2A : e.2 ∈ A <;> simp [h2A, h2, (hUD_iff e.2 h2D).mpr]
          · have hsame := hGcut e heG h1D h2D
            by_cases h1A : e.1 ∈ A
            · have h2A : e.2 ∈ A := hsame.mp h1A
              simp only [h1A, h2A, ite_true]
              exact hU.2.2.1 e heG
            · have h2A : e.2 ∉ A := fun h => h1A (hsame.mpr h)
              simp only [h1A, h2A, ite_false]
              exact hV.2.2.1 e heG
      · intro i
        simp [(hpA i).1, hU.2.2.2.1 i]
      · intro j
        simp [(hqA j).1, hV.2.2.2.2 j]
    have hfits12 : fits X1 Y2 C12 := hfits_mix X1 Y2 Y1 X2 C1 C2 hC1 hD1 hC2 hD2
    have hfits21 : fits X2 Y1 C21 := hfits_mix X2 Y1 Y2 X1 C2 C1 hC2 hD2 hC1 hD1
    have hdisj1 : Disjoint (C1 ∩ A) (C2 \ A) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hdisj2 : Disjoint (C2 ∩ A) (C1 \ A) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hsum12 : C12.sum w = (C1 ∩ A).sum w + (C2 \ A).sum w := Finset.sum_union hdisj1
    have hsum21 : C21.sum w = (C2 ∩ A).sum w + (C1 \ A).sum w := Finset.sum_union hdisj2
    have hsplit1 : (C1 ∩ A).sum w + (C1 \ A).sum w = C1.sum w := sum_inter_add_sdiff C1 A w
    have hsplit2 : (C2 ∩ A).sum w + (C2 \ A).sum w = C2.sum w := sum_inter_add_sdiff C2 A w
    have hge12 : c ≤ C12.sum w := le_trans (Nat.le_add_right c _) ((hXY X1 Y2).1 C12 hfits12)
    have hge21 : c ≤ C21.sum w := le_trans (Nat.le_add_right c _) ((hXY X2 Y1).1 C21 hfits21)
    have hweq12 : C12.sum w = c := by omega
    have hD12 : C12 ∩ D = S := by
      ext x
      rw [Finset.mem_inter]
      constructor
      · rintro ⟨hx12, hxD⟩; exact (hmem12_D x hxD).mp hx12
      · intro hxS
        have hxD : x ∈ D := by rw [← hD1] at hxS; exact (Finset.mem_inter.mp hxS).2
        exact ⟨(hmem12_D x hxD).mpr hxS, hxD⟩
    exact ⟨C12, hfits12, hweq12, hD12⟩
  let P : Finset (Finset (Fin n)) := D.powerset
  have hPcard : P.card ≤ 2 ^ h := by
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by omega) hDcard
  have hhit_card : ∀ X Y : Finset (Fin k), ¬ Disjoint X Y →
      1 ≤ (P.filter (fun S => R S X Y)).card ∧ (P.filter (fun S => R S X Y)).card ≤ t := by
    intro X Y hnd
    have hXYm := (hXY X Y).2
    simp only [hnd, ite_false, add_zero] at hXYm
    constructor
    · obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hXYm.1)
      rw [Finset.mem_filter] at hC
      refine Finset.card_pos.mpr ⟨C ∩ D, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, C, hC.2.1, hC.2.2, rfl⟩⟩
    · have hmap : ∀ S ∈ P.filter (fun S => R S X Y), ∃ C ∈ Finset.univ.filter (fun C => fits X Y C ∧ C.sum w = c), C ∩ D = S := by
        intro S hS
        obtain ⟨C, hCf, hCw, hCD⟩ := (Finset.mem_filter.mp hS).2
        exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hCf, hCw⟩, hCD⟩
      let f : Finset (Fin n) → Finset (Fin n) := fun S =>
        if hS : S ∈ P.filter (fun S => R S X Y) then Classical.choose (hmap S hS) else ∅
      have hcard_le : (P.filter (fun S => R S X Y)).card ≤
          (Finset.univ.filter (fun C => fits X Y C ∧ C.sum w = c)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro S hS
          dsimp only [f]
          split_ifs
          · exact (Classical.choose_spec (hmap S hS)).1
          · contradiction
        · intro S1 hS1 S2 hS2 heq
          have h1 := (Classical.choose_spec (hmap S1 hS1)).2
          have h2 := (Classical.choose_spec (hmap S2 hS2)).2
          dsimp only [f] at heq
          split_ifs at heq
          · rw [← h1, ← h2, heq]
          · contradiction
          · contradiction
          · contradiction
      exact hcard_le.trans hXYm.2
  constructor
  · have hexS : ∀ i : Fin k, ∃ S ∈ P, R S {i} {i} := by
      intro i
      have hnd : ¬ Disjoint ({i} : Finset (Fin k)) {i} := by simp
      have hpos : 0 < (P.filter (fun S => R S {i} {i})).card := by
        convert Nat.lt_of_lt_of_le Nat.zero_lt_one (hhit_card {i} {i} hnd).1
      obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
      have hS' := Finset.mem_filter.mp hS
      exact ⟨S, hS'.1, hS'.2⟩
    let phi : Fin k → Finset (Fin n) := fun i => Classical.choose (hexS i)
    have hphi_mem : ∀ i, phi i ∈ P := fun i => (Classical.choose_spec (hexS i)).1
    have hphi_inj : Function.Injective phi := by
      intro i j hij
      by_contra hne
      have hi : R (phi i) {i} {i} := (Classical.choose_spec (hexS i)).2
      have hj : R (phi j) {j} {j} := (Classical.choose_spec (hexS j)).2
      rw [hij] at hi
      have hmix := hR_rect (phi j) {i} {i} {j} {j} hi hj
      exact hR_not_disj (phi j) {i} {j} hmix (Finset.disjoint_singleton.mpr hne)
    have hle : (Finset.univ : Finset (Fin k)).card ≤ P.card :=
      Finset.card_le_card_of_injOn phi (fun i _ => hphi_mem i) (fun i _ j _ h => hphi_inj h)
    rw [Finset.card_fin] at hle
    exact hle.trans hPcard
  · let L : Finset (Fin n) → Finset (Fin k) → Prop := fun S X => ∃ Y, R S X Y
    let M : Finset (Fin n) → Finset (Fin k) → Prop := fun S Y => ∃ X, R S X Y
    have hR_iff : ∀ S X Y, R S X Y ↔ L S X ∧ M S Y := fun S X Y =>
      ⟨fun h => ⟨⟨Y, h⟩, ⟨X, h⟩⟩, fun ⟨⟨Y', h1⟩, ⟨X', h2⟩⟩ => hR_rect S X Y' X' Y h1 h2⟩
    let Fam : Finset (Finset (Finset (Fin n))) := P.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t)
    have hFam_card : Fam.card ≤ ∑ j ∈ Finset.Icc 1 t, Nat.choose (2 ^ h) j := by
      dsimp only [Fam]
      rw [card_powerset_Icc]
      exact Finset.sum_le_sum fun j _ => choose_mono_left hPcard
    have hdecomp : ∀ X Y : Finset (Fin k),
        (if Disjoint X Y then (0 : ℚ) else 1) =
          ∑ F ∈ Fam, ((-1 : ℚ) ^ (F.card - 1) * (if ∀ S ∈ F, L S X then 1 else 0)) *
            (if ∀ S ∈ F, M S Y then 1 else 0) := by
      intro X Y
      let hit := P.filter (fun S => R S X Y)
      have hhit_le : hit.card ≤ t := by
        by_cases hd : Disjoint X Y
        · have hemp : hit = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro S _ hR; exact hR_not_disj S X Y hR hd
          rw [hemp, Finset.card_empty]; exact Nat.zero_le t
        · exact (hhit_card X Y hd).2
      have hhit_ne : hit.Nonempty ↔ ¬ Disjoint X Y := by
        constructor
        · rintro ⟨S, hS⟩ hd; exact hR_not_disj S X Y (Finset.mem_filter.mp hS).2 hd
        · intro hnd
          have hpos : 0 < hit.card := Nat.lt_of_lt_of_le Nat.zero_lt_one (hhit_card X Y hnd).1
          exact Finset.card_pos.mp hpos
      have hie := trunc_ie t hit hhit_le
      have hrhs : (if Disjoint X Y then (0 : ℚ) else 1) =
          ∑ F ∈ hit.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t), (-1 : ℚ) ^ (F.card - 1) := by
        rw [hie]
        by_cases hd : Disjoint X Y
        · have hne : ¬ hit.Nonempty := fun h => hhit_ne.mp h hd
          simp [hd, hne]
        · have hne : hit.Nonempty := hhit_ne.mpr hd
          simp [hd, hne]
      rw [hrhs]
      have hsub : hit.powerset.filter (fun F => 1 ≤ F.card ∧ F.card ≤ t) =
          Fam.filter (fun F => (∀ S ∈ F, L S X) ∧ (∀ S ∈ F, M S Y)) := by
        ext F
        simp only [Fam, hit, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hFhit, h1, h2⟩
          refine ⟨⟨fun S hSF => (Finset.mem_filter.mp (hFhit hSF)).1, h1, h2⟩, ?_, ?_⟩
          · intro S hSF; exact ((hR_iff S X Y).mp (Finset.mem_filter.mp (hFhit hSF)).2).1
          · intro S hSF; exact ((hR_iff S X Y).mp (Finset.mem_filter.mp (hFhit hSF)).2).2
        · rintro ⟨⟨hFP, h1, h2⟩, hL, hM⟩
          refine ⟨fun S hSF => Finset.mem_filter.mpr ⟨hFP hSF, (hR_iff S X Y).mpr ⟨hL S hSF, hM S hSF⟩⟩, h1, h2⟩
      rw [hsub, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro F _
      split_ifs <;> simp_all
    have hbound : 2 ^ k - 1 ≤ Fam.card := by
      by_contra hlt
      push Not at hlt
      let s : Finset (Finset (Fin k)) := Finset.univ.erase ∅
      have hscard : s.card = 2 ^ k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      let eFam : Fin Fam.card ≃ Fam := (Fintype.equivFinOfCardEq (Fintype.card_coe Fam)).symm
      let g : Fin Fam.card → Finset (Fin k) → ℚ := fun a Y => if ∀ S ∈ (eFam a).1, M S Y then 1 else 0
      obtain ⟨v, ⟨Y1, hY1s, hvY1⟩, hvout, hvortho⟩ := exists_nonzero_ortho Fam.card s g (hscard ▸ hlt)
      have hv0 : v ∅ = 0 := hvout ∅ (by simp [s])
      have hvsum : ∀ X : Finset (Fin k),
          ∑ Y : Finset (Fin k), (if Disjoint X Y then (0 : ℚ) else 1) * v Y = 0 := by
        intro X
        simp_rw [hdecomp X]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro F hF
        have hmul : ∑ Y : Finset (Fin k),
            ((-1 : ℚ) ^ (F.card - 1) * (if ∀ S ∈ F, L S X then 1 else 0)) *
              (if ∀ S ∈ F, M S Y then 1 else 0) * v Y =
            ((-1 : ℚ) ^ (F.card - 1) * (if ∀ S ∈ F, L S X then 1 else 0)) *
              ∑ Y : Finset (Fin k), (if ∀ S ∈ F, M S Y then 1 else 0) * v Y := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro Y _; ring
        rw [hmul]
        have hYsum : ∑ Y : Finset (Fin k), (if ∀ S ∈ F, M S Y then 1 else 0) * v Y =
            ∑ Y ∈ s, (if ∀ S ∈ F, M S Y then 1 else 0) * v Y := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
          simp [s, hv0]
        rw [hYsum]
        let a := eFam.symm ⟨F, hF⟩
        have ha : (eFam a).1 = F := by simp [a]
        have ho := hvortho a
        simp only [g, ha] at ho
        rw [ho, mul_zero]
      exact hvY1 (nonempty_subsets_vanish v hv0 hvsum Y1)
    have hrange : ∑ j ∈ Finset.range (t + 1), Nat.choose (2 ^ h) j =
        1 + ∑ j ∈ Finset.Icc 1 t, Nat.choose (2 ^ h) j := by
      have h0 : Finset.range (t + 1) = insert 0 (Finset.Icc 1 t) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [h0, Finset.sum_insert (by simp), Nat.choose_zero_right]
    rw [hrange]
    have hpos2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

private lemma good_h0_imp_k0 {k t : ℕ} (hgood : GoodSpec k 0 t) : k = 0 := by
  classical
  by_contra hk
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  let i0 : Fin k := ⟨0, hkpos⟩
  obtain ⟨n, c, G, w, D, A, I, O, p, q, hDcard, _, _, hpA, hqA, hGcut, hXY⟩ := hgood
  have hDemp : D = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hDcard)
  let fits : Finset (Fin k) → Finset (Fin k) → Finset (Fin n) → Prop :=
    fun X Y C => I ⊆ C ∧ Disjoint C O ∧ (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
      (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
  have hpick : ∀ X Y : Finset (Fin k), ∃ C, fits X Y C ∧ C.sum w = c + (if Disjoint X Y then 1 else 0) := by
    intro X Y
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hXY X Y).2.1)
    rw [Finset.mem_filter] at hC
    exact ⟨C, hC.2.1, hC.2.2⟩
  have hmix : ∀ (X Y Ya Xb : Finset (Fin k)) (U V : Finset (Fin n)),
      fits X Ya U → fits Xb Y V → fits X Y ((U ∩ A) ∪ (V \ A)) := by
    intro X Y Ya Xb U V hU hV
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hxI
      by_cases hxA : x ∈ A
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hU.1 hxI, hxA⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hV.1 hxI, hxA⟩)
    · rw [Finset.disjoint_union_left]
      exact ⟨hU.2.1.mono_left Finset.inter_subset_left, hV.2.1.mono_left Finset.sdiff_subset⟩
    · intro e heG
      have h1D : e.1 ∉ D := by rw [hDemp]; simp
      have h2D : e.2 ∉ D := by rw [hDemp]; simp
      have hsame := hGcut e heG h1D h2D
      by_cases h1A : e.1 ∈ A
      · have h2A : e.2 ∈ A := hsame.mp h1A
        rcases hU.2.2.1 e heG with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h1A⟩))
        · exact Or.inr (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h2, h2A⟩))
      · have h2A : e.2 ∉ A := fun h => h1A (hsame.mpr h)
        rcases hV.2.2.1 e heG with h1 | h2
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, h1A⟩))
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h2A⟩))
    · intro i; simp [(hpA i).1, hU.2.2.2.1 i]
    · intro j; simp [(hqA j).1, hV.2.2.2.2 j]
  obtain ⟨C0, hC0, hw0⟩ := hpick {i0} {i0}
  have hnd : ¬ Disjoint ({i0} : Finset (Fin k)) {i0} := by simp
  simp only [hnd, ite_false, add_zero] at hw0
  obtain ⟨C3, hC3, hw3⟩ := hpick ∅ ∅
  simp only [Finset.disjoint_empty_left, ite_true] at hw3
  have hmix3a : fits ∅ {i0} ((C3 ∩ A) ∪ (C0 \ A)) := hmix ∅ {i0} ∅ {i0} C3 C0 hC3 hC0
  have hmix3b : fits {i0} ∅ ((C0 ∩ A) ∪ (C3 \ A)) := hmix {i0} ∅ {i0} ∅ C0 C3 hC0 hC3
  have hge3a : c + 1 ≤ ((C3 ∩ A) ∪ (C0 \ A)).sum w := by
    have h := (hXY ∅ {i0}).1 _ hmix3a; simp only [Finset.disjoint_empty_left, ite_true] at h; exact h
  have hge3b : c + 1 ≤ ((C0 ∩ A) ∪ (C3 \ A)).sum w := by
    have h := (hXY {i0} ∅).1 _ hmix3b; simp only [Finset.disjoint_empty_right, ite_true] at h; exact h
  have hdisj : ∀ U V : Finset (Fin n), ((U ∩ A) ∪ (V \ A)).sum w = (U ∩ A).sum w + (V \ A).sum w := fun U V =>
    Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  have hs3a := hdisj C3 C0
  have hs3b := hdisj C0 C3
  have hsp0 := sum_inter_add_sdiff C0 A w
  have hsp3 := sum_inter_add_sdiff C3 A w
  omega

private lemma block_partition {t k : ℕ} (d : Fin t → ℕ) (hd : ∑ i, d i = k) :
    ∃ blk : Fin k → Fin t, ∀ i : Fin t, (Finset.univ.filter (fun x : Fin k => blk x = i)).card = d i := by
  let s : Fin t → ℕ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin t => j < i), d j
  have hle : ∀ i : Fin t, s i + d i ≤ k := by
    intro i
    rw [← hd]
    have hsub : insert i (Finset.univ.filter (fun j : Fin t => j < i)) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : i ∉ Finset.univ.filter (fun j : Fin t => j < i) := by simp
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := d) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hnot] at hsum
    dsimp only [s]
    omega
  have hmono : ∀ i j : Fin t, i < j → s i + d i ≤ s j := by
    intro i j hij
    have hsub : insert i (Finset.univ.filter (fun u : Fin t => u < i)) ⊆
        Finset.univ.filter (fun u : Fin t => u < j) := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_filter] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, ?_⟩
      rcases hu with rfl | ⟨_, hui⟩
      · exact hij
      · exact lt_trans hui hij
    have hnot : i ∉ Finset.univ.filter (fun u : Fin t => u < i) := by simp
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := d) hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert hnot] at hsum
    dsimp only [s]
    omega
  have hcov : ∀ x : Fin k, ∃ i : Fin t, s i ≤ x.val ∧ x.val < s i + d i := by
    intro x
    have hex : ∃ i : Fin t, x.val < s i + d i := by
      by_contra hno
      push Not at hno
      have hge : ∀ i : Fin t, s i + d i ≤ x.val := hno
      have htot : ∑ i : Fin t, d i ≤ x.val := by
        cases t with
        | zero => simp at hd; exact Nat.zero_le _
        | succ t' =>
          let last : Fin (t' + 1) := ⟨t', Nat.lt_succ_self t'⟩
          have hlast := hge last
          have hall : insert last (Finset.univ.filter (fun j : Fin (t' + 1) => j < last)) = Finset.univ := by
            ext j
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            by_cases hjl : j = last
            · exact Or.inl hjl
            · exact Or.inr (Fin.lt_def.mpr (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hjl (Fin.ext h))))
          have hnot : last ∉ Finset.univ.filter (fun j : Fin (t' + 1) => j < last) := by simp
          have heq : ∑ i : Fin (t' + 1), d i = d last + s last := by
            rw [← hall, Finset.sum_insert hnot]
          linarith
      rw [hd] at htot
      exact absurd htot (not_le.mpr x.isLt)
    let T := Finset.univ.filter (fun i : Fin t => x.val < s i + d i)
    have hTne : T.Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i0 := T.min' hTne
    have hi0T : i0 ∈ T := Finset.min'_mem T hTne
    have hi0lt : x.val < s i0 + d i0 := (Finset.mem_filter.mp hi0T).2
    have hi0le : s i0 ≤ x.val := by
      by_cases h0 : i0.val = 0
      · have hs0 : s i0 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [Finset.mem_filter] at hj
          have : j.val < i0.val := hj.2
          omega
        omega
      · let prev : Fin t := ⟨i0.val - 1, by omega⟩
        have hprev_val : prev.val = i0.val - 1 := rfl
        have hprev_lt : prev < i0 := Fin.lt_def.mpr (by omega)
        have hprev_not : prev ∉ T := fun h => not_lt_of_ge (Finset.min'_le T prev h) hprev_lt
        rw [Finset.mem_filter] at hprev_not
        push Not at hprev_not
        have hprev_ge : s prev + d prev ≤ x.val := hprev_not (Finset.mem_univ prev)
        have hseq : s i0 = s prev + d prev := by
          have hset : Finset.univ.filter (fun j : Fin t => j < i0) =
              insert prev (Finset.univ.filter (fun j : Fin t => j < prev)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.lt_def, Fin.ext_iff]
            omega
          have hnot : prev ∉ Finset.univ.filter (fun j : Fin t => j < prev) := by simp
          simp only [s, hset, Finset.sum_insert hnot]
          ring
        omega
    exact ⟨i0, hi0le, hi0lt⟩
  let blk : Fin k → Fin t := fun x => Classical.choose (hcov x)
  have hblk_spec : ∀ x : Fin k, s (blk x) ≤ x.val ∧ x.val < s (blk x) + d (blk x) :=
    fun x => Classical.choose_spec (hcov x)
  have hblk_iff : ∀ (x : Fin k) (i : Fin t), blk x = i ↔ s i ≤ x.val ∧ x.val < s i + d i := by
    intro x i
    constructor
    · rintro rfl; exact hblk_spec x
    · rintro ⟨h1, h2⟩
      by_contra hne
      have hb := hblk_spec x
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm := hmono (blk x) i hlt; omega
      · have hm := hmono i (blk x) hgt; omega
  refine ⟨blk, fun i => ?_⟩
  let f : Fin (d i) → Fin k := fun r => ⟨s i + r.val, lt_of_lt_of_le (Nat.add_lt_add_left r.isLt (s i)) (hle i)⟩
  have hbij : Finset.univ.filter (fun x : Fin k => blk x = i) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hblk_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x.val - s i, by omega⟩, Fin.ext (by simp [f]; omega)⟩
    · rintro ⟨r, rfl⟩
      simp [f, r.isLt]
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro r1 r2 heq
    have hval : s i + r1.val = s i + r2.val := congrArg Fin.val heq
    exact Fin.ext (by omega)

private lemma symm_diff_4 {α : Type*} [DecidableEq α] (S1 S2 C : Finset α)
    (h1 : S1 ⊆ C) (h2 : S2 ⊆ C) :
    2 * S1.card + 2 * S2.card ≤ 4 * C.card ∧
      (2 * S1.card + 2 * S2.card = 4 * C.card ↔ C = S1 ∧ C = S2) ∧
      (S1 ≠ S2 ∨ C ≠ S1 → 2 * S1.card + 2 * S2.card + 2 ≤ 4 * C.card) := by
  have hc1 : S1.card ≤ C.card := Finset.card_le_card h1
  have hc2 : S2.card ≤ C.card := Finset.card_le_card h2
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro heq
      exact ⟨(Finset.eq_of_subset_of_card_le h1 (by omega)).symm,
        (Finset.eq_of_subset_of_card_le h2 (by omega)).symm⟩
    · rintro ⟨rfl, h12⟩; rw [← h12]; omega
  · intro hne
    by_contra hlt
    have heq : 2 * S1.card + 2 * S2.card = 4 * C.card := by omega
    have h1e : C = S1 := (Finset.eq_of_subset_of_card_le h1 (by omega)).symm
    have h2e : C = S2 := (Finset.eq_of_subset_of_card_le h2 (by omega)).symm
    rcases hne with h12 | hC1
    · exact h12 (h1e.symm.trans h2e)
    · exact hC1 h1e

private inductive GV (k h : ℕ) (Br RBr : Type)
  | cut : Fin h → GV k h Br RBr
  | pad : GV k h Br RBr
  | portL : Fin k → GV k h Br RBr
  | compL : Fin k → GV k h Br RBr
  | portR : Fin k → GV k h Br RBr
  | compR : Fin k → GV k h Br RBr
  | brL : Br → GV k h Br RBr
  | brR : RBr → GV k h Br RBr
  deriving DecidableEq

private instance instFintypeGV (k h : ℕ) (Br RBr : Type) [Fintype Br] [Fintype RBr] :
    Fintype (GV k h Br RBr) :=
  Fintype.ofEquiv (Fin h ⊕ Unit ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Fin k ⊕ Br ⊕ RBr)
    { toFun := fun x => match x with
        | .inl j => .cut j
        | .inr (.inl ()) => .pad
        | .inr (.inr (.inl i)) => .portL i
        | .inr (.inr (.inr (.inl i))) => .compL i
        | .inr (.inr (.inr (.inr (.inl i)))) => .portR i
        | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .compR i
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))) => .brL b
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr r)))))) => .brR r
      invFun := fun v => match v with
        | .cut j => .inl j
        | .pad => .inr (.inl ())
        | .portL i => .inr (.inr (.inl i))
        | .compL i => .inr (.inr (.inr (.inl i)))
        | .portR i => .inr (.inr (.inr (.inr (.inl i))))
        | .compR i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
        | .brL b => .inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))
        | .brR r => .inr (.inr (.inr (.inr (.inr (.inr (.inr r))))))
      left_inv := by rintro (j | ⟨⟩ | i | i | i | i | b | r) <;> rfl
      right_inv := by rintro (j | ⟨⟩ | i | i | i | i | b | r) <;> rfl }

private lemma part2 {k h t : ℕ} (ht : 0 < t) (d : Fin t → ℕ) (hd : ∑ i, d i = k)
    (hr : 1 + ∑ i, (2 ^ d i - 1) ≤ 2 ^ h) : GoodSpec k h t := by
  classical
  obtain ⟨blk, hblk⟩ := block_partition d hd
  let block : Fin t → Finset (Fin k) := fun i => Finset.univ.filter (fun x : Fin k => blk x = i)
  let NonEmptySub (i : Fin t) := {U : Finset (Fin k) // U.Nonempty ∧ U ⊆ block i}
  let Br := Option (Σ i : Fin t, NonEmptySub i)
  let RBr := Option (Σ (i : Fin t) (U : NonEmptySub i), {a : Fin k // a ∈ U.1})
  let toBr : RBr → Br := fun r => match r with
    | none => none
    | some ⟨i, U, _⟩ => some ⟨i, U⟩
  have hcard_sub : ∀ i : Fin t, Fintype.card (NonEmptySub i) = 2 ^ d i - 1 := by
    intro i
    have hbij : (Finset.univ : Finset (NonEmptySub i)).card = ((block i).powerset.erase ∅).card := by
      refine Finset.card_bij (fun (u : NonEmptySub i) _ => u.1) ?_ ?_ ?_
      · intro u _
        exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp u.2.1, Finset.mem_powerset.mpr u.2.2⟩
      · intro u1 _ u2 _ heq; exact Subtype.ext heq
      · intro S hS
        rw [Finset.mem_erase, Finset.mem_powerset] at hS
        exact ⟨⟨S, Finset.nonempty_iff_ne_empty.mpr hS.1, hS.2⟩, Finset.mem_univ _, rfl⟩
    rw [Finset.card_univ] at hbij
    rw [hbij, Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
    dsimp only [block]
    rw [hblk i]
  have hcard_Br : Fintype.card Br ≤ Fintype.card (Finset (Fin h)) := by
    rw [Fintype.card_option, Fintype.card_sigma]
    simp_rw [hcard_sub]
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  obtain ⟨encEmb⟩ := Function.Embedding.nonempty_of_card_le hcard_Br
  let enc : Br → Finset (Fin h) := encEmb
  have henc_inj : Function.Injective enc := encEmb.injective
  let V := GV k h Br RBr
  let M0 : ℕ := 4 * h + 10
  let wV : V → ℕ := fun v => match v with
    | .cut _ => 4
    | .pad => 2
    | .portL _ => 1
    | .compL _ => 1
    | .portR _ => 1
    | .compR _ => 1
    | .brL none => M0 + 2 * (enc none).card
    | .brL (some u) => M0 + 1 + 2 * (enc (some u)).card
    | .brR r => M0 + 2 * (enc (toBr r)).card
  let edgeRel : V → V → Prop := fun u v =>
    (∃ i, u = .portL i ∧ v = .compL i) ∨
    (∃ i, u = .portR i ∧ v = .compR i) ∨
    (∃ b1 b2, b1 ≠ b2 ∧ u = .brL b1 ∧ v = .brL b2) ∨
    (∃ r1 r2, r1 ≠ r2 ∧ u = .brR r1 ∧ v = .brR r2) ∨
    (∃ b j, j ∈ enc b ∧ u = .brL b ∧ v = .cut j) ∨
    (∃ r j, j ∈ enc (toBr r) ∧ u = .brR r ∧ v = .cut j) ∨
    (∃ i U x, x ∈ U.1 ∧ u = .brL (some ⟨i, U⟩) ∧ v = .portL x) ∨
    (∃ i U x, x ∈ block i ∧ x ∉ U.1 ∧ u = .brL (some ⟨i, U⟩) ∧ v = .compL x) ∨
    (∃ i U a, u = .brR (some ⟨i, U, a⟩) ∧ v = .portR a.1) ∨
    (∃ i U a x, x ∈ U.1 ∧ x < a.1 ∧ u = .brR (some ⟨i, U, a⟩) ∧ v = .compR x)
  let GVset : Finset (V × V) := Finset.univ.filter (fun e => edgeRel e.1 e.2)
  let DV : Finset V := Finset.univ.image GV.cut
  let AV : Finset V := Finset.univ.filter (fun v => match v with
    | .pad | .portL _ | .compL _ | .brL _ => True
    | _ => False)
  let IV : Finset V := {.pad}
  let OV : Finset V := ∅
  let sumBL : ℕ := ∑ b : Br, wV (.brL b)
  let sumBR : ℕ := ∑ r : RBr, wV (.brR r)
  have hsumBL_ge : M0 + 2 * (enc none).card ≤ sumBL := by
    have h := Finset.single_le_sum (f := fun b : Br => wV (.brL b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (none : Br))
    simpa [wV] using h
  have hsumBR_ge : M0 + 2 * (enc none).card ≤ sumBR := by
    have h := Finset.single_le_sum (f := fun r : RBr => wV (.brR r)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (none : RBr))
    simpa [wV, toBr] using h
  let c : ℕ := sumBL + sumBR + 2 * k + 1 - 2 * M0
  have hc_eq : c + 2 * M0 = sumBL + sumBR + 2 * k + 1 := by
    have : 2 * M0 ≤ sumBL + sumBR := by omega
    omega
  let fitsV : Finset (Fin k) → Finset (Fin k) → Finset V → Prop := fun X Y C =>
    IV ⊆ C ∧ Disjoint C OV ∧ (∀ e ∈ GVset, e.1 ∈ C ∨ e.2 ∈ C) ∧
    (∀ i, i ∈ X ↔ GV.portL i ∈ C) ∧ (∀ j, j ∈ Y ↔ GV.portR j ∈ C)
  have hsumV_decomp : ∀ C : Finset V,
      C.sum wV =
        (∑ j : Fin h, if GV.cut j ∈ C then 4 else 0) +
        (if GV.pad ∈ C then 2 else 0) +
        (∑ i : Fin k, ((if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0))) +
        (∑ i : Fin k, ((if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0))) +
        (∑ b : Br, if GV.brL b ∈ C then wV (.brL b) else 0) +
        (∑ r : RBr, if GV.brR r ∈ C then wV (.brR r) else 0) := by
    intro C
    have hCu : C = Finset.univ ∩ C := by simp
    conv_lhs => rw [hCu, ← Finset.sum_ite_mem Finset.univ C wV]
    have huniv : (Finset.univ : Finset V) =
        Finset.univ.image GV.cut ∪ ({GV.pad} ∪ (Finset.univ.image GV.portL ∪ (Finset.univ.image GV.compL ∪
        (Finset.univ.image GV.portR ∪ (Finset.univ.image GV.compR ∪ (Finset.univ.image GV.brL ∪ Finset.univ.image GV.brR)))))) := by
      ext v; cases v <;> simp
    rw [huniv]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨j, rfl⟩; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; subst hv; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨i, rfl⟩; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨i, rfl⟩; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨i, rfl⟩; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨i, rfl⟩; simp)]
    rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro v hv; simp at hv; rcases hv with ⟨b, rfl⟩; simp)]
    rw [Finset.sum_image (fun _ _ _ _ h => GV.cut.inj h),
      Finset.sum_singleton,
      Finset.sum_image (fun _ _ _ _ h => GV.portL.inj h),
      Finset.sum_image (fun _ _ _ _ h => GV.compL.inj h),
      Finset.sum_image (fun _ _ _ _ h => GV.portR.inj h),
      Finset.sum_image (fun _ _ _ _ h => GV.compR.inj h),
      Finset.sum_image (fun _ _ _ _ h => GV.brL.inj h),
      Finset.sum_image (fun _ _ _ _ h => GV.brR.inj h)]
    simp only [wV, Finset.sum_add_distrib]
    ring
  have hcut_sum : ∀ C : Finset V,
      (∑ j : Fin h, if GV.cut j ∈ C then 4 else 0) = 4 * (Finset.univ.filter (fun j : Fin h => GV.cut j ∈ C)).card := by
    intro C
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcliqueL : ∀ X Y C, fitsV X Y C →
      (∀ b : Br, GV.brL b ∈ C) ∨ (∃! b : Br, GV.brL b ∉ C) := by
    intro X Y C hC
    by_cases hall : ∀ b : Br, GV.brL b ∈ C
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨b0, hb0⟩ := hall
      refine ⟨b0, hb0, fun b1 hb1 => ?_⟩
      by_contra hne
      have he : (GV.brL b1, GV.brL b0) ∈ GVset := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        exact Or.inr (Or.inr (Or.inl ⟨b1, b0, hne, rfl, rfl⟩))
      rcases hC.2.2.1 _ he with h1 | h2
      · exact hb1 h1
      · exact hb0 h2
  have hcliqueR : ∀ X Y C, fitsV X Y C →
      (∀ r : RBr, GV.brR r ∈ C) ∨ (∃! r : RBr, GV.brR r ∉ C) := by
    intro X Y C hC
    by_cases hall : ∀ r : RBr, GV.brR r ∈ C
    · exact Or.inl hall
    · right
      push Not at hall
      obtain ⟨r0, hr0⟩ := hall
      refine ⟨r0, hr0, fun r1 hr1 => ?_⟩
      by_contra hne
      have he : (GV.brR r1, GV.brR r0) ∈ GVset := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r1, r0, hne, rfl, rfl⟩)))
      rcases hC.2.2.1 _ he with h1 | h2
      · exact hr1 h1
      · exact hr0 h2
  have hportL_ge : ∀ X Y C, fitsV X Y C → ∀ i : Fin k,
      1 ≤ (if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0) := by
    intro X Y C hC i
    have he : (GV.portL i, GV.compL i) ∈ GVset := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inl ⟨i, rfl, rfl⟩⟩
    rcases hC.2.2.1 _ he with h1 | h2
    · simp [h1]
    · simp [h2]
  have hportR_ge : ∀ X Y C, fitsV X Y C → ∀ i : Fin k,
      1 ≤ (if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0) := by
    intro X Y C hC i
    have he : (GV.portR i, GV.compR i) ∈ GVset := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨i, rfl, rfl⟩)⟩
    rcases hC.2.2.1 _ he with h1 | h2
    · simp [h1]
    · simp [h2]
  have hportL_sum_ge : ∀ X Y C, fitsV X Y C →
      k ≤ ∑ i : Fin k, ((if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0)) := by
    intro X Y C hC
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hportL_ge X Y C hC i
  have hportR_sum_ge : ∀ X Y C, fitsV X Y C →
      k ≤ ∑ i : Fin k, ((if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0)) := by
    intro X Y C hC
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hportR_ge X Y C hC i
  have hbl_all : ∀ (C : Finset V), (∀ b : Br, GV.brL b ∈ C) → (∑ b : Br, if GV.brL b ∈ C then wV (.brL b) else 0) = sumBL := by
    intro C h; simp [sumBL, h]
  have hbr_all : ∀ (C : Finset V), (∀ r : RBr, GV.brR r ∈ C) → (∑ r : RBr, if GV.brR r ∈ C then wV (.brR r) else 0) = sumBR := by
    intro C h; simp [sumBR, h]
  have hbl_one : ∀ (C : Finset V) (b0 : Br), (GV.brL b0 ∉ C) → (∀ b, b ≠ b0 → GV.brL b ∈ C) →
      (∑ b : Br, if GV.brL b ∈ C then wV (.brL b) else 0) + wV (.brL b0) = sumBL := by
    intro C b0 hnot hrest
    dsimp only [sumBL]
    rw [← Finset.add_sum_erase Finset.univ (fun b => if GV.brL b ∈ C then wV (.brL b) else 0) (Finset.mem_univ b0)]
    rw [← Finset.add_sum_erase Finset.univ (fun b => wV (.brL b)) (Finset.mem_univ b0)]
    simp only [hnot, ite_false, zero_add]
    have hcongr : ∑ b ∈ Finset.univ.erase b0, (if GV.brL b ∈ C then wV (.brL b) else 0) =
        ∑ b ∈ Finset.univ.erase b0, wV (.brL b) := by
      apply Finset.sum_congr rfl
      intro b hb; simp [hrest b (Finset.mem_erase.mp hb).1]
    rw [hcongr]; ring
  have hbr_one : ∀ (C : Finset V) (r0 : RBr), (GV.brR r0 ∉ C) → (∀ r, r ≠ r0 → GV.brR r ∈ C) →
      (∑ r : RBr, if GV.brR r ∈ C then wV (.brR r) else 0) + wV (.brR r0) = sumBR := by
    intro C r0 hnot hrest
    dsimp only [sumBR]
    rw [← Finset.add_sum_erase Finset.univ (fun r => if GV.brR r ∈ C then wV (.brR r) else 0) (Finset.mem_univ r0)]
    rw [← Finset.add_sum_erase Finset.univ (fun r => wV (.brR r)) (Finset.mem_univ r0)]
    simp only [hnot, ite_false, zero_add]
    have hcongr : ∑ r ∈ Finset.univ.erase r0, (if GV.brR r ∈ C then wV (.brR r) else 0) =
        ∑ r ∈ Finset.univ.erase r0, wV (.brR r) := by
      apply Finset.sum_congr rfl
      intro r hr; simp [hrest r (Finset.mem_erase.mp hr).1]
    rw [hcongr]; ring
  have hcanon : ∀ (X Y : Finset (Fin k)) (b : Br) (r : RBr),
      toBr r = b →
      (match b with | none => True | some ⟨i, U⟩ => X ∩ block i = U.1) →
      (match r with | none => True | some ⟨_, U, a⟩ => a.1 ∈ Y ∧ ∀ x ∈ U.1, x < a.1 → x ∉ Y) →
      ∃ C : Finset V, fitsV X Y C ∧
        C.sum wV = c + (if b = none then 1 else 0) ∧
        GV.brL b ∉ C ∧ GV.brR r ∉ C := by
    intro X Y b r hrb hbX hrY
    let C : Finset V := Finset.univ.filter (fun v => match v with
      | .cut j => j ∈ enc b
      | .pad => True
      | .portL i => i ∈ X
      | .compL i => i ∉ X
      | .portR i => i ∈ Y
      | .compR i => i ∉ Y
      | .brL b' => b' ≠ b
      | .brR r' => r' ≠ r)
    refine ⟨C, ?_, ?_, by simp [C], by simp [C]⟩
    · refine ⟨by simp [C, IV], by simp [OV], ?_, fun i => by simp [C], fun j => by simp [C]⟩
      intro e heG
      rw [Finset.mem_filter] at heG
      rcases heG.2 with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨b1, b2, hne, h1, h2⟩ | ⟨r1, r2, hne, h1, h2⟩ |
        ⟨b', j, hj, h1, h2⟩ | ⟨r', j, hj, h1, h2⟩ | ⟨i, U, x, hx, h1, h2⟩ |
        ⟨i, U, x, hxB, hxU, h1, h2⟩ | ⟨i, U, a, h1, h2⟩ | ⟨i, U, a, x, hxU, hxlt, h1, h2⟩
      · rw [h1, h2]; by_cases hi : i ∈ X <;> simp [C, hi]
      · rw [h1, h2]; by_cases hi : i ∈ Y <;> simp [C, hi]
      · rw [h1, h2]; by_cases hb1 : b1 = b
        · subst hb1; right; simp [C, hne.symm]
        · left; simp [C, hb1]
      · rw [h1, h2]; by_cases hr1 : r1 = r
        · subst hr1; right; simp [C, hne.symm]
        · left; simp [C, hr1]
      · rw [h1, h2]; by_cases hbb : b' = b
        · subst hbb; right; simp [C, hj]
        · left; simp [C, hbb]
      · rw [h1, h2]; by_cases hrr : r' = r
        · subst hrr; right; simp [C, ← hrb, hj]
        · left; simp [C, hrr]
      · rw [h1, h2]; by_cases hbb : some ⟨i, U⟩ = b
        · subst hbb; right
          have hxX : x ∈ X := (Finset.mem_inter.mp (hbX.symm ▸ hx)).1
          simp [C, hxX]
        · left; simp [C, hbb]
      · rw [h1, h2]; by_cases hbb : some ⟨i, U⟩ = b
        · subst hbb; right
          have hxnotX : x ∉ X := fun hxX => hxU (hbX ▸ Finset.mem_inter.mpr ⟨hxX, hxB⟩)
          simp [C, hxnotX]
        · left; simp [C, hbb]
      · rw [h1, h2]; by_cases hrr : some ⟨i, U, a⟩ = r
        · subst hrr; right; simp [C, hrY.1]
        · left; simp [C, hrr]
      · rw [h1, h2]; by_cases hrr : some ⟨i, U, a⟩ = r
        · subst hrr; right; simp [C, hrY.2 x hxU hxlt]
        · left; simp [C, hrr]
    · rw [hsumV_decomp C, hcut_sum C]
      have hcutC : Finset.univ.filter (fun j : Fin h => GV.cut j ∈ C) = enc b := by
        ext j; simp [C]
      have hpadC : GV.pad ∈ C := by simp [C]
      have hplC : ∑ i : Fin k, ((if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0)) = k := by
        trans ∑ _i : Fin k, 1
        · apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ X <;> simp [C, hi]
        · simp
      have hprC : ∑ i : Fin k, ((if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0)) = k := by
        trans ∑ _i : Fin k, 1
        · apply Finset.sum_congr rfl; intro i _; by_cases hi : i ∈ Y <;> simp [C, hi]
        · simp
      have hblC := hbl_one C b (by simp [C]) (fun b' hne => by simp [C, hne])
      have hbrC := hbr_one C r (by simp [C]) (fun r' hne => by simp [C, hne])
      rw [hcutC, hplC, hprC]
      simp only [hpadC, ite_true]
      cases b with
      | none =>
        have hwL : wV (.brL none) = M0 + 2 * (enc none).card := rfl
        have hwR : wV (.brR r) = M0 + 2 * (enc none).card := by simp [wV, hrb]
        simp only [ite_true]
        omega
      | some u =>
        have hwL : wV (.brL (some u)) = M0 + 1 + 2 * (enc (some u)).card := rfl
        have hwR : wV (.brR r) = M0 + 2 * (enc (some u)).card := by simp [wV, hrb]
        simp only [reduceCtorEq, ite_false, add_zero]
        omega
  have hchar : ∀ (X Y : Finset (Fin k)) (C : Finset V), fitsV X Y C →
      (c + (if Disjoint X Y then 1 else 0) ≤ C.sum wV) ∧
      (C.sum wV = c + (if Disjoint X Y then 1 else 0) →
        ∃ (b : Br) (r : RBr),
          toBr r = b ∧
          (Disjoint X Y ↔ b = none) ∧
          (match b with | none => True | some ⟨i, U⟩ => X ∩ block i = U.1) ∧
          (match r with | none => True | some ⟨_, U, a⟩ => a.1 ∈ Y ∧ ∀ x ∈ U.1, x < a.1 → x ∉ Y) ∧
          C = Finset.univ.filter (fun v => match v with
            | .cut j => j ∈ enc b
            | .pad => True
            | .portL i => i ∈ X
            | .compL i => i ∉ X
            | .portR i => i ∈ Y
            | .compR i => i ∉ Y
            | .brL b' => b' ≠ b
            | .brR r' => r' ≠ r)) := by
    intro X Y C hC
    have hpadC : GV.pad ∈ C := hC.1 (by simp [IV])
    have hpl := hportL_sum_ge X Y C hC
    have hpr := hportR_sum_ge X Y C hC
    have hdec := hsumV_decomp C
    rw [hcut_sum C] at hdec
    simp only [hpadC, ite_true] at hdec
    let Scut := Finset.univ.filter (fun j : Fin h => GV.cut j ∈ C)
    have hScut_card : (Finset.univ.filter (fun j : Fin h => GV.cut j ∈ C)).card = Scut.card := rfl
    rw [hScut_card] at hdec
    rcases hcliqueL X Y C hC with hallL | ⟨b0, hb0not, hb0uniq⟩
    · have hbl := hbl_all C hallL
      have hbr_low : sumBR ≤ (∑ r : RBr, if GV.brR r ∈ C then wV (.brR r) else 0) + (M0 + 2 * h) := by
        rcases hcliqueR X Y C hC with hallR | ⟨r0, hr0not, hr0uniq⟩
        · rw [hbr_all C hallR]; omega
        · have h1 := hbr_one C r0 hr0not (fun r hr => by_contra fun h => hr (hr0uniq r h))
          have hcard : (enc (toBr r0)).card ≤ h := by
            simpa using Finset.card_le_univ (enc (toBr r0))
          have hw : wV (.brR r0) ≤ M0 + 2 * h := by simp only [wV]; omega
          omega
      have hbig : c + 2 ≤ C.sum wV := by omega
      exact ⟨by split_ifs <;> omega, fun heq => by split_ifs at heq <;> omega⟩
    · rcases hcliqueR X Y C hC with hallR | ⟨r0, hr0not, hr0uniq⟩
      · have hbr := hbr_all C hallR
        have h1 := hbl_one C b0 hb0not (fun b hb => by_contra fun h => hb (hb0uniq b h))
        have hcard : (enc b0).card ≤ h := by simpa using Finset.card_le_univ (enc b0)
        have hw : wV (.brL b0) ≤ M0 + 1 + 2 * h := by cases b0 <;> simp only [wV] <;> omega
        have hbig : c + 2 ≤ C.sum wV := by omega
        exact ⟨by split_ifs <;> omega, fun heq => by split_ifs at heq <;> omega⟩
      · have hbl := hbl_one C b0 hb0not (fun b hb => by_contra fun h => hb (hb0uniq b h))
        have hbr := hbr_one C r0 hr0not (fun r hr => by_contra fun h => hr (hr0uniq r h))
        have hsub1 : enc b0 ⊆ Scut := by
          intro j hj
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
          have he : (GV.brL b0, GV.cut j) ∈ GVset := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b0, j, hj, rfl, rfl⟩))))⟩
          exact (hC.2.2.1 _ he).resolve_left hb0not
        have hsub2 : enc (toBr r0) ⊆ Scut := by
          intro j hj
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
          have he : (GV.brR r0, GV.cut j) ∈ GVset := by
            rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r0, j, hj, rfl, rfl⟩)))))⟩
          exact (hC.2.2.1 _ he).resolve_left hr0not
        have hsd := symm_diff_4 (enc b0) (enc (toBr r0)) Scut hsub1 hsub2
        have hbr_not_disj : b0 = toBr r0 → b0 ≠ none → ¬ Disjoint X Y := by
          intro hbeq hbne hd
          cases r0 with
          | none => exact hbne (hbeq.trans rfl)
          | some x0 =>
            rcases x0 with ⟨i, U, a⟩
            have hb0eq : b0 = some ⟨i, U⟩ := hbeq
            have heL : (GV.brL b0, GV.portL a.1) ∈ GVset := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              rw [hb0eq]
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, U, a.1, a.2, rfl, rfl⟩))))))
            have haL : GV.portL a.1 ∈ C := (hC.2.2.1 _ heL).resolve_left hb0not
            have heR : (GV.brR (some ⟨i, U, a⟩), GV.portR a.1) ∈ GVset := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, U, a, rfl, rfl⟩))))))))
            have haR : GV.portR a.1 ∈ C := (hC.2.2.1 _ heR).resolve_left hr0not
            have haX : a.1 ∈ X := (hC.2.2.2.1 a.1).mpr haL
            have haY : a.1 ∈ Y := (hC.2.2.2.2 a.1).mpr haR
            exact Finset.disjoint_left.mp hd haX haY
        have hge : c + (if Disjoint X Y then 1 else 0) ≤ C.sum wV := by
          by_cases hd : Disjoint X Y
          · simp only [hd, ite_true]
            by_cases hbeq : b0 = toBr r0
            · cases b0 with
              | none =>
                have hsd1 := hsd.1
                rw [← hbeq] at hsd1
                have hwL : wV (.brL none) = M0 + 2 * (enc none).card := rfl
                have hwR : wV (.brR r0) = M0 + 2 * (enc none).card := by simp [wV, ← hbeq]
                omega
              | some u =>
                exact absurd hd (hbr_not_disj hbeq (by simp))
            · have hne : enc b0 ≠ enc (toBr r0) := fun h => hbeq (henc_inj h)
              have hsd2 := hsd.2.2 (Or.inl hne)
              have hwL : wV (.brL b0) ≤ M0 + 1 + 2 * (enc b0).card := by cases b0 <;> simp only [wV] <;> omega
              have hwR : wV (.brR r0) = M0 + 2 * (enc (toBr r0)).card := rfl
              omega
          · simp only [hd, ite_false, add_zero]
            have hwL : wV (.brL b0) ≤ M0 + 1 + 2 * (enc b0).card := by cases b0 <;> simp only [wV] <;> omega
            have hwR : wV (.brR r0) = M0 + 2 * (enc (toBr r0)).card := rfl
            omega
        refine ⟨hge, fun heq => ?_⟩
        have hbeq : b0 = toBr r0 := by
          by_contra hne
          have hne' : enc b0 ≠ enc (toBr r0) := fun h => hne (henc_inj h)
          have hsd2 := hsd.2.2 (Or.inl hne')
          have hwL : wV (.brL b0) ≤ M0 + 1 + 2 * (enc b0).card := by cases b0 <;> simp only [wV] <;> omega
          have hwR : wV (.brR r0) = M0 + 2 * (enc (toBr r0)).card := rfl
          split_ifs at heq <;> omega
        have hdisj_iff : Disjoint X Y ↔ b0 = none := by
          constructor
          · intro hd
            by_contra hbne
            exact hbr_not_disj hbeq hbne hd
          · intro hb0n
            by_contra hnd
            simp only [hnd, ite_false, add_zero] at heq
            have hsd1 := hsd.1
            rw [← hbeq] at hsd1
            have hwL : wV (.brL b0) = M0 + 2 * (enc b0).card := by rw [hb0n]
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            omega
        have hcut_eq : Scut = enc b0 := by
          by_contra hne
          have hsd2 := hsd.2.2 (Or.inr hne)
          rw [← hbeq] at hsd2
          by_cases hd : Disjoint X Y
          · have hb0n : b0 = none := hdisj_iff.mp hd
            simp only [hd, ite_true] at heq
            have hwL : wV (.brL b0) = M0 + 2 * (enc b0).card := by rw [hb0n]
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            omega
          · have hb0s : b0 ≠ none := fun h => hd (hdisj_iff.mpr h)
            simp only [hd, ite_false, add_zero] at heq
            have hwL : wV (.brL b0) = M0 + 1 + 2 * (enc b0).card := by cases b0 with | none => exact absurd rfl hb0s | some u => rfl
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            omega
        have hpl_eq : ∑ i : Fin k, ((if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0)) = k := by
          by_cases hd : Disjoint X Y
          · have hb0n : b0 = none := hdisj_iff.mp hd
            simp only [hd, ite_true] at heq
            have hwL : wV (.brL b0) = M0 + 2 * (enc b0).card := by rw [hb0n]
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            rw [hcut_eq] at hdec; omega
          · have hb0s : b0 ≠ none := fun h => hd (hdisj_iff.mpr h)
            simp only [hd, ite_false, add_zero] at heq
            have hwL : wV (.brL b0) = M0 + 1 + 2 * (enc b0).card := by cases b0 with | none => exact absurd rfl hb0s | some u => rfl
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            rw [hcut_eq] at hdec; omega
        have hpr_eq : ∑ i : Fin k, ((if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0)) = k := by
          by_cases hd : Disjoint X Y
          · have hb0n : b0 = none := hdisj_iff.mp hd
            simp only [hd, ite_true] at heq
            have hwL : wV (.brL b0) = M0 + 2 * (enc b0).card := by rw [hb0n]
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            rw [hcut_eq] at hdec; omega
          · have hb0s : b0 ≠ none := fun h => hd (hdisj_iff.mpr h)
            simp only [hd, ite_false, add_zero] at heq
            have hwL : wV (.brL b0) = M0 + 1 + 2 * (enc b0).card := by cases b0 with | none => exact absurd rfl hb0s | some u => rfl
            have hwR : wV (.brR r0) = M0 + 2 * (enc b0).card := by simp [wV, ← hbeq]
            rw [hcut_eq] at hdec; omega
        have hcompL_iff : ∀ i : Fin k, GV.compL i ∈ C ↔ i ∉ X := by
          have hall1 : ∀ i : Fin k, (if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0) = 1 := by
            intro i
            by_contra hne
            have hgt : 2 ≤ (if GV.portL i ∈ C then 1 else 0) + (if GV.compL i ∈ C then 1 else 0) := by
              have := hportL_ge X Y C hC i; omega
            have hsum_gt : k + 1 ≤ ∑ j : Fin k, ((if GV.portL j ∈ C then 1 else 0) + (if GV.compL j ∈ C then 1 else 0)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hrest : k - 1 ≤ ∑ j ∈ Finset.univ.erase i, ((if GV.portL j ∈ C then 1 else 0) + (if GV.compL j ∈ C then 1 else 0)) := by
                have hc : (Finset.univ.erase i).card = k - 1 := by simp
                calc k - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [hc]
                  _ ≤ _ := Finset.sum_le_sum fun j _ => hportL_ge X Y C hC j
              have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ i))
              omega
            omega
          intro i
          have hi := hall1 i
          have hpi := hC.2.2.2.1 i
          by_cases hx : i ∈ X
          · have hp : GV.portL i ∈ C := hpi.mp hx
            simp only [hp, ite_true] at hi
            constructor
            · intro hc; simp [hc] at hi
            · intro h; exact absurd hx h
          · have hp : GV.portL i ∉ C := fun h => hx (hpi.mpr h)
            simp only [hp, ite_false, zero_add] at hi
            constructor
            · intro _; exact hx
            · intro _; by_contra hnc; simp [hnc] at hi
        have hcompR_iff : ∀ i : Fin k, GV.compR i ∈ C ↔ i ∉ Y := by
          have hall1 : ∀ i : Fin k, (if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0) = 1 := by
            intro i
            by_contra hne
            have hgt : 2 ≤ (if GV.portR i ∈ C then 1 else 0) + (if GV.compR i ∈ C then 1 else 0) := by
              have := hportR_ge X Y C hC i; omega
            have hsum_gt : k + 1 ≤ ∑ j : Fin k, ((if GV.portR j ∈ C then 1 else 0) + (if GV.compR j ∈ C then 1 else 0)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
              have hrest : k - 1 ≤ ∑ j ∈ Finset.univ.erase i, ((if GV.portR j ∈ C then 1 else 0) + (if GV.compR j ∈ C then 1 else 0)) := by
                have hc : (Finset.univ.erase i).card = k - 1 := by simp
                calc k - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [hc]
                  _ ≤ _ := Finset.sum_le_sum fun j _ => hportR_ge X Y C hC j
              have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (fun hk0 => Fin.elim0 (hk0 ▸ i))
              omega
            omega
          intro i
          have hi := hall1 i
          have hqi := hC.2.2.2.2 i
          by_cases hy : i ∈ Y
          · have hq : GV.portR i ∈ C := hqi.mp hy
            simp only [hq, ite_true] at hi
            constructor
            · intro hc; simp [hc] at hi
            · intro h; exact absurd hy h
          · have hq : GV.portR i ∉ C := fun h => hy (hqi.mpr h)
            simp only [hq, ite_false, zero_add] at hi
            constructor
            · intro _; exact hy
            · intro _; by_contra hnc; simp [hnc] at hi
        refine ⟨b0, r0, hbeq.symm, hdisj_iff, ?_, ?_, ?_⟩
        · cases b0 with
          | none => trivial
          | some x0 =>
            rcases x0 with ⟨i, U⟩
            ext x
            rw [Finset.mem_inter]
            constructor
            · rintro ⟨hxX, hxB⟩
              by_contra hxU
              have he : (GV.brL (some ⟨i, U⟩), GV.compL x) ∈ GVset := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, U, x, hxB, hxU, rfl, rfl⟩)))))))⟩
              have hcx : GV.compL x ∈ C := (hC.2.2.1 _ he).resolve_left hb0not
              exact (hcompL_iff x).mp hcx hxX
            · intro hxU
              refine ⟨?_, U.2.2 hxU⟩
              have he : (GV.brL (some ⟨i, U⟩), GV.portL x) ∈ GVset := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, U, x, hxU, rfl, rfl⟩))))))⟩
              exact (hC.2.2.2.1 x).mpr ((hC.2.2.1 _ he).resolve_left hb0not)
        · cases r0 with
          | none => trivial
          | some x0 =>
            rcases x0 with ⟨i, U, a⟩
            refine ⟨?_, fun x hxU hxlt => ?_⟩
            · have he : (GV.brR (some ⟨i, U, a⟩), GV.portR a.1) ∈ GVset := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, U, a, rfl, rfl⟩))))))))⟩
              exact (hC.2.2.2.2 a.1).mpr ((hC.2.2.1 _ he).resolve_left hr0not)
            · have he : (GV.brR (some ⟨i, U, a⟩), GV.compR x) ∈ GVset := by
                rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, U, a, x, hxU, hxlt, rfl, rfl⟩))))))))⟩
              exact (hcompR_iff x).mp ((hC.2.2.1 _ he).resolve_left hr0not)
        · ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases v with
          | cut j =>
            have hj : j ∈ Scut ↔ j ∈ enc b0 := by rw [hcut_eq]
            simpa [Scut] using hj
          | pad => simp [hpadC]
          | portL i => exact (hC.2.2.2.1 i).symm
          | compL i => exact hcompL_iff i
          | portR i => exact (hC.2.2.2.2 i).symm
          | compR i => exact hcompR_iff i
          | brL b' =>
            constructor
            · intro hmem heq; subst heq; exact hb0not hmem
            · intro hne; by_contra hnot; exact hne (hb0uniq b' hnot)
          | brR r' =>
            constructor
            · intro hmem heq; subst heq; exact hr0not hmem
            · intro hne; by_contra hnot; exact hne (hr0uniq r' hnot)
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  refine ⟨Fintype.card V, c, GVset.image (fun e => (eV e.1, eV e.2)), fun x => wV (eV.symm x),
    DV.image eV, AV.image eV, IV.image eV, OV.image eV,
    fun i => eV (.portL i), fun j => eV (.portR j), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ eV.injective]
    rw [Finset.card_image_of_injective _ (fun _ _ h => GV.cut.inj h), Finset.card_fin]
  · intro i j hij; exact GV.portL.inj (eV.injective hij)
  · intro i j hij; exact GV.portR.inj (eV.injective hij)
  · intro i
    refine ⟨Finset.mem_image.mpr ⟨.portL i, by simp [AV], rfl⟩, ?_, by simp [wV]⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
    have hv' : v = .portL i := eV.injective hveq
    subst hv'
    rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
    cases hj
  · intro i
    refine ⟨?_, ?_, by simp [wV]⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
      have hv' : v = .portR i := eV.injective hveq
      subst hv'
      simp [AV] at hv
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨v, hv, hveq⟩
      have hv' : v = .portR i := eV.injective hveq
      subst hv'
      rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
      cases hj
  · intro e he h1D h2D
    rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
    rw [Finset.mem_filter] at huv
    have hmA : ∀ x : V, eV x ∈ AV.image eV ↔ x ∈ AV := fun x =>
      ⟨fun h => by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact eV.injective hyx ▸ hy,
       fun h => Finset.mem_image.mpr ⟨x, h, rfl⟩⟩
    have hmD : ∀ x : V, eV x ∈ DV.image eV ↔ x ∈ DV := fun x =>
      ⟨fun h => by rcases Finset.mem_image.mp h with ⟨y, hy, hyx⟩; exact eV.injective hyx ▸ hy,
       fun h => Finset.mem_image.mpr ⟨x, h, rfl⟩⟩
    rw [hmA, hmA]
    rw [hmD] at h1D h2D
    rcases huv.2 with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩ | ⟨b1, b2, _, rfl, rfl⟩ | ⟨r1, r2, _, rfl, rfl⟩ |
      ⟨b, j, _, rfl, rfl⟩ | ⟨r, j, _, rfl, rfl⟩ | ⟨i, U, x, _, rfl, rfl⟩ |
      ⟨i, U, x, _, _, rfl, rfl⟩ | ⟨i, U, a, rfl, rfl⟩ | ⟨i, U, a, x, _, _, rfl, rfl⟩
    · simp [AV]
    · simp [AV]
    · simp [AV]
    · simp [AV]
    · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h2D
    · exact absurd (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩) h2D
    · simp [AV]
    · simp [AV]
    · simp [AV]
    · simp [AV]
  · intro X Y
    have htransport : ∀ C' : Finset (Fin (Fintype.card V)),
        (IV.image eV ⊆ C' ∧ Disjoint C' (OV.image eV) ∧
          (∀ e ∈ GVset.image (fun e => (eV e.1, eV e.2)), e.1 ∈ C' ∨ e.2 ∈ C') ∧
          (∀ i, i ∈ X ↔ eV (.portL i) ∈ C') ∧ (∀ j, j ∈ Y ↔ eV (.portR j) ∈ C')) ↔
          fitsV X Y (C'.image eV.symm) := by
      intro C'
      let C := C'.image eV.symm
      have hmem : ∀ v : V, v ∈ C ↔ eV v ∈ C' := fun v => by
        simp only [C, Finset.mem_image]
        exact ⟨fun ⟨x, hx, hxv⟩ => by rw [← hxv, eV.apply_symm_apply]; exact hx,
               fun h => ⟨eV v, h, eV.symm_apply_apply v⟩⟩
      constructor
      · rintro ⟨hI, _, hG, hL, hR⟩
        refine ⟨fun v hv => (hmem v).mpr (hI (Finset.mem_image.mpr ⟨v, hv, rfl⟩)), by simp [OV], ?_,
          fun i => (hL i).trans (hmem _).symm, fun j => (hR j).trans (hmem _).symm⟩
        intro e he
        rcases hG (eV e.1, eV e.2) (Finset.mem_image.mpr ⟨e, he, rfl⟩) with h1 | h2
        · exact Or.inl ((hmem e.1).mpr h1)
        · exact Or.inr ((hmem e.2).mpr h2)
      · rintro ⟨hI, _, hG, hL, hR⟩
        refine ⟨?_, by simp [OV], ?_, fun i => (hL i).trans (hmem _), fun j => (hR j).trans (hmem _)⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          exact (hmem v).mp (hI hv)
        · intro e he
          rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
          rcases hG (u, v) huv with h1 | h2
          · exact Or.inl ((hmem u).mp h1)
          · exact Or.inr ((hmem v).mp h2)
    have hsum_tr : ∀ C' : Finset (Fin (Fintype.card V)),
        C'.sum (fun x => wV (eV.symm x)) = (C'.image eV.symm).sum wV := fun C' =>
      (Finset.sum_image (fun _ _ _ _ h => eV.symm.injective h)).symm
    constructor
    · intro C' hC'
      rw [hsum_tr C']
      exact (hchar X Y (C'.image eV.symm) ((htransport C').mp hC')).1
    · have hcard_eq : (Finset.univ.filter (fun C' : Finset (Fin (Fintype.card V)) =>
          (IV.image eV ⊆ C' ∧ Disjoint C' (OV.image eV) ∧
            (∀ e ∈ GVset.image (fun e => (eV e.1, eV e.2)), e.1 ∈ C' ∨ e.2 ∈ C') ∧
            (∀ i, i ∈ X ↔ eV (.portL i) ∈ C') ∧ (∀ j, j ∈ Y ↔ eV (.portR j) ∈ C')) ∧
          C'.sum (fun x => wV (eV.symm x)) = c + (if Disjoint X Y then 1 else 0))).card =
          (Finset.univ.filter (fun C : Finset V =>
            fitsV X Y C ∧ C.sum wV = c + (if Disjoint X Y then 1 else 0))).card := by
        refine Finset.card_bij (fun C' _ => C'.image eV.symm) ?_ ?_ ?_
        · intro C' hC'
          rw [Finset.mem_filter] at hC' ⊢
          exact ⟨Finset.mem_univ _, (htransport C').mp hC'.2.1, hsum_tr C' ▸ hC'.2.2⟩
        · intro C1 _ C2 _ heq
          ext x
          have h1 : eV.symm x ∈ C1.image eV.symm ↔ x ∈ C1 := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨y, hy, hyx⟩ => eV.symm.injective hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩
          have h2 : eV.symm x ∈ C2.image eV.symm ↔ x ∈ C2 := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨y, hy, hyx⟩ => eV.symm.injective hyx ▸ hy, fun h => ⟨x, h, rfl⟩⟩
          rw [← h1, ← h2, heq]
        · intro C hC
          rw [Finset.mem_filter] at hC
          refine ⟨C.image eV, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
          · have himg : (C.image eV).image eV.symm = C := by
              ext v; simp [Finset.mem_image]
            rw [htransport, himg]; exact hC.2.1
          · have himg : (C.image eV).image eV.symm = C := by
              ext v; simp [Finset.mem_image]
            rw [hsum_tr, himg]; exact hC.2.2
          · ext v; simp [Finset.mem_image]
      rw [hcard_eq]
      let Sol := Finset.univ.filter (fun C : Finset V => fitsV X Y C ∧ C.sum wV = c + (if Disjoint X Y then 1 else 0))
      by_cases hd : Disjoint X Y
      · have h1 : Sol.card = 1 := by
          obtain ⟨C0, hC0f, hC0w, _, _⟩ := hcanon X Y none none rfl trivial trivial
          simp only [ite_true] at hC0w
          have hC0S : C0 ∈ Sol := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0f, by simp [hd, hC0w]⟩
          have huniq : ∀ C ∈ Sol, C = C0 := by
            intro C hC
            rw [Finset.mem_filter] at hC
            obtain ⟨b, r, hrb, hdi, _, _, hCeq⟩ := (hchar X Y C hC.2.1).2 hC.2.2
            have hb : b = none := hdi.mp hd
            have hr' : r = none := by cases r with | none => rfl | some _ => simp [toBr, hb] at hrb
            obtain ⟨b0, r0, hrb0, hdi0, _, _, hC0eq⟩ := (hchar X Y C0 hC0f).2 (by simp [hd, hC0w])
            have hb0 : b0 = none := hdi0.mp hd
            have hr0 : r0 = none := by cases r0 with | none => rfl | some _ => simp [toBr, hb0] at hrb0
            rw [hCeq, hC0eq, hb, hr', hb0, hr0]
          rw [Finset.card_eq_one]
          exact ⟨C0, Finset.ext fun C => ⟨fun h => Finset.mem_singleton.mpr (huniq C h), fun h => Finset.mem_singleton.mp h ▸ hC0S⟩⟩
        change 1 ≤ Sol.card ∧ Sol.card ≤ t
        omega
      · have hneXY : (X ∩ Y).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hd
        obtain ⟨x0, hx0⟩ := hneXY
        have hbi_ne : (X ∩ block (blk x0)).Nonempty :=
          ⟨x0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx0).1, by simp [block]⟩⟩
        let U0 : NonEmptySub (blk x0) := ⟨X ∩ block (blk x0), hbi_ne, Finset.inter_subset_right⟩
        have hYU0 : (Y ∩ U0.1).Nonempty :=
          ⟨x0, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx0).2, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx0).1, by simp [block]⟩⟩⟩
        let a0 : Fin k := (Y ∩ U0.1).min' hYU0
        have ha0mem : a0 ∈ Y ∩ U0.1 := Finset.min'_mem _ hYU0
        have ha0U : a0 ∈ U0.1 := (Finset.mem_inter.mp ha0mem).2
        have ha0Y : a0 ∈ Y := (Finset.mem_inter.mp ha0mem).1
        have ha0min : ∀ x ∈ U0.1, x < a0 → x ∉ Y := fun x hxU hxlt hxY =>
          not_lt_of_ge (Finset.min'_le _ x (Finset.mem_inter.mpr ⟨hxY, hxU⟩)) hxlt
        obtain ⟨C0, hC0f, hC0w, _, _⟩ := hcanon X Y (some ⟨blk x0, U0⟩) (some ⟨blk x0, U0, ⟨a0, ha0U⟩⟩)
          rfl rfl ⟨ha0Y, ha0min⟩
        simp only [reduceCtorEq, ite_false, add_zero] at hC0w
        constructor
        · exact Finset.card_pos.mpr ⟨C0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC0f, by simp [hd, hC0w]⟩⟩
        · have hex_blk : ∀ C ∈ Sol, ∃ i : Fin t, ∃ (U : NonEmptySub i) (a : {x : Fin k // x ∈ U.1}),
              X ∩ block i = U.1 ∧ a.1 ∈ Y ∧ (∀ x ∈ U.1, x < a.1 → x ∉ Y) ∧
              C = Finset.univ.filter (fun v => match v with
                | .cut j => j ∈ enc (some ⟨i, U⟩)
                | .pad => True
                | .portL x => x ∈ X
                | .compL x => x ∉ X
                | .portR x => x ∈ Y
                | .compR x => x ∉ Y
                | .brL b' => b' ≠ some ⟨i, U⟩
                | .brR r' => r' ≠ some ⟨i, U, a⟩) := by
            intro C hC
            rw [Finset.mem_filter] at hC
            obtain ⟨b, r, hrb, hdi, hbX, hrY, hCeq⟩ := (hchar X Y C hC.2.1).2 hC.2.2
            have hbne : b ≠ none := fun h => hd (hdi.mpr h)
            cases r with
            | none => exact absurd hrb.symm hbne
            | some x0 =>
              rcases x0 with ⟨i, U, a⟩
              have hbeq : b = some ⟨i, U⟩ := hrb.symm
              subst hbeq
              exact ⟨i, U, a, hbX, hrY.1, hrY.2, hCeq⟩
          let phi : Finset V → Fin t := fun C =>
            if hC : C ∈ Sol then Classical.choose (hex_blk C hC) else ⟨0, ht⟩
          have hle : Sol.card ≤ (Finset.univ : Finset (Fin t)).card := by
            refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
            intro C1 hC1 C2 hC2 heq
            rw [Finset.mem_coe] at hC1 hC2
            dsimp only [phi] at heq
            simp only [hC1, hC2, dite_true] at heq
            obtain ⟨U1, a1, hU1, ha1Y, ha1m, hC1eq⟩ := Classical.choose_spec (hex_blk C1 hC1)
            obtain ⟨U2, a2, hU2, ha2Y, ha2m, hC2eq⟩ := Classical.choose_spec (hex_blk C2 hC2)
            generalize Classical.choose (hex_blk C1 hC1) = i1 at heq U1 a1 hU1 ha1Y ha1m hC1eq
            generalize Classical.choose (hex_blk C2 hC2) = i2 at heq U2 a2 hU2 ha2Y ha2m hC2eq
            subst heq
            have hUeq : U1 = U2 := Subtype.ext (hU1.symm.trans hU2)
            subst hUeq
            have haeq : a1 = a2 := by
              apply Subtype.ext
              by_contra hane
              rcases lt_or_gt_of_ne hane with hlt | hgt
              · exact ha2m a1.1 a1.2 hlt ha1Y
              · exact ha1m a2.1 a2.2 hgt ha2Y
            subst haeq
            exact hC1eq.trans hC2eq.symm
          simpa using hle

private lemma part3 {k h : ℕ} : GoodSpec k h 1 ↔ k ≤ h := by
  constructor
  · intro hg
    by_cases hh : h = 0
    · subst hh
      have hk0 := good_h0_imp_k0 hg
      omega
    · have h1 := (part1 hg).2
      have hsum : ∑ j ∈ Finset.range (1 + 1), Nat.choose (2 ^ h) j = 1 + 2 ^ h := by
        simp [Finset.sum_range_succ]
      rw [hsum] at h1
      by_contra hlt
      push Not at hlt
      have hpow : 2 ^ (h + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hlt
      have hpos : 2 ≤ 2 ^ h := by
        have h1le : 1 ≤ h := by omega
        simpa using Nat.pow_le_pow_right (by omega : 0 < 2) h1le
      rw [pow_succ] at hpow
      omega
  · intro hkh
    refine part2 (by omega) (fun _ : Fin 1 => k) (by simp) ?_
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hle : 2 ^ k ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hkh
    omega

private lemma goodSpec_iff_classical (k h cap : ℕ) :
    GoodSpec k h cap ↔
    (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
     ∃ (n c : ℕ) (G : Finset (Fin n × Fin n)) (w : Fin n → ℕ)
       (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
       D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
       (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = 1) ∧
       (∀ i, q i ∉ A ∧ q i ∉ D ∧ w (q i) = 1) ∧
       (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
       ∀ X Y : Finset (Fin k),
         let price := c + (if Disjoint X Y then 1 else 0)
         let fits := fun (C : Finset (Fin n)) => I ⊆ C ∧ Disjoint C O ∧
           (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
           (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
         (∀ C, fits C → price ≤ C.sum w) ∧
         let m := (Finset.univ.filter (fun C => fits C ∧ C.sum w = price)).card
         1 ≤ m ∧ m ≤ cap) := by
  dsimp only [GoodSpec]
  constructor <;>
  · rintro ⟨n, c, G, w, D, A, I, O, p, q, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨n, c, G, w, D, A, I, O, p, q, h1, h2, h3, h4, h5, h6, fun X Y => ?_⟩
    convert h7 X Y

end PEqualNP.Outside.L_lib_1584

theorem PEqualNP.Outside.L_lib_1584 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ k h t : Nat, 0 < t →
let B := Finset (Fin k)
let good := fun (cap : Nat) =>
  ∃ (n c : Nat) (G : Finset (Fin n × Fin n)) (w : Fin n → Nat)
    (D A I O : Finset (Fin n)) (p q : Fin k → Fin n),
    D.card ≤ h ∧ Function.Injective p ∧ Function.Injective q ∧
    (∀ i, p i ∈ A ∧ p i ∉ D ∧ w (p i) = 1) ∧
    (∀ i, q i ∉ A ∧ q i ∉ D ∧ w (q i) = 1) ∧
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ A ↔ e.2 ∈ A)) ∧
    ∀ X Y : B,
      let price := c + (if Disjoint X Y then 1 else 0)
      let fits := fun (C : Finset (Fin n)) => I ⊆ C ∧ Disjoint C O ∧
        (∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C) ∧
        (∀ i, i ∈ X ↔ p i ∈ C) ∧ (∀ j, j ∈ Y ↔ q j ∈ C)
      (∀ C, fits C → price ≤ C.sum w) ∧
      let m := (Finset.univ.filter (fun C => fits C ∧ C.sum w = price)).card
      1 ≤ m ∧ m ≤ cap
let r := 2 ^ h
(good t → k ≤ r ∧ 2 ^ k ≤ ∑ j ∈ Finset.range (t+1), Nat.choose r j) ∧
(∀ d : Fin t → Nat, (∑ i, d i) = k →
    1 + (∑ i, (2 ^ d i - 1)) ≤ r → good t) ∧
(good 1 ↔ k ≤ h)) := by
  intro k h t ht
  refine ⟨fun hg => PEqualNP.Outside.L_lib_1584.part1 ((PEqualNP.Outside.L_lib_1584.goodSpec_iff_classical k h t).mpr hg),
    fun d hd hr => (PEqualNP.Outside.L_lib_1584.goodSpec_iff_classical k h t).mp (PEqualNP.Outside.L_lib_1584.part2 ht d hd hr),
    (PEqualNP.Outside.L_lib_1584.goodSpec_iff_classical k h 1).symm.trans PEqualNP.Outside.L_lib_1584.part3⟩
