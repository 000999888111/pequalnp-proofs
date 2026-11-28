import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1648

open Classical

private def hit {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C

private def joined {p n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w + I.card ≤ b

private def ideal {p n : Nat} (q : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) : Prop :=
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w + q ≤ b)

private def eligible {p n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) : Prop :=
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i) = a i

private def maskRead {p t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) : Prop :=
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b

private def demand {p : Nat} (q : Nat) (a : Fin p → Nat) (X : Finset (Fin p)) : Nat :=
  min q (X.sum a)

private noncomputable def critB {p : Nat} (q : Nat) (a : Fin p → Nat) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Finset (Fin p))).filter (fun X =>
    X.Nonempty ∧ ((X.sum a ≤ q ∧ ∀ i : Fin p, i ∉ X → q < X.sum a + a i) ∨
    (q ≤ X.sum a ∧ ∀ i ∈ X, (X.erase i).sum a < q)))

private def fits {p t : Nat} (a : Fin p → Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (X : Finset (Fin p)) (b : Nat) : Prop :=
  maskRead a X A F ((Finset.univ \ X).sum a + b)

private def safeAt {p t : Nat} (q : Nat) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) : Prop :=
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligible G s w a → ∀ b, joined G s w A F b → ideal q G s w (b + r)

private lemma fits_iff {p t : Nat} (a : Fin p → Nat) (A : Finset (Fin p × Fin t))
    (F : Finset (Fin t × Fin t)) (X : Finset (Fin p)) (b : Nat) :
    fits a A F X b ↔
      ∃ C : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
        (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧ (C ∩ X).sum a + I.card ≤ b := by
  constructor
  · rintro ⟨C, L, I, hF, hCL, hA, hle⟩
    refine ⟨C, I, hF, hA, ?_⟩
    have hdisj : Disjoint (C ∩ X) (Finset.univ \ X) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
    have hsub : (C ∩ X) ∪ (Finset.univ \ X) ⊆ C ∪ L := by
      intro i hi
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp hi1).1
      · rcases hCL i (Finset.mem_sdiff.mp hi2).2 with hC | hL
        · exact Finset.mem_union_left _ hC
        · exact Finset.mem_union_right _ hL
    have hsum1 : ((C ∩ X) ∪ (Finset.univ \ X)).sum a = (C ∩ X).sum a + (Finset.univ \ X).sum a :=
      Finset.sum_union hdisj
    have hsum2 : ((C ∩ X) ∪ (Finset.univ \ X)).sum a ≤ (C ∪ L).sum a :=
      Finset.sum_le_sum_of_subset hsub
    have hsum3 : (C ∪ L).sum a ≤ C.sum a + L.sum a := by
      have h := Finset.sum_union_inter (s₁ := C) (s₂ := L) (f := a)
      change (C ∪ L).sum a + (C ∩ L).sum a = C.sum a + L.sum a at h
      omega
    omega
  · rintro ⟨C, I, hF, hA, hle⟩
    refine ⟨C, (Finset.univ \ X) \ C, I, hF, ?_, hA, ?_⟩
    · intro i hiX
      by_cases hiC : i ∈ C
      · exact Or.inl hiC
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiX⟩, hiC⟩)
    · have hdisj1 : Disjoint C ((Finset.univ \ X) \ C) := by
        rw [Finset.disjoint_left]
        intro i hiC hi2
        exact (Finset.mem_sdiff.mp hi2).2 hiC
      have hdisj2 : Disjoint (C ∩ X) (Finset.univ \ X) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
      have heq : C ∪ ((Finset.univ \ X) \ C) = (C ∩ X) ∪ (Finset.univ \ X) := by
        ext i
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
        by_cases hiX : i ∈ X <;> by_cases hiC : i ∈ C <;> simp [hiX, hiC]
      have hsum : C.sum a + ((Finset.univ \ X) \ C).sum a =
          (C ∩ X).sum a + (Finset.univ \ X).sum a := by
        rw [← Finset.sum_union hdisj1, heq, Finset.sum_union hdisj2]
      omega

private lemma safeAt_imp_fits {p q t : Nat} (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat)
    (hsafe : safeAt q a A F r) (X : Finset (Fin p)) (b : Nat) (hfits : fits a A F X b) :
    demand q a X ≤ b + r := by
  rcases (fits_iff a A F X b).mp hfits with ⟨C, I, hF, hA, hle⟩
  let s : Fin p → Fin (2 * p) := fun i => ⟨i.val, by omega⟩
  let tV : Fin p → Fin (2 * p) := fun i => ⟨p + i.val, by omega⟩
  let w : Fin (2 * p) → Nat := fun v =>
    if hv : v.val < p then a ⟨v.val, hv⟩ else a ⟨v.val - p, by omega⟩
  let G : Finset (Fin (2 * p) × Fin (2 * p)) :=
    (Finset.univ \ X).image (fun i => (s i, tV i))
  have hs_inj : Function.Injective s := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simpa [s] using this
  have ht_inj : Function.Injective tV := by
    intro i j hij
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [tV] at this
    omega
  have hws : ∀ i : Fin p, w (s i) = a i := by
    intro i
    simp [w, s]
  have hwt : ∀ i : Fin p, w (tV i) = a i := by
    intro i
    have hnot : ¬ (p + i.val < p) := by omega
    simp only [w, tV, dif_neg hnot]
    have hsub : p + i.val - p = i.val := by omega
    simp [hsub]
  have helig : eligible G s w a := by
    refine ⟨?_, hs_inj, hws⟩
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    change i.val < p + i.val
    omega
  let Chost : Finset (Fin (2 * p)) := C.image s ∪ ((Finset.univ \ X) \ C).image tV
  have hdisj_st : Disjoint (C.image s) (((Finset.univ \ X) \ C).image tV) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨j, _, hj⟩
    have hval := congrArg Fin.val hj
    simp only [s, tV] at hval
    omega
  have hChost_sum : Chost.sum w = (C ∩ X).sum a + (Finset.univ \ X).sum a := by
    rw [Finset.sum_union hdisj_st, Finset.sum_image (fun i _ j _ h => hs_inj h),
      Finset.sum_image (fun i _ j _ h => ht_inj h)]
    have hs1 : C.sum (fun i => w (s i)) = C.sum a := Finset.sum_congr rfl (fun i _ => hws i)
    have hs2 : ((Finset.univ \ X) \ C).sum (fun i => w (tV i)) = ((Finset.univ \ X) \ C).sum a :=
      Finset.sum_congr rfl (fun i _ => hwt i)
    rw [hs1, hs2]
    have hdisj1 : Disjoint C ((Finset.univ \ X) \ C) := by
      rw [Finset.disjoint_left]
      intro i hiC hi2
      exact (Finset.mem_sdiff.mp hi2).2 hiC
    have hdisj2 : Disjoint (C ∩ X) (Finset.univ \ X) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
    have heq : C ∪ ((Finset.univ \ X) \ C) = (C ∩ X) ∪ (Finset.univ \ X) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
      by_cases hiX : i ∈ X <;> by_cases hiC : i ∈ C <;> simp [hiX, hiC]
    rw [← Finset.sum_union hdisj1, heq, Finset.sum_union hdisj2]
  have hjoin : joined G s w A F ((Finset.univ \ X).sum a + b) := by
    refine ⟨Chost, I, ?_, hF, ?_, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
      by_cases hiC : i ∈ C
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem s hiC))
      · exact Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem tV (Finset.mem_sdiff.mpr ⟨hi, hiC⟩)))
    · intro e he
      rcases hA e he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_image_of_mem s h1))
      · exact Or.inr h2
    · omega
  have hideal := hsafe (2 * p) G s w helig ((Finset.univ \ X).sum a + b) hjoin
  rcases hideal with ⟨C', _, hAll, hC'le⟩ | ⟨C', hhit, hC'le⟩
  · have hsub : Finset.univ.image s ⊆ C' := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact hAll i
    have hsum_ge : Finset.univ.sum a ≤ C'.sum w := by
      calc Finset.univ.sum a
          = Finset.univ.sum (fun i => w (s i)) := Finset.sum_congr rfl (fun i _ => (hws i).symm)
        _ = (Finset.univ.image s).sum w := (Finset.sum_image (fun i _ j _ h => hs_inj h)).symm
        _ ≤ C'.sum w := Finset.sum_le_sum_of_subset hsub
    have hpart : Finset.univ.sum a = X.sum a + (Finset.univ \ X).sum a := by
      have hdisj : Disjoint X (Finset.univ \ X) := Finset.disjoint_sdiff
      have hunion : X ∪ (Finset.univ \ X) = Finset.univ := by
        ext i; by_cases hi : i ∈ X <;> simp [hi]
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj]
    have hXle : X.sum a ≤ b + r := by omega
    exact le_trans (Nat.min_le_right _ _) hXle
  · let pick : Fin p → Fin (2 * p) := fun i => if s i ∈ C' then s i else tV i
    have hpick_mem : ∀ i ∈ Finset.univ \ X, pick i ∈ C' := by
      intro i hi
      have hpair : s i ∈ C' ∨ tV i ∈ C' :=
        hhit (s i, tV i) (Finset.mem_image_of_mem (fun i => (s i, tV i)) hi)
      by_cases hsC : s i ∈ C'
      · simp [pick, hsC]
      · simp only [pick, hsC, ↓reduceIte]
        exact hpair.resolve_left hsC
    have hpick_inj : Set.InjOn pick ↑(Finset.univ \ X) := by
      intro i _ j _ hij
      by_cases hsi : s i ∈ C' <;> by_cases hsj : s j ∈ C'
      · simp only [pick, hsi, hsj, ↓reduceIte] at hij
        exact hs_inj hij
      · simp only [pick, hsi, hsj, ↓reduceIte] at hij
        have hval := congrArg Fin.val hij
        simp only [s, tV] at hval
        omega
      · simp only [pick, hsi, hsj, ↓reduceIte] at hij
        have hval := congrArg Fin.val hij
        simp only [s, tV] at hval
        omega
      · simp only [pick, hsi, hsj, ↓reduceIte] at hij
        exact ht_inj hij
    have hpick_w : ∀ i, w (pick i) = a i := by
      intro i
      by_cases hsi : s i ∈ C'
      · simp [pick, hsi, hws]
      · simp [pick, hsi, hwt]
    have hsub : (Finset.univ \ X).image pick ⊆ C' := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
      exact hpick_mem i hi
    have hsum_ge : (Finset.univ \ X).sum a ≤ C'.sum w := by
      calc (Finset.univ \ X).sum a
          = (Finset.univ \ X).sum (fun i => w (pick i)) := Finset.sum_congr rfl (fun i _ => (hpick_w i).symm)
        _ = ((Finset.univ \ X).image pick).sum w := (Finset.sum_image hpick_inj).symm
        _ ≤ C'.sum w := Finset.sum_le_sum_of_subset hsub
    have hqle : q ≤ b + r := by omega
    exact le_trans (Nat.min_le_left _ _) hqle

private lemma exists_max_light {p q : Nat} (a : Fin p → Nat) (U : Finset (Fin p))
    (hUne : U.Nonempty) (hUle : U.sum a ≤ q) :
    ∃ X ∈ critB q a, U ⊆ X ∧ X.sum a ≤ q := by
  let S := (Finset.univ : Finset (Finset (Fin p))).filter (fun X => U ⊆ X ∧ X.sum a ≤ q)
  have hSne : S.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, Finset.Subset.refl U, hUle⟩⟩
  rcases Finset.exists_max_image S Finset.card hSne with ⟨X, hXS, hXmax⟩
  rcases Finset.mem_filter.mp hXS with ⟨_, hUX, hXle⟩
  refine ⟨X, ?_, hUX, hXle⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ X, hUne.mono hUX, Or.inl ⟨hXle, ?_⟩⟩
  intro i hiX
  by_contra hnot
  have hle' : (insert i X).sum a ≤ q := by
    rw [Finset.sum_insert hiX]
    change a i + X.sum a ≤ q
    omega
  have hinsS : insert i X ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.trans hUX (Finset.subset_insert i X), hle'⟩
  have hcard := hXmax (insert i X) hinsS
  rw [Finset.card_insert_of_notMem hiX] at hcard
  omega

private lemma exists_min_heavy {p q : Nat} (hq : 0 < q) (a : Fin p → Nat) (U : Finset (Fin p))
    (hUge : q ≤ U.sum a) :
    ∃ X ∈ critB q a, X ⊆ U ∧ q ≤ X.sum a := by
  let S := (Finset.univ : Finset (Finset (Fin p))).filter (fun X => X ⊆ U ∧ q ≤ X.sum a)
  have hSne : S.Nonempty := ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ U, Finset.Subset.refl U, hUge⟩⟩
  rcases Finset.exists_min_image S Finset.card hSne with ⟨X, hXS, hXmin⟩
  rcases Finset.mem_filter.mp hXS with ⟨_, hXU, hXge⟩
  have hXne : X.Nonempty := by
    by_contra hempty
    have hX0 : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    rw [hX0] at hXge
    simp at hXge
    omega
  refine ⟨X, ?_, hXU, hXge⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ X, hXne, Or.inr ⟨hXge, ?_⟩⟩
  intro i hiX
  by_contra hnot
  have hge' : q ≤ (X.erase i).sum a := by omega
  have herS : X.erase i ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.trans (Finset.erase_subset i X) hXU, hge'⟩
  have hcard := hXmin (X.erase i) herS
  have hcard_er : (X.erase i).card = X.card - 1 := Finset.card_erase_of_mem hiX
  have hpos : 0 < X.card := Finset.card_pos.mpr hXne
  omega

private lemma fits_imp_safeAt {p q t : Nat} (hq : 0 < q) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat)
    (hB : ∀ X ∈ critB q a, ∀ b, fits a A F X b → demand q a X ≤ b + r) :
    safeAt q a A F r := by
  intro n G s w ⟨_, hs_inj, hws⟩ b ⟨C, I, hG, hF, hA, hle⟩
  let Cp : Finset (Fin p) := Finset.univ.filter (fun i => s i ∈ C)
  let U : Finset (Fin p) := Finset.univ \ Cp
  have hAp : ∀ e ∈ A, e.1 ∈ Cp ∨ e.2 ∈ I := by
    intro e he
    rcases hA e he with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr h2
  have hdemU : demand q a U ≤ I.card + r := by
    by_cases hUne : U.Nonempty
    · by_cases hUle : U.sum a ≤ q
      · rcases exists_max_light a U hUne hUle with ⟨X, hXB, hUX, hXle⟩
        have hfitsX : fits a A F X ((Cp ∩ X).sum a + I.card) :=
          (fits_iff a A F X _).mpr ⟨Cp, I, hF, hAp, le_refl _⟩
        have hdemX := hB X hXB _ hfitsX
        have hdemX_eq : demand q a X = X.sum a := Nat.min_eq_right hXle
        have hdisj : Disjoint U (Cp ∩ X) := by
          rw [Finset.disjoint_left]
          intro i hiU hi2
          exact (Finset.mem_sdiff.mp hiU).2 (Finset.mem_inter.mp hi2).1
        have hunion : U ∪ (Cp ∩ X) = X := by
          ext i
          simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · rintro (hiU | ⟨_, hiX⟩)
            · exact hUX hiU
            · exact hiX
          · intro hiX
            by_cases hiC : i ∈ Cp
            · exact Or.inr ⟨hiC, hiX⟩
            · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiC⟩)
        have hXsum : X.sum a = U.sum a + (Cp ∩ X).sum a := by
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj]
        have hUbound : U.sum a ≤ I.card + r := by omega
        exact le_trans (Nat.min_le_right _ _) hUbound
      · have hUge : q ≤ U.sum a := by omega
        rcases exists_min_heavy hq a U hUge with ⟨X, hXB, hXU, hXge⟩
        have hCpX : Cp ∩ X = ∅ := by
          ext i
          simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hiC hiX
          exact (Finset.mem_sdiff.mp (hXU hiX)).2 hiC
        have hfitsX : fits a A F X I.card :=
          (fits_iff a A F X I.card).mpr ⟨Cp, I, hF, hAp, by rw [hCpX]; simp⟩
        have hdemX := hB X hXB I.card hfitsX
        have hdemX_eq : demand q a X = q := Nat.min_eq_left hXge
        have hqbound : q ≤ I.card + r := by omega
        exact le_trans (Nat.min_le_left _ _) hqbound
    · have hU0 : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hUne
      simp [demand, hU0]
  by_cases hqU : q ≤ U.sum a
  · have hqle : q ≤ I.card + r := by
      have := hdemU
      rw [demand, Nat.min_eq_left hqU] at this
      exact this
    exact Or.inr ⟨C, hG, by omega⟩
  · have hUle : U.sum a ≤ I.card + r := by
      have := hdemU
      rw [demand, Nat.min_eq_right (by omega)] at this
      exact this
    refine Or.inl ⟨C ∪ U.image s, ?_, ?_, ?_⟩
    · intro e he
      rcases hG e he with h1 | h2
      · exact Or.inl (Finset.mem_union_left _ h1)
      · exact Or.inr (Finset.mem_union_left _ h2)
    · intro i
      by_cases hiC : s i ∈ C
      · exact Finset.mem_union_left _ hiC
      · have hiU : i ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [Cp, hiC]⟩
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem s hiU)
    · have hdisj : Disjoint C (U.image s) := by
        rw [Finset.disjoint_left]
        intro v hvC hvU
        rcases Finset.mem_image.mp hvU with ⟨i, hiU, rfl⟩
        have hnot : i ∉ Cp := (Finset.mem_sdiff.mp hiU).2
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvC⟩)
      rw [Finset.sum_union hdisj, Finset.sum_image (fun i _ j _ h => hs_inj h)]
      have hsumU : U.sum (fun i => w (s i)) = U.sum a := Finset.sum_congr rfl (fun i _ => hws i)
      rw [hsumU]
      change C.sum w + U.sum a ≤ b + r
      omega

private lemma part1 {p q t : Nat} (hq : 0 < q) (a : Fin p → Nat)
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) :
    safeAt q a A F r ↔ ∀ X ∈ critB q a, ∀ b, fits a A F X b → demand q a X ≤ b + r :=
  ⟨fun hs X _ b hf => safeAt_imp_fits a A F r hs X b hf, fits_imp_safeAt hq a A F r⟩

private lemma part2 {p q : Nat} (hq : 0 < q) (a : Fin p → Nat) (ha : ∀ i, 0 < a i)
    (Q : Finset (Fin p)) (hQB : Q ∈ critB q a) :
    ∃ A : Finset (Fin p × Fin q), ¬safeAt q a A ∅ 0 ∧ safeAt q a A ∅ 1 ∧
      ∀ (X : Finset (Fin p)) (b : Nat),
        fits a A ∅ X b ↔ demand q a X ≤ b + (if X = Q then 1 else 0) := by
  rcases Finset.mem_filter.mp hQB with ⟨_, hQne, hQext⟩
  set d : Nat := demand q a Q
  have hd_pos : 0 < d := by
    rcases hQne with ⟨i0, hi0⟩
    have hQpos : 0 < Q.sum a :=
      lt_of_lt_of_le (ha i0) (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi0)
    exact lt_min hq hQpos
  have hd_le_q : d ≤ q := Nat.min_le_left _ _
  let Icom : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => k.val < d - 1)
  let Iout : Finset (Fin q) := Finset.univ.filter (fun k : Fin q => d - 1 ≤ k.val)
  have hIcom_card : Icom.card = d - 1 := by
    have hbij : Icom = (Finset.range (d - 1)).attach.image
        (fun x => (⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ : Fin q)) := by
      ext k
      simp only [Icom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hk
        exact ⟨k.val, Finset.mem_range.mpr hk, Fin.ext rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact Finset.mem_range.mp hx
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro x y hxy
      apply Subtype.ext
      exact congrArg Fin.val hxy
  let A : Finset (Fin p × Fin q) :=
    Finset.univ.filter (fun e : Fin p × Fin q => e.2.val < d - 1 ∨ e.1 ∉ Q)
  have hfits_char : ∀ (X : Finset (Fin p)) (b : Nat),
      fits a A ∅ X b ↔ demand q a X ≤ b + (if X = Q then 1 else 0) := by
    intro X b
    rw [fits_iff]
    constructor
    · rintro ⟨C, I, _, hA, hle⟩
      by_cases hcom : Icom ⊆ I
      · by_cases hout : Iout ⊆ I
        · have hIuniv : I = Finset.univ := by
            ext k
            simp only [Finset.mem_univ, iff_true]
            by_cases hk : k.val < d - 1
            · exact hcom (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
            · exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega⟩)
          have hIq : I.card = q := by rw [hIuniv]; simp
          have h1 : demand q a X ≤ q := Nat.min_le_left _ _
          omega
        · rw [Finset.not_subset] at hout
          rcases hout with ⟨k1, hk1_out, hk1_notI⟩
          have houtC : Finset.univ \ Q ⊆ C := by
            intro i hi
            have hiQ : i ∉ Q := (Finset.mem_sdiff.mp hi).2
            have heA : (i, k1) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hiQ⟩
            exact (hA (i, k1) heA).resolve_right hk1_notI
          have hXQsub : X \ Q ⊆ C ∩ X := by
            intro i hi
            rcases Finset.mem_sdiff.mp hi with ⟨hiX, hiQ⟩
            exact Finset.mem_inter.mpr ⟨houtC (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiQ⟩), hiX⟩
          have hsum_ge : (X \ Q).sum a ≤ (C ∩ X).sum a := Finset.sum_le_sum_of_subset hXQsub
          have hI_ge : d - 1 ≤ I.card := by rw [← hIcom_card]; exact Finset.card_le_card hcom
          by_cases hXQ : X = Q
          · rw [hXQ, if_pos rfl]
            change d ≤ b + 1
            omega
          · rw [if_neg hXQ, Nat.add_zero]
            by_cases hdiff : (X \ Q).Nonempty
            · rcases hdiff with ⟨i0, hi0⟩
              have hi0Q : i0 ∉ Q := (Finset.mem_sdiff.mp hi0).2
              have hai0 : a i0 ≤ (X \ Q).sum a :=
                Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) hi0
              have hai0_pos : 0 < a i0 := ha i0
              rcases hQext with ⟨hQle, hQmax⟩ | ⟨hQge, _⟩
              · have hlt := hQmax i0 hi0Q
                have hd_eq : d = Q.sum a := Nat.min_eq_right hQle
                have h1 : demand q a X ≤ q := Nat.min_le_left _ _
                omega
              · have hd_eq : d = q := Nat.min_eq_left hQge
                have h1 : demand q a X ≤ q := Nat.min_le_left _ _
                omega
            · have hXsubQ : X ⊆ Q := by
                intro i hiX
                by_contra hiQ
                exact hdiff ⟨i, Finset.mem_sdiff.mpr ⟨hiX, hiQ⟩⟩
              have hQdiff : (Q \ X).Nonempty := by
                by_contra hempty
                have hQsubX : Q ⊆ X := by
                  intro i hiQ
                  by_contra hiX
                  exact hempty ⟨i, Finset.mem_sdiff.mpr ⟨hiQ, hiX⟩⟩
                exact hXQ (Finset.Subset.antisymm hXsubQ hQsubX)
              rcases hQdiff with ⟨i0, hi0⟩
              rcases Finset.mem_sdiff.mp hi0 with ⟨hi0Q, hi0X⟩
              have hXsub_er : X ⊆ Q.erase i0 := by
                intro i hiX
                exact Finset.mem_erase.mpr ⟨fun h => hi0X (h ▸ hiX), hXsubQ hiX⟩
              have hXsum_le : X.sum a ≤ (Q.erase i0).sum a := Finset.sum_le_sum_of_subset hXsub_er
              have hQsum_split : (Q.erase i0).sum a + a i0 = Q.sum a := Finset.sum_erase_add Q a hi0Q
              have hai0_pos : 0 < a i0 := ha i0
              rcases hQext with ⟨hQle, _⟩ | ⟨hQge, hQmin⟩
              · have hd_eq : d = Q.sum a := Nat.min_eq_right hQle
                have h1 : demand q a X ≤ X.sum a := Nat.min_le_right _ _
                omega
              · have hlt := hQmin i0 hi0Q
                have hd_eq : d = q := Nat.min_eq_left hQge
                have h1 : demand q a X ≤ X.sum a := Nat.min_le_right _ _
                omega
      · rw [Finset.not_subset] at hcom
        rcases hcom with ⟨k0, hk0_com, hk0_notI⟩
        have hk0_lt : k0.val < d - 1 := (Finset.mem_filter.mp hk0_com).2
        have hCuniv : C = Finset.univ := by
          ext i
          simp only [Finset.mem_univ, iff_true]
          have heA : (i, k0) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hk0_lt⟩
          exact (hA (i, k0) heA).resolve_right hk0_notI
        have hCX : C ∩ X = X := by rw [hCuniv, Finset.univ_inter]
        rw [hCX] at hle
        have h1 : demand q a X ≤ X.sum a := Nat.min_le_right _ _
        omega
    · intro hdem
      by_cases hXQ : X = Q
      · rw [hXQ, if_pos rfl] at hdem
        refine ⟨Finset.univ \ Q, Icom, ?_, ?_, ?_⟩
        · intro e he; simp at he
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with hk | hiQ
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiQ⟩)
        · have hinter : (Finset.univ \ Q) ∩ X = ∅ := by
            rw [hXQ]
            ext i
            simp
          rw [hinter, Finset.sum_empty, hIcom_card]
          change d ≤ b + 1 at hdem
          omega
      · rw [if_neg hXQ, Nat.add_zero] at hdem
        by_cases hqX : q ≤ X.sum a
        · have hqle : q ≤ b := by
            have := hdem
            rw [demand, Nat.min_eq_left hqX] at this
            exact this
          refine ⟨∅, Finset.univ, ?_, ?_, ?_⟩
          · intro e he; simp at he
          · intro e _; exact Or.inr (Finset.mem_univ _)
          · simp [hqle]
        · have hXle : X.sum a ≤ b := by
            have := hdem
            rw [demand, Nat.min_eq_right (by omega)] at this
            exact this
          refine ⟨Finset.univ, ∅, ?_, ?_, ?_⟩
          · intro e he; simp at he
          · intro e _; exact Or.inl (Finset.mem_univ _)
          · simp [hXle]
  refine ⟨A, ?_, ?_, hfits_char⟩
  · intro hsafe0
    have hfitsQ : fits a A ∅ Q (d - 1) := (hfits_char Q (d - 1)).mpr (by rw [if_pos rfl]; change d ≤ d - 1 + 1; omega)
    have hle0 := (part1 hq a A ∅ 0).mp hsafe0 Q hQB (d - 1) hfitsQ
    change d ≤ d - 1 + 0 at hle0
    omega
  · refine (part1 hq a A ∅ 1).mpr ?_
    intro X _ b hfitsX
    have h := (hfits_char X b).mp hfitsX
    by_cases hXQ : X = Q
    · rw [if_pos hXQ] at h; exact h
    · rw [if_neg hXQ] at h; omega

private lemma main_thm (p q : Nat) (hq : 0 < q) (a : Fin p → Nat) (ha : ∀ i, 0 < a i) :
    (∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
      (∀ f ∈ F, f.1 < f.2) → ∀ r,
      (safeAt q a A F r ↔ ∀ X ∈ critB q a, ∀ b, fits a A F X b → demand q a X ≤ b + r)) ∧
    (∀ Q ∈ critB q a, ∃ A : Finset (Fin p × Fin q), ¬safeAt q a A ∅ 0 ∧ safeAt q a A ∅ 1 ∧
      ∀ (X : Finset (Fin p)) (b : Nat),
        fits a A ∅ X b ↔ demand q a X ≤ b + (if X = Q then 1 else 0)) :=
  ⟨fun _ A F _ r => part1 hq a A F r, fun Q hQ => part2 hq a ha Q hQ⟩

end PEqualNP.Outside.L_lib_1648

theorem PEqualNP.Outside.L_lib_1648 : (
letI : ∀ a : Prop, Decidable a := Classical.propDecidable
let hit := fun {n : Nat} (G : Finset (Fin n × Fin n)) (C : Finset (Fin n)) =>
  ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
∀ (p q : Nat), 0 < q →
let joined := fun {n t : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C I, hit G C ∧ hit F I ∧ (∀ e ∈ A, s e.1 ∈ C ∨ e.2 ∈ I) ∧ C.sum w+I.card ≤ b
let ideal := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (b : Nat) =>
  (∃ C, hit G C ∧ (∀ i, s i ∈ C) ∧ C.sum w ≤ b) ∨
  (∃ C, hit G C ∧ C.sum w+q ≤ b)
let eligible := fun {n : Nat} (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n)
    (w : Fin n → Nat) (a : Fin p → Nat) =>
  (∀ e ∈ G, e.1 < e.2) ∧ Function.Injective s ∧ ∀ i, w (s i)=a i
let maskRead := fun {t : Nat} (a : Fin p → Nat) (X : Finset (Fin p))
    (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (b : Nat) =>
  ∃ C L : Finset (Fin p), ∃ I : Finset (Fin t), hit F I ∧
    (∀ i, i ∉ X → i ∈ C ∨ i ∈ L) ∧ (∀ e ∈ A, e.1 ∈ C ∨ e.2 ∈ I) ∧
    C.sum a + L.sum a + I.card ≤ b
∀ (a : Fin p → Nat), (∀ i, 0 < a i) → q ≤ ∑ i, a i →
let demand := fun (X : Finset (Fin p)) => min q (X.sum a)
let B := (Finset.univ : Finset (Finset (Fin p))).filter (fun X =>
  X.Nonempty ∧ ((X.sum a ≤ q ∧ ∀ i : Fin p, i ∉ X → q < X.sum a+a i) ∨
  (q ≤ X.sum a ∧ ∀ i ∈ X, (X.erase i).sum a < q)))
let fits := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
    (X : Finset (Fin p)) (b : Nat) =>
  maskRead a X A F ((Finset.univ \ X).sum a+b)
let safeAt := fun {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)) (r : Nat) =>
  ∀ (n : Nat) (G : Finset (Fin n × Fin n)) (s : Fin p → Fin n) (w : Fin n → Nat),
    eligible G s w a → ∀ b, joined G s w A F b → ideal G s w (b+r)
(∀ (t : Nat) (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t)),
  (∀ f ∈ F, f.1 < f.2) → ∀ r,
  (safeAt A F r ↔ ∀ X ∈ B, ∀ b, fits A F X b → demand X ≤ b+r)) ∧
(∀ Q ∈ B, ∃ A : Finset (Fin p × Fin q), ¬safeAt A ∅ 0 ∧ safeAt A ∅ 1 ∧
  ∀ (X : Finset (Fin p)) (b : Nat),
    fits A ∅ X b ↔ demand X ≤ b+(if X=Q then 1 else 0))) := by
  intro hit p q hq joined ideal eligible maskRead a ha _ demand B fits safeAt
  have hB_eq : ∀ X, (X ∈ B) ↔ (X ∈ PEqualNP.Outside.L_lib_1648.critB q a) := by
    intro X
    simp only [B, PEqualNP.Outside.L_lib_1648.critB, Finset.mem_filter, Finset.mem_univ, true_and]
    have her : ∀ i : Fin p, (@Finset.erase (Fin p) (fun x y => Classical.propDecidable (x = y)) X i) =
        X.erase i := by
      intro i
      ext x
      simp [Finset.mem_erase]
    constructor
    · rintro ⟨hne, h1 | ⟨hge, hmin⟩⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr ⟨hge, fun i hi => by rw [← her i]; exact hmin i hi⟩⟩
    · rintro ⟨hne, h1 | ⟨hge, hmin⟩⟩
      · exact ⟨hne, Or.inl h1⟩
      · exact ⟨hne, Or.inr ⟨hge, fun i hi => by rw [her i]; exact hmin i hi⟩⟩
  have hfits_eq : ∀ {t : Nat} (A : Finset (Fin p × Fin t)) (F : Finset (Fin t × Fin t))
      (X : Finset (Fin p)) (b : Nat),
      fits A F X b ↔ PEqualNP.Outside.L_lib_1648.fits a A F X b := by
    intro t A F X b
    have hsdiff : (@SDiff.sdiff (Finset (Fin p))
        (@Finset.instSDiff (Fin p) (fun x y => Classical.propDecidable (x = y))) Finset.univ X) =
        Finset.univ \ X := by
      ext i
      simp [Finset.mem_sdiff]
    show maskRead a X A F ((@SDiff.sdiff (Finset (Fin p))
        (@Finset.instSDiff (Fin p) (fun x y => Classical.propDecidable (x = y))) Finset.univ X).sum a + b) ↔
      PEqualNP.Outside.L_lib_1648.maskRead a X A F ((Finset.univ \ X).sum a + b)
    rw [hsdiff]
    rfl
  rcases PEqualNP.Outside.L_lib_1648.main_thm p q hq a ha with ⟨h1, h2⟩
  constructor
  · intro t A F hF r
    rw [show safeAt A F r = PEqualNP.Outside.L_lib_1648.safeAt q a A F r from rfl, h1 t A F hF r]
    constructor
    · intro h X hX b hf
      exact h X ((hB_eq X).mp hX) b ((hfits_eq A F X b).mp hf)
    · intro h X hX b hf
      exact h X ((hB_eq X).mpr hX) b ((hfits_eq A F X b).mpr hf)
  · intro Q hQ
    rcases h2 Q ((hB_eq Q).mp hQ) with ⟨A, hns0, hs1, hfc⟩
    refine ⟨A, hns0, hs1, fun X b => ?_⟩
    rw [hfits_eq A ∅ X b, hfc X b]
    by_cases hXQ : X = Q <;> simp [hXQ, demand, PEqualNP.Outside.L_lib_1648.demand]
