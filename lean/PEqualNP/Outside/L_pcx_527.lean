import Mathlib

namespace PEqualNP.Outside.L_pcx_527

private def pm527 {n : ℕ} (A : Finset (Fin n × Fin n)) : Prop :=
  ∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, (i, p i) ∈ A

private def F527 (n : ℕ) : Finset (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)

private def S527 (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ \ F527 n

private def finShift (n : ℕ) (hn : 0 < n) (x : Fin n) (t : ℕ) : Fin n :=
  ⟨(x.val + t) % n, Nat.mod_lt _ hn⟩

private def cdist (n : ℕ) (x y : Fin n) : ℕ :=
  (y.val + n - x.val) % n

private lemma cdist_lt {n : ℕ} (hn : 0 < n) (x y : Fin n) : cdist n x y < n :=
  Nat.mod_lt _ hn

private lemma cdist_self {n : ℕ} (hn : 0 < n) (x : Fin n) : cdist n x x = 0 := by
  dsimp only [cdist]
  have hx := x.isLt
  have : x.val + n - x.val = n := by omega
  rw [this, Nat.mod_self]

private lemma cdist_eq_zero_iff {n : ℕ} (hn : 0 < n) (x y : Fin n) :
    cdist n x y = 0 ↔ x = y := by
  constructor
  · intro h
    dsimp only [cdist] at h
    have hx := x.isLt; have hy := y.isLt
    by_cases hle : x.val ≤ y.val
    · have h1 : y.val + n - x.val = (y.val - x.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      exact Fin.ext (by omega)
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rintro rfl; exact cdist_self hn x

private lemma finShift_zero {n : ℕ} (hn : 0 < n) (x : Fin n) : finShift n hn x 0 = x :=
  Fin.ext (by dsimp only [finShift]; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])

private lemma finShift_add {n : ℕ} (hn : 0 < n) (x : Fin n) (a b : ℕ) :
    finShift n hn (finShift n hn x a) b = finShift n hn x (a + b) :=
  Fin.ext (by dsimp only [finShift]; rw [Nat.mod_add_mod, Nat.add_assoc])

private lemma finShift_cdist {n : ℕ} (hn : 0 < n) (x y : Fin n) :
    finShift n hn x (cdist n x y) = y := by
  apply Fin.ext
  dsimp only [finShift, cdist]
  have hx := x.isLt; have hy := y.isLt
  rw [Nat.add_mod_mod]
  have : x.val + (y.val + n - x.val) = y.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private lemma cdist_finShift {n : ℕ} (hn : 0 < n) (x : Fin n) (t : ℕ) (ht : t < n) :
    cdist n x (finShift n hn x t) = t := by
  dsimp only [cdist, finShift]
  have hx := x.isLt
  by_cases hsum : x.val + t < n
  · rw [Nat.mod_eq_of_lt hsum]
    have : x.val + t + n - x.val = t + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hmod : (x.val + t) % n = x.val + t - n :=
      calc (x.val + t) % n = ((x.val + t - n) + n) % n := congrArg (· % n) (by omega)
        _ = (x.val + t - n) % n := Nat.add_mod_right _ _
        _ = x.val + t - n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : x.val + t - n + n - x.val = t := by omega
    rw [this, Nat.mod_eq_of_lt ht]

private lemma cdist_finShift_mod {n : ℕ} (hn : 0 < n) (x : Fin n) (t : ℕ) :
    cdist n x (finShift n hn x t) = t % n := by
  have h1 : finShift n hn x t = finShift n hn x (t % n) :=
    Fin.ext (by dsimp only [finShift]; rw [Nat.add_mod_mod])
  rw [h1, cdist_finShift hn x (t % n) (Nat.mod_lt _ hn)]

private lemma cdist_symm_add {n : ℕ} (hn : 0 < n) (x y : Fin n) (hne : x ≠ y) :
    cdist n x y + cdist n y x = n := by
  have h1 := cdist_lt hn x y
  have h2 := cdist_lt hn y x
  have hne1 : cdist n x y ≠ 0 := fun h => hne ((cdist_eq_zero_iff hn x y).mp h)
  have hne2 : cdist n y x ≠ 0 := fun h => hne ((cdist_eq_zero_iff hn y x).mp h).symm
  have hx := x.isLt; have hy := y.isLt
  dsimp only [cdist] at *
  by_cases hle : x.val ≤ y.val
  · have e1 : (y.val + n - x.val) % n = y.val - x.val := by
      have : y.val + n - x.val = (y.val - x.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have e2 : (x.val + n - y.val) % n = x.val + n - y.val := Nat.mod_eq_of_lt (by omega)
    omega
  · have e1 : (y.val + n - x.val) % n = y.val + n - x.val := Nat.mod_eq_of_lt (by omega)
    have e2 : (x.val + n - y.val) % n = x.val - y.val := by
      have : x.val + n - y.val = (x.val - y.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cdist_triangle_mod {n : ℕ} (hn : 0 < n) (x y z : Fin n) :
    (cdist n x y + cdist n y z) % n = cdist n x z := by
  have h1 : finShift n hn x (cdist n x y + cdist n y z) = z := by
    rw [← finShift_add hn x, finShift_cdist hn x y, finShift_cdist hn y z]
  rw [← cdist_finShift_mod hn x (cdist n x y + cdist n y z), h1]

private lemma cdist_succ_step {n : ℕ} (hn : 0 < n) (x y : Fin n) :
    cdist n x (finShift n hn y 1) = (cdist n x y + 1) % n := by
  have h := cdist_triangle_mod hn x y (finShift n hn y 1)
  rw [cdist_finShift_mod hn y 1, Nat.add_mod_mod] at h
  exact h.symm

private lemma finShift_inj {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Function.Injective (fun x : Fin n => finShift n hn x t) := by
  intro x y h
  have h1 : finShift n hn (finShift n hn x t) (n - t % n) =
      finShift n hn (finShift n hn y t) (n - t % n) := congrArg (fun z => finShift n hn z (n - t % n)) h
  have hcancel : ∀ z : Fin n, finShift n hn (finShift n hn z t) (n - t % n) = z := fun z => by
    apply Fin.ext
    dsimp only [finShift]
    have hz := z.isLt
    have htm := Nat.mod_lt t hn
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod]
    have hsum2 : (t + (n - t % n)) % n = 0 := by
      have hdiv := Nat.div_add_mod t n
      have hmul : t + (n - t % n) = n * (t / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hmul, Nat.mul_mod_right]
    rw [hsum2, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]
  simpa only [hcancel] using h1

private lemma finShift_pred_succ {n : ℕ} (hn : 0 < n) (x : Fin n) :
    finShift n hn (finShift n hn x (n - 1)) 1 = x := by
  rw [finShift_add hn x (n - 1) 1]
  apply Fin.ext; dsimp only [finShift]
  have : x.val + (n - 1 + 1) = x.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma finShift_succ_pred {n : ℕ} (hn : 0 < n) (x : Fin n) :
    finShift n hn (finShift n hn x 1) (n - 1) = x := by
  rw [finShift_add hn x 1 (n - 1)]
  apply Fin.ext; dsimp only [finShift]
  have : x.val + (1 + (n - 1)) = x.val + n := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma mem_S527_iff {n : ℕ} (hn : 4 ≤ n) (u : Fin n × Fin n) :
    u ∈ S527 n ↔ 1 ≤ cdist n u.1 u.2 ∧ cdist n u.1 u.2 ≤ n - 2 := by
  have hn0 : 0 < n := by omega
  simp only [S527, F527, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, not_or]
  constructor
  · rintro ⟨hne1, hne2⟩
    have hpos : 0 < cdist n u.1 u.2 := by
      by_contra h0
      have h0' : cdist n u.1 u.2 = 0 := by omega
      exact hne1 ((cdist_eq_zero_iff hn0 u.1 u.2).mp h0')
    have hlt := cdist_lt hn0 u.1 u.2
    have hne_last : cdist n u.1 u.2 ≠ n - 1 := by
      intro heq
      have hf := finShift_cdist hn0 u.1 u.2
      rw [heq] at hf
      have hs := congrArg (fun z => finShift n hn0 z 1) hf
      rw [finShift_pred_succ hn0 u.1] at hs
      have hv := congrArg Fin.val hs
      dsimp only [finShift] at hv
      exact hne2 hv
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun heq => by rw [heq, cdist_self hn0] at h1; omega, fun heq => ?_⟩
    have hfs : u.1 = finShift n hn0 u.2 1 := Fin.ext heq
    have hcd : cdist n u.1 u.2 = n - 1 := by
      rw [hfs]
      have := cdist_finShift hn0 (finShift n hn0 u.2 1) (n - 1) (by omega)
      rwa [finShift_succ_pred hn0 u.2] at this
    omega

-- Hall obstruction & extraction (from L-pcx-526)
private lemma not_pm_of_rc {n : ℕ} {F : Finset (Fin n × Fin n)} {R C : Finset (Fin n)}
    (hRC : R.card + C.card = n + 1) :
    ¬ pm527 (F \ R.product C) := by
  rintro ⟨p, hp⟩
  have hsub : R.image p ⊆ Finset.univ \ C := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hiR, rfl⟩
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hpC => ?_⟩
    exact (Finset.mem_sdiff.mp (hp i)).2 (Finset.mem_product.mpr ⟨hiR, hpC⟩)
  have hCle : C.card ≤ n := by have := Finset.card_le_univ C; rwa [Fintype.card_fin] at this
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ p.injective,
    Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin] at hle
  omega

private lemma hall_rc_of_not_pm {n : ℕ} {A : Finset (Fin n × Fin n)}
    (hno : ¬ pm527 A) :
    ∃ R C : Finset (Fin n), R.card + C.card = n + 1 ∧ Disjoint A (R.product C) := by
  have hnotHall : ¬ ∀ R : Finset (Fin n),
      R.card ≤ (R.biUnion fun i => Finset.univ.filter fun j : Fin n => (i, j) ∈ A).card := by
    intro hHall
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (fun i : Fin n => Finset.univ.filter fun j : Fin n => (i, j) ∈ A)).mp hHall
    let p : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    exact hno ⟨p, fun i => (Finset.mem_filter.mp (hf_mem i)).2⟩
  push Not at hnotHall
  rcases hnotHall with ⟨R, hRlt⟩
  let N := R.biUnion fun i => Finset.univ.filter fun j : Fin n => (i, j) ∈ A
  let C0 := Finset.univ \ N
  have hRle : R.card ≤ n := by have := Finset.card_le_univ R; rwa [Fintype.card_fin] at this
  have hNle : N.card ≤ n := by have := Finset.card_le_univ N; rwa [Fintype.card_fin] at this
  have hNlt : N.card < R.card := hRlt
  have hC0_ge : n + 1 - R.card ≤ C0.card := by
    dsimp only [C0]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hC0_ge
  refine ⟨R, C, by omega, ?_⟩
  rw [Finset.disjoint_left]
  intro e heA heRC
  obtain ⟨heR, heC⟩ := Finset.mem_product.mp heRC
  have heNotN : e.2 ∉ N := (Finset.mem_sdiff.mp (hCsub heC)).2
  exact heNotN (Finset.mem_biUnion.mpr ⟨e.1, heR, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩⟩)

private lemma trivial_rc {n : ℕ} (hn : 0 < n) :
    ∃ R C : Finset (Fin n), R.card + C.card = n + 1 :=
  ⟨Finset.univ, {⟨0, hn⟩}, by rw [Finset.card_univ, Fintype.card_fin, Finset.card_singleton]⟩

-- Uniqueness of the permutation using chord u = (r, c) in insert u F527!
private lemma pm_insert_F_unique {n : ℕ} (hn : 4 ≤ n) {r c : Fin n}
    (hu : (r, c) ∈ S527 n) {R C : Finset (Fin n)} (hRC : R.card + C.card = n + 1)
    {p : Equiv.Perm (Fin n)} (hp : ∀ i : Fin n, (i, p i) ∈ insert (r, c) (F527 n \ R.product C)) :
    p r = c ∧
    (∀ i : Fin n, 0 < cdist n r i → cdist n r i ≤ cdist n r c → p i = finShift n (by omega) i (n - 1)) ∧
    (∀ i : Fin n, cdist n r c < cdist n r i → p i = i) := by
  have hn0 : 0 < n := by omega
  have hpr : p r = c := by
    by_contra hne
    apply not_pm_of_rc (F := F527 n) hRC
    refine ⟨p, fun i => ?_⟩
    rcases Finset.mem_insert.mp (hp i) with heq | hmem
    · exfalso
      have h1 : i = r := congrArg Prod.fst heq
      have h2 : p i = c := congrArg Prod.snd heq
      subst h1; exact hne h2
    · exact hmem
  have hp_F : ∀ i : Fin n, i ≠ r → p i = i ∨ p i = finShift n hn0 i (n - 1) := fun i hir => by
    rcases Finset.mem_insert.mp (hp i) with heq | hmem
    · exact False.elim (hir (congrArg Prod.fst heq))
    · have hF := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
      rcases hF with he | hsucc
      · exact Or.inl he.symm
      · right
        have hs : i = finShift n hn0 (p i) 1 := Fin.ext hsucc
        have := congrArg (fun z => finShift n hn0 z (n - 1)) hs
        rw [finShift_succ_pred hn0 (p i)] at this
        exact this.symm
  have hL := (mem_S527_iff hn (r, c)).mp hu
  dsimp only at hL
  -- Forward induction on t = cdist n c i - 1 for the P_0 arc (c, r)!
  have harc0 : ∀ t : ℕ, 1 ≤ t → t < n - cdist n r c →
      p (finShift n hn0 c t) = finShift n hn0 c t := by
    intro t ht1 ht2
    induction t with
    | zero => omega
    | succ k ih =>
      have hne_r : finShift n hn0 c (k + 1) ≠ r := by
        intro heq
        have hcd := cdist_finShift hn0 c (k + 1) (by omega)
        rw [heq] at hcd
        have hcr := cdist_symm_add hn0 r c (fun h => by rw [h, cdist_self hn0] at hL; omega)
        omega
      rcases hp_F (finShift n hn0 c (k + 1)) hne_r with h0 | h1
      · exact h0
      · exfalso
        have hpred : finShift n hn0 (finShift n hn0 c (k + 1)) (n - 1) = finShift n hn0 c k := by
          rw [finShift_add hn0 c (k + 1) (n - 1)]
          apply Fin.ext; dsimp only [finShift]
          have : c.val + (k + 1 + (n - 1)) = (c.val + k) + n := by omega
          rw [this, Nat.add_mod_right]
        rw [hpred] at h1
        by_cases hk0 : k = 0
        · subst hk0; rw [finShift_zero hn0 c] at h1
          have := p.injective (h1.trans hpr.symm)
          exact hne_r this
        · have hprev := ih (by omega) (by omega)
          have := p.injective (h1.trans hprev.symm)
          have hcd1 := cdist_finShift hn0 c (k + 1) (by omega)
          have hcd2 := cdist_finShift hn0 c k (by omega)
          rw [this] at hcd1; omega
  -- Backward induction on t = cdist n i c for the P_1 arc (r, c]!
  have harc1 : ∀ t : ℕ, t < cdist n r c →
      p (finShift n hn0 r (cdist n r c - t)) = finShift n hn0 r (cdist n r c - t - 1) := by
    intro t ht
    induction t with
    | zero =>
      rw [Nat.sub_zero, finShift_cdist hn0 r c]
      have hcr : c ≠ r := fun h => by rw [h, cdist_self hn0] at hL; omega
      rcases hp_F c hcr with h0 | h1
      · exact False.elim (hcr (p.injective (h0.trans hpr.symm)))
      · rw [h1]
        calc finShift n hn0 c (n - 1)
            = finShift n hn0 (finShift n hn0 r (cdist n r c)) (n - 1) := by rw [finShift_cdist hn0 r c]
          _ = finShift n hn0 r (cdist n r c - 1) := by
              rw [finShift_add hn0 r]
              apply Fin.ext; dsimp only [finShift]
              have : r.val + (cdist n r c + (n - 1)) = (r.val + (cdist n r c - 1)) + n := by omega
              rw [this, Nat.add_mod_right]
    | succ k ih =>
      have hne_r : finShift n hn0 r (cdist n r c - (k + 1)) ≠ r := by
        intro heq
        have hcd := cdist_finShift hn0 r (cdist n r c - (k + 1)) (by omega)
        rw [heq, cdist_self hn0] at hcd; omega
      rcases hp_F (finShift n hn0 r (cdist n r c - (k + 1))) hne_r with h0 | h1
      · exfalso
        have hprev := ih (by omega)
        have hsame : cdist n r c - k - 1 = cdist n r c - (k + 1) := by omega
        rw [hsame] at hprev
        have := p.injective (h0.trans hprev.symm)
        have hcd1 := cdist_finShift hn0 r (cdist n r c - (k + 1)) (by omega)
        have hcd2 := cdist_finShift hn0 r (cdist n r c - k) (by omega)
        rw [this] at hcd1; omega
      · rw [h1, finShift_add hn0 r]
        apply Fin.ext; dsimp only [finShift]
        have : r.val + (cdist n r c - (k + 1) + (n - 1)) = (r.val + (cdist n r c - (k + 1) - 1)) + n := by omega
        rw [this, Nat.add_mod_right]
  refine ⟨hpr, ?_, ?_⟩
  · intro i hi1 hi2
    let t := cdist n r c - cdist n r i
    have ht : t < cdist n r c := by dsimp only [t]; omega
    have hstep := harc1 t ht
    have hsub1 : cdist n r c - t = cdist n r i := by dsimp only [t]; omega
    rw [hsub1, finShift_cdist hn0 r i] at hstep
    rw [hstep]
    have h2 : finShift n hn0 i (n - 1) = finShift n hn0 r (cdist n r i - 1) :=
      calc finShift n hn0 i (n - 1)
          = finShift n hn0 (finShift n hn0 r (cdist n r i)) (n - 1) := by rw [finShift_cdist hn0 r i]
        _ = finShift n hn0 r (cdist n r i - 1) := by
            rw [finShift_add hn0 r]
            apply Fin.ext; dsimp only [finShift]
            have : r.val + (cdist n r i + (n - 1)) = (r.val + (cdist n r i - 1)) + n := by omega
            rw [this, Nat.add_mod_right]
    exact h2.symm
  · intro i hi
    have hlt := cdist_lt hn0 r i
    let t := cdist n r i - cdist n r c
    have ht1 : 1 ≤ t := by dsimp only [t]; omega
    have ht2 : t < n - cdist n r c := by dsimp only [t]; omega
    have hci : finShift n hn0 c t = i := by
      rw [← finShift_cdist hn0 r c, finShift_add hn0 r]
      have : cdist n r c + t = cdist n r i := by dsimp only [t]; omega
      rw [this, finShift_cdist hn0 r i]
    have := harc0 t ht1 ht2
    rwa [hci] at this

-- Short chord families TA and TB!
private def TA (n : ℕ) (hn : 0 < n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun k : Fin n => (k, finShift n hn k 1)

private def TB (n : ℕ) (hn : 0 < n) : Finset (Fin n × Fin n) :=
  Finset.univ.image fun k : Fin n => (finShift n hn k 2, k)

private lemma TA_card {n : ℕ} (hn : 0 < n) : (TA n hn).card = n := by
  rw [TA, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_univ, Fintype.card_fin]

private lemma TB_card {n : ℕ} (hn : 0 < n) : (TB n hn).card = n := by
  rw [TB, Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Finset.card_univ, Fintype.card_fin]

private lemma TA_subset_S {n : ℕ} (hn : 4 ≤ n) : TA n (by omega) ⊆ S527 n := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
  rw [mem_S527_iff hn]
  rw [cdist_finShift (by omega) k 1 (by omega)]
  omega

private lemma TB_subset_S {n : ℕ} (hn : 4 ≤ n) : TB n (by omega) ⊆ S527 n := by
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩
  rw [mem_S527_iff hn]
  dsimp only
  have h1 : cdist n k (finShift n (by omega) k 2) = 2 := cdist_finShift (by omega) k 2 (by omega)
  have hne : k ≠ finShift n (by omega) k 2 := fun h => by
    rw [← h, cdist_self (by omega)] at h1; omega
  have hsym := cdist_symm_add (by omega) k (finShift n (by omega) k 2) hne
  omega

private lemma disjoint_TA_TB {n : ℕ} (hn : 4 ≤ n) : Disjoint (TA n (by omega)) (TB n (by omega)) := by
  rw [Finset.disjoint_left]
  intro u huA huB
  rcases Finset.mem_image.mp huA with ⟨k, _, rfl⟩
  rcases Finset.mem_image.mp huB with ⟨j, _, hj⟩
  have h1 : finShift n (by omega) j 2 = k := congrArg Prod.fst hj
  have h2 : j = finShift n (by omega) k 1 := congrArg Prod.snd hj
  rw [h2, finShift_add (by omega) k 1 2] at h1
  have hcd := cdist_finShift (by omega) k 3 (by omega)
  rw [h1, cdist_self (by omega)] at hcd
  omega

private lemma rc_enabled_T0_le_four {n : ℕ} (hn : 4 ≤ n) (R C : Finset (Fin n))
    (hRC : R.card + C.card = n + 1) :
    letI : DecidablePred (fun u : Fin n × Fin n => pm527 (insert u (F527 n \ R.product C))) :=
      Classical.decPred _
    ((TA n (by omega) ∪ TB n (by omega)).filter
      fun u => pm527 (insert u (F527 n \ R.product C))).card ≤ 4 := by
  have hn0 : 0 < n := by omega
  letI : DecidablePred (fun u : Fin n × Fin n => pm527 (insert u (F527 n \ R.product C))) :=
    Classical.decPred _
  -- 1. Show R ∩ C is nonempty!
  have hA_ne : (R ∩ C).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint R C := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hu := Finset.card_union_of_disjoint hdisj
    have hle : (R ∪ C).card ≤ n := by have := Finset.card_le_univ (R ∪ C); rwa [Fintype.card_fin] at this
    omega
  obtain ⟨a, haRC⟩ := hA_ne
  obtain ⟨haR, haC⟩ := Finset.mem_inter.mp haRC
  -- 2. Show (R ∩ C.image (+1)) is nonempty!
  let C1 := C.image (fun j => finShift n hn0 j 1)
  have hC1_card : C1.card = C.card := Finset.card_image_of_injective _ (finShift_inj hn0 1)
  have hB_ne : (R ∩ C1).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint R C1 := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hu := Finset.card_union_of_disjoint hdisj
    have hle : (R ∪ C1).card ≤ n := by have := Finset.card_le_univ (R ∪ C1); rwa [Fintype.card_fin] at this
    omega
  obtain ⟨b, hbRC⟩ := hB_ne
  obtain ⟨hbR, hbC1⟩ := Finset.mem_inter.mp hbRC
  rcases Finset.mem_image.mp hbC1 with ⟨b0, hb0C, rfl⟩
  have hb_pred : finShift n hn0 (finShift n hn0 b0 1) (n - 1) = b0 := finShift_succ_pred hn0 b0
  -- 3. At most 2 chords in TA are enabled!
  have hTA_le : ((TA n hn0).filter fun u => pm527 (insert u (F527 n \ R.product C))).card ≤ 2 := by
    let S2 : Finset (Fin n × Fin n) :=
      {(a, finShift n hn0 a 1), (finShift n hn0 a (n - 1), a)}
    have hsub : (TA n hn0).filter (fun u => pm527 (insert u (F527 n \ R.product C))) ⊆ S2 := by
      intro u hu
      obtain ⟨huA, hpm⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_image.mp huA with ⟨k, _, rfl⟩
      rcases hpm with ⟨p, hp⟩
      have huS := TA_subset_S hn huA
      obtain ⟨hpr, _, harc0⟩ := pm_insert_F_unique hn huS hRC hp
      have hcd1 : cdist n k (finShift n hn0 k 1) = 1 := cdist_finShift hn0 k 1 (by omega)
      by_cases hka : cdist n k a ≤ 1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hka with h0 | h1
        · have hk : k = a := (cdist_eq_zero_iff hn0 k a).mp h0
          subst hk; exact Finset.mem_insert_self _ _
        · have ha_eq : a = finShift n hn0 k 1 := by rw [← h1, finShift_cdist hn0 k a]
          have hk_eq : k = finShift n hn0 a (n - 1) := by rw [ha_eq, finShift_succ_pred hn0 k]
          rw [← ha_eq, hk_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exfalso
        have hpa : p a = a := harc0 a (by omega)
        rcases Finset.mem_insert.mp (hp a) with heq | hmem
        · have hak : a = k := congrArg Prod.fst heq
          rw [hak, cdist_self hn0] at hka; omega
        · have hnot := (Finset.mem_sdiff.mp hmem).2
          rw [hpa] at hnot
          exact hnot (Finset.mem_product.mpr ⟨haR, haC⟩)
    calc ((TA n hn0).filter _).card ≤ S2.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  -- 4. At most 2 chords in TB are enabled!
  have hTB_le : ((TB n hn0).filter fun u => pm527 (insert u (F527 n \ R.product C))).card ≤ 2 := by
    let b := finShift n hn0 b0 1
    let S2 : Finset (Fin n × Fin n) :=
      {(finShift n hn0 b 1, finShift n hn0 b (n - 1)), (b, finShift n hn0 b (n - 2))}
    have hsub : (TB n hn0).filter (fun u => pm527 (insert u (F527 n \ R.product C))) ⊆ S2 := by
      intro u hu
      obtain ⟨huB, hpm⟩ := Finset.mem_filter.mp hu
      rcases Finset.mem_image.mp huB with ⟨k, _, rfl⟩
      rcases hpm with ⟨p, hp⟩
      have huS := TB_subset_S hn huB
      obtain ⟨_, harc1, _⟩ := pm_insert_F_unique hn huS hRC hp
      have hcd2 : cdist n (finShift n hn0 k 2) k = n - 2 := by
        have h1 := cdist_finShift hn0 k 2 (by omega)
        have hne : k ≠ finShift n hn0 k 2 := fun h => by rw [← h, cdist_self hn0] at h1; omega
        have hsym := cdist_symm_add hn0 k (finShift n hn0 k 2) hne
        omega
      have hblt := cdist_lt hn0 (finShift n hn0 k 2) b
      by_cases hkb : cdist n (finShift n hn0 k 2) b = 0 ∨ cdist n (finShift n hn0 k 2) b = n - 1
      · rcases hkb with h0 | hlast
        · have heq : finShift n hn0 k 2 = b := (cdist_eq_zero_iff hn0 _ _).mp h0
          have hk : k = finShift n hn0 b (n - 2) := by
            rw [← heq, finShift_add hn0 k 2 (n - 2)]
            apply Fin.ext; dsimp only [finShift]
            have : k.val + (2 + (n - 2)) = k.val + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          rw [heq, hk]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · have heq : finShift n hn0 k 2 = finShift n hn0 b 1 := by
            have := finShift_cdist hn0 (finShift n hn0 k 2) b
            rw [hlast] at this
            have hs := congrArg (fun z => finShift n hn0 z 1) this
            rw [finShift_pred_succ hn0] at hs
            exact hs
          have hk : k = finShift n hn0 b (n - 1) := by
            have := congrArg (fun z => finShift n hn0 z (n - 2)) heq
            rw [finShift_add hn0 k 2 (n - 2), finShift_add hn0 b 1 (n - 2)] at this
            have hL : finShift n hn0 k (2 + (n - 2)) = k := by
              apply Fin.ext; dsimp only [finShift]
              have : k.val + (2 + (n - 2)) = k.val + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
            have hR : 1 + (n - 2) = n - 1 := by omega
            rw [hL, hR] at this; exact this
          rw [heq, hk]; exact Finset.mem_insert_self _ _
      · exfalso
        have hpb : p b = finShift n hn0 b (n - 1) := harc1 b (by omega) (by omega)
        rcases Finset.mem_insert.mp (hp b) with heq | hmem
        · have hbe : b = finShift n hn0 k 2 := congrArg Prod.fst heq
          rw [hbe, cdist_self hn0] at hkb; exact hkb (Or.inl rfl)
        · have hnot := (Finset.mem_sdiff.mp hmem).2
          rw [hpb, hb_pred] at hnot
          exact hnot (Finset.mem_product.mpr ⟨hbR, hb0C⟩)
    calc ((TB n hn0).filter _).card ≤ S2.card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  rw [Finset.filter_union]
  calc ((TA n hn0).filter _ ∪ (TB n hn0).filter _).card
      ≤ ((TA n hn0).filter _).card + ((TB n hn0).filter _).card := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add hTA_le hTB_le

-- Backward direction: explicit (R_ab, C_ab) with A = {a}, B = {b} and pm_insert_of_ab!
private def R_ab (n : ℕ) (a b : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => cdist n b i ≤ cdist n b a

private def C_ab (n : ℕ) (a b : Fin n) : Finset (Fin n) :=
  if a = b then Finset.univ else Finset.univ.filter fun j : Fin n => cdist n a j < cdist n a b

private lemma card_R_ab_add_C_ab {n : ℕ} (hn : 0 < n) (a b : Fin n) :
    (R_ab n a b).card + (C_ab n a b).card = n + 1 := by
  by_cases hab : a = b
  · subst hab
    have hR : R_ab n a a = {a} := by
      ext i; simp only [R_ab, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        cdist_self hn, Nat.le_zero, cdist_eq_zero_iff hn, eq_comm]
    rw [hR, Finset.card_singleton, C_ab, if_pos rfl, Finset.card_univ, Fintype.card_fin]
    omega
  · have hR : (R_ab n a b).card = cdist n b a + 1 := by
      have hbij : (R_ab n a b).card = (Finset.range (cdist n b a + 1)).card := by
        refine Finset.card_bij (fun i _ => cdist n b i)
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
          (fun i1 _ i2 _ heq => by
            rw [← finShift_cdist hn b i1, ← finShift_cdist hn b i2, heq])
          (fun t ht => by
            have htl : t < cdist n b a + 1 := Finset.mem_range.mp ht
            have hlt := cdist_lt hn b a
            exact ⟨finShift n hn b t,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cdist_finShift hn b t (by omega)]; omega⟩,
              cdist_finShift hn b t (by omega)⟩)
      rw [hbij, Finset.card_range]
    have hC : (C_ab n a b).card = cdist n a b := by
      rw [C_ab, if_neg hab]
      have hbij : (Finset.univ.filter fun j : Fin n => cdist n a j < cdist n a b).card =
          (Finset.range (cdist n a b)).card := by
        refine Finset.card_bij (fun j _ => cdist n a j)
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun j1 _ j2 _ heq => by
            rw [← finShift_cdist hn a j1, ← finShift_cdist hn a j2, heq])
          (fun t ht => by
            have htl : t < cdist n a b := Finset.mem_range.mp ht
            have hlt := cdist_lt hn a b
            exact ⟨finShift n hn a t,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [cdist_finShift hn a t (by omega)]; omega⟩,
              cdist_finShift hn a t (by omega)⟩)
      rw [hbij, Finset.card_range]
    have hsym := cdist_symm_add hn a b hab
    omega

private lemma mem_R_ab_inter_C_ab {n : ℕ} (hn : 0 < n) (a b i : Fin n)
    (hiR : i ∈ R_ab n a b) (hiC : i ∈ C_ab n a b) : i = a := by
  have h1 := (Finset.mem_filter.mp hiR).2
  by_cases hab : a = b
  · subst hab; rw [cdist_self hn] at h1
    exact ((cdist_eq_zero_iff hn a i).mp (Nat.eq_zero_of_le_zero h1)).symm
  · rw [C_ab, if_neg hab] at hiC
    have h2 := (Finset.mem_filter.mp hiC).2
    by_contra hia
    have hsym := cdist_symm_add hn a b hab
    have htri := cdist_triangle_mod hn a i b
    -- We have cdist b i <= cdist b a and cdist a i < cdist a b!
    have hlt1 := cdist_lt hn b i
    have hlt2 := cdist_lt hn a i
    have hne_ai : 0 < cdist n a i := by
      by_contra h0; exact hia ((cdist_eq_zero_iff hn a i).mp (by omega)).symm
    have htri2 := cdist_triangle_mod hn b a i
    -- cdist b a + cdist a i = n - cdist a b + cdist a i < n!
    have hsum : cdist n b a + cdist n a i < n := by omega
    rw [Nat.mod_eq_of_lt hsum] at htri2
    omega

private lemma mem_R_ab_pred_C_ab {n : ℕ} (hn : 0 < n) (a b i : Fin n)
    (hiR : i ∈ R_ab n a b) (hiC : finShift n hn i (n - 1) ∈ C_ab n a b) : i = b := by
  have h1 := (Finset.mem_filter.mp hiR).2
  by_cases hab : a = b
  · subst hab; rw [cdist_self hn] at h1
    exact ((cdist_eq_zero_iff hn a i).mp (Nat.eq_zero_of_le_zero h1)).symm
  · rw [C_ab, if_neg hab] at hiC
    have h2 := (Finset.mem_filter.mp hiC).2
    by_contra hib
    have hne_bi : 0 < cdist n b i := by
      by_contra h0; exact hib ((cdist_eq_zero_iff hn b i).mp (by omega)).symm
    have hsym := cdist_symm_add hn a b hab
    have hpred : cdist n b (finShift n hn i (n - 1)) = cdist n b i - 1 := by
      have htri := cdist_triangle_mod hn b i (finShift n hn i (n - 1))
      rw [cdist_finShift hn i (n - 1) (by omega)] at htri
      have hlt := cdist_lt hn b i
      have : cdist n b i + (n - 1) = (cdist n b i - 1) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at htri
      exact htri.symm
    -- Now cdist a (i-1) < cdist a b AND cdist b (i-1) < cdist b a!
    have htri := cdist_triangle_mod hn b a (finShift n hn i (n - 1))
    have hsum : cdist n b a + cdist n a (finShift n hn i (n - 1)) < n := by omega
    rw [Nat.mod_eq_of_lt hsum] at htri
    omega

private def enAB (n : ℕ) (a b : Fin n) (u : Fin n × Fin n) : Prop :=
  cdist n u.1 a ≤ cdist n u.1 u.2 ∧ (b = u.1 ∨ cdist n u.1 u.2 < cdist n u.1 b)

private lemma pm_insert_of_enAB {n : ℕ} (hn : 4 ≤ n) {a b : Fin n} {u : Fin n × Fin n}
    (hu : u ∈ S527 n) (hen : enAB n a b u) :
    pm527 (insert u (F527 n \ (R_ab n a b).product (C_ab n a b))) := by
  have hn0 : 0 < n := by omega
  rcases u with ⟨r, c⟩
  obtain ⟨ha_le, hb_gt⟩ := hen
  have hL := (mem_S527_iff hn (r, c)).mp hu
  dsimp only at hL ha_le hb_gt
  let f : Fin n → Fin n := fun i =>
    if i = r then c
    else if cdist n r i ≤ cdist n r c then finShift n hn0 i (n - 1)
    else i
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hir : i = r <;> by_cases hjr : j = r
    · rw [hir, hjr]
    · exfalso
      dsimp only [f] at hij
      rw [if_pos hir, if_neg hjr] at hij
      have hcdj_pos : 0 < cdist n r j := by
        by_contra h0; exact hjr ((cdist_eq_zero_iff hn0 r j).mp (by omega)).symm
      split_ifs at hij with hjle
      · have hstep := cdist_succ_step hn0 r (finShift n hn0 j (n - 1))
        rw [finShift_pred_succ hn0 j, ← hij] at hstep
        have hlt := cdist_lt hn0 r c
        rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · rw [← hij] at hjle; exact hjle (le_refl _)
    · exfalso
      dsimp only [f] at hij
      rw [if_neg hir, if_pos hjr] at hij
      have hcdi_pos : 0 < cdist n r i := by
        by_contra h0; exact hir ((cdist_eq_zero_iff hn0 r i).mp (by omega)).symm
      split_ifs at hij with hile
      · have hstep := cdist_succ_step hn0 r (finShift n hn0 i (n - 1))
        rw [finShift_pred_succ hn0 i, hij] at hstep
        have hlt := cdist_lt hn0 r c
        rw [Nat.mod_eq_of_lt (by omega)] at hstep; omega
      · rw [hij] at hile; exact hile (le_refl _)
    · dsimp only [f] at hij
      rw [if_neg hir, if_neg hjr] at hij
      have hcdi_pos : 0 < cdist n r i := by
        by_contra h0; exact hir ((cdist_eq_zero_iff hn0 r i).mp (by omega)).symm
      have hcdj_pos : 0 < cdist n r j := by
        by_contra h0; exact hjr ((cdist_eq_zero_iff hn0 r j).mp (by omega)).symm
      split_ifs at hij with hile hjle
      · exact finShift_inj hn0 (n - 1) hij
      · exfalso
        have hstep := cdist_succ_step hn0 r (finShift n hn0 i (n - 1))
        rw [finShift_pred_succ hn0 i, hij] at hstep
        have hlt := cdist_lt hn0 r j
        have hlt2 := cdist_lt hn0 r i
        by_cases hjm : cdist n r j + 1 < n
        · rw [Nat.mod_eq_of_lt hjm] at hstep; omega
        · have : cdist n r j + 1 = n := by omega
          rw [this, Nat.mod_self] at hstep; omega
      · exfalso
        have hstep := cdist_succ_step hn0 r (finShift n hn0 j (n - 1))
        rw [finShift_pred_succ hn0 j, ← hij] at hstep
        have hlt := cdist_lt hn0 r i
        have hlt2 := cdist_lt hn0 r j
        by_cases him : cdist n r i + 1 < n
        · rw [Nat.mod_eq_of_lt him] at hstep; omega
        · have : cdist n r i + 1 = n := by omega
          rw [this, Nat.mod_self] at hstep; omega
      · exact hij
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨p, fun i => ?_⟩
  change (i, f i) ∈ _
  by_cases hir : i = r
  · subst hir; dsimp only [f]; rw [if_pos rfl]; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    dsimp only [f]; rw [if_neg hir]
    have hcdi_pos : 0 < cdist n r i := by
      by_contra h0; exact hir ((cdist_eq_zero_iff hn0 r i).mp (by omega)).symm
    split_ifs with hile
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩, ?_⟩
      · have hs := congrArg Fin.val (finShift_pred_succ hn0 i)
        dsimp only [finShift] at hs
        exact hs.symm
      · intro hprod
        obtain ⟨hiR, hiC⟩ := Finset.mem_product.mp hprod
        have hib := mem_R_ab_pred_C_ab hn0 a b i hiR hiC
        subst hib
        rcases hb_gt with rfl | hgt
        · exact hir rfl
        · omega
    · refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
      intro hprod
      obtain ⟨hiR, hiC⟩ := Finset.mem_product.mp hprod
      have hia := mem_R_ab_inter_C_ab hn0 a b i hiR hiC
      subst hia; omega

-- =========================================================================
-- PART 1: Adaptive lower bound (∀ m, identify m true → n / 2 + 2 ≤ m)
-- =========================================================================
private def bucket527 (m : ℕ) (i : Fin m) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun y : Fin m → Bool => (∀ j : Fin m, j.val < i.val → y j = false) ∧ y i = true

private lemma bucket527_disjoint {m : ℕ} {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) :
    Disjoint (bucket527 m i₁) (bucket527 m i₂) := by
  rw [Finset.disjoint_left]
  intro y h1 h2
  obtain ⟨hf1, ht1⟩ := (Finset.mem_filter.mp h1).2
  obtain ⟨hf2, ht2⟩ := (Finset.mem_filter.mp h2).2
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have := hf2 i₁ hlt; rw [ht1] at this; exact Bool.noConfusion this
  · have := hf1 i₂ hgt; rw [ht2] at this; exact Bool.noConfusion this

private lemma bucket527_card (m : ℕ) (i : Fin m) :
    (bucket527 m i).card = 2 ^ (m - 1 - i.val) := by
  have hbij : (bucket527 m i).card = (Finset.univ : Finset (Fin (m - 1 - i.val) → Bool)).card := by
    refine Finset.card_bij
      (fun y _ => fun k : Fin (m - 1 - i.val) => y ⟨i.val + 1 + k.val, by have := k.isLt; have := i.isLt; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun y1 hy1 y2 hy2 heq => by
        obtain ⟨hf1, ht1⟩ := (Finset.mem_filter.mp hy1).2
        obtain ⟨hf2, ht2⟩ := (Finset.mem_filter.mp hy2).2
        funext j
        rcases lt_trichotomy j.val i.val with hlt | hjeq | hgt
        · rw [hf1 j hlt, hf2 j hlt]
        · have : j = i := Fin.ext hjeq; subst this; rw [ht1, ht2]
        · let k : Fin (m - 1 - i.val) := ⟨j.val - i.val - 1, by have := j.isLt; omega⟩
          have hk := congrFun heq k
          have hfin : (⟨i.val + 1 + k.val, by have := k.isLt; have := i.isLt; omega⟩ : Fin m) = j :=
            Fin.ext (by dsimp only [k]; omega)
          rwa [hfin] at hk)
      (fun g _ => by
        let y : Fin m → Bool := fun j =>
          if h1 : j.val < i.val then false
          else if h2 : j.val = i.val then true
          else g ⟨j.val - i.val - 1, by have := j.isLt; omega⟩
        refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro j hj; dsimp only [y]; rw [dite_eq_left hj]
        · dsimp only [y]; rw [dite_eq_right (lt_irrefl _), dite_eq_left rfl]
        · funext k; dsimp only [y]
          rw [dite_eq_right (by omega), dite_eq_right (by omega)]
          congr 1; exact Fin.ext (by dsimp only; omega))
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma adaptive_lb_527 {n m : ℕ} (hn : 4 ≤ n)
    (hident : ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val (w.take i.val))) (Classical.propDecidable _)) →
          decode w = X) :
    n / 2 + 2 ≤ m := by
  have hn0 : 0 < n := by omega
  rcases hident with ⟨ask, decode, hprot⟩
  let recW : Finset (Fin n × Fin n) → ℕ → List Bool := fun X k =>
    Nat.rec [] (fun t pref => pref ++ [@decide (pm527 ((F527 n ∪ X) ∩ ask t pref)) (Classical.propDecidable _)]) k
  have hrec_len : ∀ X k, (recW X k).length = k := fun X k => by
    induction k with
    | zero => rfl
    | succ k ih => dsimp only [recW]; rw [List.length_append, ih]; rfl
  have hrec_take : ∀ X k t, t ≤ k → (recW X k).take t = recW X t := fun X k => by
    induction k with
    | zero => intro t ht; cases Nat.eq_zero_of_le_zero ht; rfl
    | succ k ih =>
      intro t ht
      by_cases htk : t ≤ k
      · dsimp only [recW]
        rw [List.take_append_of_le_length (by rw [hrec_len]; exact htk)]
        exact ih t htk
      · have hteq : t = k + 1 := by omega
        subst hteq
        rw [List.take_of_length_le (le_of_eq (hrec_len X (k + 1)))]
  have hrec_get : ∀ X k t, (ht : t < k) →
      (recW X k)[t]'(by rw [hrec_len]; exact ht) =
        @decide (pm527 ((F527 n ∪ X) ∩ ask t (recW X t))) (Classical.propDecidable _) := fun X k => by
    induction k with
    | zero => intro t ht; omega
    | succ k ih =>
      intro t ht
      by_cases htk : t < k
      · dsimp only [recW]
        rw [List.getElem_append_left (by rw [hrec_len]; exact htk)]
        exact ih t htk
      · have hteq : t = k := by omega
        subst hteq
        dsimp only [recW]
        rw [List.getElem_append_right (by rw [hrec_len])]
        simp
  let yOf : Finset (Fin n × Fin n) → Fin m → Bool := fun X i =>
    (recW X m)[i.val]'(by rw [hrec_len]; exact i.isLt)
  have hofFn : ∀ X, List.ofFn (yOf X) = recW X m := fun X => by
    apply List.ext_getElem (by rw [List.length_ofFn, hrec_len])
    intro i _ _; simp [yOf]
  have hyOf_valid : ∀ X (i : Fin m),
      yOf X i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val ((List.ofFn (yOf X)).take i.val))) (Classical.propDecidable _) :=
    fun X i => by
      rw [hofFn, hrec_take X m i.val (Nat.le_of_lt i.isLt)]
      exact hrec_get X m i.val i.isLt
  have hyOf_dec : ∀ X ⊆ S527 n, X.card ≤ 1 → decode (List.ofFn (yOf X)) = X := fun X hXS hXc =>
    hprot X hXS hXc (yOf X) (hyOf_valid X)
  let Q0 : Fin m → Finset (Fin n × Fin n) := fun i => ask i.val (recW ∅ i.val)
  have hex_rc : ∀ i : Fin m, ∃ rc : Finset (Fin n) × Finset (Fin n),
      rc.1.card + rc.2.card = n + 1 ∧
      (¬ pm527 (F527 n ∩ Q0 i) → Disjoint (F527 n ∩ Q0 i) (rc.1.product rc.2)) := fun i => by
    by_cases hpm : pm527 (F527 n ∩ Q0 i)
    · obtain ⟨R0, C0, hcard⟩ := trivial_rc hn0
      exact ⟨(R0, C0), hcard, fun hno => False.elim (hno hpm)⟩
    · obtain ⟨R0, C0, hcard, hD⟩ := hall_rc_of_not_pm hpm
      exact ⟨(R0, C0), hcard, fun _ => hD⟩
  choose rc hrc_card hrc_disj using hex_rc
  let R : Fin m → Finset (Fin n) := fun i => (rc i).1
  let C : Fin m → Finset (Fin n) := fun i => (rc i).2
  let avail : (Fin n × Fin n) → Finset (Fin m) := fun u =>
    @Finset.filter _ (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) (Classical.decPred _) Finset.univ
  have hHall : ∀ T ⊆ S527 n, T.card ≤ (T.biUnion avail).sum (fun i => 2 ^ (m - 1 - i.val)) := by
    intro T hTS
    let yFlip : (Fin n × Fin n) → Fin m → Bool := fun u i => xor (yOf {u} i) (yOf ∅ i)
    have hcard_le : T.card ≤ ((T.biUnion avail).biUnion (bucket527 m)).card := by
      refine Finset.card_le_card_of_injOn yFlip ?_ ?_
      · intro u huT
        have huS : u ∈ S527 n := hTS huT
        have hne_y : yOf {u} ≠ yOf ∅ := fun heq => by
          have h1 := hyOf_dec {u} (Finset.singleton_subset_iff.mpr huS) (by simp)
          have h0 := hyOf_dec ∅ (Finset.empty_subset _) (by simp)
          rw [heq] at h1
          exact Finset.singleton_ne_empty u (h1.symm.trans h0)
        let Diff := Finset.univ.filter fun i : Fin m => yOf {u} i ≠ yOf ∅ i
        have hDiff_ne : Diff.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          apply hne_y; funext i
          by_contra hne
          have hm : i ∈ Diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hempty] at hm; exact Finset.notMem_empty _ hm
        let i0 := Diff.min' hDiff_ne
        have hi0_ne : yOf {u} i0 ≠ yOf ∅ i0 := (Finset.mem_filter.mp (Finset.min'_mem Diff hDiff_ne)).2
        have hprev_eq : ∀ j : Fin m, j.val < i0.val → yOf {u} j = yOf ∅ j := fun j hj => by
          by_contra hne
          have hle := Finset.min'_le Diff j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          exact absurd hj (not_lt.mpr hle)
        have htake_eq : recW {u} i0.val = recW ∅ i0.val := by
          apply List.ext_getElem (by rw [hrec_len, hrec_len])
          intro j hj1 hj2
          have hjlt : j < i0.val := by rw [hrec_len] at hj1; exact hj1
          have hjm : j < m := lt_trans hjlt i0.isLt
          have h1 : (recW {u} i0.val)[j]'hj1 = yOf {u} ⟨j, hjm⟩ := by
            have hopt := congrArg (fun l : List Bool => l[j]?) (hrec_take {u} m i0.val (Nat.le_of_lt i0.isLt))
            rw [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem (by rw [hrec_len]; exact hjm),
              List.getElem?_eq_getElem hj1] at hopt
            exact Option.some.inj hopt.symm
          have h2 : (recW ∅ i0.val)[j]'hj2 = yOf ∅ ⟨j, hjm⟩ := by
            have hopt := congrArg (fun l : List Bool => l[j]?) (hrec_take ∅ m i0.val (Nat.le_of_lt i0.isLt))
            rw [List.getElem?_take_of_lt hjlt, List.getElem?_eq_getElem (by rw [hrec_len]; exact hjm),
              List.getElem?_eq_getElem hj2] at hopt
            exact Option.some.inj hopt.symm
          rw [h1, h2]; exact hprev_eq ⟨j, hjm⟩ hjlt
        have hi0_avail : i0 ∈ avail u := by
          have hvalU := hyOf_valid {u} i0
          have hval0 := hyOf_valid ∅ i0
          rw [hofFn, hrec_take {u} m i0.val (Nat.le_of_lt i0.isLt), htake_eq] at hvalU
          rw [hofFn, hrec_take ∅ m i0.val (Nat.le_of_lt i0.isLt), Finset.union_empty] at hval0
          have hnot0 : ¬ pm527 (F527 n ∩ Q0 i0) := by
            intro h0
            have h1 : pm527 ((F527 n ∪ {u}) ∩ Q0 i0) := by
              rcases h0 with ⟨p, hp⟩
              exact ⟨p, fun j => Finset.mem_inter.mpr
                ⟨Finset.mem_union_left _ (Finset.mem_inter.mp (hp j)).1, (Finset.mem_inter.mp (hp j)).2⟩⟩
            apply hi0_ne
            rw [hvalU, hval0, @decide_eq_true _ (Classical.propDecidable _) h1,
              @decide_eq_true _ (Classical.propDecidable _) h0]
          have hpmU : pm527 ((F527 n ∪ {u}) ∩ Q0 i0) := by
            by_contra hno
            apply hi0_ne
            rw [hvalU, hval0, @decide_eq_false _ (Classical.propDecidable _) hno,
              @decide_eq_false _ (Classical.propDecidable _) hnot0]
          have hD := hrc_disj i0 hnot0
          letI : DecidablePred (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) := Classical.decPred _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hpmU with ⟨p, hp⟩
          refine ⟨p, fun j => ?_⟩
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (hp j)
          rcases Finset.mem_union.mp h1 with hF | hU
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨hF, Finset.disjoint_left.mp hD (Finset.mem_inter.mpr ⟨hF, h2⟩)⟩)
          · rw [Finset.mem_singleton.mp hU]; exact Finset.mem_insert_self _ _
        have hmem_b : yFlip u ∈ bucket527 m i0 := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro j hj; dsimp only [yFlip]; rw [hprev_eq j hj, Bool.xor_self]
          · dsimp only [yFlip]; cases h1 : yOf {u} i0 <;> cases h2 : yOf ∅ i0 <;> simp_all
        exact Finset.mem_biUnion.mpr ⟨i0, Finset.mem_biUnion.mpr ⟨u, huT, hi0_avail⟩, hmem_b⟩
      · intro u1 hu1 u2 hu2 heq
        have hu1S := hTS hu1; have hu2S := hTS hu2
        have hy_eq : yOf {u1} = yOf {u2} := by
          funext i
          have hi := congrFun heq i
          dsimp only [yFlip] at hi
          cases h1 : yOf {u1} i <;> cases h2 : yOf {u2} i <;> cases h0 : yOf ∅ i <;> simp_all
        have h1 := hyOf_dec {u1} (Finset.singleton_subset_iff.mpr hu1S) (by simp)
        have h2 := hyOf_dec {u2} (Finset.singleton_subset_iff.mpr hu2S) (by simp)
        rw [hy_eq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
    calc T.card ≤ ((T.biUnion avail).biUnion (bucket527 m)).card := hcard_le
      _ ≤ (T.biUnion avail).sum (fun i => (bucket527 m i).card) := Finset.card_biUnion_le
      _ = (T.biUnion avail).sum (fun i => 2 ^ (m - 1 - i.val)) :=
          Finset.sum_congr rfl fun i _ => bucket527_card m i
  -- Now apply hHall to T0 = TA ∪ TB minus chords covered by the first m - 2 queries!
  let T0 := TA n hn0 ∪ TB n hn0
  have hT0_sub : T0 ⊆ S527 n := Finset.union_subset (TA_subset_S hn) (TB_subset_S hn)
  have hT0_card : T0.card = 2 * n := by
    rw [Finset.card_union_of_disjoint (disjoint_TA_TB hn), TA_card hn0, TB_card hn0]; omega
  by_contra hlt
  have hm_le : m ≤ n / 2 + 1 := by omega
  by_cases hm2 : m < 2
  · have hle := hHall T0 hT0_sub
    have hsum_le : (T0.biUnion avail).sum (fun i => 2 ^ (m - 1 - i.val)) ≤ 1 := by
      rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
      · have : (T0.biUnion avail) = ∅ := Finset.eq_empty_of_isEmpty _
        rw [this]; simp
      · calc (T0.biUnion avail).sum (fun i => 2 ^ (1 - 1 - i.val))
            ≤ (Finset.univ : Finset (Fin 1)).sum (fun i => 2 ^ (1 - 1 - i.val)) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = 1 := by simp
    omega
  · -- m >= 2: let T = T0 \ biUnion_{i < m - 2} cov(i)!
    let Early : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < m - 2
    let Cov : Fin m → Finset (Fin n × Fin n) := fun i => T0.filter fun u => i ∈ avail u
    let T := T0 \ Early.biUnion Cov
    have hCov_le : ∀ i : Fin m, (Cov i).card ≤ 4 := fun i => by
      have hsame : Cov i = @Finset.filter _ (fun u => pm527 (insert u (F527 n \ (R i).product (C i))))
          (Classical.decPred _) T0 := by
        ext u
        letI : DecidablePred (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) := Classical.decPred _
        letI : DecidablePred (fun v : Fin n × Fin n => pm527 (insert v (F527 n \ (R i).product (C i)))) := Classical.decPred _
        simp only [Cov, avail, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsame]
      exact rc_enabled_T0_le_four hn (R i) (C i) (hrc_card i)
    have hEarly_card : Early.card = m - 2 := by
      have hbij : Early.card = (Finset.range (m - 2)).card := by
        refine Finset.card_bij (fun i _ => i.val)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    have hUnion_le : (Early.biUnion Cov).card ≤ 4 * (m - 2) := by
      calc (Early.biUnion Cov).card ≤ Early.sum (fun i => (Cov i).card) := Finset.card_biUnion_le
        _ ≤ Early.sum (fun _ => 4) := Finset.sum_le_sum fun i _ => hCov_le i
        _ = 4 * (m - 2) := by rw [Finset.sum_const, smul_eq_mul, hEarly_card]; ring
    have hT_ge : 4 ≤ T.card := by
      have hsub_u : Early.biUnion Cov ⊆ T0 := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨_, _, hmem⟩
        exact (Finset.mem_filter.mp hmem).1
      rw [Finset.card_sdiff_of_subset hsub_u, hT0_card]
      omega
    have hLate_sub : T.biUnion avail ⊆ ({⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) := by
      intro i hi
      rcases Finset.mem_biUnion.mp hi with ⟨u, huT, hiav⟩
      obtain ⟨huT0, huNot⟩ := Finset.mem_sdiff.mp huT
      have hnotEarly : ¬ i.val < m - 2 := fun hlt =>
        huNot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
          Finset.mem_filter.mpr ⟨huT0, hiav⟩⟩)
      have hilt := i.isLt
      by_cases h1 : i.val = m - 2
      · have hi_eq : i = ⟨m - 2, by omega⟩ := Fin.ext h1
        rw [hi_eq]; exact Finset.mem_insert_self _ _
      · have h2 : i.val = m - 1 := by omega
        exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h2))
    have hSum_le : (T.biUnion avail).sum (fun i => 2 ^ (m - 1 - i.val)) ≤ 3 := by
      calc (T.biUnion avail).sum (fun i => 2 ^ (m - 1 - i.val))
          ≤ ({⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)).sum (fun i => 2 ^ (m - 1 - i.val)) :=
            Finset.sum_le_sum_of_subset hLate_sub
        _ = 2 ^ (m - 1 - (m - 2)) + 2 ^ (m - 1 - (m - 1)) := by
            rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)]
        _ = 3 := by
            have e1 : m - 1 - (m - 2) = 1 := by omega
            have e2 : m - 1 - (m - 1) = 0 := by omega
            rw [e1, e2]; norm_num
    have hle := hHall T (Finset.Subset.trans Finset.sdiff_subset hT0_sub)
    omega

-- =========================================================================
-- PART 4: Non-adaptive lower bound (∀ m, identify m false → 4 * n ≤ 5 * m)
-- =========================================================================
private lemma nonadapt_lb_527 {n m : ℕ} (hn : 4 ≤ n)
    (hident : ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val [])) (Classical.propDecidable _)) →
          decode w = X) :
    4 * n ≤ 5 * m := by
  have hn0 : 0 < n := by omega
  rcases hident with ⟨ask, decode, hprot⟩
  let y0 : Fin m → Bool := fun i => @decide (pm527 (F527 n ∩ ask i.val [])) (Classical.propDecidable _)
  have hy0_dec : decode (List.ofFn y0) = ∅ :=
    hprot ∅ (Finset.empty_subset _) (by simp) y0 (fun i => by rw [Finset.union_empty])
  have hex_rc : ∀ i : Fin m, ∃ rc : Finset (Fin n) × Finset (Fin n),
      rc.1.card + rc.2.card = n + 1 ∧
      (¬ pm527 (F527 n ∩ ask i.val []) → Disjoint (F527 n ∩ ask i.val []) (rc.1.product rc.2)) := fun i => by
    by_cases hpm : pm527 (F527 n ∩ ask i.val [])
    · obtain ⟨R0, C0, hcard⟩ := trivial_rc hn0
      exact ⟨(R0, C0), hcard, fun hno => False.elim (hno hpm)⟩
    · obtain ⟨R0, C0, hcard, hD⟩ := hall_rc_of_not_pm hpm
      exact ⟨(R0, C0), hcard, fun _ => hD⟩
  choose rc hrc_card hrc_disj using hex_rc
  let R : Fin m → Finset (Fin n) := fun i => (rc i).1
  let C : Fin m → Finset (Fin n) := fun i => (rc i).2
  let avail : (Fin n × Fin n) → Finset (Fin m) := fun u =>
    @Finset.filter _ (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) (Classical.decPred _) Finset.univ
  let yU : (Fin n × Fin n) → Fin m → Bool := fun u i =>
    @decide (pm527 ((F527 n ∪ {u}) ∩ ask i.val [])) (Classical.propDecidable _)
  let diffU : (Fin n × Fin n) → Finset (Fin m) := fun u =>
    Finset.univ.filter fun i : Fin m => yU u i ≠ y0 i
  let T0 := TA n hn0 ∪ TB n hn0
  have hT0_sub : T0 ⊆ S527 n := Finset.union_subset (TA_subset_S hn) (TB_subset_S hn)
  have hT0_card : T0.card = 2 * n := by
    rw [Finset.card_union_of_disjoint (disjoint_TA_TB hn), TA_card hn0, TB_card hn0]; omega
  have hdiff_ne : ∀ u ∈ T0, diffU u ≠ ∅ := fun u hu => by
    have huS := hT0_sub hu
    have hyU_dec : decode (List.ofFn (yU u)) = {u} :=
      hprot {u} (Finset.singleton_subset_iff.mpr huS) (by simp) (yU u) (fun _ => rfl)
    intro hempty
    have heq : yU u = y0 := by
      funext i; by_contra hne
      have hm : i ∈ diffU u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hempty] at hm; exact Finset.notMem_empty _ hm
    rw [heq, hy0_dec] at hyU_dec
    exact Finset.singleton_ne_empty u hyU_dec.symm
  have hdiff_sub : ∀ u ∈ T0, diffU u ⊆ avail u := fun u _ i hi => by
    have hne := (Finset.mem_filter.mp hi).2
    have hnot0 : ¬ pm527 (F527 n ∩ ask i.val []) := by
      intro h0
      have h1 : pm527 ((F527 n ∪ {u}) ∩ ask i.val []) := by
        rcases h0 with ⟨p, hp⟩
        exact ⟨p, fun j => Finset.mem_inter.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_inter.mp (hp j)).1, (Finset.mem_inter.mp (hp j)).2⟩⟩
      apply hne
      dsimp only [yU, y0]
      rw [@decide_eq_true _ (Classical.propDecidable _) h1, @decide_eq_true _ (Classical.propDecidable _) h0]
    have hpmU : pm527 ((F527 n ∪ {u}) ∩ ask i.val []) := by
      by_contra hno
      apply hne
      dsimp only [yU, y0]
      rw [@decide_eq_false _ (Classical.propDecidable _) hno, @decide_eq_false _ (Classical.propDecidable _) hnot0]
    have hD := hrc_disj i hnot0
    letI : DecidablePred (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) := Classical.decPred _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hpmU with ⟨p, hp⟩
    refine ⟨p, fun j => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (hp j)
    rcases Finset.mem_union.mp h1 with hF | hU
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨hF, Finset.disjoint_left.mp hD (Finset.mem_inter.mpr ⟨hF, h2⟩)⟩)
    · rw [Finset.mem_singleton.mp hU]; exact Finset.mem_insert_self _ _
  have hdiff_inj : Set.InjOn diffU (T0 : Set (Fin n × Fin n)) := by
    intro u1 hu1 u2 hu2 heq
    have hy_eq : yU u1 = yU u2 := by
      funext i
      have hiff : yU u1 i ≠ y0 i ↔ yU u2 i ≠ y0 i := by
        have := Finset.ext_iff.mp heq i
        simpa only [diffU, Finset.mem_filter, Finset.mem_univ, true_and] using this
      cases h1 : yU u1 i <;> cases h2 : yU u2 i <;> cases h0 : y0 i <;> simp_all
    have h1 := hprot {u1} (Finset.singleton_subset_iff.mpr (hT0_sub hu1)) (by simp) (yU u1) (fun _ => rfl)
    have h2 := hprot {u2} (Finset.singleton_subset_iff.mpr (hT0_sub hu2)) (by simp) (yU u2) (fun _ => rfl)
    rw [hy_eq] at h1
    exact Finset.singleton_injective (h1.symm.trans h2)
  -- Partition T0 into T1 (card = 1) and T2 (card >= 2)!
  let T1 := T0.filter fun u => (diffU u).card = 1
  let T2 := T0.filter fun u => (diffU u).card ≠ 1
  have hT1_le : T1.card ≤ m := by
    have hsub : T1.image diffU ⊆ Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m))) := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨u, hu1, rfl⟩
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hu1).2
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
    have hinj1 : Set.InjOn diffU (T1 : Set (Fin n × Fin n)) := fun a ha b hb h =>
      hdiff_inj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h
    calc T1.card = (T1.image diffU).card := (Finset.card_image_of_injOn hinj1).symm
      _ ≤ (Finset.univ.image (fun i : Fin m => ({i} : Finset (Fin m)))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by rw [Finset.card_univ, Fintype.card_fin]
  have hpart : T1.card + T2.card = T0.card := Finset.card_filter_add_card_filter_not _
  have hsum_ge : 4 * n - m ≤ T0.sum (fun u => (diffU u).card) := by
    have hsplit : T0.sum (fun u => (diffU u).card) =
        T1.sum (fun u => (diffU u).card) + T2.sum (fun u => (diffU u).card) :=
      (Finset.sum_filter_add_sum_filter_not T0 (fun u => (diffU u).card = 1) (fun u => (diffU u).card)).symm
    have h1 : T1.sum (fun u => (diffU u).card) = T1.card := by
      calc T1.sum (fun u => (diffU u).card) = T1.sum (fun _ => 1) :=
            Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
        _ = T1.card := by simp
    have h2 : 2 * T2.card ≤ T2.sum (fun u => (diffU u).card) := by
      calc 2 * T2.card = T2.sum (fun _ => 2) := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ T2.sum (fun u => (diffU u).card) := Finset.sum_le_sum fun u hu => by
            obtain ⟨huT0, hne1⟩ := Finset.mem_filter.mp hu
            have hne0 : (diffU u).card ≠ 0 := fun h0 => hdiff_ne u huT0 (Finset.card_eq_zero.mp h0)
            omega
    omega
  have hsum_le : T0.sum (fun u => (diffU u).card) ≤ 4 * m := by
    calc T0.sum (fun u => (diffU u).card)
        ≤ T0.sum (fun u => (avail u).card) :=
          Finset.sum_le_sum fun u hu => Finset.card_le_card (hdiff_sub u hu)
      _ = T0.sum (fun u => (Finset.univ : Finset (Fin m)).sum (fun i => if i ∈ avail u then 1 else 0)) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext i; simp
      _ = (Finset.univ : Finset (Fin m)).sum (fun i => T0.sum (fun u => if i ∈ avail u then 1 else 0)) :=
          Finset.sum_comm
      _ = (Finset.univ : Finset (Fin m)).sum (fun i => (T0.filter fun u => i ∈ avail u).card) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_boole, Nat.cast_id]
      _ ≤ (Finset.univ : Finset (Fin m)).sum (fun _ => 4) := Finset.sum_le_sum fun i _ => by
          have hsame : (T0.filter fun u => i ∈ avail u) =
              @Finset.filter _ (fun u => pm527 (insert u (F527 n \ (R i).product (C i)))) (Classical.decPred _) T0 := by
            ext u
            letI : DecidablePred (fun i : Fin m => pm527 (insert u (F527 n \ (R i).product (C i)))) := Classical.decPred _
            letI : DecidablePred (fun v : Fin n × Fin n => pm527 (insert v (F527 n \ (R i).product (C i)))) := Classical.decPred _
            simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsame]
          exact rc_enabled_T0_le_four hn (R i) (C i) (hrc_card i)
      _ = 4 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  omega

-- =========================================================================
-- PART 3: Non-adaptive upper bound (identify n false) for all 4 <= n
-- =========================================================================
private lemma nonadapt_of_code {n m : ℕ}
    (R C : Fin m → Finset (Fin n)) (hRC : ∀ i, (R i).card + (C i).card = n + 1)
    (code : (Fin n × Fin n) → Finset (Fin m))
    (hcode_ne : ∀ u ∈ S527 n, code u ≠ ∅)
    (hcode_sub : ∀ u ∈ S527 n, ∀ i ∈ code u, pm527 (insert u (F527 n \ (R i).product (C i))))
    (hcode_inj : Set.InjOn code (S527 n : Set (Fin n × Fin n))) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val [])) (Classical.propDecidable _)) →
          decode w = X := by
  have hDisjFS : Disjoint (F527 n) (S527 n) := by
    rw [S527]; exact disjoint_sdiff_self_right
  let ask : ℕ → List Bool → Finset (Fin n × Fin n) := fun k _ =>
    if hk : k < m then
      (F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪ (S527 n |>.filter fun u => ⟨k, hk⟩ ∈ code u)
    else ∅
  let decode : List Bool → Finset (Fin n × Fin n) := fun w =>
    if h : ∃ u ∈ S527 n, List.ofFn (fun i : Fin m => decide (i ∈ code u)) = w then {h.choose} else ∅
  refine ⟨ask, decode, ?_⟩
  intro X hXS hXcard y
  dsimp only
  intro hy
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hXcard with h0 | h1
  · have hXempty : X = ∅ := Finset.card_eq_zero.mp h0
    subst hXempty
    have hy_false : ∀ i : Fin m, y i = false := fun i => by
      rw [hy i, Finset.union_empty]
      apply @decide_eq_false _ (Classical.propDecidable _)
      have hask : ask i.val [] = (F527 n \ (R i).product (C i)) ∪ (S527 n |>.filter fun u => i ∈ code u) := by
        dsimp only [ask]; rw [dite_eq_left i.isLt]
      rw [hask]
      have heq : F527 n ∩ ((F527 n \ (R i).product (C i)) ∪ (S527 n |>.filter fun u => i ∈ code u)) =
          F527 n \ (R i).product (C i) := by
        ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
        constructor
        · rintro ⟨hF, ⟨_, hnotRC⟩ | ⟨hS, _⟩⟩
          · exact ⟨hF, hnotRC⟩
          · exact False.elim (Finset.disjoint_left.mp hDisjFS hF hS)
        · rintro ⟨hF, hnotRC⟩; exact ⟨hF, Or.inl ⟨hF, hnotRC⟩⟩
      rw [heq]; exact not_pm_of_rc (hRC i)
    dsimp only [decode]
    rw [dite_eq_right]
    rintro ⟨u, huS, huEq⟩
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (hcode_ne u huS)
    have hget : (List.ofFn (fun i : Fin m => decide (i ∈ code u)))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) =
        (List.ofFn y)[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by congr 1
    simp only [List.getElem_ofFn, Fin.eta, decide_eq_true hi, hy_false i] at hget
    exact Bool.noConfusion hget
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have huS : u ∈ S527 n := hXS (Finset.mem_singleton_self u)
    have hy_eq : y = fun i : Fin m => decide (i ∈ code u) := by
      funext i
      rw [hy i]
      have hask : ask i.val [] = (F527 n \ (R i).product (C i)) ∪ (S527 n |>.filter fun v => i ∈ code v) := by
        dsimp only [ask]; rw [dite_eq_left i.isLt]
      by_cases hic : i ∈ code u
      · rw [decide_eq_true hic]
        apply @decide_eq_true _ (Classical.propDecidable _)
        rw [hask]
        have hsub : insert u (F527 n \ (R i).product (C i)) ⊆
            (F527 n ∪ {u}) ∩ ((F527 n \ (R i).product (C i)) ∪ (S527 n |>.filter fun v => i ∈ code v)) := by
          intro e he
          rcases Finset.mem_insert.mp he with rfl | hFs
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
              Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, hic⟩)⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hFs).1,
              Finset.mem_union_left _ hFs⟩
        rcases hcode_sub u huS i hic with ⟨p, hp⟩
        exact ⟨p, fun j => hsub (hp j)⟩
      · rw [decide_eq_false hic]
        apply @decide_eq_false _ (Classical.propDecidable _)
        rw [hask]
        have hsub : (F527 n ∪ {u}) ∩ ((F527 n \ (R i).product (C i)) ∪ (S527 n |>.filter fun v => i ∈ code v)) ⊆
            F527 n \ (R i).product (C i) := by
          intro e he
          obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
          rcases Finset.mem_union.mp h1 with hF | hU
          · rcases Finset.mem_union.mp h2 with hFs | hSf
            · exact hFs
            · exact False.elim (Finset.disjoint_left.mp hDisjFS hF (Finset.mem_filter.mp hSf).1)
          · rw [Finset.mem_singleton.mp hU] at h2
            rcases Finset.mem_union.mp h2 with hFs | hSf
            · exact False.elim (Finset.disjoint_left.mp hDisjFS (Finset.mem_sdiff.mp hFs).1 huS)
            · exact False.elim (hic (Finset.mem_filter.mp hSf).2)
        rintro ⟨p, hp⟩
        exact not_pm_of_rc (hRC i) ⟨p, fun j => hsub (hp j)⟩
    have hex : ∃ v ∈ S527 n, List.ofFn (fun i : Fin m => decide (i ∈ code v)) = List.ofFn y :=
      ⟨u, huS, by rw [hy_eq]⟩
    dsimp only [decode]; rw [dite_eq_left hex]
    obtain ⟨hvS, hvEq⟩ := hex.choose_spec
    have hch : List.ofFn (fun i : Fin m => decide (i ∈ code hex.choose)) =
        List.ofFn (fun i : Fin m => decide (i ∈ code u)) :=
      hvEq.trans (congrArg List.ofFn hy_eq)
    have hcode_eq : code hex.choose = code u := by
      ext i
      have hget : (List.ofFn (fun j : Fin m => decide (j ∈ code hex.choose)))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) =
          (List.ofFn (fun j : Fin m => decide (j ∈ code u)))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by
        congr 1
      simp only [List.getElem_ofFn, Fin.eta] at hget
      exact ⟨fun h => of_decide_eq_true (hget.symm.trans (decide_eq_true h)),
             fun h => of_decide_eq_true (hget.trans (decide_eq_true h))⟩
    exact congrArg (fun x : Fin n × Fin n => ({x} : Finset (Fin n × Fin n))) (hcode_inj hvS huS hcode_eq)

private lemma nonadapt_ub_527 {n : ℕ} (hn : 4 ≤ n) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin n → Bool,
        let w := List.ofFn y
        (∀ i : Fin n, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val [])) (Classical.propDecidable _)) →
          decode w = X := by
  have hn0 : 0 < n := by omega
  let d := n / 2 + 1
  let q := n - d
  have hqd : q + d = n := by dsimp only [d, q]; omega
  have hq_lt : 2 * q < n := by dsimp only [d, q]; omega
  have hq_pos : 1 ≤ q := by dsimp only [d, q]; omega
  let R : Fin n → Finset (Fin n) := fun k => R_ab n k (finShift n hn0 k d)
  let C : Fin n → Finset (Fin n) := fun k => C_ab n k (finShift n hn0 k d)
  let code : (Fin n × Fin n) → Finset (Fin n) := fun u =>
    let L := cdist n u.1 u.2
    if L ≤ q then {u.1, u.2}
    else if L = n - 2 then {finShift n hn0 u.1 q}
    else
      let lo := L + 1 - d
      {finShift n hn0 u.1 lo, finShift n hn0 u.1 (lo + 1), finShift n hn0 u.1 q}
  have hen_shift : ∀ u ∈ S527 n, ∀ x : ℕ, (cdist n u.1 u.2 + 1 - d) ≤ x → x ≤ min (cdist n u.1 u.2) q →
      enAB n (finShift n hn0 u.1 x) (finShift n hn0 (finShift n hn0 u.1 x) d) u := by
    intro u hu x hxlo hxhi
    have hL := (mem_S527_iff hn u).mp hu
    dsimp only [enAB]
    rw [cdist_finShift hn0 u.1 x (by omega), finShift_add hn0 u.1 x d]
    refine ⟨by omega, ?_⟩
    by_cases hwrap : x + d = n
    · left; apply Fin.ext; dsimp only [finShift]; rw [hwrap, Nat.add_mod_right, Nat.mod_eq_of_lt u.1.isLt]
    · right
      rw [cdist_finShift hn0 u.1 (x + d) (by omega)]
      omega
  have hcode_card_1 : ∀ u ∈ S527 n, cdist n u.1 u.2 = n - 2 → ¬ cdist n u.1 u.2 ≤ q →
      (code u).card = 1 := fun u _ hL hnot => by
    dsimp only [code]; rw [if_neg hnot, if_pos hL, Finset.card_singleton]
  have hcode_card_2 : ∀ u ∈ S527 n, cdist n u.1 u.2 ≤ q → (code u).card = 2 := fun u hu hLq => by
    have hL := (mem_S527_iff hn u).mp hu
    dsimp only [code]; rw [if_pos hLq]
    exact Finset.card_pair (fun h => by rw [h, cdist_self hn0] at hL; omega)
  have hcode_card_3 : ∀ u ∈ S527 n, ¬ cdist n u.1 u.2 ≤ q → cdist n u.1 u.2 ≠ n - 2 →
      (code u).card = 3 := fun u hu hnotq hne2 => by
    have hL := (mem_S527_iff hn u).mp hu
    dsimp only [code]; rw [if_neg hnotq, if_neg hne2]
    let lo := cdist n u.1 u.2 + 1 - d
    have hlo_le : lo + 2 ≤ q := by dsimp only [lo, d, q]; omega
    have h12 : finShift n hn0 u.1 lo ≠ finShift n hn0 u.1 (lo + 1) := fun h => by
      have h1 := cdist_finShift hn0 u.1 lo (by omega)
      have h2 := cdist_finShift hn0 u.1 (lo + 1) (by omega)
      rw [h] at h1; omega
    have h13 : finShift n hn0 u.1 lo ≠ finShift n hn0 u.1 q := fun h => by
      have h1 := cdist_finShift hn0 u.1 lo (by omega)
      have h2 := cdist_finShift hn0 u.1 q (by omega)
      rw [h] at h1; omega
    have h23 : finShift n hn0 u.1 (lo + 1) ≠ finShift n hn0 u.1 q := fun h => by
      have h1 := cdist_finShift hn0 u.1 (lo + 1) (by omega)
      have h2 := cdist_finShift hn0 u.1 q (by omega)
      rw [h] at h1; omega
    dsimp only [lo] at h12 h13 h23
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  refine nonadapt_of_code R C (fun k => card_R_ab_add_C_ab hn0 k _) code ?_ ?_ ?_
  · -- Nonempty
    intro u hu
    by_cases h1 : cdist n u.1 u.2 ≤ q
    · exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by rw [hcode_card_2 u hu h1]; omega))
    · by_cases h2 : cdist n u.1 u.2 = n - 2
      · exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by rw [hcode_card_1 u hu h2 h1]; omega))
      · exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by rw [hcode_card_3 u hu h1 h2]; omega))
  · -- Every k ∈ code u enables u
    intro u hu k hk
    have hL := (mem_S527_iff hn u).mp hu
    dsimp only [code] at hk
    split_ifs at hk with h1 h2
    · rcases Finset.mem_insert.mp hk with rfl | hk2
      · have := hen_shift u hu 0 (by omega) (by omega)
        rw [finShift_zero hn0] at this
        exact pm_insert_of_enAB hn hu this
      · rw [Finset.mem_singleton.mp hk2]
        have := hen_shift u hu (cdist n u.1 u.2) (by omega) (by omega)
        rw [finShift_cdist hn0] at this
        exact pm_insert_of_enAB hn hu this
    · rw [Finset.mem_singleton.mp hk]
      exact pm_insert_of_enAB hn hu (hen_shift u hu q (by omega) (by omega))
    · let lo := cdist n u.1 u.2 + 1 - d
      have hlo_le : lo + 2 ≤ q := by dsimp only [lo, d, q]; omega
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · exact pm_insert_of_enAB hn hu (hen_shift u hu lo (by omega) (by omega))
      · rcases Finset.mem_insert.mp hk2 with rfl | hk3
        · exact pm_insert_of_enAB hn hu (hen_shift u hu (lo + 1) (by omega) (by omega))
        · rw [Finset.mem_singleton.mp hk3]
          exact pm_insert_of_enAB hn hu (hen_shift u hu q (by omega) (by omega))
  · -- Injectivity of code on S527 n!
    intro u1 hu1 u2 hu2 heq
    have hL1 := (mem_S527_iff hn u1).mp hu1
    have hL2 := (mem_S527_iff hn u2).mp hu2
    have hcard_eq : (code u1).card = (code u2).card := congrArg Finset.card heq
    by_cases h1a : cdist n u1.1 u1.2 ≤ q <;> by_cases h2a : cdist n u2.1 u2.2 ≤ q
    · -- Both size 2: {r1, c1} = {r2, c2} with cdist <= q < n/2!
      dsimp only [code] at heq; rw [if_pos h1a, if_pos h2a] at heq
      have hr1 : u1.1 ∈ ({u2.1, u2.2} : Finset (Fin n)) := by rw [← heq]; exact Finset.mem_insert_self _ _
      have hc1 : u1.2 ∈ ({u2.1, u2.2} : Finset (Fin n)) := by rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hr1 with h11 | h12
      · rcases Finset.mem_insert.mp hc1 with h21 | h22
        · exfalso; rw [h11, h21, cdist_self hn0] at hL1; omega
        · exact Prod.ext h11 (Finset.mem_singleton.mp h22)
      · exfalso
        have h12' : u1.1 = u2.2 := Finset.mem_singleton.mp h12
        rcases Finset.mem_insert.mp hc1 with h21 | h22
        · have hne : u2.1 ≠ u2.2 := fun h => by rw [h, cdist_self hn0] at hL2; omega
          have hsym := cdist_symm_add hn0 u2.1 u2.2 hne
          rw [h12', h21] at h1a; omega
        · rw [h12', Finset.mem_singleton.mp h22, cdist_self hn0] at hL1; omega
    · exfalso
      rw [hcode_card_2 u1 hu1 h1a] at hcard_eq
      by_cases h2b : cdist n u2.1 u2.2 = n - 2
      · rw [hcode_card_1 u2 hu2 h2b h2a] at hcard_eq; omega
      · rw [hcode_card_3 u2 hu2 h2a h2b] at hcard_eq; omega
    · exfalso
      rw [hcode_card_2 u2 hu2 h2a] at hcard_eq
      by_cases h1b : cdist n u1.1 u1.2 = n - 2
      · rw [hcode_card_1 u1 hu1 h1b h1a] at hcard_eq; omega
      · rw [hcode_card_3 u1 hu1 h1a h1b] at hcard_eq; omega
    · by_cases h1b : cdist n u1.1 u1.2 = n - 2 <;> by_cases h2b : cdist n u2.1 u2.2 = n - 2
      · -- Both size 1!
        dsimp only [code] at heq
        rw [if_neg h1a, if_pos h1b, if_neg h2a, if_pos h2b] at heq
        have hr : u1.1 = u2.1 := finShift_inj hn0 q (Finset.singleton_injective heq)
        have hc : u1.2 = u2.2 := by
          rw [← finShift_cdist hn0 u1.1 u1.2, h1b, ← finShift_cdist hn0 u2.1 u2.2, h2b, hr]
        exact Prod.ext hr hc
      · exfalso
        rw [hcode_card_1 u1 hu1 h1b h1a, hcode_card_3 u2 hu2 h2a h2b] at hcard_eq; omega
      · exfalso
        rw [hcode_card_3 u1 hu1 h1a h1b, hcode_card_1 u2 hu2 h2b h2a] at hcard_eq; omega
      · -- Both size 3: {x, x+1, y}! Recover unique x via ∀ z ∈ code, cdist x z <= q!
        let lo1 := cdist n u1.1 u1.2 + 1 - d
        let lo2 := cdist n u2.1 u2.2 + 1 - d
        have hlo1 : lo1 + 2 ≤ q := by dsimp only [lo1, d, q]; omega
        have hlo2 : lo2 + 2 ≤ q := by dsimp only [lo2, d, q]; omega
        let x1 := finShift n hn0 u1.1 lo1; let y1 := finShift n hn0 u1.1 q
        let x2 := finShift n hn0 u2.1 lo2; let y2 := finShift n hn0 u2.1 q
        have hcode1 : code u1 = {x1, finShift n hn0 x1 1, y1} := by
          dsimp only [code, x1, y1, lo1]; rw [if_neg h1a, if_neg h1b, finShift_add hn0 u1.1]
        have hcode2 : code u2 = {x2, finShift n hn0 x2 1, y2} := by
          dsimp only [code, x2, y2, lo2]; rw [if_neg h2a, if_neg h2b, finShift_add hn0 u2.1]
        have hcd_all : ∀ (u : Fin n × Fin n) (lo : ℕ), lo + 2 ≤ q →
            ∀ z ∈ ({finShift n hn0 u.1 lo, finShift n hn0 (finShift n hn0 u.1 lo) 1, finShift n hn0 u.1 q} : Finset (Fin n)),
              cdist n (finShift n hn0 u.1 lo) z ≤ q := by
          intro u lo hlo z hz
          rcases Finset.mem_insert.mp hz with rfl | hz2
          · rw [cdist_self hn0]; omega
          · rcases Finset.mem_insert.mp hz2 with rfl | hz3
            · rw [cdist_finShift hn0 _ 1 (by omega)]; omega
            · rw [Finset.mem_singleton.mp hz3]
              have hsh : finShift n hn0 u.1 q = finShift n hn0 (finShift n hn0 u.1 lo) (q - lo) := by
                rw [finShift_add hn0 u.1]; congr 1; omega
              rw [hsh, cdist_finShift hn0 _ (q - lo) (by omega)]; omega
        have hx1_in : x1 ∈ code u2 := by rw [← heq, hcode1]; exact Finset.mem_insert_self _ _
        have hx2_in : x2 ∈ code u1 := by rw [heq, hcode2]; exact Finset.mem_insert_self _ _
        have h12 : cdist n x1 x2 ≤ q := hcd_all u1 lo1 hlo1 x2 (by rwa [← hcode1])
        have h21 : cdist n x2 x1 ≤ q := hcd_all u2 lo2 hlo2 x1 (by rwa [← hcode2])
        have hx_eq : x1 = x2 := by
          by_contra hne
          have hsym := cdist_symm_add hn0 x1 x2 hne
          omega
        -- Now y1 is the unique z ∈ code u1 with cdist x1 z >= 2!
        have hcd_xy : ∀ (u : Fin n × Fin n) (lo : ℕ), lo + 2 ≤ q →
            cdist n (finShift n hn0 u.1 lo) (finShift n hn0 u.1 q) = q - lo := fun u lo hlo => by
          have hsh : finShift n hn0 u.1 q = finShift n hn0 (finShift n hn0 u.1 lo) (q - lo) := by
            rw [finShift_add hn0 u.1]; congr 1; omega
          rw [hsh, cdist_finShift hn0 _ (q - lo) (by omega)]
        have hy1_in : y1 ∈ code u2 := by
          rw [← heq, hcode1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rw [hcode2] at hy1_in
        have hy_eq : y1 = y2 := by
          have hcd1 : cdist n x1 y1 = q - lo1 := hcd_xy u1 lo1 hlo1
          rcases Finset.mem_insert.mp hy1_in with h | hy2
          · rw [h, ← hx_eq, cdist_self hn0] at hcd1; omega
          · rcases Finset.mem_insert.mp hy2 with h | hy3
            · rw [h, ← hx_eq, cdist_finShift hn0 x1 1 (by omega)] at hcd1; omega
            · exact Finset.mem_singleton.mp hy3
        have hr_eq : u1.1 = u2.1 := finShift_inj hn0 q hy_eq
        have hlo_eq : lo1 = lo2 := by
          have h1 := cdist_finShift hn0 u1.1 lo1 (by omega)
          have h2 := cdist_finShift hn0 u2.1 lo2 (by omega)
          change cdist n u1.1 x1 = lo1 at h1
          change cdist n u2.1 x2 = lo2 at h2
          rw [hr_eq, hx_eq] at h1; omega
        have hL_eq : cdist n u1.1 u1.2 = cdist n u2.1 u2.2 := by
          dsimp only [lo1, lo2, d, q] at hlo_eq h1a h2a; omega
        have hc_eq : u1.2 = u2.2 :=
          calc u1.2 = finShift n hn0 u1.1 (cdist n u1.1 u1.2) := (finShift_cdist hn0 _ _).symm
            _ = finShift n hn0 u2.1 (cdist n u2.1 u2.2) := by rw [hL_eq, hr_eq]
            _ = u2.2 := finShift_cdist hn0 _ _
        exact Prod.ext hr_eq hc_eq

-- =========================================================================
-- PART 2: Adaptive upper bound (128 <= n → ∀ m, n/2 + 2 <= m → identify m true)
-- =========================================================================
private lemma adapt_mono_527 {n m1 m2 : ℕ} (hle : m1 ≤ m2)
    (h1 : ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m1 → Bool,
        let w := List.ofFn y
        (∀ i : Fin m1, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val (w.take i.val))) (Classical.propDecidable _)) →
          decode w = X) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m2 → Bool,
        let w := List.ofFn y
        (∀ i : Fin m2, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val (w.take i.val))) (Classical.propDecidable _)) →
          decode w = X := by
  rcases h1 with ⟨ask, decode, hprot⟩
  refine ⟨ask, fun w => decode (w.take m1), ?_⟩
  intro X hXS hXc y
  dsimp only
  intro hy
  let y1 : Fin m1 → Bool := fun i => y ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have htake : (List.ofFn y).take m1 = List.ofFn y1 := by
    apply List.ext_getElem
    · rw [List.length_take, List.length_ofFn, List.length_ofFn, Nat.min_eq_left hle]
    · intro j hj1 hj2
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  rw [htake]
  refine hprot X hXS hXc y1 (fun i => ?_)
  have hi := hy ⟨i.val, lt_of_lt_of_le i.isLt hle⟩
  have htk : (List.ofFn y1).take i.val = (List.ofFn y).take i.val := by
    rw [← htake, List.take_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  rw [htk]
  exact hi

private lemma adapt_of_assign {n m : ℕ}
    (R C : Fin m → Finset (Fin n)) (hRC : ∀ i, (R i).card + (C i).card = n + 1)
    (assign : (Fin n × Fin n) → Fin m)
    (hen : ∀ u ∈ S527 n, pm527 (insert u (F527 n \ (R (assign u)).product (C (assign u)))))
    (hcap : ∀ i : Fin m, ((S527 n).filter fun u => assign u = i).card ≤ 2 ^ (m - 1 - i.val)) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val (w.take i.val))) (Classical.propDecidable _)) →
          decode w = X := by
  have hDisjFS : Disjoint (F527 n) (S527 n) := by rw [S527]; exact disjoint_sdiff_self_right
  -- For each i : Fin m, construct an injection from fiber i into bucket527 m i!
  have hex_emb : ∀ i : Fin m, ∃ f : (Fin n × Fin n) → (Fin m → Bool),
      (∀ u ∈ (S527 n).filter fun v => assign v = i, f u ∈ bucket527 m i) ∧
      Set.InjOn f (((S527 n).filter fun v => assign v = i) : Set (Fin n × Fin n)) := fun i => by
    let Fib := (S527 n).filter fun v => assign v = i
    have hle : Fib.card ≤ (bucket527 m i).card := by
      rw [bucket527_card m i]; exact hcap i
    have hcard : Fintype.card Fib ≤ Fintype.card (bucket527 m i) := by
      simpa only [Fintype.card_coe] using hle
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    let f : (Fin n × Fin n) → (Fin m → Bool) := fun u =>
      if h : u ∈ Fib then (e ⟨u, h⟩).1 else fun _ => false
    refine ⟨f, fun u hu => by dsimp only [f]; rw [dite_eq_left hu]; exact (e ⟨u, hu⟩).2, ?_⟩
    intro u1 hu1 u2 hu2 heq
    have hu1' : u1 ∈ Fib := hu1
    have hu2' : u2 ∈ Fib := hu2
    dsimp only [f] at heq
    rw [dite_eq_left hu1', dite_eq_left hu2'] at heq
    exact congrArg Subtype.val (e.injective (Subtype.ext heq))
  choose fFib hf_mem hf_inj using hex_emb
  let leaf : (Fin n × Fin n) → (Fin m → Bool) := fun u => fFib (assign u) u
  have hleaf_bucket : ∀ u ∈ S527 n, leaf u ∈ bucket527 m (assign u) := fun u hu =>
    hf_mem (assign u) u (Finset.mem_filter.mpr ⟨hu, rfl⟩)
  have hleaf_inj : Set.InjOn leaf (S527 n : Set (Fin n × Fin n)) := by
    intro u1 hu1 u2 hu2 heq
    have hb1 := hleaf_bucket u1 hu1
    have hb2 := hleaf_bucket u2 hu2
    rw [heq] at hb1
    have ha_eq : assign u1 = assign u2 := by
      by_contra hne
      exact Finset.disjoint_left.mp (bucket527_disjoint hne) hb1 hb2
    have heq' : fFib (assign u2) u1 = fFib (assign u2) u2 := by
      dsimp only [leaf] at heq; rwa [ha_eq] at heq
    exact hf_inj (assign u2) (Finset.mem_filter.mpr ⟨hu1, ha_eq⟩)
      (Finset.mem_filter.mpr ⟨hu2, rfl⟩) heq'
  let ask : ℕ → List Bool → Finset (Fin n × Fin n) := fun k h =>
    if hk : k < m then
      if htrue : ∃ t : Fin m, ∃ ht : t.val < h.length, h[t.val]'ht = true then
        let Ttrue := Finset.univ.filter fun t : Fin m => ∃ ht : t.val < h.length, h[t.val]'ht = true
        have hTne : Ttrue.Nonempty := by
          rcases htrue with ⟨t, ht, hv⟩
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hv⟩⟩
        let i0 := Ttrue.min' hTne
        (F527 n \ (R i0).product (C i0)) ∪
          ((S527 n).filter fun u => assign u = i0 ∧ leaf u ⟨k, hk⟩ = true)
      else
        (F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪
          ((S527 n).filter fun u => assign u = ⟨k, hk⟩)
    else ∅
  let decode : List Bool → Finset (Fin n × Fin n) := fun w =>
    if h : ∃ u ∈ S527 n, List.ofFn (leaf u) = w then {h.choose} else ∅
  refine ⟨ask, decode, ?_⟩
  intro X hXS hXcard y
  dsimp only
  intro hy
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hXcard with h0 | h1
  · have hXempty : X = ∅ := Finset.card_eq_zero.mp h0
    subst hXempty
    have hy_false : ∀ k : ℕ, (hk : k < m) → y ⟨k, hk⟩ = false := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rw [hy ⟨k, hk⟩, Finset.union_empty]
        apply @decide_eq_false _ (Classical.propDecidable _)
        have hno_true : ¬ ∃ t : Fin m, ∃ ht : t.val < ((List.ofFn y).take k).length,
            ((List.ofFn y).take k)[t.val]'ht = true := by
          rintro ⟨t, htlen, htv⟩
          have htk : t.val < k := by
            rw [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)] at htlen
            exact htlen
          rw [List.getElem_take, List.getElem_ofFn] at htv
          rw [ih t.val htk t.isLt] at htv; exact Bool.noConfusion htv
        have hask : ask k ((List.ofFn y).take k) =
            (F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪ ((S527 n).filter fun u => assign u = ⟨k, hk⟩) := by
          dsimp only [ask]; rw [dite_eq_left hk, dite_eq_right hno_true]
        rw [hask]
        have heq : F527 n ∩ ((F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪
            ((S527 n).filter fun u => assign u = ⟨k, hk⟩)) = F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩) := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
          constructor
          · rintro ⟨hF, ⟨_, hnotRC⟩ | ⟨hS, _⟩⟩
            · exact ⟨hF, hnotRC⟩
            · exact False.elim (Finset.disjoint_left.mp hDisjFS hF hS)
          · rintro ⟨hF, hnotRC⟩; exact ⟨hF, Or.inl ⟨hF, hnotRC⟩⟩
        rw [heq]; exact not_pm_of_rc (hRC ⟨k, hk⟩)
    dsimp only [decode]
    rw [dite_eq_right]
    rintro ⟨u, huS, huEq⟩
    have hb := (Finset.mem_filter.mp (hleaf_bucket u huS)).2.2
    let i0 := assign u
    have hget : (List.ofFn (leaf u))[i0.val]'(by rw [List.length_ofFn]; exact i0.isLt) =
        (List.ofFn y)[i0.val]'(by rw [List.length_ofFn]; exact i0.isLt) := by congr 1
    simp only [List.getElem_ofFn, Fin.eta, hy_false i0.val i0.isLt] at hget
    rw [hb] at hget; exact Bool.noConfusion hget
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have huS : u ∈ S527 n := hXS (Finset.mem_singleton_self u)
    let i0 := assign u
    have hi0_b := (Finset.mem_filter.mp (hleaf_bucket u huS)).2
    have hy_eq_leaf : ∀ k : ℕ, (hk : k < m) → y ⟨k, hk⟩ = leaf u ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rw [hy ⟨k, hk⟩]
        by_cases hki : k ≤ i0.val
        · have hno_true : ¬ ∃ t : Fin m, ∃ ht : t.val < ((List.ofFn y).take k).length,
              ((List.ofFn y).take k)[t.val]'ht = true := by
            rintro ⟨t, htlen, htv⟩
            have htk : t.val < k := by
              rw [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)] at htlen
              exact htlen
            rw [List.getElem_take, List.getElem_ofFn] at htv
            rw [ih t.val htk t.isLt, hi0_b.1 t (by omega)] at htv; exact Bool.noConfusion htv
          have hask : ask k ((List.ofFn y).take k) =
              (F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪ ((S527 n).filter fun v => assign v = ⟨k, hk⟩) := by
            dsimp only [ask]; rw [dite_eq_left hk, dite_eq_right hno_true]
          by_cases hkeq : k = i0.val
          · have hkfin : (⟨k, hk⟩ : Fin m) = i0 := Fin.ext hkeq
            rw [hkfin, hi0_b.2]
            apply @decide_eq_true _ (Classical.propDecidable _)
            rw [← hkeq, hask, hkfin]
            have hsub : insert u (F527 n \ (R i0).product (C i0)) ⊆
                (F527 n ∪ {u}) ∩ ((F527 n \ (R i0).product (C i0)) ∪ ((S527 n).filter fun v => assign v = i0)) := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | hFs
              · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, rfl⟩)⟩
              · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hFs).1,
                  Finset.mem_union_left _ hFs⟩
            rcases hen u huS with ⟨p, hp⟩
            exact ⟨p, fun j => hsub (hp j)⟩
          · have hklt : k < i0.val := by omega
            rw [hi0_b.1 ⟨k, hk⟩ hklt]
            apply @decide_eq_false _ (Classical.propDecidable _)
            rw [hask]
            have hsub : (F527 n ∪ {u}) ∩ ((F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩)) ∪
                ((S527 n).filter fun v => assign v = ⟨k, hk⟩)) ⊆ F527 n \ (R ⟨k, hk⟩).product (C ⟨k, hk⟩) := by
              intro e he
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
              rcases Finset.mem_union.mp h1 with hF | hU
              · rcases Finset.mem_union.mp h2 with hFs | hSf
                · exact hFs
                · exact False.elim (Finset.disjoint_left.mp hDisjFS hF (Finset.mem_filter.mp hSf).1)
              · rw [Finset.mem_singleton.mp hU] at h2
                rcases Finset.mem_union.mp h2 with hFs | hSf
                · exact False.elim (Finset.disjoint_left.mp hDisjFS (Finset.mem_sdiff.mp hFs).1 huS)
                · exfalso
                  have hv : i0.val = k := congrArg Fin.val (Finset.mem_filter.mp hSf).2
                  omega
            rintro ⟨p, hp⟩
            exact not_pm_of_rc (hRC ⟨k, hk⟩) ⟨p, fun j => hsub (hp j)⟩
        · have hik : i0.val < k := by omega
          have hlen_eq : ((List.ofFn y).take k).length = k := by
            rw [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_of_lt hk)]
          have hhas_true : ∃ t : Fin m, ∃ ht : t.val < ((List.ofFn y).take k).length,
              ((List.ofFn y).take k)[t.val]'ht = true := by
            refine ⟨i0, by rw [hlen_eq]; exact hik, ?_⟩
            rw [List.getElem_take, List.getElem_ofFn]
            exact (ih i0.val hik i0.isLt).trans hi0_b.2
          have hmin_eq : (Finset.univ.filter fun t : Fin m =>
              ∃ ht : t.val < ((List.ofFn y).take k).length, ((List.ofFn y).take k)[t.val]'ht = true).min'
              (by rcases hhas_true with ⟨t, ht, hv⟩; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hv⟩⟩) = i0 := by
            apply le_antisymm
            · apply Finset.min'_le
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hlen_eq]; exact hik, ?_⟩
              rw [List.getElem_take, List.getElem_ofFn]
              exact (ih i0.val hik i0.isLt).trans hi0_b.2
            · apply Finset.le_min'
              intro t ht
              obtain ⟨htlen, htv⟩ := (Finset.mem_filter.mp ht).2
              rw [hlen_eq] at htlen
              rw [List.getElem_take, List.getElem_ofFn, ih t.val htlen t.isLt] at htv
              by_contra hlt
              rw [hi0_b.1 t (by omega)] at htv; exact Bool.noConfusion htv
          have hask : ask k ((List.ofFn y).take k) =
              (F527 n \ (R i0).product (C i0)) ∪
                ((S527 n).filter fun v => assign v = i0 ∧ leaf v ⟨k, hk⟩ = true) := by
            dsimp only [ask]; rw [dite_eq_left hk, dite_eq_left hhas_true, hmin_eq]
          cases hval : leaf u ⟨k, hk⟩
          · apply @decide_eq_false _ (Classical.propDecidable _)
            rw [hask]
            have hsub : (F527 n ∪ {u}) ∩ ((F527 n \ (R i0).product (C i0)) ∪
                ((S527 n).filter fun v => assign v = i0 ∧ leaf v ⟨k, hk⟩ = true)) ⊆
                F527 n \ (R i0).product (C i0) := by
              intro e he
              obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
              rcases Finset.mem_union.mp h1 with hF | hU
              · rcases Finset.mem_union.mp h2 with hFs | hSf
                · exact hFs
                · exact False.elim (Finset.disjoint_left.mp hDisjFS hF (Finset.mem_filter.mp hSf).1)
              · rw [Finset.mem_singleton.mp hU] at h2
                rcases Finset.mem_union.mp h2 with hFs | hSf
                · exact False.elim (Finset.disjoint_left.mp hDisjFS (Finset.mem_sdiff.mp hFs).1 huS)
                · exfalso
                  have ht := (Finset.mem_filter.mp hSf).2.2
                  rw [hval] at ht; exact Bool.noConfusion ht
            rintro ⟨p, hp⟩
            exact not_pm_of_rc (hRC i0) ⟨p, fun j => hsub (hp j)⟩
          · apply @decide_eq_true _ (Classical.propDecidable _)
            rw [hask]
            have hsub : insert u (F527 n \ (R i0).product (C i0)) ⊆
                (F527 n ∪ {u}) ∩ ((F527 n \ (R i0).product (C i0)) ∪
                  ((S527 n).filter fun v => assign v = i0 ∧ leaf v ⟨k, hk⟩ = true)) := by
              intro e he
              rcases Finset.mem_insert.mp he with rfl | hFs
              · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self _),
                  Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huS, rfl, hval⟩)⟩
              · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hFs).1,
                  Finset.mem_union_left _ hFs⟩
            rcases hen u huS with ⟨p, hp⟩
            exact ⟨p, fun j => hsub (hp j)⟩
    have hy_fun : y = leaf u := funext fun i => hy_eq_leaf i.val i.isLt
    have hex : ∃ v ∈ S527 n, List.ofFn (leaf v) = List.ofFn y := ⟨u, huS, by rw [hy_fun]⟩
    dsimp only [decode]; rw [dite_eq_left hex]
    obtain ⟨hvS, hvEq⟩ := hex.choose_spec
    have hch : List.ofFn (leaf hex.choose) = List.ofFn (leaf u) :=
      hvEq.trans (congrArg List.ofFn hy_fun)
    have hleaf_eq : leaf hex.choose = leaf u := by
      funext i
      have hget : (List.ofFn (leaf hex.choose))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) =
          (List.ofFn (leaf u))[i.val]'(by rw [List.length_ofFn]; exact i.isLt) := by congr 1
      simp only [List.getElem_ofFn, Fin.eta] at hget
      exact hget
    exact congrArg (fun x : Fin n × Fin n => ({x} : Finset (Fin n × Fin n))) (hleaf_inj hvS huS hleaf_eq)

private lemma sq_le_two_pow_quarter {n : ℕ} (hn : 128 ≤ n) : n * n ≤ 2 ^ (n / 4) := by
  have haux : ∀ t : ℕ, 32 ≤ t → (4 * t + 3) * (4 * t + 3) ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [Nat.pow_succ]
      nlinarith
  have h1 := haux (n / 4) (by omega)
  have h2 : n ≤ 4 * (n / 4) + 3 := by omega
  nlinarith

-- Explicit 2-phase (a, b) query definitions for m = n / 2 + 2 (128 <= n)
private def baseA527 (n j : ℕ) : ℕ :=
  if n % 2 = 0 then
    if j = 0 then 0 else 2 * j + 2
  else
    if j = 0 then 0 else if j = 1 then 4 else 2 * j + 3

private def baseBOff527 (n j : ℕ) : ℕ :=
  if n % 2 = 0 then
    if j = 0 then 0 else if j = 1 then 3 else 2 * j + 2
  else
    if j = 0 then 0 else if j = 1 then 3 else if j = 2 then 6 else 2 * j + 3

private def p1J (i : ℕ) : ℕ :=
  if i < 5 then i else 2 * (i - 2)

private def queryAB527 (n : ℕ) (hn : 128 ≤ n) (i : Fin (n / 2 + 2)) : Fin n × Fin n :=
  let k := n / 2
  let d := n / 2
  let m := k + 2
  let np1 := k / 2 + 2
  if i.val < np1 then
    let j := p1J i.val
    (⟨baseA527 n j % n, Nat.mod_lt _ (by omega)⟩,
     ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ (by omega)⟩)
  else if i.val < m - 3 then
    let j := 2 * (i.val - np1) + 5
    (⟨baseA527 n j % n, Nat.mod_lt _ (by omega)⟩,
     ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ (by omega)⟩)
  else if i.val = m - 3 then
    (⟨2 % n, Nat.mod_lt _ (by omega)⟩, ⟨(d + 1) % n, Nat.mod_lt _ (by omega)⟩)
  else if i.val = m - 2 then
    (⟨(if n % 2 = 0 then 0 else 5) % n, Nat.mod_lt _ (by omega)⟩, ⟨(d + 4) % n, Nat.mod_lt _ (by omega)⟩)
  else
    (⟨0, by omega⟩, ⟨(if n % 2 = 0 then d else d + 7) % n, Nat.mod_lt _ (by omega)⟩)

private lemma p1_gap_A {n : ℕ} (hn : 128 ≤ n) (x : Fin n) :
    ∃ i : Fin (n / 2 + 2), i.val < n / 2 / 2 + 2 ∧
      cdist n x (queryAB527 n hn i).1 ≤ 3 := by
  have hn0 : 0 < n := by omega
  let k := n / 2
  let np1 := k / 2 + 2
  -- Helper: given a base index j < k - 1 that is in p1 (j < 5 or j % 2 = 0), build i < np1 with p1J i = j!
  have mkP1 : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) →
      ∃ i : Fin (n / 2 + 2), i.val < np1 ∧ (queryAB527 n hn i).1 = ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩ := by
    intro j hj hcond
    by_cases hj5 : j < 5
    · refine ⟨⟨j, by omega⟩, by dsimp only [np1, k]; omega, ?_⟩
      simp only [queryAB527, p1J, show j < n / 2 / 2 + 2 by omega, ↓reduceIte, hj5]
    · have hev : j % 2 = 0 := hcond.resolve_left hj5
      let iv := j / 2 + 2
      have hiv : iv < np1 := by dsimp only [iv, np1, k]; omega
      refine ⟨⟨iv, by dsimp only [iv, k]; omega⟩, hiv, ?_⟩
      have hiv' : iv < n / 2 / 2 + 2 := hiv
      have hp1 : p1J iv = j := by dsimp only [p1J, iv]; rw [if_neg (by omega)]; omega
      simp only [queryAB527, hiv', ↓reduceIte, hp1]
  have step_hit : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) →
      baseA527 n j < n →
      (x.val ≤ baseA527 n j ∧ baseA527 n j ≤ x.val + 3) ∨
      (baseA527 n j + n ≤ x.val + 3) →
      ∃ i : Fin (n / 2 + 2), i.val < np1 ∧ cdist n x (queryAB527 n hn i).1 ≤ 3 := by
    intro j hj hcond hlt hrange
    obtain ⟨i, hi, hq⟩ := mkP1 j hj hcond
    refine ⟨i, hi, ?_⟩
    rw [hq]; dsimp only [cdist]
    rw [Nat.mod_eq_of_lt hlt]
    rcases hrange with ⟨h1, h2⟩ | hwrap
    · have : baseA527 n j + n - x.val = (baseA527 n j - x.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hx := x.isLt
  by_cases hev : n % 2 = 0
  · by_cases h0 : x.val = 0
    · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
        (Or.inl (by simp [baseA527, hev]; omega))
    · by_cases h1 : x.val ≤ 4
      · exact step_hit 1 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          (Or.inl (by simp [baseA527, hev]; omega))
      · by_cases h2 : x.val ≤ 10
        · by_cases h2a : x.val ≤ 6
          · exact step_hit 2 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
              (Or.inl (by simp [baseA527, hev]; omega))
          · by_cases h2b : x.val ≤ 8
            · exact step_hit 3 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
                (Or.inl (by simp [baseA527, hev]; omega))
            · exact step_hit 4 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
                (Or.inl (by simp [baseA527, hev]; omega))
        · by_cases hwrap : n - 3 ≤ x.val
          · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
              (Or.inr (by simp [baseA527, hev]; omega))
          · let t := (x.val + 1) / 4
            let j := 2 * t
            by_cases hjlt : j < k - 1
            · exact step_hit j hjlt (Or.inr (by dsimp only [j]; omega))
                (by dsimp only [baseA527, j, t, k]; rw [if_pos hev, if_neg (by omega)]; omega)
                (Or.inl (by dsimp only [baseA527, j, t]; rw [if_pos hev, if_neg (by omega)]; omega))
            · exfalso; dsimp only [j, t, k] at hjlt; omega
  · by_cases h0 : x.val = 0
    · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
        (Or.inl (by simp [baseA527, hev]; omega))
    · by_cases h1 : x.val ≤ 4
      · exact step_hit 1 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          (Or.inl (by simp [baseA527, hev]; omega))
      · by_cases h2 : x.val ≤ 11
        · by_cases h2a : x.val ≤ 7
          · exact step_hit 2 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
              (Or.inl (by simp [baseA527, hev]; omega))
          · by_cases h2b : x.val ≤ 9
            · exact step_hit 3 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
                (Or.inl (by simp [baseA527, hev]; omega))
            · exact step_hit 4 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
                (Or.inl (by simp [baseA527, hev]; omega))
        · by_cases hwrap : n - 3 ≤ x.val
          · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
              (Or.inr (by simp [baseA527, hev]; omega))
          · let t := x.val / 4
            let j := 2 * t
            by_cases hjlt : j < k - 1
            · exact step_hit j hjlt (Or.inr (by dsimp only [j]; omega))
                (by dsimp only [baseA527, j, t, k]; rw [if_neg hev, if_neg (by omega), if_neg (by omega)]; omega)
                (Or.inl (by dsimp only [baseA527, j, t]; rw [if_neg hev, if_neg (by omega), if_neg (by omega)]; omega))
            · exfalso; dsimp only [j, t, k] at hjlt; omega

private lemma p1_gap_B {n : ℕ} (hn : 128 ≤ n) (x : Fin n) :
    ∃ i : Fin (n / 2 + 2), i.val < n / 2 / 2 + 2 ∧
      cdist n x (queryAB527 n hn i).2 ≤ 3 := by
  have hn0 : 0 < n := by omega
  let k := n / 2
  let d := n / 2
  let np1 := k / 2 + 2
  let y : Fin n := finShift n hn0 x (n - d)
  have hy_cd : ∀ off : ℕ, cdist n x ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ =
      cdist n y ⟨off % n, Nat.mod_lt _ hn0⟩ := fun off => by
    have hx_eq : x = finShift n hn0 y d := by
      dsimp only [y]; rw [finShift_add hn0 x]
      apply Fin.ext; dsimp only [finShift]
      have : x.val + (n - d + d) = x.val + n := by dsimp only [d]; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
    have hshift : (⟨(d + off) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
        finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d := by
      apply Fin.ext; dsimp only [finShift]; rw [Nat.mod_add_mod, Nat.add_comm]
    rw [hx_eq, hshift]
    have hl1 := cdist_lt hn0 (finShift n hn0 y d) (finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d)
    have hl2 := cdist_lt hn0 y ⟨off % n, Nat.mod_lt _ hn0⟩
    have h1 : finShift n hn0 (finShift n hn0 y d)
        (cdist n (finShift n hn0 y d) (finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d)) =
        finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d := finShift_cdist hn0 _ _
    rw [finShift_add hn0 y, Nat.add_comm d] at h1
    have h2 : finShift n hn0 y (cdist n y ⟨off % n, Nat.mod_lt _ hn0⟩ + d) =
        finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d := by
      rw [← finShift_add hn0 y, finShift_cdist hn0]
    have h3 : finShift n hn0 (finShift n hn0 y (cdist n (finShift n hn0 y d) (finShift n hn0 ⟨off % n, Nat.mod_lt _ hn0⟩ d))) d =
        finShift n hn0 (finShift n hn0 y (cdist n y ⟨off % n, Nat.mod_lt _ hn0⟩)) d := by
      rw [finShift_add hn0 y, finShift_add hn0 y]; exact h1.trans h2.symm
    have h4 := finShift_inj hn0 d h3
    have h5 := congrArg (cdist n y) h4
    rw [cdist_finShift hn0 y _ hl1, cdist_finShift hn0 y _ hl2] at h5
    exact h5
  have mkP1 : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) →
      ∃ i : Fin (n / 2 + 2), i.val < np1 ∧
        (queryAB527 n hn i).2 = ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ := by
    intro j hj hcond
    by_cases hj5 : j < 5
    · refine ⟨⟨j, by omega⟩, by dsimp only [np1, k]; omega, ?_⟩
      simp only [d, queryAB527, p1J, show j < n / 2 / 2 + 2 by omega, ↓reduceIte, hj5]
    · have hev : j % 2 = 0 := hcond.resolve_left hj5
      let iv := j / 2 + 2
      have hiv : iv < np1 := by dsimp only [iv, np1, k]; omega
      refine ⟨⟨iv, by dsimp only [iv, k]; omega⟩, hiv, ?_⟩
      have hiv' : iv < n / 2 / 2 + 2 := hiv
      have hp1 : p1J iv = j := by dsimp only [p1J, iv]; rw [if_neg (by omega)]; omega
      simp only [d, queryAB527, hiv', ↓reduceIte, hp1]
  have step_hit : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) →
      baseBOff527 n j < n →
      (y.val ≤ baseBOff527 n j ∧ baseBOff527 n j ≤ y.val + 3) ∨
      (baseBOff527 n j + n ≤ y.val + 3) →
      ∃ i : Fin (n / 2 + 2), i.val < np1 ∧ cdist n x (queryAB527 n hn i).2 ≤ 3 := by
    intro j hj hcond hlt hrange
    obtain ⟨i, hi, hq⟩ := mkP1 j hj hcond
    refine ⟨i, hi, ?_⟩
    rw [hq, hy_cd]; dsimp only [cdist]
    rw [Nat.mod_eq_of_lt hlt]
    rcases hrange with ⟨h1, h2⟩ | hwrap
    · have : baseBOff527 n j + n - y.val = (baseBOff527 n j - y.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hy := y.isLt
  by_cases hev : n % 2 = 0
  · by_cases h0 : y.val = 0
    · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
        (Or.inl (by simp [baseBOff527, hev]; omega))
    · by_cases h1 : y.val ≤ 3
      · exact step_hit 1 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
          (Or.inl (by simp [baseBOff527, hev]; omega))
      · by_cases h2 : y.val ≤ 10
        · by_cases h2a : y.val ≤ 6
          · exact step_hit 2 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
              (Or.inl (by simp [baseBOff527, hev]; omega))
          · by_cases h2b : y.val ≤ 8
            · exact step_hit 3 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
                (Or.inl (by simp [baseBOff527, hev]; omega))
            · exact step_hit 4 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
                (Or.inl (by simp [baseBOff527, hev]; omega))
        · by_cases hwrap : n - 3 ≤ y.val
          · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
              (Or.inr (by simp [baseBOff527, hev]; omega))
          · let t := (y.val + 1) / 4
            let j := 2 * t
            by_cases hjlt : j < k - 1
            · exact step_hit j hjlt (Or.inr (by dsimp only [j]; omega))
                (by dsimp only [baseBOff527, j, t, k]; rw [if_pos hev, if_neg (by omega), if_neg (by omega)]; omega)
                (Or.inl (by dsimp only [baseBOff527, j, t]; rw [if_pos hev, if_neg (by omega), if_neg (by omega)]; omega))
            · exfalso; dsimp only [j, t, k] at hjlt; omega
  · by_cases h0 : y.val = 0
    · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
        (Or.inl (by simp [baseBOff527, hev]; omega))
    · by_cases h1 : y.val ≤ 3
      · exact step_hit 1 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
          (Or.inl (by simp [baseBOff527, hev]; omega))
      · by_cases h2 : y.val ≤ 11
        · by_cases h2a : y.val ≤ 6
          · exact step_hit 2 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
              (Or.inl (by simp [baseBOff527, hev]; omega))
          · by_cases h2b : y.val ≤ 9
            · exact step_hit 3 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
                (Or.inl (by simp [baseBOff527, hev]; omega))
            · exact step_hit 4 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
                (Or.inl (by simp [baseBOff527, hev]; omega))
        · by_cases hwrap : n - 3 ≤ y.val
          · exact step_hit 0 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
              (Or.inr (by simp [baseBOff527, hev]; omega))
          · let t := y.val / 4
            let j := 2 * t
            by_cases hjlt : j < k - 1
            · exact step_hit j hjlt (Or.inr (by dsimp only [j]; omega))
                (by dsimp only [baseBOff527, j, t, k]; rw [if_neg hev, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega)
                (Or.inl (by dsimp only [baseBOff527, j, t]; rw [if_neg hev, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega))
            · exfalso; dsimp only [j, t, k] at hjlt; omega

private lemma queryAB_dist {n : ℕ} (hn : 128 ≤ n) (i : Fin (n / 2 + 2)) :
    n / 2 - 2 ≤ cdist n (queryAB527 n hn i).1 (queryAB527 n hn i).2 ∧
    cdist n (queryAB527 n hn i).1 (queryAB527 n hn i).2 ≤ n / 2 + 7 := by
  have hn0 : 0 < n := by omega
  let d := n / 2
  have hmod_cd : ∀ a off : ℕ, a < n → off < n → (a ≤ off + 2 ∧ off ≤ a + 7) →
      d - 2 ≤ cdist n ⟨a % n, Nat.mod_lt _ hn0⟩ ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ ∧
      cdist n ⟨a % n, Nat.mod_lt _ hn0⟩ ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ ≤ d + 7 := by
    intro a off ha hoff hrel
    have hshift : (⟨(d + off) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
        finShift n hn0 ⟨a % n, Nat.mod_lt _ hn0⟩ (d + off - a) := by
      apply Fin.ext; dsimp only [finShift]
      rw [Nat.mod_eq_of_lt ha]
      have : a + (d + off - a) = d + off := by dsimp only [d]; omega
      rw [this]
    rw [hshift, cdist_finShift hn0 _ (d + off - a) (by dsimp only [d]; omega)]
    dsimp only [d]; omega
  dsimp only [queryAB527]
  split_ifs with h1 h2 h3 h4
  · let j := p1J i.val
    have hj : j < n / 2 - 1 := by dsimp only [j, p1J]; split_ifs <;> omega
    by_cases hev : n % 2 = 0
    · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
      · dsimp only [baseA527]; rw [if_pos hev]; split_ifs <;> omega
      · dsimp only [baseBOff527]; rw [if_pos hev]; split_ifs <;> omega
      · dsimp only [baseA527, baseBOff527]; rw [if_pos hev, if_pos hev]; split_ifs <;> omega
    · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
      · dsimp only [baseA527]; rw [if_neg hev]; split_ifs <;> omega
      · dsimp only [baseBOff527]; rw [if_neg hev]; split_ifs <;> omega
      · dsimp only [baseA527, baseBOff527]; rw [if_neg hev, if_neg hev]; split_ifs <;> omega
  · let j := 2 * (i.val - (n / 2 / 2 + 2)) + 5
    have hj : 5 ≤ j ∧ j < n / 2 - 1 := by dsimp only [j]; omega
    by_cases hev : n % 2 = 0
    · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
      · dsimp only [baseA527]; rw [if_pos hev]; split_ifs <;> omega
      · dsimp only [baseBOff527]; rw [if_pos hev]; split_ifs <;> omega
      · dsimp only [baseA527, baseBOff527]; rw [if_pos hev, if_pos hev]; split_ifs <;> omega
    · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
      · dsimp only [baseA527]; rw [if_neg hev]; split_ifs <;> omega
      · dsimp only [baseBOff527]; rw [if_neg hev]; split_ifs <;> omega
      · dsimp only [baseA527, baseBOff527]; rw [if_neg hev, if_neg hev]; split_ifs <;> omega
  · exact hmod_cd 2 1 (by omega) (by omega) (by omega)
  · exact hmod_cd 0 4 (by omega) (by omega) (by omega)
  · exact hmod_cd 5 4 (by omega) (by omega) (by omega)
  · have := hmod_cd 0 0 (by omega) (by omega) (by omega)
    simpa only [Nat.add_zero, Nat.zero_mod] using this
  · have := hmod_cd 0 7 (by omega) (by omega) (by omega)
    simpa only [Nat.zero_mod] using this

private lemma p1_dist_tight {n : ℕ} (hn : 128 ≤ n) (i : Fin (n / 2 + 2))
    (hi : i.val < n / 2 / 2 + 2) :
    n / 2 - 1 ≤ cdist n (queryAB527 n hn i).1 (queryAB527 n hn i).2 ∧
    cdist n (queryAB527 n hn i).1 (queryAB527 n hn i).2 ≤ n / 2 := by
  have hn0 : 0 < n := by omega
  let d := n / 2
  have hmod_cd : ∀ a off : ℕ, a < n → off < n → (a ≤ off + 1 ∧ off ≤ a) →
      d - 1 ≤ cdist n ⟨a % n, Nat.mod_lt _ hn0⟩ ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ ∧
      cdist n ⟨a % n, Nat.mod_lt _ hn0⟩ ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ ≤ d := by
    intro a off ha hoff hrel
    have hshift : (⟨(d + off) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
        finShift n hn0 ⟨a % n, Nat.mod_lt _ hn0⟩ (d + off - a) := by
      apply Fin.ext; dsimp only [finShift]
      rw [Nat.mod_eq_of_lt ha]
      have : a + (d + off - a) = d + off := by dsimp only [d]; omega
      rw [this]
    rw [hshift, cdist_finShift hn0 _ (d + off - a) (by dsimp only [d]; omega)]
    dsimp only [d]; omega
  dsimp only [queryAB527]; rw [if_pos hi]
  let j := p1J i.val
  have hj : j < n / 2 - 1 := by dsimp only [j, p1J]; split_ifs <;> omega
  by_cases hev : n % 2 = 0
  · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
    · dsimp only [baseA527]; rw [if_pos hev]; split_ifs <;> omega
    · dsimp only [baseBOff527]; rw [if_pos hev]; split_ifs <;> omega
    · dsimp only [baseA527, baseBOff527]; rw [if_pos hev, if_pos hev]; split_ifs <;> omega
  · apply hmod_cd (baseA527 n j) (baseBOff527 n j)
    · dsimp only [baseA527]; rw [if_neg hev]; split_ifs <;> omega
    · dsimp only [baseBOff527]; rw [if_neg hev]; split_ifs <;> omega
    · dsimp only [baseA527, baseBOff527]; rw [if_neg hev, if_neg hev]; split_ifs <;> omega

private lemma enAB_of_a_in {n : ℕ} (hn : 128 ≤ n) {a b : Fin n} {u : Fin n × Fin n}
    (hu : u ∈ S527 n) (hdist : n / 2 - 2 ≤ cdist n a b ∧ cdist n a b ≤ n / 2 + 7)
    (ha_le : cdist n u.1 a ≤ cdist n u.1 u.2)
    (hL_lt : cdist n u.1 u.2 < cdist n u.1 a + cdist n a b)
    (hsum_lt : cdist n u.1 a + cdist n a b < n) :
    enAB n a b u := by
  have hn0 : 0 < n := by omega
  refine ⟨ha_le, Or.inr ?_⟩
  have htri := cdist_triangle_mod hn0 u.1 a b
  rw [Nat.mod_eq_of_lt hsum_lt] at htri
  omega

private lemma enAB_of_b_in {n : ℕ} (hn : 128 ≤ n) {a b : Fin n} {u : Fin n × Fin n}
    (hu : u ∈ S527 n) (hdist : n / 2 - 2 ≤ cdist n a b ∧ cdist n a b ≤ n / 2 + 7)
    (hb_pos : 1 ≤ cdist n u.2 b) (hb_le : cdist n u.2 b ≤ n - cdist n u.1 u.2)
    (hcb_le : cdist n u.2 b ≤ cdist n a b)
    (hab_lt : cdist n a b < cdist n u.1 u.2 + cdist n u.2 b) :
    enAB n a b u := by
  have hn0 : 0 < n := by omega
  have hL := (mem_S527_iff (by omega) u).mp hu
  have hrb_sum : cdist n u.1 u.2 + cdist n u.2 b ≤ n := by omega
  have ha_eq : cdist n u.1 a = cdist n u.1 u.2 + cdist n u.2 b - cdist n a b := by
    have htri1 := cdist_triangle_mod hn0 u.1 u.2 b
    have htri2 := cdist_triangle_mod hn0 u.1 a b
    have hlt_a := cdist_lt hn0 u.1 a
    have htarget := cdist_triangle_mod hn0 u.1 a b
    have hsh : finShift n hn0 u.1 (cdist n u.1 u.2 + cdist n u.2 b - cdist n a b) = a := by
      have h1 : finShift n hn0 (finShift n hn0 u.1 (cdist n u.1 u.2 + cdist n u.2 b - cdist n a b)) (cdist n a b) =
          finShift n hn0 a (cdist n a b) := by
        rw [finShift_add hn0 u.1, finShift_cdist hn0 a b]
        have : cdist n u.1 u.2 + cdist n u.2 b - cdist n a b + cdist n a b = cdist n u.1 u.2 + cdist n u.2 b := by omega
        rw [this, ← finShift_add hn0 u.1, finShift_cdist hn0 u.1 u.2, finShift_cdist hn0 u.2 b]
      exact finShift_inj hn0 (cdist n a b) h1
    have hcd := cdist_finShift hn0 u.1 (cdist n u.1 u.2 + cdist n u.2 b - cdist n a b) (by omega)
    rwa [hsh] at hcd
  refine ⟨by omega, ?_⟩
  by_cases hwrap : cdist n u.1 u.2 + cdist n u.2 b = n
  · left
    have htri := cdist_triangle_mod hn0 u.1 u.2 b
    rw [hwrap, Nat.mod_self] at htri
    exact ((cdist_eq_zero_iff hn0 u.1 b).mp htri.symm).symm
  · right
    have htri := cdist_triangle_mod hn0 u.1 u.2 b
    rw [Nat.mod_eq_of_lt (by omega)] at htri
    omega

private lemma p1_covers_mid {n : ℕ} (hn : 128 ≤ n) {u : Fin n × Fin n}
    (hu : u ∈ S527 n) (hL1 : 3 ≤ cdist n u.1 u.2) (hL2 : cdist n u.1 u.2 ≤ n - 4) :
    ∃ i : Fin (n / 2 + 2), i.val < n / 2 / 2 + 2 ∧
      enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u := by
  have hn0 : 0 < n := by omega
  let d := n / 2
  by_cases hband1 : cdist n u.1 u.2 ≤ d - 2
  · obtain ⟨i, hi, hcd⟩ := p1_gap_A hn u.1
    have hdt := p1_dist_tight hn i hi
    dsimp only [d] at hband1
    exact ⟨i, hi, enAB_of_a_in hn hu ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)⟩
  · by_cases hband2 : cdist n u.1 u.2 ≤ d + 1
    · -- Middle band: d - 1 <= L <= d + 1! Pick a in [u.1 + 10, u.1 + 13]!
      obtain ⟨i, hi, hcd⟩ := p1_gap_A hn (finShift n hn0 u.1 10)
      have hdt := p1_dist_tight hn i hi
      have hcd_u1 : cdist n u.1 (queryAB527 n hn i).1 = 10 + cdist n (finShift n hn0 u.1 10) (queryAB527 n hn i).1 := by
        have htri := cdist_triangle_mod hn0 u.1 (finShift n hn0 u.1 10) (queryAB527 n hn i).1
        rw [cdist_finShift hn0 u.1 10 (by omega), Nat.mod_eq_of_lt (by omega)] at htri
        exact htri.symm
      dsimp only [d] at hband1 hband2
      exact ⟨i, hi, enAB_of_a_in hn hu ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)⟩
    · -- High band: d + 2 <= L <= n - 4! Pick b in [u.2 + 1, u.2 + 4]!
      obtain ⟨i, hi, hcd⟩ := p1_gap_B hn (finShift n hn0 u.2 1)
      have hdt := p1_dist_tight hn i hi
      have hcd_u2 : cdist n u.2 (queryAB527 n hn i).2 = 1 + cdist n (finShift n hn0 u.2 1) (queryAB527 n hn i).2 := by
        have htri := cdist_triangle_mod hn0 u.2 (finShift n hn0 u.2 1) (queryAB527 n hn i).2
        rw [cdist_finShift hn0 u.2 1 (by omega), Nat.mod_eq_of_lt (by omega)] at htri
        exact htri.symm
      dsimp only [d] at hband1 hband2
      exact ⟨i, hi, enAB_of_b_in hn hu ⟨by omega, by omega⟩ (by omega) (by omega) (by omega) (by omega)⟩

-- Explicit small fiber sets for Phase 2 and tail[0..2]!
private def fib6 (n : ℕ) (hn : 4 ≤ n) (a b : Fin n) : Finset (Fin n × Fin n) :=
  have hn0 : 0 < n := by omega
  {(finShift n hn0 a (n - 1), a), (a, finShift n hn0 a 1), (finShift n hn0 a (n - 1), finShift n hn0 a 1),
   (b, finShift n hn0 b (n - 2)), (finShift n hn0 b 1, finShift n hn0 b (n - 1)), (finShift n hn0 b 1, finShift n hn0 b (n - 2))}

private def tailSet (n : ℕ) (hn : 128 ≤ n) (idx : Fin (n / 2 + 2)) : Finset (Fin n × Fin n) :=
  have hn0 : 0 < n := by omega
  let k := n / 2
  let d := n / 2
  let m := k + 2
  let np1 := k / 2 + 2
  if idx.val < np1 then ∅
  else if idx.val < m - 3 then
    let ab := queryAB527 n hn idx
    fib6 n (by omega) ab.1 ab.2
  else if idx.val = m - 3 then
    {(⟨1, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨3, by omega⟩),
     (⟨1, by omega⟩, ⟨3, by omega⟩), (⟨(d + 2) % n, Nat.mod_lt _ hn0⟩, ⟨d % n, Nat.mod_lt _ hn0⟩)}
  else if idx.val = m - 2 then
    if n % 2 = 0 then {(⟨(d + 5) % n, Nat.mod_lt _ hn0⟩, ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩)}
    else {(⟨5, by omega⟩, ⟨6, by omega⟩), (⟨(d + 5) % n, Nat.mod_lt _ hn0⟩, ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩)}
  else
    if n % 2 = 0 then ∅
    else {(⟨(d + 8) % n, Nat.mod_lt _ hn0⟩, ⟨(d + 6) % n, Nat.mod_lt _ hn0⟩)}

private lemma tailSet_card_le {n : ℕ} (hn : 128 ≤ n) (i : Fin (n / 2 + 2)) :
    (tailSet n hn i).card ≤ 2 ^ (n / 2 + 2 - 1 - i.val) := by
  let k := n / 2; let m := k + 2; let np1 := k / 2 + 2
  dsimp only [tailSet]
  split_ifs with h1 h2 h3 h4 h5 h6
  · simp
  · have h6le : (fib6 n (by omega) (queryAB527 n hn i).1 (queryAB527 n hn i).2).card ≤ 6 := by
      dsimp only [fib6]
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      exact Finset.card_le_two
    have hexp : 3 ≤ n / 2 + 2 - 1 - i.val := by omega
    have h8 : 8 ≤ 2 ^ (n / 2 + 2 - 1 - i.val) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hexp)
    omega
  · have h4le : ({(⟨1, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨3, by omega⟩),
        (⟨1, by omega⟩, ⟨3, by omega⟩), (⟨(n / 2 + 2) % n, Nat.mod_lt _ (by omega)⟩, ⟨n / 2 % n, Nat.mod_lt _ (by omega)⟩)} :
        Finset (Fin n × Fin n)).card ≤ 4 := by
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
      exact Finset.card_le_two
    have hexp : n / 2 + 2 - 1 - i.val = 2 := by omega
    rw [hexp]; omega
  · rw [Finset.card_singleton]
    have hexp : n / 2 + 2 - 1 - i.val = 1 := by omega
    rw [hexp]; omega
  · have h2le : ({(⟨5, by omega⟩, ⟨6, by omega⟩),
        (⟨(n / 2 + 5) % n, Nat.mod_lt _ (by omega)⟩, ⟨(n / 2 + 3) % n, Nat.mod_lt _ (by omega)⟩)} :
        Finset (Fin n × Fin n)).card ≤ 2 := Finset.card_le_two
    have hexp : n / 2 + 2 - 1 - i.val = 1 := by omega
    rw [hexp]; omega
  · simp
  · rw [Finset.card_singleton]
    have hexp : n / 2 + 2 - 1 - i.val = 0 := by omega
    rw [hexp]; omega

private lemma tailSet_enabled {n : ℕ} (hn : 128 ≤ n) (i : Fin (n / 2 + 2))
    (u : Fin n × Fin n) (hu : u ∈ S527 n) (hmem : u ∈ tailSet n hn i) :
    enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u := by
  have hn0 : 0 < n := by omega
  have hdt := queryAB_dist hn i
  let k := n / 2; let d := n / 2; let m := k + 2; let np1 := k / 2 + 2
  dsimp only [tailSet] at hmem
  split_ifs at hmem with h1 h2 h3 h4 h5 h6
  · exact False.elim (Finset.notMem_empty _ hmem)
  · -- fib6!
    let a := (queryAB527 n hn i).1; let b := (queryAB527 n hn i).2
    dsimp only [fib6] at hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · have h1 : cdist n (finShift n hn0 a (n - 1)) a = 1 := by
        have h := cdist_finShift hn0 (finShift n hn0 a (n - 1)) 1 (by omega)
        rwa [finShift_pred_succ hn0 a] at h
      exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h1]) (by dsimp only; rw [h1]; omega) (by dsimp only; rw [h1]; omega)
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · exact enAB_of_a_in hn hu hdt (by dsimp only; rw [cdist_self hn0]; omega)
          (by dsimp only; rw [cdist_self hn0, cdist_finShift hn0 a 1 (by omega)]; omega)
          (by dsimp only; rw [cdist_self hn0]; omega)
      · rcases Finset.mem_insert.mp hmem with rfl | hmem
        · have h1 : cdist n (finShift n hn0 a (n - 1)) a = 1 := by
            have h := cdist_finShift hn0 (finShift n hn0 a (n - 1)) 1 (by omega)
            rwa [finShift_pred_succ hn0 a] at h
          have h2 : cdist n (finShift n hn0 a (n - 1)) (finShift n hn0 a 1) = 2 := by
            have h := cdist_finShift hn0 (finShift n hn0 a (n - 1)) 2 (by omega)
            have hs : finShift n hn0 (finShift n hn0 a (n - 1)) 2 = finShift n hn0 a 1 := by
              rw [finShift_add hn0 a]; apply Fin.ext; dsimp only [finShift]
              have : a.val + (n - 1 + 2) = (a.val + 1) + n := by omega
              rw [this, Nat.add_mod_right]
            rwa [hs] at h
          exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h1, h2]; omega) (by dsimp only; rw [h1, h2]; omega) (by dsimp only; rw [h1]; omega)
        · rcases Finset.mem_insert.mp hmem with rfl | hmem
          · have hcb : cdist n (finShift n hn0 b (n - 2)) b = 2 := by
              have h := cdist_finShift hn0 (finShift n hn0 b (n - 2)) 2 (by omega)
              have hs : finShift n hn0 (finShift n hn0 b (n - 2)) 2 = b := by
                rw [finShift_add hn0 b]; apply Fin.ext; dsimp only [finShift]
                have : b.val + (n - 2 + 2) = b.val + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
              rwa [hs] at h
            have hbc : cdist n b (finShift n hn0 b (n - 2)) = n - 2 := cdist_finShift hn0 b (n - 2) (by omega)
            exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hbc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hbc]; omega)
          · rcases Finset.mem_insert.mp hmem with rfl | hmem
            · have hcb : cdist n (finShift n hn0 b (n - 1)) b = 1 := by
                have h := cdist_finShift hn0 (finShift n hn0 b (n - 1)) 1 (by omega)
                rwa [finShift_pred_succ hn0 b] at h
              have hbc : cdist n (finShift n hn0 b 1) (finShift n hn0 b (n - 1)) = n - 2 := by
                have h := cdist_finShift hn0 (finShift n hn0 b 1) (n - 2) (by omega)
                have hs : finShift n hn0 (finShift n hn0 b 1) (n - 2) = finShift n hn0 b (n - 1) := by
                  rw [finShift_add hn0 b]; congr 1; omega
                rwa [hs] at h
              exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]) (by dsimp only; rw [hcb, hbc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hbc]; omega)
            · obtain rfl := Finset.mem_singleton.mp hmem
              have hcb : cdist n (finShift n hn0 b (n - 2)) b = 2 := by
                have h := cdist_finShift hn0 (finShift n hn0 b (n - 2)) 2 (by omega)
                have hs : finShift n hn0 (finShift n hn0 b (n - 2)) 2 = b := by
                  rw [finShift_add hn0 b]; apply Fin.ext; dsimp only [finShift]
                  have : b.val + (n - 2 + 2) = b.val + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
                rwa [hs] at h
              have hbc : cdist n (finShift n hn0 b 1) (finShift n hn0 b (n - 2)) = n - 3 := by
                have h := cdist_finShift hn0 (finShift n hn0 b 1) (n - 3) (by omega)
                have hs : finShift n hn0 (finShift n hn0 b 1) (n - 3) = finShift n hn0 b (n - 2) := by
                  rw [finShift_add hn0 b]; congr 1; omega
                rwa [hs] at h
              exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hbc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hbc]; omega)
  · -- tail[0]: i = m - 3, ab = (2, d + 1)!
    have hq : queryAB527 n hn i = (⟨2 % n, Nat.mod_lt _ hn0⟩, ⟨(d + 1) % n, Nat.mod_lt _ hn0⟩) := by
      dsimp only [queryAB527, d]
      rw [if_neg h1, if_neg h2, if_pos h3]
    rw [hq] at hdt ⊢
    dsimp only at hdt
    have hcd_nat : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        cdist n ⟨x, hx⟩ ⟨y, hy⟩ = if x ≤ y then y - x else y + n - x := fun x y hx hy => by
      dsimp only [cdist]
      split_ifs with hxy
      · have h1 : (y + n - x) % n = ((y - x) + n) % n := congrArg (· % n) (by omega)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · have h2e : (⟨2 % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h2e] at hdt ⊢
      have h12 : cdist n ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 := by rw [hcd_nat, if_pos (by omega)]
      exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h12]) (by dsimp only; rw [h12]; omega) (by dsimp only; rw [h12]; omega)
    · rcases Finset.mem_insert.mp hmem with rfl | hmem
      · have h2e : (⟨2 % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
        rw [h2e] at hdt ⊢
        have h22 : cdist n ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := cdist_self hn0 _
        have h23 : cdist n ⟨2, by omega⟩ ⟨3, by omega⟩ = 1 := by rw [hcd_nat, if_pos (by omega)]
        exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h22, h23]; omega) (by dsimp only; rw [h22, h23]; omega) (by dsimp only; rw [h22]; omega)
      · rcases Finset.mem_insert.mp hmem with rfl | hmem
        · have h2e : (⟨2 % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [h2e] at hdt ⊢
          have h12 : cdist n ⟨1, by omega⟩ ⟨2, by omega⟩ = 1 := by rw [hcd_nat, if_pos (by omega)]
          have h13 : cdist n ⟨1, by omega⟩ ⟨3, by omega⟩ = 2 := by rw [hcd_nat, if_pos (by omega)]
          exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h12, h13]; omega) (by dsimp only; rw [h12, h13]; omega) (by dsimp only; rw [h12]; omega)
        · obtain rfl := Finset.mem_singleton.mp hmem
          have hd0 : (⟨d % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
          have hd1 : (⟨(d + 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 1, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
          have hd2 : (⟨(d + 2) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 2, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
          have hcb : cdist n ⟨d % n, Nat.mod_lt _ hn0⟩ ⟨(d + 1) % n, Nat.mod_lt _ hn0⟩ = 1 := by
            rw [hd0, hd1, hcd_nat, if_pos (by omega)]; omega
          have hrc : cdist n ⟨(d + 2) % n, Nat.mod_lt _ hn0⟩ ⟨d % n, Nat.mod_lt _ hn0⟩ = n - 2 := by
            rw [hd2, hd0, hcd_nat, if_neg (by omega)]; omega
          exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]) (by dsimp only; rw [hcb, hrc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hrc]; omega)
  · -- tail[1] even: i = m - 2, ab = (0, d + 4)
    obtain rfl := Finset.mem_singleton.mp hmem
    have hq : queryAB527 n hn i = (⟨0 % n, Nat.mod_lt _ hn0⟩, ⟨(d + 4) % n, Nat.mod_lt _ hn0⟩) := by
      dsimp only [queryAB527, d]
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      simp only [h5, ↓reduceIte]
    rw [hq] at hdt ⊢
    dsimp only at hdt
    have hcd_nat : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        cdist n ⟨x, hx⟩ ⟨y, hy⟩ = if x ≤ y then y - x else y + n - x := fun x y hx hy => by
      dsimp only [cdist]
      split_ifs with hxy
      · have h1 : (y + n - x) % n = ((y - x) + n) % n := congrArg (· % n) (by omega)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hd3 : (⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 3, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hd4 : (⟨(d + 4) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 4, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hd5 : (⟨(d + 5) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 5, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hcb : cdist n ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 4) % n, Nat.mod_lt _ hn0⟩ = 1 := by
      rw [hd3, hd4, hcd_nat, if_pos (by omega)]; omega
    have hrc : cdist n ⟨(d + 5) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ = n - 2 := by
      rw [hd5, hd3, hcd_nat, if_neg (by omega)]; omega
    exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]) (by dsimp only; rw [hcb, hrc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hrc]; omega)
  · -- tail[1] odd: i = m - 2, ab = (5, d + 4)
    have hq : queryAB527 n hn i = (⟨5 % n, Nat.mod_lt _ hn0⟩, ⟨(d + 4) % n, Nat.mod_lt _ hn0⟩) := by
      dsimp only [queryAB527, d]
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
      simp only [h5, ↓reduceIte]
    rw [hq] at hdt ⊢
    dsimp only at hdt
    have hcd_nat : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        cdist n ⟨x, hx⟩ ⟨y, hy⟩ = if x ≤ y then y - x else y + n - x := fun x y hx hy => by
      dsimp only [cdist]
      split_ifs with hxy
      · have h1 : (y + n - x) % n = ((y - x) + n) % n := congrArg (· % n) (by omega)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · have h5e : (⟨5 % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨5, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h5e] at hdt ⊢
      have h55 : cdist n ⟨5, by omega⟩ ⟨5, by omega⟩ = 0 := cdist_self hn0 _
      have h56 : cdist n ⟨5, by omega⟩ ⟨6, by omega⟩ = 1 := by rw [hcd_nat, if_pos (by omega)]
      exact enAB_of_a_in hn hu hdt (by dsimp only; rw [h55, h56]; omega) (by dsimp only; rw [h55, h56]; omega) (by dsimp only; rw [h55]; omega)
    · obtain rfl := Finset.mem_singleton.mp hmem
      have hd3 : (⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 3, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
      have hd4 : (⟨(d + 4) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 4, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
      have hd5 : (⟨(d + 5) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 5, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
      have hcb : cdist n ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 4) % n, Nat.mod_lt _ hn0⟩ = 1 := by
        rw [hd3, hd4, hcd_nat, if_pos (by omega)]; omega
      have hrc : cdist n ⟨(d + 5) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ = n - 2 := by
        rw [hd5, hd3, hcd_nat, if_neg (by omega)]; omega
      exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]) (by dsimp only; rw [hcb, hrc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hrc]; omega)
  · exact False.elim (Finset.notMem_empty _ hmem)
  · -- tail[2] odd: i = m - 1, ab = (0, d + 7)
    obtain rfl := Finset.mem_singleton.mp hmem
    have hq : queryAB527 n hn i = (⟨0, hn0⟩, ⟨(d + 7) % n, Nat.mod_lt _ hn0⟩) := by
      dsimp only [queryAB527, d]
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      simp only [h6, ↓reduceIte]
    rw [hq] at hdt ⊢
    dsimp only at hdt
    have hcd_nat : ∀ x y : ℕ, (hx : x < n) → (hy : y < n) →
        cdist n ⟨x, hx⟩ ⟨y, hy⟩ = if x ≤ y then y - x else y + n - x := fun x y hx hy => by
      dsimp only [cdist]
      split_ifs with hxy
      · have h1 : (y + n - x) % n = ((y - x) + n) % n := congrArg (· % n) (by omega)
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have hd6 : (⟨(d + 6) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 6, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hd7 : (⟨(d + 7) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 7, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hd8 : (⟨(d + 8) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨d + 8, by dsimp only [d]; omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by dsimp only [d]; omega))
    have hcb : cdist n ⟨(d + 6) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 7) % n, Nat.mod_lt _ hn0⟩ = 1 := by
      rw [hd6, hd7, hcd_nat, if_pos (by omega)]; omega
    have hrc : cdist n ⟨(d + 8) % n, Nat.mod_lt _ hn0⟩ ⟨(d + 6) % n, Nat.mod_lt _ hn0⟩ = n - 2 := by
      rw [hd8, hd6, hcd_nat, if_neg (by omega)]; omega
    exact enAB_of_b_in hn hu hdt (by dsimp only; rw [hcb]) (by dsimp only; rw [hcb, hrc]; omega) (by dsimp only; rw [hcb]; omega) (by dsimp only; rw [hcb, hrc]; omega)

-- Every u ∈ S527 n is EITHER in some tailSet i (i >= np1) OR enabled by some Phase-1 query (i < np1)!
private lemma every_chord_covered_clean {n : ℕ} (hn : 128 ≤ n) (u : Fin n × Fin n) (hu : u ∈ S527 n) :
    (∃ i : Fin (n / 2 + 2), u ∈ tailSet n hn i) ∨
    (∃ i : Fin (n / 2 + 2), i.val < n / 2 / 2 + 2 ∧
      enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u) := by
  have hn0 : 0 < n := by omega
  let k := n / 2; let d := n / 2; let m := k + 2; let np1 := k / 2 + 2
  have hL := (mem_S527_iff (by omega) u).mp hu
  by_cases hp1 : ∃ i : Fin m, i.val < np1 ∧ enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u
  · exact Or.inr hp1
  · left
    -- Since u is not enabled by Phase 1, L ∈ {1, 2} or L ∈ {n - 3, n - 2}!
    have hnotmid : ¬ (3 ≤ cdist n u.1 u.2 ∧ cdist n u.1 u.2 ≤ n - 4) := fun hm =>
      hp1 (p1_covers_mid hn hu hm.1 hm.2)
    have hnoA : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) → cdist n u.1 u.2 ≤ 2 →
        ¬ cdist n u.1 ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩ ≤ cdist n u.1 u.2 := by
      intro j hj hcond hsh hle
      have hex : ∃ i : Fin m, i.val < np1 ∧ (queryAB527 n hn i).1 = ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩ := by
        by_cases hj5 : j < 5
        · refine ⟨⟨j, by dsimp only [m, k]; omega⟩, by dsimp only [np1, k]; omega, ?_⟩
          simp only [queryAB527, p1J, show j < n / 2 / 2 + 2 by omega, ↓reduceIte, hj5]
        · have hev : j % 2 = 0 := hcond.resolve_left hj5
          let iv := j / 2 + 2
          have hiv : iv < np1 := by dsimp only [iv, np1, k]; omega
          refine ⟨⟨iv, by dsimp only [iv, m, k]; omega⟩, hiv, ?_⟩
          have hiv' : iv < n / 2 / 2 + 2 := hiv
          have hp1j : p1J iv = j := by dsimp only [p1J, iv]; rw [if_neg (by omega)]; omega
          simp only [queryAB527, hiv', ↓reduceIte, hp1j]
      obtain ⟨i, hi, hq⟩ := hex
      have hdt := p1_dist_tight hn i hi
      have hle' : cdist n u.1 (queryAB527 n hn i).1 ≤ cdist n u.1 u.2 := by rw [hq]; exact hle
      apply hp1
      exact ⟨i, hi, enAB_of_a_in hn hu ⟨by omega, by omega⟩ hle' (by omega) (by omega)⟩
    have hnoB : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) → n - 3 ≤ cdist n u.1 u.2 →
        ¬ (1 ≤ cdist n u.2 ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ ∧
           cdist n u.2 ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ ≤ n - cdist n u.1 u.2) := by
      intro j hj hcond hlg ⟨hb1, hb2⟩
      have hex : ∃ i : Fin m, i.val < np1 ∧ (queryAB527 n hn i).2 = ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ := by
        by_cases hj5 : j < 5
        · refine ⟨⟨j, by dsimp only [m, k]; omega⟩, by dsimp only [np1, k]; omega, ?_⟩
          simp only [d, queryAB527, p1J, show j < n / 2 / 2 + 2 by omega, ↓reduceIte, hj5]
        · have hev : j % 2 = 0 := hcond.resolve_left hj5
          let iv := j / 2 + 2
          have hiv : iv < np1 := by dsimp only [iv, np1, k]; omega
          refine ⟨⟨iv, by dsimp only [iv, m, k]; omega⟩, hiv, ?_⟩
          have hiv' : iv < n / 2 / 2 + 2 := hiv
          have hp1j : p1J iv = j := by dsimp only [p1J, iv]; rw [if_neg (by omega)]; omega
          simp only [d, queryAB527, hiv', ↓reduceIte, hp1j]
      obtain ⟨i, hi, hq⟩ := hex
      have hdt := p1_dist_tight hn i hi
      have hb1' : 1 ≤ cdist n u.2 (queryAB527 n hn i).2 := by rw [hq]; exact hb1
      have hb2' : cdist n u.2 (queryAB527 n hn i).2 ≤ n - cdist n u.1 u.2 := by rw [hq]; exact hb2
      apply hp1
      exact ⟨i, hi, enAB_of_b_in hn hu ⟨by omega, by omega⟩ hb1' hb2' (by omega) (by omega)⟩
    -- Helper to show a short chord u with u.1.val ∈ {a-1, a} and u.2.val ∈ {a, a+1} is in fib6 (for odd j >= 5)
    have hfib6_A : ∀ j : ℕ, 5 ≤ j → j < k - 1 → j % 2 = 1 →
        let a : Fin n := ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩
        (u = (finShift n hn0 a (n - 1), a) ∨ u = (a, finShift n hn0 a 1) ∨
         u = (finShift n hn0 a (n - 1), finShift n hn0 a 1)) →
        ∃ i : Fin m, u ∈ tailSet n hn i := by
      intro j hj5 hjk hjodd a hu3
      let iv := np1 + (j - 5) / 2
      have hiv1 : ¬ iv < n / 2 / 2 + 2 := by dsimp only [iv, np1, k]; omega
      have hiv2 : iv < n / 2 + 2 - 3 := by dsimp only [iv, np1, k]; omega
      refine ⟨⟨iv, by dsimp only [m, k]; omega⟩, ?_⟩
      simp only [tailSet, hiv1, hiv2, ↓reduceIte]
      have hqa : (queryAB527 n hn ⟨iv, by omega⟩).1 = a := by
        have heq : 2 * (iv - (n / 2 / 2 + 2)) + 5 = j := by dsimp only [iv, np1, k]; omega
        simp only [queryAB527, hiv1, hiv2, ↓reduceIte, heq, a]
      rw [hqa]
      dsimp only [fib6]
      rcases hu3 with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hfib6_B : ∀ j : ℕ, 5 ≤ j → j < k - 1 → j % 2 = 1 →
        let b : Fin n := ⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩
        (u = (b, finShift n hn0 b (n - 2)) ∨ u = (finShift n hn0 b 1, finShift n hn0 b (n - 1)) ∨
         u = (finShift n hn0 b 1, finShift n hn0 b (n - 2))) →
        ∃ i : Fin m, u ∈ tailSet n hn i := by
      intro j hj5 hjk hjodd b hu3
      let iv := np1 + (j - 5) / 2
      have hiv1 : ¬ iv < n / 2 / 2 + 2 := by dsimp only [iv, np1, k]; omega
      have hiv2 : iv < n / 2 + 2 - 3 := by dsimp only [iv, np1, k]; omega
      refine ⟨⟨iv, by dsimp only [m, k]; omega⟩, ?_⟩
      simp only [tailSet, hiv1, hiv2, ↓reduceIte]
      have hqb : (queryAB527 n hn ⟨iv, by omega⟩).2 = b := by
        have heq : 2 * (iv - (n / 2 / 2 + 2)) + 5 = j := by dsimp only [iv, np1, k]; omega
        simp only [d, queryAB527, hiv1, hiv2, ↓reduceIte, heq, b]
      rw [hqb]
      dsimp only [fib6]
      rcases hu3 with rfl | rfl | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
    -- Now split short (L ∈ {1, 2}) vs long (L ∈ {n-3, n-2})!
    rcases (by omega : cdist n u.1 u.2 ≤ 2 ∨ n - 3 ≤ cdist n u.1 u.2) with hsh | hlg
    · -- Short chord: L ∈ {1, 2}! u.2 = finShift u.1 L!
      have hu1lt := u.1.isLt
      have hu2_eq : u.2 = finShift n hn0 u.1 (cdist n u.1 u.2) := (finShift_cdist hn0 u.1 u.2).symm
      have hnoA_val : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) → baseA527 n j < n →
          ¬ ((u.1.val ≤ baseA527 n j ∧ baseA527 n j ≤ u.1.val + cdist n u.1 u.2) ∨
             (baseA527 n j + n ≤ u.1.val + cdist n u.1 u.2)) := by
        intro j hj hc hlt hbad
        apply hnoA j hj hc hsh
        rcases hbad with ⟨h1, h2⟩ | hwrap
        · have hcd_e : cdist n u.1 ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩ = baseA527 n j - u.1.val := by
            dsimp only [cdist]; rw [Nat.mod_eq_of_lt hlt]
            have : baseA527 n j + n - u.1.val = (baseA527 n j - u.1.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hcd_e]; omega
        · have hcd_e : cdist n u.1 ⟨baseA527 n j % n, Nat.mod_lt _ hn0⟩ = baseA527 n j + n - u.1.val := by
            dsimp only [cdist]; rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
          rw [hcd_e]; omega
      -- First rule out u.1.val = 0 and u.1.val >= n - 2 using j = 0 (baseA = 0)!
      have hnot0 := hnoA_val 0 (by omega) (Or.inl (by omega)) (by simp [baseA527]; omega)
      have hA0 : baseA527 n 0 = 0 := by simp [baseA527]
      rw [hA0] at hnot0
      -- Also j = 1 has baseA = 4!
      have hnot1 := hnoA_val 1 (by omega) (Or.inl (by omega)) (by simp [baseA527]; omega)
      have hA1 : baseA527 n 1 = 4 := by simp [baseA527]
      rw [hA1] at hnot1
      by_cases hlt4 : u.1.val < 4
      · -- u.1.val ∈ {1, 2, 3} and u.1.val + L < 4! So u ∈ {(1,2), (2,3), (1,3)} -> tail[0] (i = m - 3)!
        refine ⟨⟨m - 3, by dsimp only [m, k]; omega⟩, ?_⟩
        dsimp only [tailSet, m, k, np1]
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hu1_opts : (u.1.val = 1 ∧ cdist n u.1 u.2 = 1) ∨ (u.1.val = 2 ∧ cdist n u.1 u.2 = 1) ∨
            (u.1.val = 1 ∧ cdist n u.1 u.2 = 2) := by omega
        rcases hu1_opts with ⟨hr, hl⟩ | ⟨hr, hl⟩ | ⟨hr, hl⟩
        · have heq : u = (⟨1, by omega⟩, ⟨2, by omega⟩) := Prod.ext (Fin.ext hr) (by
            rw [hu2_eq, hl]; apply Fin.ext; dsimp only [finShift]; rw [hr, Nat.mod_eq_of_lt (by omega)])
          rw [heq]; exact Finset.mem_insert_self _ _
        · have heq : u = (⟨2, by omega⟩, ⟨3, by omega⟩) := Prod.ext (Fin.ext hr) (by
            rw [hu2_eq, hl]; apply Fin.ext; dsimp only [finShift]; rw [hr, Nat.mod_eq_of_lt (by omega)])
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have heq : u = (⟨1, by omega⟩, ⟨3, by omega⟩) := Prod.ext (Fin.ext hr) (by
            rw [hu2_eq, hl]; apply Fin.ext; dsimp only [finShift]; rw [hr, Nat.mod_eq_of_lt (by omega)])
          rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · -- u.1.val >= 4! Split by parity of n!
        by_cases hev : n % 2 = 0
        · -- Even n: Phase 1 has 4 (j=1), 6 (j=2), 8 (j=3), 10 (j=4), then 4*t + 2 for even j = 2*t >= 6!
          have hnot2 := hnoA_val 2 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hnot3 := hnoA_val 3 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hnot4 := hnoA_val 4 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hA2 : baseA527 n 2 = 6 := by simp [baseA527, hev]
          have hA3 : baseA527 n 3 = 8 := by simp [baseA527, hev]
          have hA4 : baseA527 n 4 = 10 := by simp [baseA527, hev]
          rw [hA2] at hnot2; rw [hA3] at hnot3; rw [hA4] at hnot4
          -- So u.1.val >= 11! Let t = (u.1.val - 11) / 4, j = 2 * t + 5 (odd >= 5, baseA = 4*t + 12)!
          have hge11 : 11 ≤ u.1.val := by omega
          let t := (u.1.val - 11) / 4
          let j := 2 * t + 5
          have hjb : baseA527 n j = 4 * t + 12 := by dsimp only [baseA527, j]; rw [if_pos hev, if_neg (by omega)]; omega
          -- Check j < k - 1! If j >= k - 1, then j - 1 is even < k - 1 with baseA = 4*t + 10 <= n - 2...
          have hj_even_prev : j - 1 < k - 1 → baseA527 n (j - 1) = 4 * t + 10 := fun _ => by
            dsimp only [baseA527, j]; rw [if_pos hev, if_neg (by omega)]; omega
          have hj_even_next : j + 1 < k - 1 → baseA527 n (j + 1) = 4 * t + 14 := fun _ => by
            dsimp only [baseA527, j]; rw [if_pos hev, if_neg (by omega)]; omega
          have hjk : j < k - 1 := by
            by_contra hge
            -- Then 4*t + 12 >= 2*k = n, so u.1.val >= 4*t + 11 >= n - 1, impossible by hnot0!
            dsimp only [j, t, k] at hge; omega
          have hnot_prev := hnoA_val (j - 1) (by omega) (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_prev (by omega)]; omega)
          rw [hj_even_prev (by omega)] at hnot_prev
          have hupper : u.1.val + cdist n u.1 u.2 ≤ 4 * t + 13 := by
            by_cases hjn : j + 1 < k - 1
            · have hnot_next := hnoA_val (j + 1) hjn (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_next hjn]; omega)
              rw [hj_even_next hjn] at hnot_next; dsimp only [t] at *; omega
            · -- j = k - 2, so 4*t + 12 = n - 2, and hnot0 forbids u.1 + L >= n!
              dsimp only [j, t, k] at hjn hjk hnot0 ⊢; omega
          have hopts : (u.1.val = 4 * t + 11 ∧ cdist n u.1 u.2 = 1) ∨
              (u.1.val = 4 * t + 12 ∧ cdist n u.1 u.2 = 1) ∨
              (u.1.val = 4 * t + 11 ∧ cdist n u.1 u.2 = 2) := by dsimp only [t] at *; omega
          apply hfib6_A j (by dsimp only [j]; omega) hjk (by dsimp only [j]; omega)
          have haval : baseA527 n j % n = 4 * t + 12 := by
            rw [hjb, Nat.mod_eq_of_lt (by dsimp only [j, t, k] at hjk ⊢; omega)]
          rcases hopts with ⟨hr, hl⟩ | ⟨hr, hl⟩ | ⟨hr, hl⟩
          · left; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · dsimp only [finShift]; rw [haval]
              have : 4 * t + 12 + (n - 1) = (4 * t + 11) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hr
            · rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval, Nat.mod_eq_of_lt (by omega)]
          · right; left; refine Prod.ext (Fin.ext (by dsimp only; rw [hr, haval])) (Fin.ext ?_)
            rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval]
          · right; right; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
            · dsimp only [finShift]; rw [haval]
              have : 4 * t + 12 + (n - 1) = (4 * t + 11) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hr
            · rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval]
        · -- Odd n: Phase 1 has 4 (j=1), 7 (j=2), 9 (j=3), 11 (j=4), then 4*t + 3 for even j = 2*t >= 6!
          have hnot2 := hnoA_val 2 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hnot3 := hnoA_val 3 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hnot4 := hnoA_val 4 (by omega) (Or.inl (by omega)) (by simp [baseA527, hev]; omega)
          have hA2 : baseA527 n 2 = 7 := by simp [baseA527, hev]
          have hA3 : baseA527 n 3 = 9 := by simp [baseA527, hev]
          have hA4 : baseA527 n 4 = 11 := by simp [baseA527, hev]
          rw [hA2] at hnot2; rw [hA3] at hnot3; rw [hA4] at hnot4
          by_cases hlt7 : u.1.val < 7
          · -- Must be (5, 6) -> tail[1] (i = m - 2)!
            have hr : u.1.val = 5 := by omega
            have hl : cdist n u.1 u.2 = 1 := by omega
            refine ⟨⟨m - 2, by dsimp only [m, k]; omega⟩, ?_⟩
            dsimp only [tailSet, m, k, np1]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg hev]
            have heq : u = (⟨5, by omega⟩, ⟨6, by omega⟩) := Prod.ext (Fin.ext hr) (by
              rw [hu2_eq, hl]; apply Fin.ext; dsimp only [finShift]; rw [hr, Nat.mod_eq_of_lt (by omega)])
            rw [heq]; exact Finset.mem_insert_self _ _
          · -- u.1.val >= 12! Let t = (u.1.val - 12) / 4, j = 2 * t + 5 (odd >= 5, baseA = 4*t + 13)!
            have hge12 : 12 ≤ u.1.val := by omega
            let t := (u.1.val - 12) / 4
            let j := 2 * t + 5
            have hjb : baseA527 n j = 4 * t + 13 := by
              dsimp only [baseA527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega)]; omega
            have hj_even_prev : j - 1 < k - 1 → baseA527 n (j - 1) = 4 * t + 11 := fun _ => by
              dsimp only [baseA527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega)]; omega
            have hj_even_next : j + 1 < k - 1 → baseA527 n (j + 1) = 4 * t + 15 := fun _ => by
              dsimp only [baseA527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega)]; omega
            have hjk : j < k - 1 := by
              by_contra hge
              dsimp only [j, t, k] at hge; omega
            have hnot_prev := hnoA_val (j - 1) (by omega) (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_prev (by omega)]; omega)
            rw [hj_even_prev (by omega)] at hnot_prev
            have hupper : u.1.val + cdist n u.1 u.2 ≤ 4 * t + 14 := by
              by_cases hjn : j + 1 < k - 1
              · have hnot_next := hnoA_val (j + 1) hjn (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_next hjn]; omega)
                rw [hj_even_next hjn] at hnot_next; dsimp only [t] at *; omega
              · dsimp only [j, t, k] at hjn hjk hnot0 ⊢; omega
            have hopts : (u.1.val = 4 * t + 12 ∧ cdist n u.1 u.2 = 1) ∨
                (u.1.val = 4 * t + 13 ∧ cdist n u.1 u.2 = 1) ∨
                (u.1.val = 4 * t + 12 ∧ cdist n u.1 u.2 = 2) := by dsimp only [t] at *; omega
            apply hfib6_A j (by dsimp only [j]; omega) hjk (by dsimp only [j]; omega)
            have haval : baseA527 n j % n = 4 * t + 13 := by
              rw [hjb, Nat.mod_eq_of_lt (by dsimp only [j, t, k] at hjk ⊢; omega)]
            rcases hopts with ⟨hr, hl⟩ | ⟨hr, hl⟩ | ⟨hr, hl⟩
            · left; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
              · dsimp only [finShift]; rw [haval]
                have : 4 * t + 13 + (n - 1) = (4 * t + 12) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hr
              · rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval, Nat.mod_eq_of_lt (by omega)]
            · right; left; refine Prod.ext (Fin.ext (by dsimp only; rw [hr, haval])) (Fin.ext ?_)
              rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval]
            · right; right; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
              · dsimp only [finShift]; rw [haval]
                have : 4 * t + 13 + (n - 1) = (4 * t + 12) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; exact hr
              · rw [hu2_eq, hl]; dsimp only [finShift]; rw [hr, haval]
    · -- Long chord: L ∈ {n - 3, n - 2}! Let len = n - L ∈ {2, 3}, y = finShift u.2 (n - d)!
      -- Notice u.1 = finShift u.2 len, and u.2 = finShift y d!
      let len := n - cdist n u.1 u.2
      have hlen : len = 2 ∨ len = 3 := by dsimp only [len]; omega
      have hu1_eq : u.1 = finShift n hn0 u.2 len := by
        have hne : u.1 ≠ u.2 := fun h => by rw [h, cdist_self hn0] at hL; omega
        have hsym := cdist_symm_add hn0 u.1 u.2 hne
        have hcd : cdist n u.2 u.1 = len := by dsimp only [len]; omega
        rw [← hcd, finShift_cdist hn0 u.2 u.1]
      let y : Fin n := finShift n hn0 u.2 (n - d)
      have hylt := y.isLt
      have hu2_y : u.2 = finShift n hn0 y d := by
        dsimp only [y]; rw [finShift_add hn0 u.2]
        apply Fin.ext; dsimp only [finShift]
        have : u.2.val + (n - d + d) = u.2.val + n := by dsimp only [d]; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt u.2.isLt]
      have hcd_y : ∀ off : ℕ, (hoff : off < n) →
          cdist n u.2 ⟨(d + off) % n, Nat.mod_lt _ hn0⟩ = cdist n y ⟨off, hoff⟩ := fun off hoff => by
        have hsh : (⟨(d + off) % n, Nat.mod_lt _ hn0⟩ : Fin n) = finShift n hn0 ⟨off, hoff⟩ d := by
          apply Fin.ext; dsimp only [finShift]; rw [Nat.add_comm]
        rw [hu2_y, hsh]
        have h1 : finShift n hn0 (finShift n hn0 y (cdist n (finShift n hn0 y d) (finShift n hn0 ⟨off, hoff⟩ d))) d =
            finShift n hn0 (finShift n hn0 y (cdist n y ⟨off, hoff⟩)) d := by
          rw [finShift_add hn0 y, finShift_add hn0 y, Nat.add_comm _ d, ← finShift_add hn0 y,
            finShift_cdist hn0, ← finShift_add hn0 y, finShift_cdist hn0]
        have h2 := finShift_inj hn0 d h1
        have h3 := congrArg (cdist n y) h2
        rw [cdist_finShift hn0 y _ (cdist_lt hn0 _ _), cdist_finShift hn0 y _ (cdist_lt hn0 _ _)] at h3
        exact h3
      have hnoB_val : ∀ j : ℕ, j < k - 1 → (j < 5 ∨ j % 2 = 0) → baseBOff527 n j < n →
          ¬ ((y.val + 1 ≤ baseBOff527 n j ∧ baseBOff527 n j ≤ y.val + len) ∨
             (baseBOff527 n j + n ≤ y.val + len)) := by
        intro j hj hc hlt hbad
        apply hnoB j hj hc hlg
        rw [hcd_y (baseBOff527 n j) hlt]
        rcases hbad with ⟨h1, h2⟩ | hwrap
        · have hcd_e : cdist n y ⟨baseBOff527 n j, hlt⟩ = baseBOff527 n j - y.val := by
            dsimp only [cdist]
            have : baseBOff527 n j + n - y.val = (baseBOff527 n j - y.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hcd_e]; exact ⟨by omega, by dsimp only [len] at h2; omega⟩
        · have hcd_e : cdist n y ⟨baseBOff527 n j, hlt⟩ = baseBOff527 n j + n - y.val := by
            dsimp only [cdist]; exact Nat.mod_eq_of_lt (by omega)
          rw [hcd_e]; exact ⟨by omega, by dsimp only [len] at hwrap; omega⟩
      -- Use j = 0 (off = 0), j = 1 (off = 3), j = 2 (off = 6)!
      have hnot0 := hnoB_val 0 (by omega) (Or.inl (by omega)) (by simp [baseBOff527]; omega)
      have hnot1 := hnoB_val 1 (by omega) (Or.inl (by omega)) (by simp [baseBOff527]; omega)
      have hnot2 := hnoB_val 2 (by omega) (Or.inl (by omega)) (by simp [baseBOff527]; omega)
      have hB0 : baseBOff527 n 0 = 0 := by simp [baseBOff527]
      have hB1 : baseBOff527 n 1 = 3 := by simp [baseBOff527]
      have hB2 : baseBOff527 n 2 = 6 := by simp [baseBOff527]
      rw [hB0] at hnot0; rw [hB1] at hnot1; rw [hB2] at hnot2
      -- Note: hnot0 says y.val + len < n!
      by_cases hy0 : y.val = 0
      · -- y.val = 0, and hnot1 (off = 3) forbids y.val + len >= 3, so len = 2! u = (d + 2, d) -> tail[0]!
        have hlen2 : len = 2 := by omega
        refine ⟨⟨m - 3, by dsimp only [m, k]; omega⟩, ?_⟩
        dsimp only [tailSet, m, k, np1]
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
        have hu2e : u.2 = ⟨d % n, Nat.mod_lt _ hn0⟩ := by
          rw [hu2_y]; apply Fin.ext; dsimp only [finShift]; rw [hy0, Nat.zero_add]
        have hu1e : u.1 = ⟨(d + 2) % n, Nat.mod_lt _ hn0⟩ := by
          rw [hu1_eq, hlen2, hu2e]; apply Fin.ext; dsimp only [finShift]; rw [Nat.mod_add_mod]
        have hueq : u = (⟨(n / 2 + 2) % n, Nat.mod_lt _ hn0⟩, ⟨n / 2 % n, Nat.mod_lt _ hn0⟩) := Prod.ext hu1e hu2e
        rw [hueq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      · by_cases hy3 : y.val = 3
        · -- y.val = 3, hnot2 (off = 6) forces len = 2! u = (d + 5, d + 3) -> tail[1]!
          have hlen2 : len = 2 := by omega
          refine ⟨⟨m - 2, by dsimp only [m, k]; omega⟩, ?_⟩
          dsimp only [tailSet, m, k, np1]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
          have hu2e : u.2 = ⟨(d + 3) % n, Nat.mod_lt _ hn0⟩ := by
            rw [hu2_y]; apply Fin.ext; dsimp only [finShift]; rw [hy3, Nat.add_comm]
          have hu1e : u.1 = ⟨(d + 5) % n, Nat.mod_lt _ hn0⟩ := by
            rw [hu1_eq, hlen2, hu2e]; apply Fin.ext; dsimp only [finShift]; rw [Nat.mod_add_mod]
          have hueq : u = (⟨(n / 2 + 5) % n, Nat.mod_lt _ hn0⟩, ⟨(n / 2 + 3) % n, Nat.mod_lt _ hn0⟩) := Prod.ext hu1e hu2e
          rw [hueq]; split_ifs
          · exact Finset.mem_singleton_self _
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · -- Now y.val >= 6 (since y=1,2 hit 3; y=4,5 hit 6)! Split by parity of n!
          by_cases hev : n % 2 = 0
          · have hnot3 := hnoB_val 3 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
            have hnot4 := hnoB_val 4 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
            have hB3 : baseBOff527 n 3 = 8 := by simp [baseBOff527, hev]
            have hB4 : baseBOff527 n 4 = 10 := by simp [baseBOff527, hev]
            rw [hB3] at hnot3; rw [hB4] at hnot4
            have hge10 : 10 ≤ y.val := by omega
            let t := (y.val - 10) / 4
            let j := 2 * t + 5
            have hjb : baseBOff527 n j = 4 * t + 12 := by
              dsimp only [baseBOff527, j]; rw [if_pos hev, if_neg (by omega), if_neg (by omega)]; omega
            have hj_even_prev : j - 1 < k - 1 → baseBOff527 n (j - 1) = 4 * t + 10 := fun _ => by
              dsimp only [baseBOff527, j]; rw [if_pos hev, if_neg (by omega), if_neg (by omega)]; omega
            have hj_even_next : j + 1 < k - 1 → baseBOff527 n (j + 1) = 4 * t + 14 := fun _ => by
              dsimp only [baseBOff527, j]; rw [if_pos hev, if_neg (by omega), if_neg (by omega)]; omega
            have hjk : j < k - 1 := by
              by_contra hge
              dsimp only [j, t, k] at hge; omega
            have hnot_prev := hnoB_val (j - 1) (by omega) (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_prev (by omega)]; omega)
            rw [hj_even_prev (by omega)] at hnot_prev
            have hupper : y.val + len ≤ 4 * t + 13 := by
              by_cases hjn : j + 1 < k - 1
              · have hnot_next := hnoB_val (j + 1) hjn (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_next hjn]; omega)
                rw [hj_even_next hjn] at hnot_next; dsimp only [t] at *; omega
              · dsimp only [j, t, k] at hjn hjk hnot0 ⊢; omega
            have hopts : (y.val = 4 * t + 10 ∧ len = 2) ∨ (y.val = 4 * t + 11 ∧ len = 2) ∨
                (y.val = 4 * t + 10 ∧ len = 3) := by dsimp only [t] at *; omega
            apply hfib6_B j (by dsimp only [j]; omega) hjk (by dsimp only [j]; omega)
            have hbv : (⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d := by
              apply Fin.ext; dsimp only [finShift]; rw [hjb, Nat.add_comm]
            rw [hbv]
            rcases hopts with ⟨hyv, hl⟩ | ⟨hyv, hl⟩ | ⟨hyv, hl⟩
            · left; refine Prod.ext ?_ ?_
              · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                  _ = finShift n hn0 (finShift n hn0 y d) 2 := by rw [hu2_y, hl]
                  _ = finShift n hn0 y (d + 2) := finShift_add hn0 y d 2
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d := by
                      apply Fin.ext; change (y.val + (d + 2)) % n = (4 * t + 12 + d) % n
                      rw [hyv]; congr 1; omega
              · calc u.2 = finShift n hn0 y d := hu2_y
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 2)) := by
                      apply Fin.ext; change (y.val + d) % n = (4 * t + 12 + (d + (n - 2))) % n
                      rw [hyv]
                      have : 4 * t + 12 + (d + (n - 2)) = (4 * t + 10 + d) + n := by omega
                      rw [this, Nat.add_mod_right]
                  _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 2) :=
                      (finShift_add hn0 _ d (n - 2)).symm
            · right; left; refine Prod.ext ?_ ?_
              · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                  _ = finShift n hn0 (finShift n hn0 y d) 2 := by rw [hu2_y, hl]
                  _ = finShift n hn0 y (d + 2) := finShift_add hn0 y d 2
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + 1) := by
                      apply Fin.ext; change (y.val + (d + 2)) % n = (4 * t + 12 + (d + 1)) % n
                      rw [hyv]; congr 1; omega
                  _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) 1 :=
                      (finShift_add hn0 _ d 1).symm
              · calc u.2 = finShift n hn0 y d := hu2_y
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 1)) := by
                      apply Fin.ext; change (y.val + d) % n = (4 * t + 12 + (d + (n - 1))) % n
                      rw [hyv]
                      have : 4 * t + 12 + (d + (n - 1)) = (4 * t + 11 + d) + n := by omega
                      rw [this, Nat.add_mod_right]
                  _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 1) :=
                      (finShift_add hn0 _ d (n - 1)).symm
            · right; right; refine Prod.ext ?_ ?_
              · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                  _ = finShift n hn0 (finShift n hn0 y d) 3 := by rw [hu2_y, hl]
                  _ = finShift n hn0 y (d + 3) := finShift_add hn0 y d 3
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + 1) := by
                      apply Fin.ext; change (y.val + (d + 3)) % n = (4 * t + 12 + (d + 1)) % n
                      rw [hyv]; congr 1; omega
                  _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) 1 :=
                      (finShift_add hn0 _ d 1).symm
              · calc u.2 = finShift n hn0 y d := hu2_y
                  _ = finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 2)) := by
                      apply Fin.ext; change (y.val + d) % n = (4 * t + 12 + (d + (n - 2))) % n
                      rw [hyv]
                      have : 4 * t + 12 + (d + (n - 2)) = (4 * t + 10 + d) + n := by omega
                      rw [this, Nat.add_mod_right]
                  _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 12, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 2) :=
                      (finShift_add hn0 _ d (n - 2)).symm
          · -- Odd n: baseBOff has 6 (2), 9 (3), 11 (4), then 4*t + 3 for even j = 2*t!
            have hnot3 := hnoB_val 3 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
            have hnot4 := hnoB_val 4 (by omega) (Or.inl (by omega)) (by simp [baseBOff527, hev]; omega)
            have hB3 : baseBOff527 n 3 = 9 := by simp [baseBOff527, hev]
            have hB4 : baseBOff527 n 4 = 11 := by simp [baseBOff527, hev]
            rw [hB3] at hnot3; rw [hB4] at hnot4
            by_cases hy6 : y.val = 6
            · -- y.val = 6, hnot3 (off = 9) forces len = 2! u = (d + 8, d + 6) -> tail[2] (i = m - 1)!
              have hlen2 : len = 2 := by omega
              refine ⟨⟨m - 1, by dsimp only [m, k]; omega⟩, ?_⟩
              simp only [tailSet, show ¬ m - 1 < n / 2 / 2 + 2 by dsimp only [m, k]; omega,
                show ¬ m - 1 < n / 2 + 2 - 3 by dsimp only [m, k]; omega,
                show ¬ m - 1 = n / 2 + 2 - 3 by dsimp only [m, k]; omega,
                show ¬ m - 1 = n / 2 + 2 - 2 by dsimp only [m, k]; omega, hev, ↓reduceIte]
              have hu2e : u.2 = ⟨(d + 6) % n, Nat.mod_lt _ hn0⟩ := by
                rw [hu2_y]; apply Fin.ext; dsimp only [finShift]; rw [hy6, Nat.add_comm]
              have hu1e : u.1 = ⟨(d + 8) % n, Nat.mod_lt _ hn0⟩ := by
                rw [hu1_eq, hlen2, hu2e]; apply Fin.ext; dsimp only [finShift]; rw [Nat.mod_add_mod]
              have hueq : u = (⟨(d + 8) % n, Nat.mod_lt _ hn0⟩, ⟨(d + 6) % n, Nat.mod_lt _ hn0⟩) := Prod.ext hu1e hu2e
              rw [hueq]; exact Finset.mem_singleton_self _
            · -- y.val >= 11! Let t = (y.val - 11) / 4, j = 2 * t + 5 (baseBOff = 4*t + 13)!
              have hge11 : 11 ≤ y.val := by omega
              let t := (y.val - 11) / 4
              let j := 2 * t + 5
              have hjb : baseBOff527 n j = 4 * t + 13 := by
                dsimp only [baseBOff527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
              have hj_even_prev : j - 1 < k - 1 → baseBOff527 n (j - 1) = 4 * t + 11 := fun _ => by
                dsimp only [baseBOff527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
              have hj_even_next : j + 1 < k - 1 → baseBOff527 n (j + 1) = 4 * t + 15 := fun _ => by
                dsimp only [baseBOff527, j]; rw [if_neg hev, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
              have hjk : j < k - 1 := by
                by_contra hge
                dsimp only [j, t, k] at hge; omega
              have hnot_prev := hnoB_val (j - 1) (by omega) (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_prev (by omega)]; omega)
              rw [hj_even_prev (by omega)] at hnot_prev
              have hupper : y.val + len ≤ 4 * t + 14 := by
                by_cases hjn : j + 1 < k - 1
                · have hnot_next := hnoB_val (j + 1) hjn (Or.inr (by dsimp only [j]; omega)) (by rw [hj_even_next hjn]; omega)
                  rw [hj_even_next hjn] at hnot_next; dsimp only [t] at *; omega
                · dsimp only [j, t, k] at hjn hjk hnot0 ⊢; omega
              have hopts : (y.val = 4 * t + 11 ∧ len = 2) ∨ (y.val = 4 * t + 12 ∧ len = 2) ∨
                  (y.val = 4 * t + 11 ∧ len = 3) := by dsimp only [t] at *; omega
              apply hfib6_B j (by dsimp only [j]; omega) hjk (by dsimp only [j]; omega)
              have hbv : (⟨(d + baseBOff527 n j) % n, Nat.mod_lt _ hn0⟩ : Fin n) =
                  finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d := by
                apply Fin.ext; dsimp only [finShift]; rw [hjb, Nat.add_comm]
              rw [hbv]
              rcases hopts with ⟨hyv, hl⟩ | ⟨hyv, hl⟩ | ⟨hyv, hl⟩
              · left; refine Prod.ext ?_ ?_
                · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                    _ = finShift n hn0 (finShift n hn0 y d) 2 := by rw [hu2_y, hl]
                    _ = finShift n hn0 y (d + 2) := finShift_add hn0 y d 2
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d := by
                        apply Fin.ext; change (y.val + (d + 2)) % n = (4 * t + 13 + d) % n
                        rw [hyv]; congr 1; omega
                · calc u.2 = finShift n hn0 y d := hu2_y
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 2)) := by
                        apply Fin.ext; change (y.val + d) % n = (4 * t + 13 + (d + (n - 2))) % n
                        rw [hyv]
                        have : 4 * t + 13 + (d + (n - 2)) = (4 * t + 11 + d) + n := by omega
                        rw [this, Nat.add_mod_right]
                    _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 2) :=
                        (finShift_add hn0 _ d (n - 2)).symm
              · right; left; refine Prod.ext ?_ ?_
                · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                    _ = finShift n hn0 (finShift n hn0 y d) 2 := by rw [hu2_y, hl]
                    _ = finShift n hn0 y (d + 2) := finShift_add hn0 y d 2
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + 1) := by
                        apply Fin.ext; change (y.val + (d + 2)) % n = (4 * t + 13 + (d + 1)) % n
                        rw [hyv]; congr 1; omega
                    _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) 1 :=
                        (finShift_add hn0 _ d 1).symm
                · calc u.2 = finShift n hn0 y d := hu2_y
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 1)) := by
                        apply Fin.ext; change (y.val + d) % n = (4 * t + 13 + (d + (n - 1))) % n
                        rw [hyv]
                        have : 4 * t + 13 + (d + (n - 1)) = (4 * t + 12 + d) + n := by omega
                        rw [this, Nat.add_mod_right]
                    _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 1) :=
                        (finShift_add hn0 _ d (n - 1)).symm
              · right; right; refine Prod.ext ?_ ?_
                · calc u.1 = finShift n hn0 u.2 len := hu1_eq
                    _ = finShift n hn0 (finShift n hn0 y d) 3 := by rw [hu2_y, hl]
                    _ = finShift n hn0 y (d + 3) := finShift_add hn0 y d 3
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + 1) := by
                        apply Fin.ext; change (y.val + (d + 3)) % n = (4 * t + 13 + (d + 1)) % n
                        rw [hyv]; congr 1; omega
                    _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) 1 :=
                        (finShift_add hn0 _ d 1).symm
                · calc u.2 = finShift n hn0 y d := hu2_y
                    _ = finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ (d + (n - 2)) := by
                        apply Fin.ext; change (y.val + d) % n = (4 * t + 13 + (d + (n - 2))) % n
                        rw [hyv]
                        have : 4 * t + 13 + (d + (n - 2)) = (4 * t + 11 + d) + n := by omega
                        rw [this, Nat.add_mod_right]
                    _ = finShift n hn0 (finShift n hn0 ⟨4 * t + 13, by dsimp only [j, t, k] at hjk ⊢; omega⟩ d) (n - 2) :=
                        (finShift_add hn0 _ d (n - 2)).symm

private lemma adapt_ub_527 {n : ℕ} (hn : 128 ≤ n) :
    ∃ (ask : ℕ → List Bool → Finset (Fin n × Fin n)) (decode : List Bool → Finset (Fin n × Fin n)),
      ∀ X ⊆ S527 n, X.card ≤ 1 → ∀ y : Fin (n / 2 + 2) → Bool,
        let w := List.ofFn y
        (∀ i : Fin (n / 2 + 2), y i = @decide (pm527 ((F527 n ∪ X) ∩ ask i.val (w.take i.val))) (Classical.propDecidable _)) →
          decode w = X := by
  have hn0 : 0 < n := by omega
  let m := n / 2 + 2
  let np1 := n / 2 / 2 + 2
  let R : Fin m → Finset (Fin n) := fun i => R_ab n (queryAB527 n hn i).1 (queryAB527 n hn i).2
  let C : Fin m → Finset (Fin n) := fun i => C_ab n (queryAB527 n hn i).1 (queryAB527 n hn i).2
  let assign : (Fin n × Fin n) → Fin m := fun u =>
    @dite _ (∃ i : Fin m, i.val < np1 ∧ enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u)
      (Classical.propDecidable _) (fun h1 => h1.choose) (fun _ =>
        @dite _ (∃ i : Fin m, u ∈ tailSet n hn i) (Classical.propDecidable _)
          (fun h2 => h2.choose) (fun _ => ⟨0, by dsimp only [m]; omega⟩))
  refine adapt_of_assign R C (fun i => card_R_ab_add_C_ab hn0 _ _) assign ?_ ?_
  · intro u hu
    dsimp only [assign]
    by_cases h1 : ∃ i : Fin m, i.val < np1 ∧ enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u
    · rw [dite_eq_left h1]
      exact pm_insert_of_enAB (by omega) hu h1.choose_spec.2
    · rw [dite_eq_right h1]
      by_cases h2 : ∃ i : Fin m, u ∈ tailSet n hn i
      · rw [dite_eq_left h2]
        exact pm_insert_of_enAB (by omega) hu (tailSet_enabled hn h2.choose u hu h2.choose_spec)
      · exfalso
        rcases every_chord_covered_clean hn u hu with ht | hp
        · exact h2 ht
        · exact h1 hp
  · intro i
    by_cases hi : i.val < np1
    · -- Phase 1: fiber <= n * n <= 2^(n/4) <= 2^(m - 1 - i)!
      have hcard_le : ((S527 n).filter fun u => assign u = i).card ≤ n * n := by
        calc ((S527 n).filter fun u => assign u = i).card
            ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n * n := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      have hexp : n / 4 ≤ m - 1 - i.val := by dsimp only [m, np1] at hi ⊢; omega
      exact le_trans hcard_le (le_trans (sq_le_two_pow_quarter hn) (Nat.pow_le_pow_right (by norm_num) hexp))
    · -- Phase 2 or tail: every u with assign u = i must lie in tailSet n hn i!
      have hsub : ((S527 n).filter fun u => assign u = i) ⊆ tailSet n hn i := by
        intro u hu
        obtain ⟨huS, heq⟩ := Finset.mem_filter.mp hu
        dsimp only [assign] at heq
        by_cases h1 : ∃ i : Fin m, i.val < np1 ∧ enAB n (queryAB527 n hn i).1 (queryAB527 n hn i).2 u
        · rw [dite_eq_left h1] at heq
          exfalso
          have hlt := h1.choose_spec.1
          rw [heq] at hlt; exact hi hlt
        · rw [dite_eq_right h1] at heq
          by_cases h2 : ∃ i : Fin m, u ∈ tailSet n hn i
          · rw [dite_eq_left h2] at heq
            rw [← heq]; exact h2.choose_spec
          · rw [dite_eq_right h2] at heq
            exfalso
            have hv : 0 = i.val := congrArg Fin.val heq
            dsimp only [np1] at hi; omega
      exact le_trans (Finset.card_le_card hsub) (tailSet_card_le hn i)

-- =========================================================================
-- Assemble main_527 + Classical Bridge!
-- =========================================================================
private lemma main_527 (n : ℕ) (hn : 4 ≤ n) :
    let E := Fin n × Fin n
    let F := (Finset.univ : Finset E).filter (fun u => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)
    let S := Finset.univ \ F
    let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
    let identify := fun (m : ℕ) (adapt : Bool) =>
      ∃ (ask : ℕ → List Bool → Finset E) (decode : List Bool → Finset E),
        ∀ X ⊆ S, X.card ≤ 1 → ∀ y : Fin m → Bool,
          let w := List.ofFn y
          (∀ i : Fin m, y i = @decide (pm ((F ∪ X) ∩
            ask i.val (if adapt then w.take i.val else []))) (Classical.propDecidable _)) → decode w = X
    (∀ m : ℕ, identify m true → n / 2 + 2 ≤ m) ∧
    (128 ≤ n → ∀ m : ℕ, identify m true ↔ n / 2 + 2 ≤ m) ∧
    identify n false ∧ (∀ m : ℕ, identify m false → 4 * n ≤ 5 * m) := by
  intro E F S pm identify
  have h1 : ∀ m : ℕ, identify m true → n / 2 + 2 ≤ m := fun m hm => by
    dsimp only [identify, ↓reduceIte] at hm
    exact adaptive_lb_527 hn hm
  have h2 : 128 ≤ n → ∀ m : ℕ, identify m true ↔ n / 2 + 2 ≤ m := fun hn128 m =>
    ⟨h1 m, fun hle => by
      dsimp only [identify, ↓reduceIte]
      exact adapt_mono_527 hle (adapt_ub_527 hn128)⟩
  have h3 : identify n false := by
    dsimp only [identify, Bool.false_eq_true, ↓reduceIte]
    exact nonadapt_ub_527 hn
  have h4 : ∀ m : ℕ, identify m false → 4 * n ≤ 5 * m := fun m hm => by
    dsimp only [identify, Bool.false_eq_true, ↓reduceIte] at hm
    exact nonadapt_lb_527 hn hm
  exact ⟨h1, h2, h3, h4⟩

private def std_dE527 (n : ℕ) : DecidableEq (Fin n × Fin n) := inferInstance
private def std_dF527 (n : ℕ) : DecidablePred (fun u : Fin n × Fin n => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n) := inferInstance
private noncomputable def std_dpm527 (n : ℕ) :
    ∀ A : Finset (Fin n × Fin n), Decidable (∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, (i, p i) ∈ A) :=
  fun _ => Classical.propDecidable _
private def std_dadapt527 : ∀ adapt : Bool, Decidable (adapt = true) := fun _ => inferInstance

private lemma bridge_527 (n : ℕ) (hn : 4 ≤ n)
    (dE : DecidableEq (Fin n × Fin n))
    (dF : DecidablePred (fun u : Fin n × Fin n => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n))
    (dpm : ∀ A : Finset (Fin n × Fin n), Decidable (∃ p : Equiv.Perm (Fin n), ∀ i : Fin n, (i, p i) ∈ A))
    (dadapt : ∀ adapt : Bool, Decidable (adapt = true)) :
    letI := dE
    let E := Fin n × Fin n
    let F := @Finset.filter _ (fun u : E => u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n) dF Finset.univ
    let S := Finset.univ \ F
    let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
    let identify := fun (m : ℕ) (adapt : Bool) =>
      ∃ (ask : ℕ → List Bool → Finset E) (decode : List Bool → Finset E),
        ∀ X ⊆ S, X.card ≤ 1 → ∀ y : Fin m → Bool,
          let w := List.ofFn y
          (∀ i : Fin m, y i = @decide (pm ((F ∪ X) ∩
            ask i.val (@ite _ (adapt = true) (dadapt adapt) (w.take i.val) []))) (dpm _)) → decode w = X
    (∀ m : ℕ, identify m true → n / 2 + 2 ≤ m) ∧
    (128 ≤ n → ∀ m : ℕ, identify m true ↔ n / 2 + 2 ≤ m) ∧
    identify n false ∧ (∀ m : ℕ, identify m false → 4 * n ≤ 5 * m) := by
  have hdE : dE = std_dE527 n := Subsingleton.elim _ _
  subst hdE
  have hdF : dF = std_dF527 n := funext fun _ => Subsingleton.elim _ _
  subst hdF
  have hdpm : dpm = std_dpm527 n := funext fun _ => Subsingleton.elim _ _
  subst hdpm
  have hda : dadapt = std_dadapt527 := funext fun _ => Subsingleton.elim _ _
  subst hda
  exact main_527 n hn

private lemma main_proof :
    letI : ∀ a : Prop, Decidable a := Classical.propDecidable
    ∀ n : Nat, 4 ≤ n →
      let E := Fin n × Fin n
      let F := (Finset.univ : Finset E).filter (fun u =>
        u.1 = u.2 ∨ u.1.val = (u.2.val + 1) % n)
      let S := Finset.univ \ F
      let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i, p i) ∈ A
      let identify := fun (m : Nat) (adapt : Bool) =>
        ∃ (ask : Nat → List Bool → Finset E) (decode : List Bool → Finset E),
          ∀ X ⊆ S, X.card ≤ 1 → ∀ y : Fin m → Bool,
            let w := List.ofFn y
            (∀ i : Fin m, y i = decide (pm ((F ∪ X) ∩
              ask i.val (if adapt then w.take i.val else [])))) → decode w = X
      (∀ m : Nat, identify m true → n / 2 + 2 ≤ m) ∧
      (128 ≤ n → ∀ m : Nat, identify m true ↔ n / 2 + 2 ≤ m) ∧
      identify n false ∧ (∀ m : Nat, identify m false → 4 * n ≤ 5 * m) := by
  letI : ∀ a : Prop, Decidable a := Classical.propDecidable
  intro n hn
  exact bridge_527 n hn _ _ _ _

end PEqualNP.Outside.L_pcx_527

theorem PEqualNP.Outside.L_pcx_527 : letI : ∀ a : Prop, Decidable a := Classical.propDecidable
∀ n : Nat, 4 ≤ n →
  let E := Fin n × Fin n
  let F := (Finset.univ : Finset E).filter (fun u =>
    u.1 = u.2 ∨ u.1.val = (u.2.val+1) % n)
  let S := Finset.univ \ F
  let pm := fun A : Finset E => ∃ p : Equiv.Perm (Fin n), ∀ i, (i,p i) ∈ A
  let identify := fun (m : Nat) (adapt : Bool) =>
    ∃ (ask : Nat → List Bool → Finset E) (decode : List Bool → Finset E),
      ∀ X ⊆ S, X.card ≤ 1 → ∀ y : Fin m → Bool,
        let w := List.ofFn y
        (∀ i : Fin m, y i = decide (pm ((F ∪ X) ∩
          ask i.val (if adapt then w.take i.val else [])))) → decode w = X
  (∀ m : Nat, identify m true → n/2+2 ≤ m) ∧
  (128 ≤ n → ∀ m : Nat, identify m true ↔ n/2+2 ≤ m) ∧
  identify n false ∧ (∀ m : Nat, identify m false → 4*n ≤ 5*m) :=
  PEqualNP.Outside.L_pcx_527.main_proof
