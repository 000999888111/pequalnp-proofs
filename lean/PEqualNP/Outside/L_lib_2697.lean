import PEqualNP.Defs
import Mathlib

namespace PEqualNP.Outside.L_lib_2697_aux

open Classical

-- =========================================================================
-- Core definitions matching the theorem statement
-- =========================================================================

def IsCov {d : ℕ} (E : Finset (Fin d × Fin d)) (T : Finset (Fin d)) : Prop :=
  ∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T

noncomputable def MinCovCount {d n : ℕ} (V : Finset (Fin d)) (E : Finset (Fin d × Fin d))
    (Pset : Finset (Fin n)) (p : Fin n → Fin d) (X : Finset (Fin n)) : ℕ :=
  (V.powerset.filter (fun T =>
    IsCov E T ∧ Pset.filter (fun i => p i ∉ T) = X ∧
    ∀ U ∈ V.powerset, IsCov E U → T.card ≤ U.card)).card

def Host (n D k e : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∃ (d : ℕ) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
      (p : Fin n → Fin d),
    d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
    (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
    Function.Injective p ∧ ∀ X : Finset (Fin n),
      MinCovCount Finset.univ E Finset.univ p X = m X

-- =========================================================================
-- Section 1: Elementary arithmetic & primeFactorsList superadditivity
-- =========================================================================

section Arith

private lemma perm_primeFactorsList_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.Perm (a.primeFactorsList ++ b.primeFactorsList) := by
  refine (Nat.primeFactorsList_unique ?_ ?_).symm
  · rw [List.prod_append, Nat.prod_primeFactorsList ha, Nat.prod_primeFactorsList hb]
  · intro q hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact Nat.prime_of_mem_primeFactorsList h1
    · exact Nat.prime_of_mem_primeFactorsList h2

private lemma sum_map_primeFactorsList_mul (f : ℕ → ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((a * b).primeFactorsList.map f).sum =
      (a.primeFactorsList.map f).sum + (b.primeFactorsList.map f).sum := by
  have hperm := (perm_primeFactorsList_mul ha hb).map f
  rw [hperm.sum_eq, List.map_append, List.sum_append]

private lemma sum_map_primeFactorsList_le (f : ℕ → ℕ) (hf1 : f 1 = 0)
    (hsuper : ∀ x y, 2 ≤ x → 2 ≤ y → f x + f y ≤ f (x * y)) :
    ∀ n : ℕ, 1 ≤ n → (n.primeFactorsList.map f).sum ≤ f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp [hf1]
    · by_cases hp : n.Prime
      · rw [Nat.primeFactorsList_prime hp]; simp
      · let q := n.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqdvd : q ∣ n := Nat.minFac_dvd n
        rcases hqdvd with ⟨m, hqm⟩
        have hqm' : q * m = n := hqm.symm
        have hq2 : 2 ≤ q := hqp.two_le
        have hm2 : 2 ≤ m := by
          by_contra hm
          have h01 : m = 0 ∨ m = 1 := by omega
          rcases h01 with hm0 | hm1
          · rw [hm0, mul_zero] at hqm'; omega
          · rw [hm1, mul_one] at hqm'; exact hp (hqm' ▸ hqp)
        have hmlt : m < n := by
          have : 1 * m < q * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          rw [one_mul, hqm'] at this; exact this
        have hqm : q * m = n := hqm'
        rw [← hqm, sum_map_primeFactorsList_mul f (by omega) (by omega),
          Nat.primeFactorsList_prime hqp]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have ihm := ih m hmlt (by omega)
        have hsup := hsuper q m hq2 hm2
        omega

private lemma sum_map_primeFactorsList_prod_le (f : ℕ → ℕ) (hf1 : f 1 = 0)
    (hsuper : ∀ x y, 2 ≤ x → 2 ≤ y → f x + f y ≤ f (x * y)) :
    ∀ L : List ℕ, (∀ q ∈ L, 1 ≤ q) →
      (L.prod.primeFactorsList.map f).sum ≤ (L.map f).sum := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons q qs ih =>
    intro hpos
    have hq1 : 1 ≤ q := hpos q (List.mem_cons_self ..)
    have hqs1 : ∀ x ∈ qs, 1 ≤ x := fun x hx => hpos x (List.mem_cons_of_mem q hx)
    have hqsp : 1 ≤ qs.prod := by
      clear ih hq1 hpos
      induction qs with
      | nil => simp
      | cons y ys ihy =>
        have hy := hqs1 y (List.mem_cons_self ..)
        have hys := ihy (fun x hx => hqs1 x (List.mem_cons_of_mem y hx))
        simp only [List.prod_cons]
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    simp only [List.prod_cons, List.map_cons, List.sum_cons]
    rw [sum_map_primeFactorsList_mul f (by omega) (by omega)]
    have h1 := sum_map_primeFactorsList_le f hf1 hsuper q hq1
    have h2 := ih hqs1
    omega

private lemma gcd_prod_table_eq_one {n : ℕ} (a b : Fin n → ℕ)
    (hcop : ∀ i, Nat.gcd (a i) (b i) = 1) :
    (Finset.univ : Finset (Finset (Fin n))).gcd
      (fun X => (Finset.univ : Finset (Fin n)).prod (fun i => if i ∈ X then a i else b i)) = 1 := by
  set d := (Finset.univ : Finset (Finset (Fin n))).gcd
    (fun X => (Finset.univ : Finset (Fin n)).prod (fun i => if i ∈ X then a i else b i))
  by_contra hd1
  rcases Nat.exists_prime_and_dvd hd1 with ⟨q, hqp, hqdvd⟩
  let X0 : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (q ∣ a i))
  have hqdvd_prod : q ∣ (Finset.univ : Finset (Fin n)).prod (fun i => if i ∈ X0 then a i else b i) :=
    hqdvd.trans (Finset.gcd_dvd (Finset.mem_univ X0))
  have hpdvd : ∀ (s : Finset (Fin n)) (f : Fin n → ℕ), q ∣ s.prod f → ∃ i ∈ s, q ∣ f i := by
    intro s f
    induction s using Finset.induction with
    | empty => intro h; exact absurd h hqp.not_dvd_one
    | @insert x s hx ih =>
      intro h
      rw [Finset.prod_insert hx] at h
      rcases hqp.dvd_mul.mp h with h1 | h2
      · exact ⟨x, Finset.mem_insert_self _ _, h1⟩
      · rcases ih h2 with ⟨y, hy, hyq⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, hyq⟩
  rcases hpdvd Finset.univ _ hqdvd_prod with ⟨i, _, hi⟩
  by_cases hqa : q ∣ a i
  · have hiX : i ∉ X0 := fun h => (Finset.mem_filter.mp h).2 hqa
    rw [if_neg hiX] at hi
    have hq1 : q ∣ 1 := by
      rw [← hcop i]
      exact Nat.dvd_gcd hqa hi
    exact hqp.not_dvd_one hq1
  · have hiX : i ∈ X0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa⟩
    rw [if_pos hiX] at hi
    exact hqa hi

private lemma finset_gcd_mul_left {α : Type*} (s : Finset α) (c : ℕ) (f : α → ℕ) :
    s.gcd (fun x => c * f x) = c * s.gcd f := by
  refine Nat.dvd_antisymm ?_ ?_
  · by_cases hc : c = 0
    · subst hc; simp
    · have hd1 : c ∣ s.gcd (fun x => c * f x) :=
        Finset.dvd_gcd (fun x _ => dvd_mul_right c (f x))
      rcases hd1 with ⟨r, hr⟩
      rw [hr]
      refine Nat.mul_dvd_mul_left c (Finset.dvd_gcd ?_)
      intro x hx
      have h2 := Finset.gcd_dvd (f := fun x => c * f x) hx
      rw [hr] at h2
      exact (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hc)).mp h2
  · refine Finset.dvd_gcd ?_
    intro x hx
    exact Nat.mul_dvd_mul_left c (Finset.gcd_dvd hx)

private lemma coprime_div_gcd {x y : ℕ} (hx : 0 < x) :
    Nat.gcd (x / Nat.gcd x y) (y / Nat.gcd x y) = 1 :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left y hx)

end Arith

-- =========================================================================
-- Section 2: Component factorization of MinCovCount
-- =========================================================================

section CompFactor

private lemma minCovCount_split {d n : ℕ}
    (V1 V2 : Finset (Fin d)) (hdisjV : Disjoint V1 V2)
    (E1 E2 : Finset (Fin d × Fin d))
    (hE1 : ∀ z ∈ E1, z.1 ∈ V1 ∧ z.2 ∈ V1)
    (hE2 : ∀ z ∈ E2, z.1 ∈ V2 ∧ z.2 ∈ V2)
    (P1 P2 : Finset (Fin n)) (hdisjP : Disjoint P1 P2)
    (p : Fin n → Fin d)
    (hp1 : ∀ i ∈ P1, p i ∈ V1) (hp2 : ∀ i ∈ P2, p i ∈ V2)
    (X : Finset (Fin n)) (hXsub : X ⊆ P1 ∪ P2) :
    MinCovCount (V1 ∪ V2) (E1 ∪ E2) (P1 ∪ P2) p X =
      MinCovCount V1 E1 P1 p (X ∩ P1) * MinCovCount V2 E2 P2 p (X ∩ P2) := by
  unfold MinCovCount
  have hcovV1 : IsCov E1 V1 := fun z hz => Or.inl (hE1 z hz).1
  have hcovV2 : IsCov E2 V2 := fun z hz => Or.inl (hE2 z hz).1
  let covs1 := V1.powerset.filter (fun T => IsCov E1 T)
  let covs2 := V2.powerset.filter (fun T => IsCov E2 T)
  have hne1 : covs1.Nonempty := ⟨V1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hcovV1⟩⟩
  have hne2 : covs2.Nonempty := ⟨V2, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hcovV2⟩⟩
  let m1 := covs1.inf' hne1 Finset.card
  let m2 := covs2.inf' hne2 Finset.card
  have hm1_le : ∀ T ∈ V1.powerset, IsCov E1 T → m1 ≤ T.card := fun T hT hC =>
    Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨hT, hC⟩)
  have hm2_le : ∀ T ∈ V2.powerset, IsCov E2 T → m2 ≤ T.card := fun T hT hC =>
    Finset.inf'_le Finset.card (Finset.mem_filter.mpr ⟨hT, hC⟩)
  rcases Finset.exists_mem_eq_inf' hne1 Finset.card with ⟨U1, hU1, hU1c⟩
  rcases Finset.exists_mem_eq_inf' hne2 Finset.card with ⟨U2, hU2, hU2c⟩
  have hU1p : U1 ⊆ V1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hU1).1
  have hU1cov : IsCov E1 U1 := (Finset.mem_filter.mp hU1).2
  have hU2p : U2 ⊆ V2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hU2).1
  have hU2cov : IsCov E2 U2 := (Finset.mem_filter.mp hU2).2
  change m1 = U1.card at hU1c
  change m2 = U2.card at hU2c
  have hcov_iff : ∀ T1 T2 : Finset (Fin d), T1 ⊆ V1 → T2 ⊆ V2 →
      (IsCov (E1 ∪ E2) (T1 ∪ T2) ↔ IsCov E1 T1 ∧ IsCov E2 T2) := by
    intro T1 T2 h1 h2
    constructor
    · intro hC
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · rcases hC z (Finset.mem_union_left _ hz) with ha | hb
        · rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact Or.inl ha1
          · exact absurd (h2 ha2) (Finset.disjoint_left.mp hdisjV (hE1 z hz).1)
        · rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact Or.inr hb1
          · exact absurd (h2 hb2) (Finset.disjoint_left.mp hdisjV (hE1 z hz).2)
      · rcases hC z (Finset.mem_union_right _ hz) with ha | hb
        · rcases Finset.mem_union.mp ha with ha1 | ha2
          · exact absurd (hE2 z hz).1 (Finset.disjoint_left.mp hdisjV (h1 ha1))
          · exact Or.inl ha2
        · rcases Finset.mem_union.mp hb with hb1 | hb2
          · exact absurd (hE2 z hz).2 (Finset.disjoint_left.mp hdisjV (h1 hb1))
          · exact Or.inr hb2
    · rintro ⟨hC1, hC2⟩ z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · rcases hC1 z hz1 with a | b
        · exact Or.inl (Finset.mem_union_left _ a)
        · exact Or.inr (Finset.mem_union_left _ b)
      · rcases hC2 z hz2 with a | b
        · exact Or.inl (Finset.mem_union_right _ a)
        · exact Or.inr (Finset.mem_union_right _ b)
  let F1 := V1.powerset.filter (fun T =>
    IsCov E1 T ∧ P1.filter (fun i => p i ∉ T) = X ∩ P1 ∧
    ∀ U ∈ V1.powerset, IsCov E1 U → T.card ≤ U.card)
  let F2 := V2.powerset.filter (fun T =>
    IsCov E2 T ∧ P2.filter (fun i => p i ∉ T) = X ∩ P2 ∧
    ∀ U ∈ V2.powerset, IsCov E2 U → T.card ≤ U.card)
  let F12 := (V1 ∪ V2).powerset.filter (fun T =>
    IsCov (E1 ∪ E2) T ∧ (P1 ∪ P2).filter (fun i => p i ∉ T) = X ∧
    ∀ U ∈ (V1 ∪ V2).powerset, IsCov (E1 ∪ E2) U → T.card ≤ U.card)
  change F12.card = F1.card * F2.card
  rw [← Finset.card_product]
  have hinj : Set.InjOn (fun pair : Finset (Fin d) × Finset (Fin d) => pair.1 ∪ pair.2) ((F1 ×ˢ F2 : Finset _) : Set _) := by
    intro a ha b hb heq
    dsimp only at heq
    have ha' := Finset.mem_product.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_product.mp (Finset.mem_coe.mp hb)
    have ha1 : a.1 ⊆ V1 := Finset.mem_powerset.mp (Finset.mem_filter.mp ha'.1).1
    have ha2 : a.2 ⊆ V2 := Finset.mem_powerset.mp (Finset.mem_filter.mp ha'.2).1
    have hb1 : b.1 ⊆ V1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hb'.1).1
    have hb2 : b.2 ⊆ V2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hb'.2).1
    have h1eq : a.1 = b.1 := by
      ext v
      have hv : v ∈ (a.1 ∪ a.2) ∩ V1 ↔ v ∈ (b.1 ∪ b.2) ∩ V1 := by rw [heq]
      have hsimp : ∀ T1 T2, T1 ⊆ V1 → T2 ⊆ V2 → (v ∈ (T1 ∪ T2) ∩ V1 ↔ v ∈ T1) := by
        intro T1 T2 h1 h2
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hv1⟩
          · exact h
          · exact absurd (h2 h) (Finset.disjoint_left.mp hdisjV hv1)
        · intro h; exact ⟨Or.inl h, h1 h⟩
      rwa [hsimp _ _ ha1 ha2, hsimp _ _ hb1 hb2] at hv
    have h2eq : a.2 = b.2 := by
      ext v
      have hv : v ∈ (a.1 ∪ a.2) ∩ V2 ↔ v ∈ (b.1 ∪ b.2) ∩ V2 := by rw [heq]
      have hsimp : ∀ T1 T2, T1 ⊆ V1 → T2 ⊆ V2 → (v ∈ (T1 ∪ T2) ∩ V2 ↔ v ∈ T2) := by
        intro T1 T2 h1 h2
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hv2⟩
          · exact absurd hv2 (Finset.disjoint_left.mp hdisjV (h1 h))
          · exact h
        · intro h; exact ⟨Or.inr h, h2 h⟩
      rwa [hsimp _ _ ha1 ha2, hsimp _ _ hb1 hb2] at hv
    exact Prod.ext h1eq h2eq
  rw [← Finset.card_image_of_injOn hinj]
  congr 1
  ext T
  simp only [F12, F1, F2, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨hTV, hcov, hports, hmin⟩
    let T1 := T ∩ V1
    let T2 := T ∩ V2
    have hT1 : T1 ⊆ V1 := Finset.inter_subset_right
    have hT2 : T2 ⊆ V2 := Finset.inter_subset_right
    have hTeq : T1 ∪ T2 = T := by
      ext v
      simp only [T1, T2, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv
        rcases Finset.mem_union.mp (hTV hv) with h1 | h2
        · exact Or.inl ⟨hv, h1⟩
        · exact Or.inr ⟨hv, h2⟩
    have hcovs := (hcov_iff T1 T2 hT1 hT2).mp (hTeq.symm ▸ hcov)
    have hTcard : T.card = T1.card + T2.card := by
      rw [← hTeq, Finset.card_union_of_disjoint (hdisjV.mono hT1 hT2)]
    have hU12_cov : IsCov (E1 ∪ E2) (U1 ∪ U2) := (hcov_iff U1 U2 hU1p hU2p).mpr ⟨hU1cov, hU2cov⟩
    have hT_le_U : T.card ≤ m1 + m2 := by
      have := hmin (U1 ∪ U2) (Finset.union_subset_union hU1p hU2p) hU12_cov
      rw [Finset.card_union_of_disjoint (hdisjV.mono hU1p hU2p), ← hU1c, ← hU2c] at this
      exact this
    have hm1_le1 : m1 ≤ T1.card := hm1_le T1 (Finset.mem_powerset.mpr hT1) hcovs.1
    have hm2_le2 : m2 ≤ T2.card := hm2_le T2 (Finset.mem_powerset.mpr hT2) hcovs.2
    have hT1_eq : T1.card = m1 := by omega
    have hT2_eq : T2.card = m2 := by omega
    refine ⟨(T1, T2), ⟨⟨hT1, hcovs.1, ?_, ?_⟩, ⟨hT2, hcovs.2, ?_, ?_⟩⟩, hTeq⟩
    · ext i
      rw [← hports]
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, T1]
      constructor
      · rintro ⟨hi1, hnot⟩
        exact ⟨⟨Or.inl hi1, fun hT => hnot ⟨hT, hp1 i hi1⟩⟩, hi1⟩
      · rintro ⟨⟨_, hnot⟩, hi1⟩
        exact ⟨hi1, fun h => hnot h.1⟩
    · intro U hU hUcov
      rw [hT1_eq]; exact hm1_le U (Finset.mem_powerset.mpr hU) hUcov
    · ext i
      rw [← hports]
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, T2]
      constructor
      · rintro ⟨hi2, hnot⟩
        exact ⟨⟨Or.inr hi2, fun hT => hnot ⟨hT, hp2 i hi2⟩⟩, hi2⟩
      · rintro ⟨⟨_, hnot⟩, hi2⟩
        exact ⟨hi2, fun h => hnot h.1⟩
    · intro U hU hUcov
      rw [hT2_eq]; exact hm2_le U (Finset.mem_powerset.mpr hU) hUcov
  · rintro ⟨⟨T1, T2⟩, ⟨⟨hT1, hcov1, hp1_eq, hmin1⟩, ⟨hT2, hcov2, hp2_eq, hmin2⟩⟩, rfl⟩
    refine ⟨Finset.union_subset_union hT1 hT2, (hcov_iff T1 T2 hT1 hT2).mpr ⟨hcov1, hcov2⟩, ?_, ?_⟩
    · ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hi1 | hi2, hnot⟩
        · have hi1' : i ∈ P1.filter (fun i => p i ∉ T1) :=
            Finset.mem_filter.mpr ⟨hi1, fun h => hnot (Or.inl h)⟩
          rw [hp1_eq] at hi1'
          exact (Finset.mem_inter.mp hi1').1
        · have hi2' : i ∈ P2.filter (fun i => p i ∉ T2) :=
            Finset.mem_filter.mpr ⟨hi2, fun h => hnot (Or.inr h)⟩
          rw [hp2_eq] at hi2'
          exact (Finset.mem_inter.mp hi2').1
      · intro hiX
        rcases Finset.mem_union.mp (hXsub hiX) with hi1 | hi2
        · refine ⟨Or.inl hi1, ?_⟩
          have h1 : i ∈ X ∩ P1 := Finset.mem_inter.mpr ⟨hiX, hi1⟩
          rw [← hp1_eq] at h1
          have hnot1 := (Finset.mem_filter.mp h1).2
          intro hm
          rcases hm with h | h
          · exact hnot1 h
          · exact Finset.disjoint_left.mp hdisjV (hp1 i hi1) (hT2 h)
        · refine ⟨Or.inr hi2, ?_⟩
          have h2 : i ∈ X ∩ P2 := Finset.mem_inter.mpr ⟨hiX, hi2⟩
          rw [← hp2_eq] at h2
          have hnot2 := (Finset.mem_filter.mp h2).2
          intro hm
          rcases hm with h | h
          · exact Finset.disjoint_left.mp hdisjV (hT1 h) (hp2 i hi2)
          · exact hnot2 h
    · intro U hU hUcov
      have hUV : U ⊆ V1 ∪ V2 := hU
      have hUeq : (U ∩ V1) ∪ (U ∩ V2) = U := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; rcases Finset.mem_union.mp (hUV hv) with h1 | h2
          · exact Or.inl ⟨hv, h1⟩
          · exact Or.inr ⟨hv, h2⟩
      have hUc := (hcov_iff (U ∩ V1) (U ∩ V2) Finset.inter_subset_right Finset.inter_subset_right).mp
        (hUeq.symm ▸ hUcov)
      have h1 := hmin1 (U ∩ V1) Finset.inter_subset_right hUc.1
      have h2 := hmin2 (U ∩ V2) Finset.inter_subset_right hUc.2
      rw [Finset.card_union_of_disjoint (hdisjV.mono hT1 hT2), ← hUeq,
        Finset.card_union_of_disjoint (hdisjV.mono Finset.inter_subset_right Finset.inter_subset_right)]
      omega

end CompFactor

-- =========================================================================
-- Section 3: Minimum vertex covers of paths and even cycles
-- =========================================================================

section PathCycleCovers

-- Helper: a disjoint matching of size L forces every cover to have card >= L,
-- and a cover of card L picks exactly one endpoint from each pair and nothing outside
private lemma matching_cover_props {d L : ℕ}
    (u v : Fin L → Fin d)
    (hu_inj : Function.Injective u) (hv_inj : Function.Injective v)
    (huv_disj : ∀ a b, u a ≠ v b)
    (T : Finset (Fin d))
    (hmatch : ∀ t : Fin L, u t ∈ T ∨ v t ∈ T) :
    L ≤ T.card ∧
    (T.card = L →
      (∀ t : Fin L, (u t ∈ T ↔ v t ∉ T)) ∧
      (∀ x ∈ T, ∃ t : Fin L, x = u t ∨ x = v t)) := by
  let S1 := Finset.univ.filter (fun t : Fin L => u t ∈ T)
  let S2 := Finset.univ.filter (fun t : Fin L => u t ∉ T)
  have hsub : S1.image u ∪ S2.image v ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
      exact (Finset.mem_filter.mp ht).2
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      rcases hmatch t with hu | hv
      · exact absurd hu (Finset.mem_filter.mp ht).2
      · exact hv
  have hdisj : Disjoint (S1.image u) (S2.image v) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, heq⟩
    exact huv_disj a b heq.symm
  have hS12_card : (S1.image u ∪ S2.image v).card = L := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hu_inj,
      Finset.card_image_of_injective _ hv_inj]
    have hdisjS : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro t h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisjS]
    have hu_eq : S1 ∪ S2 = Finset.univ := by
      ext t; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hu_eq, Finset.card_univ, Fintype.card_fin]
  have hge : L ≤ T.card := by rw [← hS12_card]; exact Finset.card_le_card hsub
  refine ⟨hge, ?_⟩
  intro hcard
  have hTeq : S1.image u ∪ S2.image v = T := Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro t
    constructor
    · intro hut hvt
      rw [← hTeq] at hvt
      rcases Finset.mem_union.mp hvt with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨a, _, heq⟩
        exact huv_disj a t heq
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, heq⟩
        have := hv_inj heq; subst this
        exact (Finset.mem_filter.mp ha).2 hut
    · intro hvnot
      rcases hmatch t with hu | hv
      · exact hu
      · exact absurd hv hvnot
  · intro x hx
    rw [← hTeq] at hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩; exact ⟨t, Or.inl rfl⟩
    · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩; exact ⟨t, Or.inr rfl⟩

-- Minimum covers of an even path on 2*L distinct vertices vs : Fin (2*L) -> Fin d
private lemma even_path_min_covers {d L : ℕ} (hL : 1 ≤ L)
    (vs : Fin (2 * L) → Fin d) (hvs : Function.Injective vs)
    (E : Finset (Fin d × Fin d))
    (hE : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * L,
      (z.1 = vs ⟨j, by omega⟩ ∧ z.2 = vs ⟨j + 1, hj⟩) ∨
      (z.2 = vs ⟨j, by omega⟩ ∧ z.1 = vs ⟨j + 1, hj⟩))
    (hE_has : ∀ (j : ℕ) (hj : j + 1 < 2 * L),
      (vs ⟨j, by omega⟩, vs ⟨j + 1, hj⟩) ∈ E ∨ (vs ⟨j + 1, hj⟩, vs ⟨j, by omega⟩) ∈ E) :
    let V : Finset (Fin d) := Finset.univ.image vs
    let Tof : Fin (L + 1) → Finset (Fin d) := fun s =>
      (Finset.univ.filter (fun t : Fin L => t.val < s.val)).image (fun t => vs ⟨2 * t.val + 1, by omega⟩) ∪
      (Finset.univ.filter (fun t : Fin L => s.val ≤ t.val)).image (fun t => vs ⟨2 * t.val, by omega⟩)
    Function.Injective Tof ∧
    (∀ s : Fin (L + 1), Tof s ⊆ V ∧ (Tof s).card = L ∧ IsCov E (Tof s)) ∧
    (∀ (s : Fin (L + 1)) (t : Fin L),
      (vs ⟨2 * t.val, by omega⟩ ∉ Tof s ↔ t.val < s.val) ∧
      (vs ⟨2 * t.val + 1, by omega⟩ ∉ Tof s ↔ s.val ≤ t.val)) ∧
    (V.powerset.filter (fun T => IsCov E T ∧ ∀ U ∈ V.powerset, IsCov E U → T.card ≤ U.card)) =
      Finset.univ.image Tof := by
  intro V Tof
  let u : Fin L → Fin d := fun t => vs ⟨2 * t.val, by omega⟩
  let v : Fin L → Fin d := fun t => vs ⟨2 * t.val + 1, by omega⟩
  have hu_inj : Function.Injective u := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have hv_inj : Function.Injective v := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have huv_disj : ∀ a b, u a ≠ v b := fun a b h => by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega
  have hTof_mem : ∀ (s : Fin (L + 1)) (t : Fin L),
      (u t ∈ Tof s ↔ s.val ≤ t.val) ∧ (v t ∈ Tof s ↔ t.val < s.val) := by
    intro s t
    constructor
    · simp only [Tof, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨a, _, h1⟩ | ⟨a, ha, h2⟩)
        · exact absurd h1.symm (huv_disj t a)
        · have := hu_inj h2; subst this; exact ha
      · intro hs; exact Or.inr ⟨t, hs, rfl⟩
    · simp only [Tof, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨a, ha, h1⟩ | ⟨a, _, h2⟩)
        · have := hv_inj h1; subst this; exact ha
        · exact absurd h2 (huv_disj a t)
      · intro hs; exact Or.inl ⟨t, hs, rfl⟩
  have hTof_notMem : ∀ (s : Fin (L + 1)) (t : Fin L),
      (vs ⟨2 * t.val, by omega⟩ ∉ Tof s ↔ t.val < s.val) ∧
      (vs ⟨2 * t.val + 1, by omega⟩ ∉ Tof s ↔ s.val ≤ t.val) := by
    intro s t
    change (u t ∉ Tof s ↔ t.val < s.val) ∧ (v t ∉ Tof s ↔ s.val ≤ t.val)
    rw [hTof_mem s t |>.1, hTof_mem s t |>.2]
    omega
  have hTof_props : ∀ s : Fin (L + 1), Tof s ⊆ V ∧ (Tof s).card = L ∧ IsCov E (Tof s) := by
    intro s
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨2 * t.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨2 * t.val, by omega⟩, Finset.mem_univ _, rfl⟩
    · have hd : Disjoint
          ((Finset.univ.filter (fun t : Fin L => t.val < s.val)).image v)
          ((Finset.univ.filter (fun t : Fin L => s.val ≤ t.val)).image u) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨b, _, heq⟩
        exact huv_disj b a heq
      dsimp only [Tof]
      rw [Finset.card_union_of_disjoint hd,
        Finset.card_image_of_injective _ hv_inj,
        Finset.card_image_of_injective _ hu_inj]
      have hdS : Disjoint (Finset.univ.filter (fun t : Fin L => t.val < s.val))
          (Finset.univ.filter (fun t : Fin L => s.val ≤ t.val)) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        have a := (Finset.mem_filter.mp h1).2
        have b := (Finset.mem_filter.mp h2).2
        omega
      rw [← Finset.card_union_of_disjoint hdS]
      have hu_eq : Finset.univ.filter (fun t : Fin L => t.val < s.val) ∪
          Finset.univ.filter (fun t : Fin L => s.val ≤ t.val) = Finset.univ := by
        ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [hu_eq, Finset.card_univ, Fintype.card_fin]
    · intro z hz
      rcases hE z hz with ⟨j, hj, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
      · by_cases hpar : j % 2 = 0
        · let t : Fin L := ⟨j / 2, by omega⟩
          have hj1 : (⟨j, by omega⟩ : Fin (2 * L)) = ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hj2 : (⟨j + 1, hj⟩ : Fin (2 * L)) = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [h1, h2, hj1, hj2]
          by_cases hs : s.val ≤ t.val
          · exact Or.inl ((hTof_mem s t).1.mpr hs)
          · exact Or.inr ((hTof_mem s t).2.mpr (by omega))
        · let t : Fin L := ⟨j / 2, by omega⟩
          let t' : Fin L := ⟨j / 2 + 1, by omega⟩
          have hj1 : (⟨j, by omega⟩ : Fin (2 * L)) = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hj2 : (⟨j + 1, hj⟩ : Fin (2 * L)) = ⟨2 * t'.val, by omega⟩ := Fin.ext (by dsimp [t']; omega)
          rw [h1, h2, hj1, hj2]
          by_cases hs : t.val < s.val
          · exact Or.inl ((hTof_mem s t).2.mpr hs)
          · exact Or.inr ((hTof_mem s t').1.mpr (by dsimp [t, t'] at *; omega))
      · by_cases hpar : j % 2 = 0
        · let t : Fin L := ⟨j / 2, by omega⟩
          have hj1 : (⟨j, by omega⟩ : Fin (2 * L)) = ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hj2 : (⟨j + 1, hj⟩ : Fin (2 * L)) = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          rw [h1, h2, hj1, hj2]
          by_cases hs : s.val ≤ t.val
          · exact Or.inr ((hTof_mem s t).1.mpr hs)
          · exact Or.inl ((hTof_mem s t).2.mpr (by omega))
        · let t : Fin L := ⟨j / 2, by omega⟩
          let t' : Fin L := ⟨j / 2 + 1, by omega⟩
          have hj1 : (⟨j, by omega⟩ : Fin (2 * L)) = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
          have hj2 : (⟨j + 1, hj⟩ : Fin (2 * L)) = ⟨2 * t'.val, by omega⟩ := Fin.ext (by dsimp [t']; omega)
          rw [h1, h2, hj1, hj2]
          by_cases hs : t.val < s.val
          · exact Or.inr ((hTof_mem s t).2.mpr hs)
          · exact Or.inl ((hTof_mem s t').1.mpr (by dsimp [t, t'] at *; omega))
  have hTof_inj : Function.Injective Tof := by
    intro s1 s2 heq
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let t : Fin L := ⟨s1.val, by omega⟩
      have h1 : v t ∉ Tof s1 := by rw [(hTof_mem s1 t).2]; dsimp [t]; omega
      have h2 : v t ∈ Tof s2 := (hTof_mem s2 t).2.mpr (by dsimp [t]; exact hlt)
      exact h1 (heq ▸ h2)
    · let t : Fin L := ⟨s2.val, by omega⟩
      have h1 : v t ∉ Tof s2 := by rw [(hTof_mem s2 t).2]; dsimp [t]; omega
      have h2 : v t ∈ Tof s1 := (hTof_mem s1 t).2.mpr (by dsimp [t]; exact hgt)
      exact h1 (heq.symm ▸ h2)
  have hmatch_of_cov : ∀ T : Finset (Fin d), IsCov E T → ∀ t : Fin L, u t ∈ T ∨ v t ∈ T := by
    intro T hT t
    rcases hE_has (2 * t.val) (by omega) with hm | hm
    · exact hT _ hm
    · exact (hT _ hm).symm
  refine ⟨hTof_inj, hTof_props, hTof_notMem, ?_⟩
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hTV, hTcov, hTmin⟩
    have hge : L ≤ T.card := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch_of_cov T hTcov)).1
    have hle : T.card ≤ L := by
      have hp0 := hTof_props 0
      have := hTmin (Tof 0) hp0.1 hp0.2.2
      omega
    have hcard : T.card = L := by omega
    have hm := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch_of_cov T hTcov)).2 hcard
    -- Check that {t | v t ∈ T} is a initial_seg
    have hstep : ∀ (t : ℕ) (ht : t + 1 < L), v ⟨t + 1, ht⟩ ∈ T → v ⟨t, by omega⟩ ∈ T := by
      intro t ht hvt1
      have hun1 : u ⟨t + 1, ht⟩ ∉ T := fun hu1 => (hm.1 ⟨t + 1, ht⟩).mp hu1 hvt1
      have hedge : v ⟨t, by omega⟩ ∈ T ∨ u ⟨t + 1, ht⟩ ∈ T := by
        rcases hE_has (2 * t + 1) (by omega) with hmem | hmem
        · have h1 := hTcov _ hmem
          have heq2 : (⟨2 * t + 1 + 1, by omega⟩ : Fin (2 * L)) = ⟨2 * (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq2] at h1; exact h1
        · have h1 := (hTcov _ hmem).symm
          have heq2 : (⟨2 * t + 1 + 1, by omega⟩ : Fin (2 * L)) = ⟨2 * (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq2] at h1; exact h1
      rcases hedge with hv0 | hu1
      · exact hv0
      · exact absurd hu1 hun1
    have hanti : ∀ (t1 t2 : Fin L), t1.val ≤ t2.val → v t2 ∈ T → v t1 ∈ T := by
      intro t1 t2 hle12
      induction hdiff : t2.val - t1.val generalizing t1 t2 with
      | zero =>
        have : t1 = t2 := Fin.ext (by omega)
        subst this; exact id
      | succ k ih =>
        intro hv2
        let t' : Fin L := ⟨t2.val - 1, by omega⟩
        have hvt' : v t' ∈ T := by
          have := hstep (t2.val - 1) (by omega)
          have h2eq : (⟨t2.val - 1 + 1, by omega⟩ : Fin L) = t2 := Fin.ext (by dsimp; omega)
          rw [h2eq] at this
          exact this hv2
        exact ih t1 t' (by dsimp [t']; omega) (by dsimp [t']; omega) hvt'
    let Sv := Finset.univ.filter (fun t : Fin L => v t ∈ T)
    let s : Fin (L + 1) := ⟨Sv.card, by
      have := Finset.card_le_univ Sv; rw [Fintype.card_fin] at this; omega⟩
    have hSv_iff : ∀ t : Fin L, v t ∈ T ↔ t.val < s.val := by
      intro t
      by_cases hmem : v t ∈ T
      · constructor
        · intro _
          have hsub : (Finset.univ.filter (fun r : Fin L => r.val ≤ t.val)) ⊆ Sv := by
            intro r hr
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti r t (Finset.mem_filter.mp hr).2 hmem⟩
          have hcard_pre : (Finset.univ.filter (fun r : Fin L => r.val ≤ t.val)).card = t.val + 1 := by
            have himg : (Finset.range (t.val + 1)).attach.image
                (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin L)) =
                Finset.univ.filter (fun r : Fin L => r.val ≤ t.val) := by
              ext r
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, Finset.mem_univ]
              constructor
              · rintro ⟨⟨x, hx⟩, rfl⟩; dsimp only; have := Finset.mem_range.mp hx; omega
              · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr (by omega)⟩, Fin.ext rfl⟩
            rw [← himg, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hle_c := Finset.card_le_card hsub
          rw [hcard_pre] at hle_c
          dsimp only [s]; omega
        · intro _; exact hmem
      · constructor
        · intro h; exact absurd h hmem
        · intro hlt
          exfalso
          have hsub : Sv ⊆ Finset.univ.filter (fun r : Fin L => r.val < t.val) := by
            intro r hr
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge'
            exact hmem (hanti t r (by omega) (Finset.mem_filter.mp hr).2)
          have hcard_lt : (Finset.univ.filter (fun r : Fin L => r.val < t.val)).card = t.val := by
            have himg : (Finset.range t.val).attach.image
                (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin L)) =
                Finset.univ.filter (fun r : Fin L => r.val < t.val) := by
              ext r
              simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, Finset.mem_univ]
              constructor
              · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
              · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr hr⟩, Fin.ext rfl⟩
            rw [← himg, Finset.card_image_of_injective]
            · rw [Finset.card_attach, Finset.card_range]
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
          have hle_c := Finset.card_le_card hsub
          rw [hcard_lt] at hle_c
          dsimp only [s] at hlt; omega
    refine ⟨s, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, ht, rfl⟩
        exact (hSv_iff t).mpr (Finset.mem_filter.mp ht).2
      · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
        have hvnot : v t ∉ T := by rw [hSv_iff t]; have := (Finset.mem_filter.mp ht).2; omega
        exact (hm.1 t).mpr hvnot
    · intro hx
      rcases hm.2 x hx with ⟨t, rfl | rfl⟩
      · have hvnot : v t ∉ T := (hm.1 t).mp hx
        have hge' : s.val ≤ t.val := by
          have := mt (hSv_iff t).mpr hvnot; omega
        exact (hTof_mem s t).1.mpr hge'
      · exact (hTof_mem s t).2.mpr ((hSv_iff t).mp hx)
  · rintro ⟨s, rfl⟩
    have hp := hTof_props s
    refine ⟨hp.1, hp.2.2, ?_⟩
    intro U _ hUcov
    rw [hp.2.1]
    exact (matching_cover_props u v hu_inj hv_inj huv_disj U (hmatch_of_cov U hUcov)).1

-- Minimum cover of an odd path on 2*L + 1 distinct vertices is UNIQUE
private lemma odd_path_unique_min_cover {d L : ℕ} (hL : 1 ≤ L)
    (vs : Fin (2 * L + 1) → Fin d) (hvs : Function.Injective vs)
    (E : Finset (Fin d × Fin d))
    (hE : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * L + 1,
      (z.1 = vs ⟨j, by omega⟩ ∧ z.2 = vs ⟨j + 1, hj⟩) ∨
      (z.2 = vs ⟨j, by omega⟩ ∧ z.1 = vs ⟨j + 1, hj⟩))
    (hE_has : ∀ (j : ℕ) (hj : j + 1 < 2 * L + 1),
      (vs ⟨j, by omega⟩, vs ⟨j + 1, hj⟩) ∈ E ∨ (vs ⟨j + 1, hj⟩, vs ⟨j, by omega⟩) ∈ E) :
    let V : Finset (Fin d) := Finset.univ.image vs
    let Todd : Finset (Fin d) := Finset.univ.image (fun t : Fin L => vs ⟨2 * t.val + 1, by omega⟩)
    (V.powerset.filter (fun T => IsCov E T ∧ ∀ U ∈ V.powerset, IsCov E U → T.card ≤ U.card)) = {Todd} := by
  intro V Todd
  let u : Fin L → Fin d := fun t => vs ⟨2 * t.val, by omega⟩
  let v : Fin L → Fin d := fun t => vs ⟨2 * t.val + 1, by omega⟩
  have hu_inj : Function.Injective u := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have hv_inj : Function.Injective v := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have huv_disj : ∀ a b, u a ≠ v b := fun a b h => by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega
  have hTodd_sub : Todd ⊆ V := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨2 * t.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hTodd_card : Todd.card = L := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hTodd_cov : IsCov E Todd := by
    intro z hz
    rcases hE z hz with ⟨j, hj, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · by_cases hp : j % 2 = 0
      · right; rw [h2]; refine Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
      · left; rw [h1]; refine Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
    · by_cases hp : j % 2 = 0
      · left; rw [h1]; refine Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
      · right; rw [h2]; refine Finset.mem_image.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1; apply Fin.ext; dsimp; omega
  have hmatch_of_cov : ∀ T : Finset (Fin d), IsCov E T → ∀ t : Fin L, u t ∈ T ∨ v t ∈ T := by
    intro T hT t
    rcases hE_has (2 * t.val) (by omega) with hm | hm
    · exact hT _ hm
    · exact (hT _ hm).symm
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hTcov, hTmin⟩
    have hge := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch_of_cov T hTcov)).1
    have hle : T.card ≤ L := by
      have := hTmin Todd hTodd_sub hTodd_cov
      omega
    have hm := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch_of_cov T hTcov)).2 (by omega)
    have hlast_not : vs ⟨2 * L, by omega⟩ ∉ T := by
      intro hmem
      rcases hm.2 _ hmem with ⟨t, h1 | h2⟩
      · have := congrArg Fin.val (hvs h1); dsimp at this; omega
      · have := congrArg Fin.val (hvs h2); dsimp at this; omega
    have hv_last : v ⟨L - 1, by omega⟩ ∈ T := by
      rcases hE_has (2 * L - 1) (by omega) with hm' | hm'
      · rcases hTcov _ hm' with h1 | h2
        · have heq : (⟨2 * L - 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * (L - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at h1
        · have heq : (⟨2 * L - 1 + 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * L, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at h2; exact absurd h2 hlast_not
      · rcases hTcov _ hm' with h2 | h1
        · have heq : (⟨2 * L - 1 + 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * L, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq] at h2; exact absurd h2 hlast_not
        · have heq : (⟨2 * L - 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * (L - 1) + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at h1
    have hv_all : ∀ t : Fin L, v t ∈ T := by
      intro t
      induction hdiff : (L - 1) - t.val generalizing t with
      | zero =>
        have : t = ⟨L - 1, by omega⟩ := Fin.ext (by have := t.isLt; dsimp; omega)
        rwa [this]
      | succ k ih =>
        let t' : Fin L := ⟨t.val + 1, by omega⟩
        have hvt' : v t' ∈ T := ih t' (by dsimp [t']; omega)
        have hun' : u t' ∉ T := fun hu' => (hm.1 t').mp hu' hvt'
        rcases hE_has (2 * t.val + 1) (by omega) with hm' | hm'
        · rcases hTcov _ hm' with h1 | h2
          · exact h1
          · have heq : (⟨2 * t.val + 1 + 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * t'.val, by omega⟩ :=
              Fin.ext (by dsimp [t']; omega)
            rw [heq] at h2; exact absurd h2 hun'
        · rcases hTcov _ hm' with h2 | h1
          · have heq : (⟨2 * t.val + 1 + 1, by omega⟩ : Fin (2 * L + 1)) = ⟨2 * t'.val, by omega⟩ :=
              Fin.ext (by dsimp [t']; omega)
            rw [heq] at h2; exact absurd h2 hun'
          · exact h1
    have hsub : Todd ⊆ T := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩; exact hv_all t
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro rfl
    refine ⟨hTodd_sub, hTodd_cov, ?_⟩
    intro U _ hUcov
    rw [hTodd_card]
    exact (matching_cover_props u v hu_inj hv_inj huv_disj U (hmatch_of_cov U hUcov)).1

-- Minimum covers of an even cycle on 2*L distinct vertices (L >= 2) are EXACTLY {Teven, Todd}
private lemma even_cycle_min_covers {d L : ℕ} (hL : 2 ≤ L)
    (vs : Fin (2 * L) → Fin d) (hvs : Function.Injective vs)
    (E : Finset (Fin d × Fin d))
    (hE : ∀ z ∈ E, ∃ j : Fin (2 * L),
      (z.1 = vs j ∧ z.2 = vs ⟨(j.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩) ∨
      (z.2 = vs j ∧ z.1 = vs ⟨(j.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩))
    (hE_has : ∀ j : Fin (2 * L),
      (vs j, vs ⟨(j.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩) ∈ E ∨
      (vs ⟨(j.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩, vs j) ∈ E) :
    let V : Finset (Fin d) := Finset.univ.image vs
    let Teven : Finset (Fin d) := Finset.univ.image (fun t : Fin L => vs ⟨2 * t.val, by omega⟩)
    let Todd : Finset (Fin d) := Finset.univ.image (fun t : Fin L => vs ⟨2 * t.val + 1, by omega⟩)
    Teven ≠ Todd ∧
    (∀ j : Fin (2 * L), (vs j ∈ Teven ↔ j.val % 2 = 0) ∧ (vs j ∈ Todd ↔ j.val % 2 = 1)) ∧
    (V.powerset.filter (fun T => IsCov E T ∧ ∀ U ∈ V.powerset, IsCov E U → T.card ≤ U.card)) =
      {Teven, Todd} := by
  intro V Teven Todd
  let u : Fin L → Fin d := fun t => vs ⟨2 * t.val, by omega⟩
  let v : Fin L → Fin d := fun t => vs ⟨2 * t.val + 1, by omega⟩
  let u2 : Fin L → Fin d := fun t => vs ⟨(2 * t.val + 2) % (2 * L), Nat.mod_lt _ (by omega)⟩
  have hu_inj : Function.Injective u := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have hv_inj : Function.Injective v := fun a b h => Fin.ext (by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega)
  have huv_disj : ∀ a b, u a ≠ v b := fun a b h => by
    have := congrArg Fin.val (hvs h); dsimp only at this; omega
  have hu2_inj : Function.Injective u2 := fun a b h => Fin.ext (by
    have hval := congrArg Fin.val (hvs h); dsimp only at hval
    have ha := a.isLt; have hb := b.isLt
    by_cases ha' : a.val + 1 = L <;> by_cases hb' : b.val + 1 = L
    · omega
    · have h1 : (2 * a.val + 2) % (2 * L) = 0 := by
        have : 2 * a.val + 2 = 2 * L := by omega
        rw [this, Nat.mod_self]
      have h2 : (2 * b.val + 2) % (2 * L) = 2 * b.val + 2 := Nat.mod_eq_of_lt (by omega)
      omega
    · have h1 : (2 * a.val + 2) % (2 * L) = 2 * a.val + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * b.val + 2) % (2 * L) = 0 := by
        have : 2 * b.val + 2 = 2 * L := by omega
        rw [this, Nat.mod_self]
      omega
    · have h1 : (2 * a.val + 2) % (2 * L) = 2 * a.val + 2 := Nat.mod_eq_of_lt (by omega)
      have h2 : (2 * b.val + 2) % (2 * L) = 2 * b.val + 2 := Nat.mod_eq_of_lt (by omega)
      omega)
  have hvu2_disj : ∀ a b, v a ≠ u2 b := fun a b h => by
    have hval := congrArg Fin.val (hvs h); dsimp only at hval
    have ha := a.isLt; have hb := b.isLt
    by_cases hb' : b.val + 1 = L
    · have h2 : (2 * b.val + 2) % (2 * L) = 0 := by
        have : 2 * b.val + 2 = 2 * L := by omega
        rw [this, Nat.mod_self]
      omega
    · have h2 : (2 * b.val + 2) % (2 * L) = 2 * b.val + 2 := Nat.mod_eq_of_lt (by omega)
      omega
  have hmem_EO : ∀ j : Fin (2 * L), (vs j ∈ Teven ↔ j.val % 2 = 0) ∧ (vs j ∈ Todd ↔ j.val % 2 = 1) := by
    intro j
    constructor
    · simp only [Teven, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩; have := congrArg Fin.val (hvs ht); dsimp at this; omega
      · intro hp; refine ⟨⟨j.val / 2, by omega⟩, ?_⟩; congr 1; apply Fin.ext; dsimp; omega
    · simp only [Todd, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht⟩; have := congrArg Fin.val (hvs ht); dsimp at this; omega
      · intro hp; refine ⟨⟨j.val / 2, by omega⟩, ?_⟩; congr 1; apply Fin.ext; dsimp; omega
  have hne_EO : Teven ≠ Todd := by
    intro h
    have h0 : vs ⟨0, by omega⟩ ∈ Teven := (hmem_EO ⟨0, by omega⟩).1.mpr rfl
    rw [h] at h0
    have := (hmem_EO ⟨0, by omega⟩).2.mp h0
    norm_num at this
  have hTeven_sub : Teven ⊆ V := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨2 * t.val, by omega⟩, Finset.mem_univ _, rfl⟩
  have hTodd_sub : Todd ⊆ V := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨2 * t.val + 1, by omega⟩, Finset.mem_univ _, rfl⟩
  have hTeven_card : Teven.card = L := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hTodd_card : Todd.card = L := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have hnext_par : ∀ j : Fin (2 * L), ((j.val + 1) % (2 * L)) % 2 = 1 - j.val % 2 := by
    intro j
    have hjlt := j.isLt
    by_cases hj : j.val + 1 = 2 * L
    · rw [hj, Nat.mod_self]; omega
    · have hmod : (j.val + 1) % (2 * L) = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; omega
  have hTeven_cov : IsCov E Teven := by
    intro z hz
    rcases hE z hz with ⟨j, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · rw [h1, h2, (hmem_EO j).1, (hmem_EO _).1]; dsimp only; rw [hnext_par j]; omega
    · rw [h1, h2, (hmem_EO j).1, (hmem_EO _).1]; dsimp only; rw [hnext_par j]; omega
  have hTodd_cov : IsCov E Todd := by
    intro z hz
    rcases hE z hz with ⟨j, ⟨h1, h2⟩ | ⟨h2, h1⟩⟩
    · rw [h1, h2, (hmem_EO j).2, (hmem_EO _).2]; dsimp only; rw [hnext_par j]; omega
    · rw [h1, h2, (hmem_EO j).2, (hmem_EO _).2]; dsimp only; rw [hnext_par j]; omega
  have hmatch1 : ∀ T, IsCov E T → ∀ t : Fin L, u t ∈ T ∨ v t ∈ T := by
    intro T hT t
    have hmod : (2 * t.val + 1) % (2 * L) = 2 * t.val + 1 := Nat.mod_eq_of_lt (by omega)
    rcases hE_has ⟨2 * t.val, by omega⟩ with hm | hm
    · have := hT _ hm; simpa [u, v, hmod] using this
    · have := (hT _ hm).symm; simpa [u, v, hmod] using this
  have hmatch2 : ∀ T, IsCov E T → ∀ t : Fin L, v t ∈ T ∨ u2 t ∈ T := by
    intro T hT t
    rcases hE_has ⟨2 * t.val + 1, by omega⟩ with hm | hm
    · have := hT _ hm; simpa [v, u2] using this
    · have := (hT _ hm).symm; simpa [v, u2] using this
  refine ⟨hne_EO, hmem_EO, ?_⟩
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hTcov, hTmin⟩
    have hge := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch1 T hTcov)).1
    have hle : T.card ≤ L := by
      have := hTmin Teven hTeven_sub hTeven_cov
      omega
    have hcard : T.card = L := by omega
    have hm1 := (matching_cover_props u v hu_inj hv_inj huv_disj T (hmatch1 T hTcov)).2 hcard
    have hm2 := (matching_cover_props v u2 hv_inj hu2_inj hvu2_disj T (hmatch2 T hTcov)).2 hcard
    let t0 : Fin L := ⟨0, by omega⟩
    have hsame_u : ∀ t : Fin L, u t ∈ T ↔ u t0 ∈ T := by
      intro t
      induction ht : t.val generalizing t with
      | zero => have : t = t0 := Fin.ext ht; rw [this]
      | succ m ih =>
        let t' : Fin L := ⟨m, by omega⟩
        have h1 : u t' ∈ T ↔ v t' ∉ T := hm1.1 t'
        have h2 : v t' ∈ T ↔ u2 t' ∉ T := hm2.1 t'
        have hu2_eq : u2 t' = u t := by
          dsimp only [u2, u, t']
          congr 1; apply Fin.ext
          dsimp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hu2_eq] at h2
        have h3 := ih t' rfl
        tauto
    by_cases h0 : u t0 ∈ T
    · left
      have hsub : Teven ⊆ T := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        exact (hsame_u t).mpr h0
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    · right
      have hsub : Todd ⊆ T := by
        intro x hx; rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
        have hun : u t ∉ T := fun hu => h0 ((hsame_u t).mp hu)
        rcases hmatch1 T hTcov t with hu | hv
        · exact absurd hu hun
        · exact hv
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro (rfl | rfl)
    · refine ⟨hTeven_sub, hTeven_cov, ?_⟩
      intro U _ hUcov
      rw [hTeven_card]
      exact (matching_cover_props u v hu_inj hv_inj huv_disj U (hmatch1 U hUcov)).1
    · refine ⟨hTodd_sub, hTodd_cov, ?_⟩
      intro U _ hUcov
      rw [hTodd_card]
      exact (matching_cover_props u v hu_inj hv_inj huv_disj U (hmatch1 U hUcov)).1

end PathCycleCovers

-- =========================================================================
-- Section 4: Connected component classification & global decomposition
-- =========================================================================

section Decomposition

private def IsChain {d : ℕ} (V : Finset (Fin d)) (adj : Fin d → Fin d → Prop)
    (L : List (Fin d)) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, x ∈ V) ∧
  ∀ (i : ℕ) (hi : i + 1 < L.length), adj (L.get ⟨i, by omega⟩) (L.get ⟨i + 1, hi⟩)

private lemma deg_neighbors_card {d : ℕ} (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (hbip : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) (v : Fin d) :
    (Finset.univ.filter (fun w : Fin d => (v, w) ∈ E ∨ (w, v) ∈ E)).card =
      (E.filter (fun z => z.1 = v ∨ z.2 = v)).card := by
  let Nv := Finset.univ.filter (fun w : Fin d => (v, w) ∈ E ∨ (w, v) ∈ E)
  let Ev := E.filter (fun z => z.1 = v ∨ z.2 = v)
  let f : Fin d × Fin d → Fin d := fun z => if z.1 = v then z.2 else z.1
  have hf_img : Ev.image f = Nv := by
    ext w
    simp only [Ev, Nv, f, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, ⟨hzE, h1 | h2⟩, rfl⟩
      · rw [if_pos h1]; left; rwa [← h1]
      · have hne : z.1 ≠ v := fun h =>
          (hbip z hzE).2 (h2 ▸ h ▸ (hbip z hzE).1)
        rw [if_neg hne]; right; rwa [← h2]
    · rintro (h1 | h2)
      · exact ⟨(v, w), ⟨h1, Or.inl rfl⟩, by simp⟩
      · have hne : w ≠ v := fun h => (hbip (w, v) h2).2 (h ▸ (hbip (w, v) h2).1)
        exact ⟨(w, v), ⟨h2, Or.inr rfl⟩, by simp [hne]⟩
  have hf_inj : Set.InjOn f Ev := by
    intro z1 hz1 z2 hz2 heq
    rcases Finset.mem_filter.mp hz1 with ⟨hz1E, h1a | h1b⟩ <;>
    rcases Finset.mem_filter.mp hz2 with ⟨hz2E, h2a | h2b⟩
    · dsimp only [f] at heq; rw [if_pos h1a, if_pos h2a] at heq
      exact Prod.ext (h1a.trans h2a.symm) heq
    · exfalso; exact (hbip z2 hz2E).2 (h2b ▸ h1a ▸ (hbip z1 hz1E).1)
    · exfalso; exact (hbip z1 hz1E).2 (h1b ▸ h2a ▸ (hbip z2 hz2E).1)
    · have hn1 : z1.1 ≠ v := fun h => (hbip z1 hz1E).2 (h1b ▸ h ▸ (hbip z1 hz1E).1)
      have hn2 : z2.1 ≠ v := fun h => (hbip z2 hz2E).2 (h2b ▸ h ▸ (hbip z2 hz2E).1)
      dsimp only [f] at heq; rw [if_neg hn1, if_neg hn2] at heq
      exact Prod.ext heq (h1b.trans h2b.symm)
  change Nv.card = Ev.card
  rw [← hf_img, Finset.card_image_of_injOn hf_inj]


private lemma minCovCount_eq_filter {d n : ℕ} (V : Finset (Fin d))
    (E : Finset (Fin d × Fin d)) (PC : Finset (Fin n)) (p : Fin n → Fin d)
    (M : Finset (Finset (Fin d)))
    (hM : V.powerset.filter (fun T => IsCov E T ∧ ∀ U ∈ V.powerset, IsCov E U → T.card ≤ U.card) = M)
    (Y : Finset (Fin n)) :
    MinCovCount V E PC p Y = (M.filter (fun T => PC.filter (fun i => p i ∉ T) = Y)).card := by
  unfold MinCovCount
  rw [← hM]
  congr 1
  ext T
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h4⟩, h3⟩, fun ⟨⟨h1, h2, h4⟩, h3⟩ => ⟨h1, h2, h3, h4⟩⟩

private lemma classify_even_cycle {d n K : ℕ} (hK2 : 2 ≤ K)
    (C : Finset (Fin d)) (E : Finset (Fin d × Fin d))
    (vs' : Fin (2 * K) → Fin d) (hvs'_inj : Function.Injective vs')
    (hC_img' : C = Finset.univ.image vs') (hC_card : C.card = 2 * K)
    (hE_cyc : ∀ z ∈ E, ∃ j : Fin (2 * K),
      (z.1 = vs' j ∧ z.2 = vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩) ∨
      (z.2 = vs' j ∧ z.1 = vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩))
    (hE_has_cyc : ∀ j : Fin (2 * K),
      (vs' j, vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩) ∈ E ∨
      (vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩, vs' j) ∈ E)
    (PC : Finset (Fin n)) (p : Fin n → Fin d)
    (hp_in : ∀ i ∈ PC, p i ∈ C)
    (hpos : ∀ Y : Finset (Fin n), Y ⊆ PC → 0 < MinCovCount C E PC p Y) :
    (PC = ∅ ∧ ∃ q : ℕ, 1 ≤ q ∧ MinCovCount C E ∅ p ∅ = q ∧
      (2 ≤ q → 2 * (q - 1) ≤ C.card ∧ 2 * (q - 1) - 1 ≤ E.card)) ∨
    (∃ i0 : Fin n, PC = {i0} ∧ ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ 1 ≤ b0 ∧
      MinCovCount C E {i0} p {i0} = a0 ∧ MinCovCount C E {i0} p ∅ = b0 ∧
      2 * (a0 + b0 - 1) ≤ C.card ∧ 2 * (a0 + b0 - 1) - 1 ≤ E.card) := by
  have hE_ge_2K : 2 * K ≤ E.card := by
    let mkEdge : Fin (2 * K) → Fin d × Fin d := fun j =>
      let a := vs' j
      let b := vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩
      if (a, b) ∈ E then (a, b) else (b, a)
    have hsub : Finset.univ.image mkEdge ⊆ E := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      dsimp only [mkEdge]; split_ifs with h
      · exact h
      · rcases hE_has_cyc j with hm | hm
        · exact absurd hm h
        · exact hm
    have hinj : Function.Injective mkEdge := by
      intro j1 j2 heq
      have hp1 : (mkEdge j1 = (vs' j1, vs' ⟨(j1.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩)) ∨
                 (mkEdge j1 = (vs' ⟨(j1.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩, vs' j1)) := by
        dsimp only [mkEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hp2 : (mkEdge j2 = (vs' j2, vs' ⟨(j2.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩)) ∨
                 (mkEdge j2 = (vs' ⟨(j2.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩, vs' j2)) := by
        dsimp only [mkEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hpair : ∀ (a b : Fin (2 * K)),
          (a.val = b.val ∧ (a.val + 1) % (2 * K) = (b.val + 1) % (2 * K)) ∨
          (a.val = (b.val + 1) % (2 * K) ∧ (a.val + 1) % (2 * K) = b.val) → a = b := by
        intro a b h
        rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Fin.ext h1
        · exfalso
          have ha := a.isLt; have hb := b.isLt
          by_cases ha' : a.val + 1 = 2 * K <;> by_cases hb' : b.val + 1 = 2 * K
          · rw [hb', Nat.mod_self] at h1; omega
          · rw [ha', Nat.mod_self] at h2; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          · rw [hb', Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h1 h2; omega
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
      · rw [h1, h2] at heq
        exact hpair j1 j2 (Or.inl ⟨congrArg Fin.val (hvs'_inj (congrArg Prod.fst heq)),
          congrArg Fin.val (hvs'_inj (congrArg Prod.snd heq))⟩)
      · rw [h1, h2] at heq
        exact hpair j1 j2 (Or.inr ⟨congrArg Fin.val (hvs'_inj (congrArg Prod.fst heq)),
          congrArg Fin.val (hvs'_inj (congrArg Prod.snd heq))⟩)
      · rw [h1, h2] at heq
        exact (hpair j2 j1 (Or.inr ⟨congrArg Fin.val (hvs'_inj (congrArg Prod.fst heq.symm)),
          congrArg Fin.val (hvs'_inj (congrArg Prod.snd heq.symm))⟩)).symm
      · rw [h1, h2] at heq
        exact hpair j1 j2 (Or.inl ⟨congrArg Fin.val (hvs'_inj (congrArg Prod.snd heq)),
          congrArg Fin.val (hvs'_inj (congrArg Prod.fst heq))⟩)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  have hcovs := even_cycle_min_covers hK2 vs' hvs'_inj E hE_cyc hE_has_cyc
  rcases hcovs with ⟨hne_EO, hmem_EO, hset_EO⟩
  let Teven : Finset (Fin d) := Finset.univ.image (fun t : Fin K => vs' ⟨2 * t.val, by omega⟩)
  let Todd : Finset (Fin d) := Finset.univ.image (fun t : Fin K => vs' ⟨2 * t.val + 1, by omega⟩)
  have hcnt_eq : ∀ Y : Finset (Fin n),
      MinCovCount C E PC p Y =
        (({Teven, Todd} : Finset (Finset (Fin d))).filter (fun T => PC.filter (fun i => p i ∉ T) = Y)).card := by
    intro Y
    rw [hC_img']
    exact minCovCount_eq_filter (Finset.univ.image vs') E PC p {Teven, Todd} hset_EO Y
  have hPC_le1 : PC.card ≤ 1 := by
    by_contra hgt1
    have h2 : 1 < PC.card := by omega
    rcases Finset.one_lt_card.mp h2 with ⟨i1, hi1, i2, hi2, hne12⟩
    have hcard_le : ∀ Y ⊆ PC, 0 < (({Teven, Todd} : Finset (Finset (Fin d))).filter
        (fun T => PC.filter (fun i => p i ∉ T) = Y)).card := fun Y hY => by
      rw [← hcnt_eq Y]; exact hpos Y hY
    let A1 := ({i1} : Finset (Fin n))
    let A2 := ({i2} : Finset (Fin n))
    have hex0 : ∃ T ∈ ({Teven, Todd} : Finset (Finset (Fin d))), PC.filter (fun i => p i ∉ T) = ∅ :=
      let ⟨T, hT⟩ := Finset.card_pos.mp (hcard_le ∅ (Finset.empty_subset _))
      ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
    have hex1 : ∃ T ∈ ({Teven, Todd} : Finset (Finset (Fin d))), PC.filter (fun i => p i ∉ T) = A1 :=
      let ⟨T, hT⟩ := Finset.card_pos.mp (hcard_le A1 (by intro x hx; simp [A1] at hx; subst hx; exact hi1))
      ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
    have hex2 : ∃ T ∈ ({Teven, Todd} : Finset (Finset (Fin d))), PC.filter (fun i => p i ∉ T) = A2 :=
      let ⟨T, hT⟩ := Finset.card_pos.mp (hcard_le A2 (by intro x hx; simp [A2] at hx; subst hx; exact hi2))
      ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩
    rcases hex0 with ⟨T0, hT0, e0⟩
    rcases hex1 with ⟨T1, hT1, e1⟩
    rcases hex2 with ⟨T2, hT2, e2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hT0 hT1 hT2
    have h01 : (∅ : Finset (Fin n)) ≠ A1 := by simp [A1]
    have h02 : (∅ : Finset (Fin n)) ≠ A2 := by simp [A2]
    have h12 : A1 ≠ A2 := by intro h; have : i1 ∈ A2 := h ▸ Finset.mem_singleton_self i1; simp [A2] at this; exact hne12 this
    rcases hT0 with rfl | rfl <;> rcases hT1 with rfl | rfl <;> rcases hT2 with rfl | rfl
    · exact h01 (e0.symm.trans e1)
    · exact h01 (e0.symm.trans e1)
    · exact h02 (e0.symm.trans e2)
    · exact h12 (e1.symm.trans e2)
    · exact h12 (e1.symm.trans e2)
    · exact h02 (e0.symm.trans e2)
    · exact h01 (e0.symm.trans e1)
    · exact h01 (e0.symm.trans e1)
  by_cases hPC0 : PC = ∅
  · subst hPC0
    left
    refine ⟨rfl, 2, by omega, ?_, ?_⟩
    · rw [hcnt_eq ∅]
      have hfilt : ({Teven, Todd} : Finset (Finset (Fin d))).filter (fun T => (∅ : Finset (Fin n)).filter (fun i => p i ∉ T) = ∅) =
          {Teven, Todd} := by
        rw [Finset.filter_eq_self]; intro T _; simp
      rw [hfilt, Finset.card_pair hne_EO]
    · intro _; omega
  · right
    have hcard1 : PC.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPC0); omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨i0, hi0_eq⟩
    subst hi0_eq
    refine ⟨i0, rfl, 1, 1, le_rfl, le_rfl, ?_, ?_, by omega, by omega⟩
    · rw [hcnt_eq {i0}]
      have hpC := hp_in i0 (Finset.mem_singleton_self i0)
      rw [hC_img'] at hpC
      rcases Finset.mem_image.mp hpC with ⟨j0, _, hj0⟩
      have hpar := hmem_EO j0
      by_cases hp0 : j0.val % 2 = 0
      · have hev : p i0 ∈ Teven := hj0 ▸ hpar.1.mpr hp0
        have hod : p i0 ∉ Todd := fun h => by have := hpar.2.mp (hj0.symm ▸ h); omega
        have hfilt : ({Teven, Todd} : Finset (Finset (Fin d))).filter
            (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = {i0}) = {Todd} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heq⟩
            · exfalso; have : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Teven) :=
                heq.symm ▸ Finset.mem_singleton_self i0
              exact (Finset.mem_filter.mp this).2 hev
            · rfl
          · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl, _⟩; rfl
            · rintro rfl; exact ⟨rfl, hod⟩
        rw [hfilt, Finset.card_singleton]
      · have hp1 : j0.val % 2 = 1 := by omega
        have hod : p i0 ∈ Todd := hj0 ▸ hpar.2.mpr hp1
        have hev : p i0 ∉ Teven := fun h => by have := hpar.1.mp (hj0.symm ▸ h); omega
        have hfilt : ({Teven, Todd} : Finset (Finset (Fin d))).filter
            (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = {i0}) = {Teven} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heq⟩
            · rfl
            · exfalso; have : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Todd) :=
                heq.symm ▸ Finset.mem_singleton_self i0
              exact (Finset.mem_filter.mp this).2 hod
          · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl, _⟩; rfl
            · rintro rfl; exact ⟨rfl, hev⟩
        rw [hfilt, Finset.card_singleton]
    · rw [hcnt_eq ∅]
      have hpC := hp_in i0 (Finset.mem_singleton_self i0)
      rw [hC_img'] at hpC
      rcases Finset.mem_image.mp hpC with ⟨j0, _, hj0⟩
      have hpar := hmem_EO j0
      by_cases hp0 : j0.val % 2 = 0
      · have hev : p i0 ∈ Teven := hj0 ▸ hpar.1.mpr hp0
        have hod : p i0 ∉ Todd := fun h => by have := hpar.2.mp (hj0.symm ▸ h); omega
        have hfilt : ({Teven, Todd} : Finset (Finset (Fin d))).filter
            (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = ∅) = {Teven} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heq⟩
            · rfl
            · exfalso; have : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Todd) :=
                Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i0, hod⟩
              rw [heq] at this; exact Finset.notMem_empty _ this
          · rintro rfl; refine ⟨Or.inl rfl, ?_⟩
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hn⟩; exact hn hev
        rw [hfilt, Finset.card_singleton]
      · have hp1 : j0.val % 2 = 1 := by omega
        have hod : p i0 ∈ Todd := hj0 ▸ hpar.2.mpr hp1
        have hev : p i0 ∉ Teven := fun h => by have := hpar.1.mp (hj0.symm ▸ h); omega
        have hfilt : ({Teven, Todd} : Finset (Finset (Fin d))).filter
            (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = ∅) = {Todd} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, heq⟩
            · exfalso; have : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Teven) :=
                Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i0, hev⟩
              rw [heq] at this; exact Finset.notMem_empty _ this
            · rfl
          · rintro rfl; refine ⟨Or.inr rfl, ?_⟩
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hn⟩; exact hn hod
        rw [hfilt, Finset.card_singleton]

private lemma classify_even_path {d n K : ℕ} (hK1 : 1 ≤ K)
    (C : Finset (Fin d)) (E : Finset (Fin d × Fin d))
    (vs' : Fin (2 * K) → Fin d) (hvs'_inj : Function.Injective vs')
    (hC_img' : C = Finset.univ.image vs') (hC_card : C.card = 2 * K)
    (hE' : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * K,
      (z.1 = vs' ⟨j, by omega⟩ ∧ z.2 = vs' ⟨j + 1, hj⟩) ∨
      (z.2 = vs' ⟨j, by omega⟩ ∧ z.1 = vs' ⟨j + 1, hj⟩))
    (hE_has' : ∀ (j : ℕ) (hj : j + 1 < 2 * K),
      (vs' ⟨j, by omega⟩, vs' ⟨j + 1, hj⟩) ∈ E ∨ (vs' ⟨j + 1, hj⟩, vs' ⟨j, by omega⟩) ∈ E)
    (PC : Finset (Fin n)) (p : Fin n → Fin d)
    (hp_in : ∀ i ∈ PC, p i ∈ C)
    (hpos : ∀ Y : Finset (Fin n), Y ⊆ PC → 0 < MinCovCount C E PC p Y) :
    (PC = ∅ ∧ ∃ q : ℕ, 1 ≤ q ∧ MinCovCount C E ∅ p ∅ = q ∧
      (2 ≤ q → 2 * (q - 1) ≤ C.card ∧ 2 * (q - 1) - 1 ≤ E.card)) ∨
    (∃ i0 : Fin n, PC = {i0} ∧ ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ 1 ≤ b0 ∧
      MinCovCount C E {i0} p {i0} = a0 ∧ MinCovCount C E {i0} p ∅ = b0 ∧
      2 * (a0 + b0 - 1) ≤ C.card ∧ 2 * (a0 + b0 - 1) - 1 ≤ E.card) := by
  have hE_ge : 2 * K - 1 ≤ E.card := by
    let mkEdge : Fin (2 * K - 1) → Fin d × Fin d := fun j =>
      let a := vs' ⟨j.val, by omega⟩
      let b := vs' ⟨j.val + 1, by omega⟩
      if (a, b) ∈ E then (a, b) else (b, a)
    have hsub : Finset.univ.image mkEdge ⊆ E := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      dsimp only [mkEdge]; split_ifs with h
      · exact h
      · rcases hE_has' j.val (by omega) with hm | hm
        · exact absurd hm h
        · exact hm
    have hinj : Function.Injective mkEdge := by
      intro j1 j2 heq
      have hp1 : mkEdge j1 = (vs' ⟨j1.val, by omega⟩, vs' ⟨j1.val + 1, by omega⟩) ∨
                 mkEdge j1 = (vs' ⟨j1.val + 1, by omega⟩, vs' ⟨j1.val, by omega⟩) := by
        dsimp only [mkEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hp2 : mkEdge j2 = (vs' ⟨j2.val, by omega⟩, vs' ⟨j2.val + 1, by omega⟩) ∨
                 mkEdge j2 = (vs' ⟨j2.val + 1, by omega⟩, vs' ⟨j2.val, by omega⟩) := by
        dsimp only [mkEdge]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;>
      · rw [h1, h2] at heq
        have ha := congrArg Fin.val (hvs'_inj (congrArg Prod.fst heq))
        have hb := congrArg Fin.val (hvs'_inj (congrArg Prod.snd heq))
        dsimp only at ha hb
        exact Fin.ext (by omega)
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
  rcases even_path_min_covers hK1 vs' hvs'_inj E hE' hE_has' with
    ⟨hTof_inj, _, hTof_notMem, hset_Tof⟩
  let Tof : Fin (K + 1) → Finset (Fin d) := fun s =>
    (Finset.univ.filter (fun t : Fin K => t.val < s.val)).image (fun t => vs' ⟨2 * t.val + 1, by omega⟩) ∪
    (Finset.univ.filter (fun t : Fin K => s.val ≤ t.val)).image (fun t => vs' ⟨2 * t.val, by omega⟩)
  have hcnt_eq : ∀ Y : Finset (Fin n),
      MinCovCount C E PC p Y =
        (Finset.univ.filter (fun s : Fin (K + 1) => PC.filter (fun i => p i ∉ Tof s) = Y)).card := by
    intro Y
    rw [hC_img', minCovCount_eq_filter (Finset.univ.image vs') E PC p (Finset.univ.image Tof) hset_Tof Y]
    have himg : (Finset.univ.filter (fun s : Fin (K + 1) => PC.filter (fun i => p i ∉ Tof s) = Y)).image Tof =
        (Finset.univ.image Tof).filter (fun T => PC.filter (fun i => p i ∉ T) = Y) := by
      ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, hs⟩
      · rintro ⟨⟨s, rfl⟩, hs⟩; exact ⟨s, hs, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hTof_inj]
  have hinterval : ∀ x ∈ C, ∃ (t : Fin K),
      (∀ s : Fin (K + 1), x ∉ Tof s ↔ t.val < s.val) ∨
      (∀ s : Fin (K + 1), x ∉ Tof s ↔ s.val ≤ t.val) := by
    intro x hx
    rw [hC_img'] at hx
    rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
    let t : Fin K := ⟨j.val / 2, by omega⟩
    by_cases hp : j.val % 2 = 0
    · have hjeq : j = ⟨2 * t.val, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hjeq]; exact ⟨t, Or.inl (fun s => (hTof_notMem s t).1)⟩
    · have hjeq : j = ⟨2 * t.val + 1, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      rw [hjeq]; exact ⟨t, Or.inr (fun s => (hTof_notMem s t).2)⟩
  have hPC_le1 : PC.card ≤ 1 := by
    by_contra hgt1
    rcases Finset.one_lt_card.mp (by omega : 1 < PC.card) with ⟨i1, hi1, i2, hi2, hne12⟩
    rcases hinterval (p i1) (hp_in i1 hi1) with ⟨t1, h1L | h1R⟩ <;>
    rcases hinterval (p i2) (hp_in i2 hi2) with ⟨t2, h2L | h2R⟩
    · by_cases hle : t1.val ≤ t2.val
      · have h0 := hpos {i2} (by intro x hx; simp at hx; subst hx; exact hi2)
        rw [hcnt_eq {i2}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h2m' : i2 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_singleton_self i2
        have h2mem : p i2 ∉ Tof s := (Finset.mem_filter.mp h2m').2
        have h1mem : p i1 ∉ Tof s := (h1L s).mpr (by have := (h2L s).mp h2mem; omega)
        have hi1_in : i1 ∈ ({i2} : Finset (Fin n)) :=
          hpeq ▸ Finset.mem_filter.mpr ⟨hi1, h1mem⟩
        simp at hi1_in; exact hne12 hi1_in
      · have h0 := hpos {i1} (by intro x hx; simp at hx; subst hx; exact hi1)
        rw [hcnt_eq {i1}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h1m' : i1 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_singleton_self i1
        have h1mem : p i1 ∉ Tof s := (Finset.mem_filter.mp h1m').2
        have h2mem : p i2 ∉ Tof s := (h2L s).mpr (by have := (h1L s).mp h1mem; omega)
        have hi2_in : i2 ∈ ({i1} : Finset (Fin n)) :=
          hpeq ▸ Finset.mem_filter.mpr ⟨hi2, h2mem⟩
        simp at hi2_in; exact hne12 hi2_in.symm
    · by_cases hle : t2.val ≤ t1.val
      · have h0 := hpos {i1, i2} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        rw [hcnt_eq {i1, i2}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h1m' : i1 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_insert_self i1 {i2}
        have h2m' : i2 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i2)
        have h1m : p i1 ∉ Tof s := (Finset.mem_filter.mp h1m').2
        have h2m : p i2 ∉ Tof s := (Finset.mem_filter.mp h2m').2
        have a := (h1L s).mp h1m; have b := (h2R s).mp h2m; omega
      · have h0 := hpos ∅ (Finset.empty_subset PC)
        rw [hcnt_eq ∅] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        by_cases hs1 : t1.val < s.val
        · have : i1 ∈ (∅ : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi1, (h1L s).mpr hs1⟩
          exact Finset.notMem_empty _ this
        · have : i2 ∈ (∅ : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi2, (h2R s).mpr (by omega)⟩
          exact Finset.notMem_empty _ this
    · by_cases hle : t1.val ≤ t2.val
      · have h0 := hpos {i1, i2} (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
        rw [hcnt_eq {i1, i2}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h1m' : i1 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_insert_self i1 {i2}
        have h2m' : i2 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i2)
        have h1m : p i1 ∉ Tof s := (Finset.mem_filter.mp h1m').2
        have h2m : p i2 ∉ Tof s := (Finset.mem_filter.mp h2m').2
        have a := (h1R s).mp h1m; have b := (h2L s).mp h2m; omega
      · have h0 := hpos ∅ (Finset.empty_subset PC)
        rw [hcnt_eq ∅] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        by_cases hs1 : s.val ≤ t1.val
        · have : i1 ∈ (∅ : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi1, (h1R s).mpr hs1⟩
          exact Finset.notMem_empty _ this
        · have : i2 ∈ (∅ : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi2, (h2L s).mpr (by omega)⟩
          exact Finset.notMem_empty _ this
    · by_cases hle : t1.val ≤ t2.val
      · have h0 := hpos {i1} (by intro x hx; simp at hx; subst hx; exact hi1)
        rw [hcnt_eq {i1}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h1m' : i1 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_singleton_self i1
        have h1m : p i1 ∉ Tof s := (Finset.mem_filter.mp h1m').2
        have h2m : p i2 ∉ Tof s := (h2R s).mpr (by have := (h1R s).mp h1m; omega)
        have hi2_in : i2 ∈ ({i1} : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi2, h2m⟩
        simp at hi2_in; exact hne12 hi2_in.symm
      · have h0 := hpos {i2} (by intro x hx; simp at hx; subst hx; exact hi2)
        rw [hcnt_eq {i2}] at h0
        rcases Finset.card_pos.mp h0 with ⟨s, hs⟩
        have hpeq := (Finset.mem_filter.mp hs).2
        have h2m' : i2 ∈ PC.filter (fun i => p i ∉ Tof s) := hpeq.symm ▸ Finset.mem_singleton_self i2
        have h2m : p i2 ∉ Tof s := (Finset.mem_filter.mp h2m').2
        have h1m : p i1 ∉ Tof s := (h1R s).mpr (by have := (h2R s).mp h2m; omega)
        have hi1_in : i1 ∈ ({i2} : Finset (Fin n)) := hpeq ▸ Finset.mem_filter.mpr ⟨hi1, h1m⟩
        simp at hi1_in; exact hne12 hi1_in
  by_cases hPC0 : PC = ∅
  · subst hPC0
    left
    refine ⟨rfl, K + 1, by omega, ?_, ?_⟩
    · rw [hcnt_eq ∅]
      have hfilt : Finset.univ.filter (fun s : Fin (K + 1) => (∅ : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = ∅) = Finset.univ := by
        rw [Finset.filter_eq_self]; intro s _; simp
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    · intro _; omega
  · right
    have hcard1 : PC.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hPC0); omega
    rcases Finset.card_eq_one.mp hcard1 with ⟨i0, hi0_eq⟩
    subst hi0_eq
    let a0 := MinCovCount C E {i0} p {i0}
    let b0 := MinCovCount C E {i0} p ∅
    have ha0 : 1 ≤ a0 := hpos {i0} (Finset.Subset.refl _)
    have hb0 : 1 ≤ b0 := hpos ∅ (Finset.empty_subset _)
    have hsum_ab : a0 + b0 = K + 1 := by
      dsimp only [a0, b0]
      rw [hcnt_eq {i0}, hcnt_eq ∅]
      have hd : Disjoint
          (Finset.univ.filter (fun s : Fin (K + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = {i0}))
          (Finset.univ.filter (fun s : Fin (K + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = ∅)) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact Finset.singleton_ne_empty i0 (e1.symm.trans e2)
      rw [← Finset.card_union_of_disjoint hd]
      have hu : (Finset.univ.filter (fun s : Fin (K + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = {i0})) ∪
          (Finset.univ.filter (fun s : Fin (K + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = ∅)) = Finset.univ := by
        ext s
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hmem : p i0 ∉ Tof s
        · left; ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, hmem⟩
        · right; ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hn⟩; exact hn (by tauto)
      rw [hu, Finset.card_univ, Fintype.card_fin]
    refine ⟨i0, rfl, a0, b0, ha0, hb0, rfl, rfl, by omega, by omega⟩

private lemma classify_component {d n : ℕ}
    (C : Finset (Fin d)) (hCne : C.Nonempty)
    (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
    (hE_in : ∀ z ∈ E, z.1 ∈ C ∧ z.2 ∈ C ∧ z.1 ∈ left ∧ z.2 ∉ left)
    (hdeg : ∀ v ∈ C, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2)
    (hconn : ∀ u ∈ C, ∀ w ∈ C, Relation.ReflTransGen (fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) u w)
    (PC : Finset (Fin n)) (p : Fin n → Fin d)
    (hp_inj : Set.InjOn p PC) (hp_in : ∀ i ∈ PC, p i ∈ C)
    (hpos : ∀ Y : Finset (Fin n), Y ⊆ PC → 0 < MinCovCount C E PC p Y) :
    (PC = ∅ ∧ ∃ q : ℕ, 1 ≤ q ∧ MinCovCount C E ∅ p ∅ = q ∧
      (2 ≤ q → 2 * (q - 1) ≤ C.card ∧ 2 * (q - 1) - 1 ≤ E.card)) ∨
    (∃ i0 : Fin n, PC = {i0} ∧ ∃ a0 b0 : ℕ, 1 ≤ a0 ∧ 1 ≤ b0 ∧
      MinCovCount C E {i0} p {i0} = a0 ∧ MinCovCount C E {i0} p ∅ = b0 ∧
      2 * (a0 + b0 - 1) ≤ C.card ∧ 2 * (a0 + b0 - 1) - 1 ≤ E.card) := by
  let adj : Fin d → Fin d → Prop := fun a b => (a, b) ∈ E ∨ (b, a) ∈ E
  have hadj_symm : ∀ a b, adj a b → adj b a := fun a b h => h.symm
  have hbip : ∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left := fun z hz => (hE_in z hz).2.2
  have hadj_bip : ∀ a b, adj a b → (a ∈ left ↔ b ∉ left) := by
    intro a b h
    rcases h with h1 | h2
    · exact ⟨fun _ => (hbip _ h1).2, fun _ => (hbip _ h1).1⟩
    · exact ⟨fun ha => absurd ha (hbip _ h2).2, fun hnb => absurd (hbip _ h2).1 hnb⟩
  have hadj_ne : ∀ a b, adj a b → a ≠ b := by
    intro a b h heq; subst heq; have := hadj_bip a a h; tauto
  have hdeg_nb : ∀ v ∈ C, (Finset.univ.filter (fun w => adj v w)).card ≤ 2 := by
    intro v hv
    rw [deg_neighbors_card E left hbip v]
    exact hdeg v hv
  -- Find a maximum-length simple chain L in C
  let lens : Finset ℕ := (Finset.range (C.card + 1)).filter (fun k => ∃ L : List (Fin d), IsChain C adj L ∧ L.length = k)
  have h1_mem : 1 ∈ lens := by
    rcases hCne with ⟨v0, hv0⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.card_pos.mpr ⟨v0, hv0⟩; omega),
      ⟨[v0], ⟨by simp, by simp [hv0], by intro i hi; simp at hi⟩, rfl⟩⟩
  obtain ⟨r, hr_ge1, L, hLchain, hLlen, hLmax⟩ :
      ∃ r : ℕ, 1 ≤ r ∧ ∃ L : List (Fin d), IsChain C adj L ∧ L.length = r ∧
        ∀ L' : List (Fin d), IsChain C adj L' → L'.length ≤ r := by
    refine ⟨lens.max' ⟨1, h1_mem⟩, Finset.le_max' lens 1 h1_mem, ?_⟩
    rcases (Finset.mem_filter.mp (Finset.max'_mem lens ⟨1, h1_mem⟩)).2 with ⟨L, hLchain, hLlen⟩
    refine ⟨L, hLchain, hLlen, fun L' hL' => ?_⟩
    have hleC : L'.length ≤ C.card := by
      have hsub : L'.toFinset ⊆ C := fun x hx => hL'.2.1 x (List.mem_toFinset.mp hx)
      rw [← List.toFinset_card_of_nodup hL'.1]
      exact Finset.card_le_card hsub
    exact Finset.le_max' lens L'.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨L', hL', rfl⟩⟩)
  rcases hLchain with ⟨hLnodup, hLinC, hLadj⟩
  -- Helper: any neighbor of an interior vertex L[i] (0 < i < r - 1) is L[i-1] or L[i+1]
  have hinterior_nb : ∀ (i : ℕ) (hi1 : 0 < i) (hi2 : i + 1 < r) (w : Fin d),
      adj (L.get ⟨i, by omega⟩) w →
      w = L.get ⟨i - 1, by omega⟩ ∨ w = L.get ⟨i + 1, by omega⟩ := by
    intro i hi1 hi2 w hadjw
    let vi := L.get ⟨i, by omega⟩
    let vp := L.get ⟨i - 1, by omega⟩
    let vn := L.get ⟨i + 1, by omega⟩
    have hvp : adj vi vp := hadj_symm _ _ (by
      have := hLadj (i - 1) (by omega)
      have heq : (⟨i - 1 + 1, by omega⟩ : Fin L.length) = ⟨i, by omega⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at this)
    have hvn : adj vi vn := hLadj i (by omega)
    have hne_pn : vp ≠ vn := by
      intro h
      have := (List.Nodup.get_inj_iff hLnodup).mp h
      have := congrArg Fin.val this; dsimp at this; omega
    by_contra hnot
    push Not at hnot
    have h3 : ({vp, vn, w} : Finset (Fin d)) ⊆ Finset.univ.filter (fun x => adj vi x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvn⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadjw⟩
    have hcard3 : ({vp, vn, w} : Finset (Fin d)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact Ne.symm hnot.2
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pn, Ne.symm hnot.1⟩
    have hle2 : (Finset.univ.filter (fun x => adj vi x)).card ≤ 2 :=
      hdeg_nb vi (hLinC vi (List.get_mem L _))
    have := Finset.card_le_card h3
    omega
  -- Helper: any neighbor of any vertex in L is ALREADY in L!
  have hnb_in_L : ∀ x ∈ L, ∀ w : Fin d, adj x w → w ∈ L := by
    intro x hx w hadjw
    have hwC : w ∈ C := by
      rcases hadjw with h | h
      · exact (hE_in _ h).2.1
      · exact (hE_in _ h).1
    rcases List.mem_iff_get.mp hx with ⟨idx, rfl⟩
    by_cases h0 : idx.val = 0
    · by_contra hnot
      have hchain' : IsChain C adj (w :: L) := by
        refine ⟨List.nodup_cons.mpr ⟨hnot, hLnodup⟩, ?_, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hyL; exact hwC; exact hLinC y hyL
        · intro j hj
          cases j with
          | zero =>
            have hidx0 : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [hidx0] at hadjw
            simpa using hadj_symm _ _ hadjw
          | succ j =>
            simpa using hLadj j (by simp at hj; omega)
      have := hLmax (w :: L) hchain'
      simp [hLlen] at this
    · by_cases hlast : idx.val + 1 = r
      · by_contra hnot
        have hchain' : IsChain C adj (L ++ [w]) := by
          refine ⟨List.nodup_append.mpr ⟨hLnodup, List.nodup_singleton w, fun a ha b hb => by
            simp at hb; subst hb; intro he; exact hnot (he ▸ ha)⟩, ?_, ?_⟩
          · intro y hy; rcases List.mem_append.mp hy with hyL | hyw
            · exact hLinC y hyL
            · simp at hyw; subst hyw; exact hwC
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj' : j + 1 < L.length
            · simp only [List.get_eq_getElem, List.getElem_append_left (by omega : j < L.length),
                List.getElem_append_left hj']
              exact hLadj j hj'
            · have hj_eq : j = L.length - 1 := by omega
              have hj_lt : j < L.length := by omega
              have hidx_eq : idx = ⟨j, hj_lt⟩ := Fin.ext (by dsimp only; omega)
              simp only [List.get_eq_getElem, List.getElem_append_left hj_lt]
              have hlast_get : (L ++ [w])[j + 1]'(by simp; omega) = w := by
                rw [List.getElem_append_right (by omega : L.length ≤ j + 1)]
                have : j + 1 - L.length = 0 := by omega
                simp [this]
              rw [hlast_get]
              simpa [List.get_eq_getElem, hidx_eq] using hadjw
        have := hLmax (L ++ [w]) hchain'
        simp [hLlen] at this
      · rcases hinterior_nb idx.val (by omega) (by omega) w hadjw with rfl | rfl <;>
          exact List.get_mem L _
  -- Hence C = L.toFinset!
  have hC_eq_L : ∀ x ∈ C, x ∈ L := by
    intro x hx
    have h0mem : L.get ⟨0, by omega⟩ ∈ C := hLinC _ (List.get_mem L _)
    have hrt := hconn _ h0mem x hx
    have hstep : ∀ {a b}, Relation.ReflTransGen adj a b → a ∈ L → b ∈ L := by
      intro a b hrel ha
      induction hrel with
      | refl => exact ha
      | tail _ hst ih => exact hnb_in_L _ ih _ hst
    exact hstep hrt (List.get_mem L _)
  let vs : Fin r → Fin d := fun i => L.get ⟨i.val, by omega⟩
  have hvs_inj : Function.Injective vs := fun a b h => Fin.ext (by
    have h1 := (List.Nodup.get_inj_iff hLnodup).mp h
    have h2 := congrArg Fin.val h1
    dsimp only at h2
    exact h2)
  have hC_img : C = Finset.univ.image vs := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rcases List.mem_iff_get.mp (hC_eq_L x hx) with ⟨idx, rfl⟩
      exact ⟨⟨idx.val, by omega⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact hLinC _ (List.get_mem L _)
  have hC_card : C.card = r := by
    rw [hC_img, Finset.card_image_of_injective _ hvs_inj, Finset.card_univ, Fintype.card_fin]
  -- Helper: classify every edge z in E in terms of vs indices
  have hE_indices : ∀ z ∈ E, ∃ (i j : Fin r), i.val < j.val ∧
      ((z.1 = vs i ∧ z.2 = vs j) ∨ (z.2 = vs i ∧ z.1 = vs j)) ∧
      (j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = r ∧ 3 ≤ r)) := by
    intro z hz
    have h1 : z.1 ∈ C := (hE_in z hz).1
    have h2 : z.2 ∈ C := (hE_in z hz).2.1
    rw [hC_img] at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, ha⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
    have hadjab : adj (vs a) (vs b) := Or.inl (by rw [ha, hb]; exact hz)
    have hne : a ≠ b := fun h => hadj_ne _ _ hadjab (by rw [h])
    have hclassify : ∀ (i j : Fin r), i.val < j.val → adj (vs i) (vs j) →
        j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val + 1 = r ∧ 3 ≤ r) := by
      intro i j hij hadjij
      by_cases hi0 : i.val = 0
      · by_cases hjlast : j.val + 1 = r
        · by_cases hr3 : 3 ≤ r
          · exact Or.inr ⟨hi0, hjlast, hr3⟩
          · left; omega
        · rcases hinterior_nb j.val (by omega) (by omega) (vs i) (hadj_symm _ _ hadjij) with h1' | h2'
          · left; have := (List.Nodup.get_inj_iff hLnodup).mp h1'; have := congrArg Fin.val this; dsimp at this; omega
          · exfalso; have := (List.Nodup.get_inj_iff hLnodup).mp h2'; have := congrArg Fin.val this; dsimp at this; omega
      · rcases hinterior_nb i.val (by omega) (by omega) (vs j) hadjij with h1' | h2'
        · exfalso; have := (List.Nodup.get_inj_iff hLnodup).mp h1'; have := congrArg Fin.val this; dsimp at this; omega
        · left; have := (List.Nodup.get_inj_iff hLnodup).mp h2'; have := congrArg Fin.val this; dsimp at this; omega
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨a, b, hlt, Or.inl ⟨ha.symm, hb.symm⟩, hclassify a b hlt hadjab⟩
    · exact ⟨b, a, hgt, Or.inr ⟨hb.symm, ha.symm⟩, hclassify b a hgt (hadj_symm _ _ hadjab)⟩
  -- Helper: count edges in E using unordered pairs
  have hedge_unique : ∀ (a b : Fin d), adj a b →
      ((a, b) ∈ E ∧ (b, a) ∉ E) ∨ ((b, a) ∈ E ∧ (a, b) ∉ E) := by
    intro a b hab
    rcases hab with h1 | h2
    · left; refine ⟨h1, fun h2 => (hbip (a, b) h1).2 (hbip (b, a) h2).1⟩
    · right; refine ⟨h2, fun h1 => (hbip (a, b) h1).2 (hbip (b, a) h2).1⟩
  -- Split on whether the chain closes into a cycle (r >= 3 and adj (vs 0) (vs (r-1)))
  by_cases hcyc : 3 ≤ r ∧ adj (vs ⟨0, by omega⟩) (vs ⟨r - 1, by omega⟩)
  · -- EVEN CYCLE CASE
    -- Prove r is even using bipartiteness!
    have hpar_vs : ∀ i : Fin r, (vs i ∈ left ↔ (vs ⟨0, by omega⟩ ∈ left ↔ i.val % 2 = 0)) := by
      intro i
      induction hi : i.val generalizing i with
      | zero =>
        have : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [this]; simp
      | succ m ih =>
        let i' : Fin r := ⟨m, by omega⟩
        have h1 := ih i' rfl
        have hstep := hadj_bip (vs i') (vs i) (by
          have := hLadj m (by omega)
          have heq : (⟨m + 1, by omega⟩ : Fin L.length) = ⟨i.val, by omega⟩ := Fin.ext (by dsimp; omega)
          rwa [heq] at this)
        dsimp only [i'] at h1
        have hmod : (m + 1) % 2 = 0 ↔ ¬ (m % 2 = 0) := by omega
        rw [hmod]
        tauto
    have hr_even : r % 2 = 0 := by
      have h1 := hpar_vs ⟨r - 1, by omega⟩
      have h2 := hadj_bip (vs ⟨0, by omega⟩) (vs ⟨r - 1, by omega⟩) hcyc.2
      dsimp only at h1
      by_contra hodd
      have hrm : (r - 1) % 2 = 0 := by omega
      rw [hrm] at h1
      tauto
    obtain ⟨K, hr2K⟩ : ∃ K, r = 2 * K := ⟨r / 2, by omega⟩
    have hK2 : 2 ≤ K := by omega
    let vs' : Fin (2 * K) → Fin d := fun i => vs ⟨i.val, by omega⟩
    have hvs'_inj : Function.Injective vs' := fun a b h => Fin.ext (by
      have := congrArg Fin.val (hvs_inj h); dsimp at this; exact this)
    have hC_img' : C = Finset.univ.image vs' := by
      rw [hC_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, vs']
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
    have hE_cyc : ∀ z ∈ E, ∃ j : Fin (2 * K),
        (z.1 = vs' j ∧ z.2 = vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩) ∨
        (z.2 = vs' j ∧ z.1 = vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩) := by
      intro z hz
      rcases hE_indices z hz with ⟨i, j, hij, huv, hstep | ⟨hi0, hjlast, _⟩⟩
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        have hmod : (i.val + 1) % (2 * K) = j.val := by
          rw [Nat.mod_eq_of_lt (by omega)]; exact hstep.symm
        rcases huv with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · left; refine ⟨h1, ?_⟩; rw [h2]; dsimp [vs']; congr 1; exact Fin.ext hmod.symm
        · right; refine ⟨h2, ?_⟩; rw [h1]; dsimp [vs']; congr 1; exact Fin.ext hmod.symm
      · refine ⟨⟨j.val, by omega⟩, ?_⟩
        have hmod : (j.val + 1) % (2 * K) = i.val := by
          have : j.val + 1 = 2 * K := by omega
          rw [this, Nat.mod_self]; omega
        rcases huv with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · right; refine ⟨h2, ?_⟩; rw [h1]; dsimp [vs']; congr 1; exact Fin.ext hmod.symm
        · left; refine ⟨h1, ?_⟩; rw [h2]; dsimp [vs']; congr 1; exact Fin.ext hmod.symm
    have hE_has_cyc : ∀ j : Fin (2 * K),
        (vs' j, vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩) ∈ E ∨
        (vs' ⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩, vs' j) ∈ E := by
      intro j
      by_cases hj : j.val + 1 < 2 * K
      · have hmod : (j.val + 1) % (2 * K) = j.val + 1 := Nat.mod_eq_of_lt hj
        have hadj := hLadj j.val (by omega)
        have h1 : (⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩ : Fin (2 * K)) = ⟨j.val + 1, hj⟩ :=
          Fin.ext hmod
        rw [h1]; exact hadj
      · have hjeq : j.val = r - 1 := by omega
        have hmod : (j.val + 1) % (2 * K) = 0 := by
          have : j.val + 1 = 2 * K := by omega
          rw [this, Nat.mod_self]
        have h1 : (⟨(j.val + 1) % (2 * K), Nat.mod_lt _ (by omega)⟩ : Fin (2 * K)) = ⟨0, by omega⟩ :=
          Fin.ext hmod
        have h2 : (⟨j.val, by omega⟩ : Fin r) = ⟨r - 1, by omega⟩ := Fin.ext hjeq
        rw [h1]; dsimp [vs']; rw [h2]; exact hcyc.2.symm
    exact classify_even_cycle hK2 C E vs' hvs'_inj hC_img' (by rw [hC_card, hr2K]) hE_cyc hE_has_cyc PC p hp_in hpos
  · -- PATH CASE (isolated vertex, odd path, or even path)
    have hE_path : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < r,
        (z.1 = vs ⟨j, by omega⟩ ∧ z.2 = vs ⟨j + 1, hj⟩) ∨
        (z.2 = vs ⟨j, by omega⟩ ∧ z.1 = vs ⟨j + 1, hj⟩) := by
      intro z hz
      rcases hE_indices z hz with ⟨i, j, hij, huv, hstep | ⟨hi0, hjlast, hr3⟩⟩
      · refine ⟨i.val, by omega, ?_⟩
        have hjeq : (⟨i.val + 1, by omega⟩ : Fin r) = j := Fin.ext hstep.symm
        rwa [hjeq]
      · exfalso; apply hcyc; refine ⟨hr3, ?_⟩
        have hi' : i = ⟨0, by omega⟩ := Fin.ext hi0
        have hj' : j = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rcases huv with ⟨h1, h2⟩ | ⟨h2, h1⟩
        · exact Or.inl (by rw [← hi', ← hj', ← h1, ← h2]; exact hz)
        · exact Or.inr (by rw [← hi', ← hj', ← h1, ← h2]; exact hz)
    have hE_has_path : ∀ (j : ℕ) (hj : j + 1 < r),
        (vs ⟨j, by omega⟩, vs ⟨j + 1, hj⟩) ∈ E ∨ (vs ⟨j + 1, hj⟩, vs ⟨j, by omega⟩) ∈ E :=
      fun j hj => hLadj j (by omega)
    by_cases hr1 : r = 1
    · -- ISOLATED VERTEX: E = ∅, unique min cover ∅
      have hE0 : E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; rcases hE_path z hz with ⟨j, hj, _⟩; omega
      have hmin0 : ∀ Y : Finset (Fin n), MinCovCount C E PC p Y = if Y = PC then 1 else 0 := by
        intro Y
        unfold MinCovCount
        have hfilt : C.powerset.filter (fun T => IsCov E T ∧ PC.filter (fun i => p i ∉ T) = Y ∧
            ∀ U ∈ C.powerset, IsCov E U → T.card ≤ U.card) =
            if Y = PC then {∅} else ∅ := by
          ext T
          by_cases hY : Y = PC
          · subst hY
            rw [if_pos rfl]
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
            constructor
            · rintro ⟨_, _, _, hmin⟩
              have := hmin ∅ (Finset.empty_subset _) (by simp [IsCov, hE0])
              simp only [Finset.card_empty] at this
              exact Finset.card_eq_zero.mp (by omega)
            · rintro rfl
              refine ⟨Finset.empty_subset _, by simp [IsCov, hE0], by simp, fun _ _ _ => Nat.zero_le _⟩
          · rw [if_neg hY]
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
            rintro ⟨_, _, hpeq, hmin⟩
            have hT0 : T = ∅ := Finset.card_eq_zero.mp (by
              have := hmin ∅ (Finset.empty_subset _) (by simp [IsCov, hE0])
              simp only [Finset.card_empty] at this
              omega)
            subst hT0
            simp only [Finset.notMem_empty, not_false_eq_true, Finset.filter_true] at hpeq
            exact hY hpeq.symm
        rw [hfilt]; split_ifs <;> simp
      have hPC0 : PC = ∅ := by
        by_contra hne
        have h0 := hpos ∅ (Finset.empty_subset PC)
        rw [hmin0 ∅, if_neg (Ne.symm hne)] at h0
        omega
      subst hPC0
      left
      refine ⟨rfl, 1, le_rfl, ?_, by intro h; omega⟩
      rw [hmin0 ∅, if_pos rfl]
    · by_cases hr_odd : r % 2 = 1
      · -- ODD PATH: r = 2*K + 1, K >= 1, unique min cover => PC = ∅, count = 1
        obtain ⟨K, hr_eq⟩ : ∃ K, r = 2 * K + 1 := ⟨r / 2, by omega⟩
        have hK1 : 1 ≤ K := by omega
        let vs' : Fin (2 * K + 1) → Fin d := fun i => vs ⟨i.val, by omega⟩
        have hvs'_inj : Function.Injective vs' := fun a b h => Fin.ext (by
          have := congrArg Fin.val (hvs_inj h); dsimp at this; exact this)
        have hC_img' : C = Finset.univ.image vs' := by
          rw [hC_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, vs']
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
        have hE' : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * K + 1,
            (z.1 = vs' ⟨j, by omega⟩ ∧ z.2 = vs' ⟨j + 1, hj⟩) ∨
            (z.2 = vs' ⟨j, by omega⟩ ∧ z.1 = vs' ⟨j + 1, hj⟩) := by
          intro z hz; rcases hE_path z hz with ⟨j, hj, h⟩
          exact ⟨j, by omega, h⟩
        have hE_has' : ∀ (j : ℕ) (hj : j + 1 < 2 * K + 1),
            (vs' ⟨j, by omega⟩, vs' ⟨j + 1, hj⟩) ∈ E ∨ (vs' ⟨j + 1, hj⟩, vs' ⟨j, by omega⟩) ∈ E :=
          fun j hj => hE_has_path j (by omega)
        have huniq := odd_path_unique_min_cover hK1 vs' hvs'_inj E hE' hE_has'
        let Todd : Finset (Fin d) := Finset.univ.image (fun t : Fin K => vs' ⟨2 * t.val + 1, by omega⟩)
        have hcnt_eq : ∀ Y : Finset (Fin n),
            MinCovCount C E PC p Y = if PC.filter (fun i => p i ∉ Todd) = Y then 1 else 0 := by
          intro Y
          rw [hC_img', minCovCount_eq_filter (Finset.univ.image vs') E PC p {Todd} huniq Y]
          split_ifs with h
          · rw [Finset.filter_singleton, if_pos h, Finset.card_singleton]
          · rw [Finset.filter_singleton, if_neg h, Finset.card_empty]
        have hPC0 : PC = ∅ := by
          by_contra hne
          rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨i0, hi0⟩
          have h1 := hpos ∅ (Finset.empty_subset PC)
          have h2 := hpos {i0} (by intro x hx; simp at hx; subst hx; exact hi0)
          rw [hcnt_eq ∅] at h1
          rw [hcnt_eq {i0}] at h2
          split_ifs at h1 with e1 <;> [skip; omega]
          split_ifs at h2 with e2 <;> [skip; omega]
          have : (∅ : Finset (Fin n)) = {i0} := e1.symm.trans e2
          exact Finset.singleton_ne_empty i0 this.symm
        subst hPC0
        left
        refine ⟨rfl, 1, le_rfl, ?_, by intro h; omega⟩
        rw [hcnt_eq ∅]; simp
      · -- EVEN PATH: r = 2*K, K >= 1
        obtain ⟨K, hr_eq⟩ : ∃ K, r = 2 * K := ⟨r / 2, by omega⟩
        have hK1 : 1 ≤ K := by omega
        let vs' : Fin (2 * K) → Fin d := fun i => vs ⟨i.val, by omega⟩
        have hvs'_inj : Function.Injective vs' := fun a b h => Fin.ext (by
          have := congrArg Fin.val (hvs_inj h); dsimp at this; exact this)
        have hC_img' : C = Finset.univ.image vs' := by
          rw [hC_img]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, vs']
          constructor
          · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact ⟨⟨i.val, by omega⟩, rfl⟩
        have hE' : ∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * K,
            (z.1 = vs' ⟨j, by omega⟩ ∧ z.2 = vs' ⟨j + 1, hj⟩) ∨
            (z.2 = vs' ⟨j, by omega⟩ ∧ z.1 = vs' ⟨j + 1, hj⟩) := by
          intro z hz; rcases hE_path z hz with ⟨j, hj, h⟩
          exact ⟨j, by omega, h⟩
        have hE_has' : ∀ (j : ℕ) (hj : j + 1 < 2 * K),
            (vs' ⟨j, by omega⟩, vs' ⟨j + 1, hj⟩) ∈ E ∨ (vs' ⟨j + 1, hj⟩, vs' ⟨j, by omega⟩) ∈ E :=
          fun j hj => hE_has_path j (by omega)
        exact classify_even_path hK1 C E vs' hvs'_inj hC_img' (by rw [hC_card, hr_eq]) hE' hE_has' PC p hp_in hpos

-- Global strong induction decomposing (V, E, Pset) into port pairs (A, B) and unmarked factors Q
private lemma decomp_bipartite_deg2 {d n : ℕ} (left : Finset (Fin d)) (p : Fin n → Fin d) :
    ∀ (V : Finset (Fin d)) (E : Finset (Fin d × Fin d)) (Pset : Finset (Fin n)),
      (∀ z ∈ E, z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 ∈ left ∧ z.2 ∉ left) →
      (∀ v ∈ V, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2) →
      Set.InjOn p Pset → (∀ i ∈ Pset, p i ∈ V) →
      (∀ X : Finset (Fin n), X ⊆ Pset → 0 < MinCovCount V E Pset p X) →
      ∃ (A B : Fin n → ℕ) (Q : List ℕ),
        (∀ q ∈ Q, 2 ≤ q) ∧ (∀ i ∈ Pset, 1 ≤ A i ∧ 1 ≤ B i) ∧
        (∀ X : Finset (Fin n), X ⊆ Pset →
          MinCovCount V E Pset p X = Q.prod * Pset.prod (fun i => if i ∈ X then A i else B i)) ∧
        2 * (Pset.sum (fun i => A i + B i - 1) + (Q.map (fun q => q - 1)).sum) ≤ V.card ∧
        Pset.sum (fun i => 2 * (A i + B i - 1) - 1) + (Q.map (fun q => 2 * (q - 1) - 1)).sum ≤ E.card := by
  intro V
  induction hnV : V.card using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    intro E Pset hE_in hdeg hp_inj hp_in hpos
    by_cases hVne : V.Nonempty
    · rcases hVne with ⟨v0, hv0⟩
      let adj : Fin d → Fin d → Prop := fun a b => (a, b) ∈ E ∨ (b, a) ∈ E
      let C : Finset (Fin d) := V.filter (fun w => Relation.ReflTransGen adj v0 w)
      have hv0C : v0 ∈ C := Finset.mem_filter.mpr ⟨hv0, Relation.ReflTransGen.refl⟩
      have hCsub : C ⊆ V := Finset.filter_subset _ _
      have hC_closed : ∀ u ∈ C, ∀ w : Fin d, adj u w → w ∈ C := by
        intro u hu w hadj
        have hwV : w ∈ V := by rcases hadj with h | h; exact (hE_in _ h).2.1; exact (hE_in _ h).1
        exact Finset.mem_filter.mpr ⟨hwV, Relation.ReflTransGen.tail (Finset.mem_filter.mp hu).2 hadj⟩
      have hC_conn : ∀ u ∈ C, ∀ w ∈ C, Relation.ReflTransGen adj u w := by
        intro u hu w hw
        have hsym : ∀ {a b}, Relation.ReflTransGen adj a b → Relation.ReflTransGen adj b a := by
          intro a b hrel
          induction hrel with
          | refl => exact Relation.ReflTransGen.refl
          | tail _ hst ih' => exact Relation.ReflTransGen.head hst.symm ih'
        exact (hsym (Finset.mem_filter.mp hu).2).trans (Finset.mem_filter.mp hw).2
      let V' := V \ C
      let EC := E.filter (fun z => z.1 ∈ C)
      let E' := E.filter (fun z => z.1 ∉ C)
      let PC := Pset.filter (fun i => p i ∈ C)
      let P' := Pset.filter (fun i => p i ∉ C)
      have hdisjV : Disjoint C V' := Finset.disjoint_sdiff
      have hV_eq : C ∪ V' = V := Finset.union_sdiff_of_subset hCsub
      have hdisjE : Disjoint EC E' := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hE_eq : EC ∪ E' = E := by
        ext z; simp only [EC, E', Finset.mem_union, Finset.mem_filter]; tauto
      have hdisjP : Disjoint PC P' := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hP_eq : PC ∪ P' = Pset := by
        ext i; simp only [PC, P', Finset.mem_union, Finset.mem_filter]; tauto
      have hEC_in : ∀ z ∈ EC, z.1 ∈ C ∧ z.2 ∈ C ∧ z.1 ∈ left ∧ z.2 ∉ left := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzE, hz1C⟩
        exact ⟨hz1C, hC_closed z.1 hz1C z.2 (Or.inl hzE), (hE_in z hzE).2.2⟩
      have hE'_in : ∀ z ∈ E', z.1 ∈ V' ∧ z.2 ∈ V' ∧ z.1 ∈ left ∧ z.2 ∉ left := by
        intro z hz
        rcases Finset.mem_filter.mp hz with ⟨hzE, hz1nC⟩
        have hz2nC : z.2 ∉ C := fun hz2C => hz1nC (hC_closed z.2 hz2C z.1 (Or.inr hzE))
        exact ⟨Finset.mem_sdiff.mpr ⟨(hE_in z hzE).1, hz1nC⟩,
          Finset.mem_sdiff.mpr ⟨(hE_in z hzE).2.1, hz2nC⟩, (hE_in z hzE).2.2⟩
      have hEC_conn : ∀ u ∈ C, ∀ w ∈ C, Relation.ReflTransGen (fun a b => (a, b) ∈ EC ∨ (b, a) ∈ EC) u w := by
        intro u hu w hw
        have hlift : ∀ {a b}, Relation.ReflTransGen adj a b → a ∈ C →
            Relation.ReflTransGen (fun a b => (a, b) ∈ EC ∨ (b, a) ∈ EC) a b := by
          intro a b hrel
          induction hrel with
          | refl => intro _; exact Relation.ReflTransGen.refl
          | @tail b c hab hbc ih' =>
            intro haC
            have hbC : b ∈ C := by
              clear ih' hbc
              induction hab with
              | refl => exact haC
              | tail _ hst ih2 => exact hC_closed _ ih2 _ hst
            refine Relation.ReflTransGen.tail (ih' haC) ?_
            rcases hbc with h | h
            · exact Or.inl (Finset.mem_filter.mpr ⟨h, hbC⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨h, hC_closed _ hbC _ (Or.inr h)⟩)
        exact hlift (hC_conn u hu w hw) hu
      have hsplit : ∀ X ⊆ Pset, MinCovCount V E Pset p X =
          MinCovCount C EC PC p (X ∩ PC) * MinCovCount V' E' P' p (X ∩ P') := by
        intro X hX
        rw [← hV_eq, ← hE_eq, ← hP_eq]
        exact minCovCount_split C V' hdisjV EC E'
          (fun z hz => ⟨(hEC_in z hz).1, (hEC_in z hz).2.1⟩)
          (fun z hz => ⟨(hE'_in z hz).1, (hE'_in z hz).2.1⟩)
          PC P' hdisjP p
          (fun i hi => (Finset.mem_filter.mp hi).2)
          (fun i hi => Finset.mem_sdiff.mpr ⟨hp_in i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
          X (by rwa [hP_eq])
      have hposC : ∀ Y ⊆ PC, 0 < MinCovCount C EC PC p Y := by
        intro Y hY
        have hYsub : Y ⊆ Pset := hY.trans (Finset.filter_subset _ _)
        have h1 := hpos Y hYsub
        rw [hsplit Y hYsub, Finset.inter_eq_left.mpr hY] at h1
        exact Nat.pos_of_mul_pos_right h1
      have hpos' : ∀ Z ⊆ P', 0 < MinCovCount V' E' P' p Z := by
        intro Z hZ
        have hZsub : Z ⊆ Pset := hZ.trans (Finset.filter_subset _ _)
        have h1 := hpos Z hZsub
        rw [hsplit Z hZsub, Finset.inter_eq_left.mpr hZ] at h1
        exact Nat.pos_of_mul_pos_left h1
      have hV'_lt : V'.card < k := by
        rw [← hnV, ← hV_eq, Finset.card_union_of_disjoint hdisjV]
        have := Finset.card_pos.mpr ⟨v0, hv0C⟩; omega
      have hdegC : ∀ v ∈ C, (EC.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2 := fun v hv =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hdeg v (hCsub hv))
      have hdeg' : ∀ v ∈ V', (E'.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2 := fun v hv =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans
          (hdeg v (Finset.mem_sdiff.mp hv).1)
      rcases ih V'.card hV'_lt V' rfl E' P' hE'_in hdeg'
          (hp_inj.mono (Finset.filter_subset _ _))
          (fun i hi => Finset.mem_sdiff.mpr ⟨hp_in i (Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2⟩)
          hpos' with ⟨A', B', Q', hQ'2, hAB'pos, hcnt', hV'card, hE'card⟩
      have hVcard_add : C.card + V'.card = V.card := by
        rw [← hV_eq, Finset.card_union_of_disjoint hdisjV]
      have hEcard_add : EC.card + E'.card = E.card := by
        rw [← hE_eq, Finset.card_union_of_disjoint hdisjE]
      rcases classify_component C ⟨v0, hv0C⟩ EC left hEC_in hdegC hEC_conn PC p
          (hp_inj.mono (Finset.filter_subset _ _)) (fun i hi => (Finset.mem_filter.mp hi).2) hposC with
        ⟨hPC0, q, hq1, hqcnt, hqcost⟩ | ⟨i0, hPC1, a0, b0, ha0, hb0, ha0cnt, hb0cnt, hV0, hE0⟩
      · -- Unmarked component (PC = ∅)
        have hP'_eq : P' = Pset := by rw [← hP_eq, hPC0, Finset.empty_union]
        by_cases hq2 : 2 ≤ q
        · refine ⟨A', B', q :: Q', ?_, by rwa [← hP'_eq], ?_, ?_, ?_⟩
          · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hq2; exact hQ'2 x hx'
          · intro X hX
            rw [hsplit X hX, hPC0, Finset.inter_empty, hqcnt, hP'_eq, Finset.inter_eq_left.mpr hX,
              ← hP'_eq, hcnt' X (by rwa [hP'_eq]), List.prod_cons, mul_assoc]
          · rw [← hP'_eq, List.map_cons, List.sum_cons]
            have hc := (hqcost hq2).1; omega
          · rw [← hP'_eq, List.map_cons, List.sum_cons]
            have hc := (hqcost hq2).2; omega
        · have hq_eq1 : q = 1 := by omega
          refine ⟨A', B', Q', hQ'2, by rwa [← hP'_eq], ?_, ?_, ?_⟩
          · intro X hX
            rw [hsplit X hX, hPC0, Finset.inter_empty, hqcnt, hq_eq1, one_mul,
              hP'_eq, Finset.inter_eq_left.mpr hX, ← hP'_eq, hcnt' X (by rwa [hP'_eq])]
          · rw [← hP'_eq]; omega
          · rw [← hP'_eq]; omega
      · -- Marked component (PC = {i0})
        have hi0_notP' : i0 ∉ P' := fun h =>
          Finset.disjoint_left.mp hdisjP (hPC1 ▸ Finset.mem_singleton_self i0) h
        have hPset_ins : insert i0 P' = Pset := by rw [← hP_eq, hPC1, Finset.singleton_union]
        let A : Fin n → ℕ := fun i => if i = i0 then a0 else A' i
        let B : Fin n → ℕ := fun i => if i = i0 then b0 else B' i
        have hAB_on_P' : ∀ i ∈ P', A i = A' i ∧ B i = B' i := by
          intro i hi
          have hne : i ≠ i0 := fun he => hi0_notP' (he ▸ hi)
          simp [A, B, hne]
        refine ⟨A, B, Q', hQ'2, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [← hPset_ins] at hi
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · simp [A, B, ha0, hb0]
          · rw [(hAB_on_P' i hi').1, (hAB_on_P' i hi').2]; exact hAB'pos i hi'
        · intro X hX
          rw [hsplit X hX, hcnt' (X ∩ P') Finset.inter_subset_right]
          have hprod_P' : P'.prod (fun i => if i ∈ X ∩ P' then A' i else B' i) =
              P'.prod (fun i => if i ∈ X then A i else B i) := by
            refine Finset.prod_congr rfl ?_
            intro i hi
            rw [(hAB_on_P' i hi).1, (hAB_on_P' i hi).2]
            by_cases hiX : i ∈ X
            · simp [hiX, hi]
            · simp [hiX]
          rw [hprod_P', ← hPset_ins, Finset.prod_insert hi0_notP', hPC1]
          by_cases hi0X : i0 ∈ X
          · have hinter : X ∩ {i0} = {i0} := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
              constructor
              · rintro ⟨_, rfl⟩; rfl
              · rintro rfl; exact ⟨hi0X, rfl⟩
            rw [hinter, ha0cnt, if_pos hi0X]
            dsimp only [A]; rw [if_pos rfl]; ring
          · have hinter : X ∩ {i0} = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨hx, rfl⟩; exact hi0X hx
            rw [hinter, hb0cnt, if_neg hi0X]
            dsimp only [B]; rw [if_pos rfl]; ring
        · rw [← hPset_ins, Finset.sum_insert hi0_notP']
          have hsum_eq : P'.sum (fun i => A i + B i - 1) = P'.sum (fun i => A' i + B' i - 1) :=
            Finset.sum_congr rfl (fun i hi => by rw [(hAB_on_P' i hi).1, (hAB_on_P' i hi).2])
          rw [hsum_eq]; dsimp only [A, B]; rw [if_pos rfl, if_pos rfl]; omega
        · rw [← hPset_ins, Finset.sum_insert hi0_notP']
          have hsum_eq : P'.sum (fun i => 2 * (A i + B i - 1) - 1) = P'.sum (fun i => 2 * (A' i + B' i - 1) - 1) :=
            Finset.sum_congr rfl (fun i hi => by rw [(hAB_on_P' i hi).1, (hAB_on_P' i hi).2])
          rw [hsum_eq]; dsimp only [A, B]; rw [if_pos rfl, if_pos rfl]; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hVne
      subst hVne
      have hP0 : Pset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi; exact Finset.notMem_empty _ (hp_in i hi)
      have hE0 : E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz; exact Finset.notMem_empty _ (hE_in z hz).1
      subst hP0; subst hE0
      refine ⟨fun _ => 1, fun _ => 1, [], by simp, by simp, ?_, by simp, by simp⟩
      intro X hX
      have hX0 : X = ∅ := Finset.subset_empty.mp hX
      subst hX0
      unfold MinCovCount
      have hfilt : (∅ : Finset (Fin d)).powerset.filter (fun T =>
          IsCov ∅ T ∧ (∅ : Finset (Fin n)).filter (fun i => p i ∉ T) = ∅ ∧
          ∀ U ∈ (∅ : Finset (Fin d)).powerset, IsCov ∅ U → T.card ≤ U.card) = {∅} := by
        ext T; simp [IsCov]
      rw [hfilt]; simp

private lemma dir_mp (n k e : ℕ) (m : Finset (Fin n) → ℕ) (hm_pos : ∀ X, 0 < m X)
    (hhost : Host n 2 k e m) :
    let ports := (Finset.univ : Finset (Fin n))
    let g := (Finset.univ : Finset (Finset (Fin n))).gcd m
    let a := fun (i : Fin n) => m {i} / Nat.gcd (m {i}) (m ∅)
    let b := fun (i : Fin n) => m ∅ / Nat.gcd (m {i}) (m ∅)
    let L := fun i => a i + b i - 1
    let free := g.primeFactorsList
    (∀ X : Finset (Fin n), m X = g * ports.prod (fun i => if i ∈ X then a i else b i)) ∧
    2 * (ports.sum L + (free.map (fun q => q - 1)).sum) ≤ k ∧
    ports.sum (fun i => 2 * L i - 1) + (free.map (fun q => 2 * (q - 1) - 1)).sum ≤ e := by
  intro ports g a b L free
  rcases hhost with ⟨d, E, left, p, hdk, hEe, hbip, hdeg, hp_inj, hcnt⟩
  rcases decomp_bipartite_deg2 left p Finset.univ E Finset.univ
      (fun z hz => ⟨Finset.mem_univ _, Finset.mem_univ _, hbip z hz⟩)
      (fun v _ => hdeg v)
      (fun _ _ _ _ h => hp_inj h)
      (fun _ _ => Finset.mem_univ _)
      (fun X _ => by rw [hcnt X]; exact hm_pos X) with
    ⟨A, B, Q, hQ2, hABpos, hm_fact, hVle, hEle⟩
  have hm_eq : ∀ X : Finset (Fin n), m X = Q.prod * ports.prod (fun i => if i ∈ X then A i else B i) :=
    fun X => (hcnt X).symm.trans (hm_fact X (Finset.subset_univ _))
  -- Factor out gcd di := gcd (A i) (B i) from each port
  let di : Fin n → ℕ := fun i => Nat.gcd (A i) (B i)
  have hdi_pos : ∀ i : Fin n, 1 ≤ di i := fun i =>
    Nat.gcd_pos_of_pos_left (B i) (hABpos i (Finset.mem_univ i)).1
  let a' : Fin n → ℕ := fun i => A i / di i
  let b' : Fin n → ℕ := fun i => B i / di i
  have hA_eq : ∀ i, A i = di i * a' i := fun i => (Nat.mul_div_cancel' (Nat.gcd_dvd_left (A i) (B i))).symm
  have hB_eq : ∀ i, B i = di i * b' i := fun i => (Nat.mul_div_cancel' (Nat.gcd_dvd_right (A i) (B i))).symm
  have ha'_pos : ∀ i, 1 ≤ a' i := fun i => by
    have h1 := (hABpos i (Finset.mem_univ i)).1
    have h2 := hA_eq i
    by_contra h0; have : a' i = 0 := by omega
    rw [this, mul_zero] at h2; omega
  have hb'_pos : ∀ i, 1 ≤ b' i := fun i => by
    have h1 := (hABpos i (Finset.mem_univ i)).2
    have h2 := hB_eq i
    by_contra h0; have : b' i = 0 := by omega
    rw [this, mul_zero] at h2; omega
  have hcop' : ∀ i, Nat.gcd (a' i) (b' i) = 1 := fun i =>
    coprime_div_gcd (hABpos i (Finset.mem_univ i)).1
  have hm_eq' : ∀ X : Finset (Fin n),
      m X = (Q.prod * ports.prod di) * ports.prod (fun i => if i ∈ X then a' i else b' i) := by
    intro X
    rw [hm_eq X]
    have hprod : ports.prod (fun i => if i ∈ X then A i else B i) =
        ports.prod di * ports.prod (fun i => if i ∈ X then a' i else b' i) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl ?_
      intro i _
      split_ifs <;> [exact hA_eq i; exact hB_eq i]
    rw [hprod, mul_assoc]
  have hg_eq : g = Q.prod * ports.prod di := by
    dsimp only [g]
    have hfn : m = fun X => (Q.prod * ports.prod di) * ports.prod (fun i => if i ∈ X then a' i else b' i) :=
      funext hm_eq'
    rw [hfn, finset_gcd_mul_left, gcd_prod_table_eq_one a' b' hcop', mul_one]
  -- Show a' = a and b' = b
  have ha_eq : ∀ i : Fin n, a i = a' i := by
    intro i
    let C : ℕ := g * (ports.erase i).prod b'
    have hC_pos : 0 < C := by
      have hg_pos : 0 < g := by
        by_contra h0; have hg0 : g = 0 := by omega
        have := hm_eq' ∅; rw [← hg_eq, hg0, zero_mul] at this
        have := hm_pos ∅; omega
      have hbp : 0 < (ports.erase i).prod b' := Finset.prod_pos (fun j _ => hb'_pos j)
      exact Nat.mul_pos hg_pos hbp
    have hm_sing : m {i} = C * a' i := by
      rw [hm_eq' {i}, ← hg_eq, ← Finset.mul_prod_erase ports _ (Finset.mem_univ i)]
      simp only [Finset.mem_singleton_self, ↓reduceIte]
      have hrest : (ports.erase i).prod (fun j => if j ∈ ({i} : Finset (Fin n)) then a' j else b' j) =
          (ports.erase i).prod b' := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hrest]; dsimp only [C]; ring
    have hm_emp : m ∅ = C * b' i := by
      rw [hm_eq' ∅, ← hg_eq, ← Finset.mul_prod_erase ports _ (Finset.mem_univ i)]
      simp only [Finset.notMem_empty, ↓reduceIte]
      dsimp only [C]; ring
    dsimp only [a]
    rw [hm_sing, hm_emp, Nat.gcd_mul_left, hcop' i, mul_one, Nat.mul_div_cancel_left _ hC_pos]
  have hb_eq : ∀ i : Fin n, b i = b' i := by
    intro i
    let C : ℕ := g * (ports.erase i).prod b'
    have hC_pos : 0 < C := by
      have hg_pos : 0 < g := by
        by_contra h0; have hg0 : g = 0 := by omega
        have := hm_eq' ∅; rw [← hg_eq, hg0, zero_mul] at this
        have := hm_pos ∅; omega
      have hbp : 0 < (ports.erase i).prod b' := Finset.prod_pos (fun j _ => hb'_pos j)
      exact Nat.mul_pos hg_pos hbp
    have hm_sing : m {i} = C * a' i := by
      rw [hm_eq' {i}, ← hg_eq, ← Finset.mul_prod_erase ports _ (Finset.mem_univ i)]
      simp only [Finset.mem_singleton_self, ↓reduceIte]
      have hrest : (ports.erase i).prod (fun j => if j ∈ ({i} : Finset (Fin n)) then a' j else b' j) =
          (ports.erase i).prod b' := by
        refine Finset.prod_congr rfl ?_
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hrest]; dsimp only [C]; ring
    have hm_emp : m ∅ = C * b' i := by
      rw [hm_eq' ∅, ← hg_eq, ← Finset.mul_prod_erase ports _ (Finset.mem_univ i)]
      simp only [Finset.notMem_empty, ↓reduceIte]
      dsimp only [C]; ring
    dsimp only [b]
    rw [hm_sing, hm_emp, Nat.gcd_mul_left, hcop' i, mul_one, Nat.mul_div_cancel_left _ hC_pos]
  -- Now prove the 3 conclusions
  refine ⟨?_, ?_, ?_⟩
  · intro X
    rw [hm_eq' X, ← hg_eq]
    congr 1
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [ha_eq i, hb_eq i]
  · -- Vertex budget
    let f1 : ℕ → ℕ := fun q => q - 1
    have hf1_sup : ∀ x y, 2 ≤ x → 2 ≤ y → f1 x + f1 y ≤ f1 (x * y) := by
      intro x y hx hy; dsimp only [f1]
      have h1 : (x - 1) * (y - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have h2 : x * y = (x - 1) * (y - 1) + (x - 1) + (y - 1) + 1 := by
        zify [show 1 ≤ x by omega, show 1 ≤ y by omega]; ring
      omega
    let Qall : List ℕ := Q ++ (List.finRange n).map di
    have hQall_prod : Qall.prod = g := by
      dsimp only [Qall]
      rw [List.prod_append, hg_eq]
      congr 1
    have hQall_pos : ∀ q ∈ Qall, 1 ≤ q := by
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · have := hQ2 q h1; omega
      · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩; exact hdi_pos i
    have hsum_f1 := sum_map_primeFactorsList_prod_le f1 rfl hf1_sup Qall hQall_pos
    rw [hQall_prod] at hsum_f1
    have hQall_sum : (Qall.map f1).sum = (Q.map f1).sum + ports.sum (fun i => di i - 1) := by
      dsimp only [Qall]
      rw [List.map_append, List.sum_append, List.map_map]
      congr 1
    have hport_le : ports.sum L + ports.sum (fun i => di i - 1) ≤ ports.sum (fun i => A i + B i - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i _
      change a i + b i - 1 + (di i - 1) ≤ A i + B i - 1
      rw [ha_eq i, hb_eq i, hA_eq i, hB_eq i]
      have h1 := ha'_pos i; have h2 := hb'_pos i; have h3 := hdi_pos i
      have hmul : (di i - 1) * (a' i + b' i - 1) ≥ di i - 1 := by
        have := Nat.mul_le_mul_left (di i - 1) (show 1 ≤ a' i + b' i - 1 by omega)
        simpa using this
      have hexp : di i * a' i + di i * b' i =
          (di i - 1) * (a' i + b' i - 1) + (a' i + b' i - 1) + (di i - 1) + 1 := by
        zify [h3, show 1 ≤ a' i + b' i by omega]; ring
      omega
    have hd_card : (Finset.univ : Finset (Fin d)).card = d := by rw [Finset.card_univ, Fintype.card_fin]
    rw [hd_card] at hVle
    dsimp only [ports, free, f1] at hsum_f1 hQall_sum hport_le ⊢
    omega
  · -- Edge budget
    let f2 : ℕ → ℕ := fun q => if q ≤ 1 then 0 else 2 * (q - 1) - 1
    have hf2_sup : ∀ x y, 2 ≤ x → 2 ≤ y → f2 x + f2 y ≤ f2 (x * y) := by
      intro x y hx hy
      have hxy : 4 ≤ x * y := by nlinarith
      dsimp only [f2]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have h1 : (x - 1) * (y - 1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
      have h2 : x * y = (x - 1) * (y - 1) + (x - 1) + (y - 1) + 1 := by
        zify [show 1 ≤ x by omega, show 1 ≤ y by omega]; ring
      omega
    let Qall : List ℕ := Q ++ (List.finRange n).map di
    have hQall_prod : Qall.prod = g := by
      dsimp only [Qall]
      rw [List.prod_append, hg_eq]
      congr 1
    have hQall_pos : ∀ q ∈ Qall, 1 ≤ q := by
      intro q hq
      rcases List.mem_append.mp hq with h1 | h2
      · have := hQ2 q h1; omega
      · rcases List.mem_map.mp h2 with ⟨i, _, rfl⟩; exact hdi_pos i
    have hsum_f2 := sum_map_primeFactorsList_prod_le f2 (by simp [f2]) hf2_sup Qall hQall_pos
    rw [hQall_prod] at hsum_f2
    have hfree_eq : (free.map (fun q => 2 * (q - 1) - 1)).sum = (free.map f2).sum := by
      congr 1
      refine List.map_congr_left ?_
      intro q hq
      have hqp := (Nat.prime_of_mem_primeFactorsList hq).two_le
      dsimp only [f2]; rw [if_neg (by omega)]
    have hQ_eq : (Q.map f2).sum = (Q.map (fun q => 2 * (q - 1) - 1)).sum := by
      congr 1
      refine List.map_congr_left ?_
      intro q hq
      have h2 := hQ2 q hq
      dsimp only [f2]; rw [if_neg (by omega)]
    have hQall_sum : (Qall.map f2).sum = (Q.map f2).sum + ports.sum (fun i => f2 (di i)) := by
      dsimp only [Qall]
      rw [List.map_append, List.sum_append, List.map_map]
      congr 1
    have hport_le : ports.sum (fun i => 2 * L i - 1) + ports.sum (fun i => f2 (di i)) ≤
        ports.sum (fun i => 2 * (A i + B i - 1) - 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro i _
      change (2 * (a i + b i - 1) - 1) + f2 (di i) ≤ 2 * (A i + B i - 1) - 1
      dsimp only [f2]
      rw [ha_eq i, hb_eq i, hA_eq i, hB_eq i]
      have h1 := ha'_pos i; have h2 := hb'_pos i; have h3 := hdi_pos i
      by_cases hd1 : di i ≤ 1
      · have hdeq : di i = 1 := by omega
        rw [if_pos hd1, hdeq]; simp
      · rw [if_neg hd1]
        have hmul : (di i - 1) * (a' i + b' i - 1) ≥ di i - 1 := by
          have := Nat.mul_le_mul_left (di i - 1) (show 1 ≤ a' i + b' i - 1 by omega)
          simpa using this
        have hexp : di i * a' i + di i * b' i =
            (di i - 1) * (a' i + b' i - 1) + (a' i + b' i - 1) + (di i - 1) + 1 := by
          zify [h3, show 1 ≤ a' i + b' i by omega]; ring
        omega
    rw [hfree_eq]
    dsimp only [ports, free] at hsum_f2 hQall_sum hport_le hfree_eq hQ_eq ⊢
    omega

end Decomposition

-- =========================================================================
-- Section 5: Converse construction (disjoint union of even paths)
-- =========================================================================

section Converse

-- Build a single bipartite even path of L matched pairs (2*L vertices, 2*L - 1 edges, deg <= 2)
private lemma build_even_path (L : ℕ) (hL : 1 ≤ L) :
    ∃ (E : Finset (Fin (2 * L) × Fin (2 * L))) (left : Finset (Fin (2 * L))),
      E.card = 2 * L - 1 ∧
      (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
      (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2) ∧
      (∀ z ∈ E, ∃ j : ℕ, ∃ hj : j + 1 < 2 * L,
        (z.1 = ⟨j, by omega⟩ ∧ z.2 = ⟨j + 1, hj⟩) ∨
        (z.2 = ⟨j, by omega⟩ ∧ z.1 = ⟨j + 1, hj⟩)) ∧
      (∀ (j : ℕ) (hj : j + 1 < 2 * L),
        (⟨j, by omega⟩, ⟨j + 1, hj⟩) ∈ E ∨ (⟨j + 1, hj⟩, ⟨j, by omega⟩) ∈ E) := by
  let left : Finset (Fin (2 * L)) := Finset.univ.filter (fun v => v.val % 2 = 0)
  let mkE : Fin (2 * L - 1) → Fin (2 * L) × Fin (2 * L) := fun j =>
    if j.val % 2 = 0 then (⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩)
    else (⟨j.val + 1, by omega⟩, ⟨j.val, by omega⟩)
  let E : Finset (Fin (2 * L) × Fin (2 * L)) := Finset.univ.image mkE
  have hmk_inj : Function.Injective mkE := by
    intro a b heq
    dsimp only [mkE] at heq
    split_ifs at heq with ha hb hb
    · exact Fin.ext (by have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.1.val) heq; dsimp at this; omega)
    · exfalso; have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.1.val) heq
      have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.2.val) heq; dsimp at *; omega
    · exfalso; have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.1.val) heq
      have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.2.val) heq; dsimp at *; omega
    · exact Fin.ext (by have := congrArg (fun z : Fin (2 * L) × Fin (2 * L) => z.2.val) heq; dsimp at this; omega)
  refine ⟨E, left, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin]
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    dsimp only [mkE, left]
    split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · intro v
    have hsub : E.filter (fun z => z.1 = v ∨ z.2 = v) ⊆
        (Finset.univ.filter (fun j : Fin (2 * L - 1) => j.val = v.val ∨ j.val + 1 = v.val)).image mkE := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzE, hv⟩
      rcases Finset.mem_image.mp hzE with ⟨j, _, rfl⟩
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      dsimp only [mkE] at hv
      split_ifs at hv <;> rcases hv with h1 | h2 <;>
        [left; right; right; left] <;>
        (have := congrArg Fin.val (by assumption); dsimp at this; exact this)
    have hcard_j : (Finset.univ.filter (fun j : Fin (2 * L - 1) => j.val = v.val ∨ j.val + 1 = v.val)).card ≤ 2 := by
      have hsub2 : (Finset.univ.filter (fun j : Fin (2 * L - 1) => j.val = v.val ∨ j.val + 1 = v.val)).image Fin.val ⊆
          ({v.val, v.val - 1} : Finset ℕ) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
        rcases (Finset.mem_filter.mp hj).2 with h1 | h2 <;> simp <;> omega
      have h1 := Finset.card_le_card hsub2
      rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
      have h2 : ({v.val, v.val - 1} : Finset ℕ).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hcard_j
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    refine ⟨j.val, by omega, ?_⟩
    dsimp only [mkE]; split_ifs
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro j hj
    have hmem : mkE ⟨j, by omega⟩ ∈ E := Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩
    dsimp only [mkE] at hmem
    split_ifs at hmem
    · exact Or.inl hmem
    · exact Or.inr hmem

-- Partial host predicate on a subset Pset of ports
private def PartialHost {n : ℕ} (Pset : Finset (Fin n)) (d e : ℕ) (f : Finset (Fin n) → ℕ) : Prop :=
  ∃ (E : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (p : Fin n → Fin d),
    E.card = e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
    (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2) ∧
    Set.InjOn p Pset ∧
    ∀ X : Finset (Fin n), X ⊆ Pset → MinCovCount Finset.univ E Pset p X = f X

-- Disjoint union of two PartialHosts
private lemma partialHost_union {n d1 d2 e1 e2 : ℕ}
    {P1 P2 : Finset (Fin n)} (hdisjP : Disjoint P1 P2)
    {f1 f2 : Finset (Fin n) → ℕ}
    (h1 : PartialHost P1 d1 e1 f1) (h2 : PartialHost P2 d2 e2 f2) :
    PartialHost (P1 ∪ P2) (d1 + d2) (e1 + e2) (fun X => f1 (X ∩ P1) * f2 (X ∩ P2)) := by
  rcases h1 with ⟨E1, left1, p1, hE1c, hbip1, hdeg1, hinj1, hcnt1⟩
  rcases h2 with ⟨E2, left2, p2, hE2c, hbip2, hdeg2, hinj2, hcnt2⟩
  let in1 : Fin d1 → Fin (d1 + d2) := fun v => ⟨v.val, by omega⟩
  let in2 : Fin d2 → Fin (d1 + d2) := fun v => ⟨d1 + v.val, by omega⟩
  have hin1_inj : Function.Injective in1 := fun a b h => Fin.ext (by simpa [in1] using congrArg Fin.val h)
  have hin2_inj : Function.Injective in2 := fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp [in2] at this; omega)
  have hin12_ne : ∀ a b, in1 a ≠ in2 b := fun a b h => by have := congrArg Fin.val h; dsimp [in1, in2] at this; omega
  let V1 : Finset (Fin (d1 + d2)) := Finset.univ.image in1
  let V2 : Finset (Fin (d1 + d2)) := Finset.univ.image in2
  let E1' : Finset (Fin (d1 + d2) × Fin (d1 + d2)) := E1.image (fun z => (in1 z.1, in1 z.2))
  let E2' : Finset (Fin (d1 + d2) × Fin (d1 + d2)) := E2.image (fun z => (in2 z.1, in2 z.2))
  let E := E1' ∪ E2'
  let left := left1.image in1 ∪ left2.image in2
  let p : Fin n → Fin (d1 + d2) := fun i => if i ∈ P1 then in1 (p1 i) else in2 (p2 i)
  have hdisjV : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, he⟩
    exact hin12_ne a b he.symm
  have hV_univ : V1 ∪ V2 = Finset.univ := by
    ext v; simp only [V1, V2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases hv : v.val < d1
    · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨v.val - d1, by omega⟩, Fin.ext (by dsimp [in2]; omega)⟩
  have hdisjE : Disjoint E1' E2' := by
    rw [Finset.disjoint_left]; intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, he⟩
    exact hin12_ne a.1 b.1 (congrArg Prod.fst he).symm
  have hE1'_inj : Function.Injective (fun z : Fin d1 × Fin d1 => (in1 z.1, in1 z.2)) :=
    fun a b h => Prod.ext (hin1_inj (congrArg Prod.fst h)) (hin1_inj (congrArg Prod.snd h))
  have hE2'_inj : Function.Injective (fun z : Fin d2 × Fin d2 => (in2 z.1, in2 z.2)) :=
    fun a b h => Prod.ext (hin2_inj (congrArg Prod.fst h)) (hin2_inj (congrArg Prod.snd h))
  refine ⟨E, left, p, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [E]
    rw [Finset.card_union_of_disjoint hdisjE,
      Finset.card_image_of_injective _ hE1'_inj,
      Finset.card_image_of_injective _ hE2'_inj, hE1c, hE2c]
  · intro z hz
    rcases Finset.mem_union.mp hz with hz1 | hz2
    · rcases Finset.mem_image.mp hz1 with ⟨a, ha, rfl⟩
      refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a.1, (hbip1 a ha).1, rfl⟩), ?_⟩
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b, hb, he⟩
        have := hin1_inj he; subst this; exact (hbip1 a ha).2 hb
      · rcases Finset.mem_image.mp h2 with ⟨b, _, he⟩
        exact hin12_ne a.2 b he.symm
    · rcases Finset.mem_image.mp hz2 with ⟨a, ha, rfl⟩
      refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.1, (hbip2 a ha).1, rfl⟩), ?_⟩
      intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨b, _, he⟩
        exact hin12_ne b a.2 he
      · rcases Finset.mem_image.mp h2 with ⟨b, hb, he⟩
        have := hin2_inj he; subst this; exact (hbip2 a ha).2 hb
  · intro v
    by_cases hv : v.val < d1
    · let v1 : Fin d1 := ⟨v.val, hv⟩
      have hveq : v = in1 v1 := Fin.ext rfl
      rw [hveq]
      have hfilt : E.filter (fun z => z.1 = in1 v1 ∨ z.2 = in1 v1) =
          (E1.filter (fun z => z.1 = v1 ∨ z.2 = v1)).image (fun z => (in1 z.1, in1 z.2)) := by
        ext z; simp only [E, E1', E2', Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | ⟨a, _, rfl⟩, h1 | h2⟩
          · exact ⟨a, ⟨ha, Or.inl (hin1_inj h1)⟩, rfl⟩
          · exact ⟨a, ⟨ha, Or.inr (hin1_inj h2)⟩, rfl⟩
          · exact absurd h1.symm (hin12_ne v1 a.1)
          · exact absurd h2.symm (hin12_ne v1 a.2)
        · rintro ⟨a, ⟨ha, h1 | h2⟩, rfl⟩
          · exact ⟨Or.inl ⟨a, ha, rfl⟩, Or.inl (congrArg in1 h1)⟩
          · exact ⟨Or.inl ⟨a, ha, rfl⟩, Or.inr (congrArg in1 h2)⟩
      rw [hfilt, Finset.card_image_of_injective _ hE1'_inj]
      exact hdeg1 v1
    · let v2 : Fin d2 := ⟨v.val - d1, by omega⟩
      have hveq : v = in2 v2 := Fin.ext (by dsimp [in2, v2]; omega)
      rw [hveq]
      have hfilt : E.filter (fun z => z.1 = in2 v2 ∨ z.2 = in2 v2) =
          (E2.filter (fun z => z.1 = v2 ∨ z.2 = v2)).image (fun z => (in2 z.1, in2 z.2)) := by
        ext z; simp only [E, E1', E2', Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, _, rfl⟩ | ⟨a, ha, rfl⟩, h1 | h2⟩
          · exact absurd h1 (hin12_ne a.1 v2)
          · exact absurd h2 (hin12_ne a.2 v2)
          · exact ⟨a, ⟨ha, Or.inl (hin2_inj h1)⟩, rfl⟩
          · exact ⟨a, ⟨ha, Or.inr (hin2_inj h2)⟩, rfl⟩
        · rintro ⟨a, ⟨ha, h1 | h2⟩, rfl⟩
          · exact ⟨Or.inr ⟨a, ha, rfl⟩, Or.inl (congrArg in2 h1)⟩
          · exact ⟨Or.inr ⟨a, ha, rfl⟩, Or.inr (congrArg in2 h2)⟩
      rw [hfilt, Finset.card_image_of_injective _ hE2'_inj]
      exact hdeg2 v2
  · intro a ha b hb heq
    dsimp only [p] at heq
    rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
    · rw [if_pos ha1, if_pos hb1] at heq; exact hinj1 ha1 hb1 (hin1_inj heq)
    · have hnb := Finset.disjoint_right.mp hdisjP hb2
      rw [if_pos ha1, if_neg hnb] at heq; exact absurd heq (hin12_ne _ _)
    · have hna := Finset.disjoint_right.mp hdisjP ha2
      rw [if_neg hna, if_pos hb1] at heq; exact absurd heq.symm (hin12_ne _ _)
    · have hna := Finset.disjoint_right.mp hdisjP ha2
      have hnb := Finset.disjoint_right.mp hdisjP hb2
      rw [if_neg hna, if_neg hnb] at heq; exact hinj2 ha2 hb2 (hin2_inj heq)
  · intro X hX
    rw [← hV_univ]
    have hsp := minCovCount_split V1 V2 hdisjV E1' E2'
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; exact ⟨Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩, Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, rfl⟩⟩)
      (fun z hz => by rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩; exact ⟨Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩, Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, rfl⟩⟩)
      P1 P2 hdisjP p
      (fun i hi => by dsimp only [p]; rw [if_pos hi]; exact Finset.mem_image.mpr ⟨p1 i, Finset.mem_univ _, rfl⟩)
      (fun i hi => by dsimp only [p]; rw [if_neg (Finset.disjoint_right.mp hdisjP hi)]; exact Finset.mem_image.mpr ⟨p2 i, Finset.mem_univ _, rfl⟩)
      X hX
    rw [hsp]
    -- Show MinCovCount V1 E1' P1 p Y = MinCovCount univ E1 P1 p1 Y (via image in1)
    have htransport : ∀ {d0 : ℕ} (emb : Fin d0 → Fin (d1 + d2)) (hemb : Function.Injective emb)
        (E0 : Finset (Fin d0 × Fin d0)) (P0 : Finset (Fin n)) (p0 : Fin n → Fin d0)
        (hp_eq : ∀ i ∈ P0, p i = emb (p0 i)) (Y : Finset (Fin n)),
        MinCovCount (Finset.univ.image emb) (E0.image (fun z => (emb z.1, emb z.2))) P0 p Y =
          MinCovCount Finset.univ E0 P0 p0 Y := by
      intro d0 emb hemb E0 P0 p0 hp_eq Y
      unfold MinCovCount
      let F0 := (Finset.univ : Finset (Fin d0)).powerset.filter (fun T =>
        IsCov E0 T ∧ P0.filter (fun i => p0 i ∉ T) = Y ∧
        ∀ U ∈ (Finset.univ : Finset (Fin d0)).powerset, IsCov E0 U → T.card ≤ U.card)
      let F1 := (Finset.univ.image emb).powerset.filter (fun T =>
        IsCov (E0.image (fun z => (emb z.1, emb z.2))) T ∧ P0.filter (fun i => p i ∉ T) = Y ∧
        ∀ U ∈ (Finset.univ.image emb).powerset, IsCov (E0.image (fun z => (emb z.1, emb z.2))) U → T.card ≤ U.card)
      change F1.card = F0.card
      have hmem_emb : ∀ (T : Finset (Fin d0)) (x : Fin d0), emb x ∈ T.image emb ↔ x ∈ T := by
        intro T x; simp only [Finset.mem_image]
        exact ⟨fun ⟨y, hy, he⟩ => hemb he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
      have hinj_img : Function.Injective (fun T : Finset (Fin d0) => T.image emb) := by
        intro T1 T2 h; dsimp only at h; ext x
        have : emb x ∈ T1.image emb ↔ emb x ∈ T2.image emb := by rw [h]
        rwa [hmem_emb, hmem_emb] at this
      have hcov_iff : ∀ T : Finset (Fin d0),
          IsCov (E0.image (fun z => (emb z.1, emb z.2))) (T.image emb) ↔ IsCov E0 T := by
        intro T; constructor
        · intro h z hz
          rcases h _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩) with ha | hb
          · exact Or.inl ((hmem_emb T z.1).mp ha)
          · exact Or.inr ((hmem_emb T z.2).mp hb)
        · intro h z hz
          rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
          rcases h a ha with h1 | h2
          · exact Or.inl (Finset.mem_image.mpr ⟨a.1, h1, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨a.2, h2, rfl⟩)
      have hpre : ∀ U ⊆ Finset.univ.image emb, ∃ U0 : Finset (Fin d0), U0.image emb = U := by
        intro U hU
        refine ⟨Finset.univ.filter (fun x => emb x ∈ U), ?_⟩
        ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hv; rcases Finset.mem_image.mp (hU hv) with ⟨x, _, rfl⟩; exact ⟨x, hv, rfl⟩
      have heq_set : F0.image (fun T => T.image emb) = F1 := by
        ext U
        simp only [F0, F1, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨T, ⟨_, hTcov, hTp, hTmin⟩, rfl⟩
          refine ⟨Finset.image_subset_image (Finset.subset_univ _), (hcov_iff T).mpr hTcov, ?_, ?_⟩
          · rw [← hTp]; ext i; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hi, hn⟩
            · refine ⟨hi, ?_⟩; rw [hp_eq i hi] at hn
              intro hm; exact hn (Finset.mem_image.mpr ⟨p0 i, hm, rfl⟩)
            · refine ⟨hi, ?_⟩; rw [hp_eq i hi]
              intro hm; exact hn ((hmem_emb T (p0 i)).mp hm)
          · intro W hW hWcov
            rcases hpre W hW with ⟨W0, rfl⟩
            rw [Finset.card_image_of_injective _ hemb, Finset.card_image_of_injective _ hemb]
            exact hTmin W0 (Finset.subset_univ _) ((hcov_iff W0).mp hWcov)
        · rintro ⟨hUsub, hUcov, hUp, hUmin⟩
          rcases hpre U hUsub with ⟨U0, rfl⟩
          refine ⟨U0, ⟨Finset.subset_univ _, (hcov_iff U0).mp hUcov, ?_, ?_⟩, rfl⟩
          · rw [← hUp]; ext i; simp only [Finset.mem_filter]
            constructor <;> rintro ⟨hi, hn⟩
            · refine ⟨hi, ?_⟩; rw [hp_eq i hi]
              intro hm; exact hn ((hmem_emb U0 (p0 i)).mp hm)
            · refine ⟨hi, ?_⟩; rw [hp_eq i hi] at hn
              intro hm; exact hn (Finset.mem_image.mpr ⟨p0 i, hm, rfl⟩)
          · intro W0 _ hW0cov
            have := hUmin (W0.image emb) (Finset.image_subset_image (Finset.subset_univ _)) ((hcov_iff W0).mpr hW0cov)
            rwa [Finset.card_image_of_injective _ hemb, Finset.card_image_of_injective _ hemb] at this
      rw [← heq_set, Finset.card_image_of_injective _ hinj_img]
    rw [htransport in1 hin1_inj E1 P1 p1 (fun i hi => by dsimp [p]; rw [if_pos hi]) (X ∩ P1),
      htransport in2 hin2_inj E2 P2 p2 (fun i hi => by dsimp [p]; rw [if_neg (Finset.disjoint_right.mp hdisjP hi)]) (X ∩ P2),
      hcnt1 _ Finset.inter_subset_right, hcnt2 _ Finset.inter_subset_right]

private lemma partialHost_marked_port {n : ℕ} (i0 : Fin n) (a0 b0 : ℕ) (ha0 : 1 ≤ a0) (hb0 : 1 ≤ b0) :
    PartialHost {i0} (2 * (a0 + b0 - 1)) (2 * (a0 + b0 - 1) - 1)
      (fun X => if i0 ∈ X then a0 else b0) := by
  let L := a0 + b0 - 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  rcases build_even_path L hL with ⟨E, left, hEc, hbip, hdeg, hE, hE_has⟩
  let vport : Fin (2 * L) := ⟨2 * (a0 - 1) + 1, by dsimp [L]; omega⟩
  let p : Fin n → Fin (2 * L) := fun _ => vport
  rcases even_path_min_covers hL id Function.injective_id E hE hE_has with
    ⟨hTof_inj, _, hTof_notMem, hset_Tof⟩
  let Tof : Fin (L + 1) → Finset (Fin (2 * L)) := fun s =>
    (Finset.univ.filter (fun t : Fin L => t.val < s.val)).image (fun t => ⟨2 * t.val + 1, by omega⟩) ∪
    (Finset.univ.filter (fun t : Fin L => s.val ≤ t.val)).image (fun t => ⟨2 * t.val, by omega⟩)
  have hv_img : (Finset.univ : Finset (Fin (2 * L))).image id = Finset.univ := by simp
  simp only [hv_img, id_eq] at hTof_inj hTof_notMem hset_Tof
  refine ⟨E, left, p, hEc, hbip, hdeg, by intro x hx y hy _; simp at hx hy; rw [hx, hy], ?_⟩
  intro X hX
  unfold MinCovCount
  have hrew : (Finset.univ : Finset (Fin (2 * L))).powerset.filter (fun T =>
      IsCov E T ∧ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = X ∧
      ∀ U ∈ (Finset.univ : Finset (Fin (2 * L))).powerset, IsCov E U → T.card ≤ U.card) =
      ((Finset.univ : Finset (Fin (2 * L))).powerset.filter (fun T =>
        IsCov E T ∧ ∀ U ∈ (Finset.univ : Finset (Fin (2 * L))).powerset, IsCov E U → T.card ≤ U.card)).filter
        (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = X) := by
    ext T; simp only [Finset.mem_filter]; tauto
  rw [hrew, hset_Tof]
  have himg : (Finset.univ.filter (fun s : Fin (L + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = X)).image Tof =
      (Finset.univ.image Tof).filter (fun T => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ T) = X) := by
    ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, rfl⟩, hs⟩
    · rintro ⟨⟨s, rfl⟩, hs⟩; exact ⟨s, hs, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hTof_inj]
  have hcond : ∀ s : Fin (L + 1), vport ∉ Tof s ↔ s.val < a0 := by
    intro s
    have h1 := (hTof_notMem s ⟨a0 - 1, by dsimp [L]; omega⟩).2
    dsimp only [vport] at h1 ⊢
    rw [h1]; omega
  dsimp only
  by_cases hi0 : i0 ∈ X
  · have hXeq : X = {i0} := Finset.Subset.antisymm hX (Finset.singleton_subset_iff.mpr hi0)
    rw [if_pos hi0, hXeq]
    have hfilt : Finset.univ.filter (fun s : Fin (L + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = {i0}) =
        Finset.univ.filter (fun s : Fin (L + 1) => s.val < a0) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq
        have : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) :=
          heq.symm ▸ Finset.mem_singleton_self i0
        exact (hcond s).mp (Finset.mem_filter.mp this).2
      · intro hlt
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, (hcond s).mpr hlt⟩
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun s : Fin (L + 1) => s.val < a0)).card = a0 := by
      have himg' : (Finset.range a0).attach.image
          (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; dsimp [L]; omega⟩ : Fin (L + 1))) =
          Finset.univ.filter (fun s : Fin (L + 1) => s.val < a0) := by
        ext s; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact Finset.mem_range.mp hx
        · intro hs; exact ⟨⟨s.val, Finset.mem_range.mpr hs⟩, Fin.ext rfl⟩
      rw [← himg', Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro x y h; exact Subtype.ext (congrArg Fin.val h)
    exact hcard
  · have hXeq : X = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; have := Finset.mem_singleton.mp (hX hx); subst this; exact hi0 hx
    rw [if_neg hi0, hXeq]
    have hfilt : Finset.univ.filter (fun s : Fin (L + 1) => ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) = ∅) =
        Finset.univ.filter (fun s : Fin (L + 1) => a0 ≤ s.val) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq
        by_contra hlt
        have hmem : i0 ∈ ({i0} : Finset (Fin n)).filter (fun i => p i ∉ Tof s) :=
          Finset.mem_filter.mpr ⟨Finset.mem_singleton_self i0, (hcond s).mpr (by omega)⟩
        rw [heq] at hmem; exact Finset.notMem_empty _ hmem
      · intro hge
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, hn⟩; exact (by have := (hcond s).mp hn; omega : False)
    rw [hfilt]
    have hcard : (Finset.univ.filter (fun s : Fin (L + 1) => a0 ≤ s.val)).card = b0 := by
      have himg' : (Finset.range b0).attach.image
          (fun x => (⟨a0 + x.1, by have := Finset.mem_range.mp x.2; dsimp [L]; omega⟩ : Fin (L + 1))) =
          Finset.univ.filter (fun s : Fin (L + 1) => a0 ≤ s.val) := by
        ext s; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_filter, Finset.mem_univ]
        constructor
        · rintro ⟨⟨x, _⟩, rfl⟩; dsimp; omega
        · intro hs; refine ⟨⟨s.val - a0, Finset.mem_range.mpr (by have := s.isLt; dsimp [L] at this; omega)⟩,
            Fin.ext (by dsimp; omega)⟩
      rw [← himg', Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro x y h; exact Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    exact hcard

private lemma partialHost_unmarked_path {n : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    PartialHost (∅ : Finset (Fin n)) (2 * (q - 1)) (2 * (q - 1) - 1) (fun _ => q) := by
  let L := q - 1
  have hL : 1 ≤ L := by dsimp [L]; omega
  rcases build_even_path L hL with ⟨E, left, hEc, hbip, hdeg, hE, hE_has⟩
  let p : Fin n → Fin (2 * L) := fun _ => ⟨0, by omega⟩
  rcases even_path_min_covers hL id Function.injective_id E hE hE_has with
    ⟨hTof_inj, _, _, hset_Tof⟩
  have hv_img : (Finset.univ : Finset (Fin (2 * L))).image id = Finset.univ := by simp
  simp only [hv_img, id_eq] at hTof_inj hset_Tof
  refine ⟨E, left, p, hEc, hbip, hdeg, by intro x hx; exact absurd hx (Finset.notMem_empty _), ?_⟩
  intro X hX
  have hX0 : X = ∅ := Finset.subset_empty.mp hX
  subst hX0
  unfold MinCovCount
  have hfilt : (Finset.univ : Finset (Fin (2 * L))).powerset.filter (fun T =>
      IsCov E T ∧ (∅ : Finset (Fin n)).filter (fun i => p i ∉ T) = ∅ ∧
      ∀ U ∈ (Finset.univ : Finset (Fin (2 * L))).powerset, IsCov E U → T.card ≤ U.card) =
      (Finset.univ : Finset (Fin (2 * L))).powerset.filter (fun T =>
        IsCov E T ∧ ∀ U ∈ (Finset.univ : Finset (Fin (2 * L))).powerset, IsCov E U → T.card ≤ U.card) := by
    ext T; simp
  rw [hfilt, hset_Tof, Finset.card_image_of_injective _ hTof_inj, Finset.card_univ, Fintype.card_fin]
  dsimp only [L]; omega

private lemma dir_mpr (n k e : ℕ) (m : Finset (Fin n) → ℕ) (hm_pos : ∀ X, 0 < m X)
    (hspec :
      let ports := (Finset.univ : Finset (Fin n))
      let g := (Finset.univ : Finset (Finset (Fin n))).gcd m
      let a := fun (i : Fin n) => m {i} / Nat.gcd (m {i}) (m ∅)
      let b := fun (i : Fin n) => m ∅ / Nat.gcd (m {i}) (m ∅)
      let L := fun i => a i + b i - 1
      let free := g.primeFactorsList
      (∀ X : Finset (Fin n), m X = g * ports.prod (fun i => if i ∈ X then a i else b i)) ∧
      2 * (ports.sum L + (free.map (fun q => q - 1)).sum) ≤ k ∧
      ports.sum (fun i => 2 * L i - 1) + (free.map (fun q => 2 * (q - 1) - 1)).sum ≤ e) :
    Host n 2 k e m := by
  let ports := (Finset.univ : Finset (Fin n))
  let g := (Finset.univ : Finset (Finset (Fin n))).gcd m
  let a := fun (i : Fin n) => m {i} / Nat.gcd (m {i}) (m ∅)
  let b := fun (i : Fin n) => m ∅ / Nat.gcd (m {i}) (m ∅)
  let L := fun i => a i + b i - 1
  let free := g.primeFactorsList
  have hspec' :
      (∀ X : Finset (Fin n), m X = g * ports.prod (fun i => if i ∈ X then a i else b i)) ∧
      2 * (ports.sum L + (free.map (fun q => q - 1)).sum) ≤ k ∧
      ports.sum (fun i => 2 * L i - 1) + (free.map (fun q => 2 * (q - 1) - 1)).sum ≤ e := hspec
  rcases hspec' with ⟨hm_eq, hk_le, he_le⟩
  have ha_pos : ∀ i : Fin n, 1 ≤ a i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (hm_pos {i}) (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ (hm_pos {i}))
  have hb_pos : ∀ i : Fin n, 1 ≤ b i := fun i =>
    Nat.div_pos (Nat.le_of_dvd (hm_pos ∅) (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ (hm_pos {i}))
  -- Step 1: Build sub host for any NONEMPTY subset S of ports
  have hports_host : ∀ S : Finset (Fin n), S.Nonempty →
      PartialHost S (2 * S.sum L) (S.sum (fun i => 2 * L i - 1))
        (fun X => S.prod (fun i => if i ∈ X then a i else b i)) := by
    intro S
    induction S using Finset.induction with
    | empty => intro hne; exact absurd hne (Finset.not_nonempty_empty)
    | @insert i0 S hi0 ih =>
      intro _
      by_cases hS : S = ∅
      · subst hS
        have hd : 2 * (a i0 + b i0 - 1) = 2 * (insert i0 (∅ : Finset (Fin n))).sum L := by
          rw [Finset.sum_insert (Finset.notMem_empty i0), Finset.sum_empty, add_zero]
        have he : 2 * (a i0 + b i0 - 1) - 1 = (insert i0 (∅ : Finset (Fin n))).sum (fun i => 2 * L i - 1) := by
          rw [Finset.sum_insert (Finset.notMem_empty i0), Finset.sum_empty, add_zero]
        have hf : (fun X : Finset (Fin n) => if i0 ∈ X then a i0 else b i0) =
            (fun X => (insert i0 (∅ : Finset (Fin n))).prod (fun i => if i ∈ X then a i else b i)) := by
          funext X; rw [Finset.prod_insert (Finset.notMem_empty i0), Finset.prod_empty, mul_one]
        rw [← hd, ← he, ← hf]
        exact partialHost_marked_port i0 (a i0) (b i0) (ha_pos i0) (hb_pos i0)
      · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
        have hdisj : Disjoint ({i0} : Finset (Fin n)) S := Finset.disjoint_singleton_left.mpr hi0
        have h1 := partialHost_marked_port i0 (a i0) (b i0) (ha_pos i0) (hb_pos i0)
        have hu := partialHost_union hdisj h1 (ih hSne)
        have hP : ({i0} : Finset (Fin n)) ∪ S = insert i0 S := Finset.singleton_union i0 S
        have hd : 2 * (a i0 + b i0 - 1) + 2 * S.sum L = 2 * (insert i0 S).sum L := by
          rw [Finset.sum_insert hi0]; dsimp only [L]; ring
        have he : 2 * (a i0 + b i0 - 1) - 1 + S.sum (fun i => 2 * L i - 1) =
            (insert i0 S).sum (fun i => 2 * L i - 1) := by
          rw [Finset.sum_insert hi0]
        rw [hP, hd, he] at hu
        rcases hu with ⟨E, left, p, hEc, hbip, hdeg, hinj, hcnt⟩
        refine ⟨E, left, p, hEc, hbip, hdeg, hinj, ?_⟩
        intro X hX
        rw [hcnt X hX]
        dsimp only
        rw [Finset.prod_insert hi0]
        have h1f : (if i0 ∈ X ∩ {i0} then a i0 else b i0) = if i0 ∈ X then a i0 else b i0 := by
          by_cases h : i0 ∈ X <;> simp [h]
        have h2f : S.prod (fun i => if i ∈ X ∩ S then a i else b i) =
            S.prod (fun i => if i ∈ X then a i else b i) := by
          refine Finset.prod_congr rfl ?_
          intro i hi; by_cases h : i ∈ X <;> simp [h, hi]
        rw [h1f, h2f]
  -- Step 2: Build sub host for any NONEMPTY unmarked prime factors list
  have hfree_host : ∀ Q : List ℕ, Q ≠ [] → (∀ q ∈ Q, 2 ≤ q) →
      PartialHost (∅ : Finset (Fin n)) (2 * (Q.map (fun q => q - 1)).sum)
        (Q.map (fun q => 2 * (q - 1) - 1)).sum (fun _ => Q.prod) := by
    intro Q
    induction Q with
    | nil => intro hne _; exact absurd rfl hne
    | cons q qs ih =>
      intro _ hQ
      have hq2 := hQ q (List.mem_cons_self ..)
      cases qs with
      | nil =>
        have hd : 2 * (q - 1) = 2 * ([q].map (fun x => x - 1)).sum := by simp
        have he : 2 * (q - 1) - 1 = ([q].map (fun x => 2 * (x - 1) - 1)).sum := by simp
        have hf : (fun _ : Finset (Fin n) => q) = (fun _ => [q].prod) := by funext _; simp
        rw [← hd, ← he, ← hf]
        exact partialHost_unmarked_path (n := n) q hq2
      | cons q2 qs2 =>
        have h1 := partialHost_unmarked_path (n := n) q hq2
        have h2 := ih (List.cons_ne_nil q2 qs2) (fun x hx => hQ x (List.mem_cons_of_mem q hx))
        have hu := partialHost_union (Finset.disjoint_empty_left _) h1 h2
        have hd : 2 * (q - 1) + 2 * ((q2 :: qs2).map (fun x => x - 1)).sum =
            2 * ((q :: q2 :: qs2).map (fun x => x - 1)).sum := by
          simp only [List.map_cons, List.sum_cons]; ring
        have he : 2 * (q - 1) - 1 + ((q2 :: qs2).map (fun x => 2 * (x - 1) - 1)).sum =
            ((q :: q2 :: qs2).map (fun x => 2 * (x - 1) - 1)).sum := by
          simp only [List.map_cons, List.sum_cons]
        rw [Finset.empty_union, hd, he] at hu
        rcases hu with ⟨E, left, p, hEc, hbip, hdeg, hinj, hcnt⟩
        refine ⟨E, left, p, hEc, hbip, hdeg, hinj, ?_⟩
        intro X hX
        rw [hcnt X hX]
        simp only [List.prod_cons]
  have hg_pos : 0 < g := by
    by_contra h0; have hg0 : g = 0 := by omega
    have := hm_eq ∅; rw [hg0, zero_mul] at this
    have := hm_pos ∅; omega
  have hfree_prod : free.prod = g := Nat.prod_primeFactorsList (by omega : g ≠ 0)
  have hfree_ge2 : ∀ q ∈ free, 2 ≤ q := fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
  by_cases hn0 : n = 0
  · subst hn0
    by_cases hfr : free = []
    · have hg1 : g = 1 := by rw [← hfree_prod, hfr]; rfl
      refine ⟨0, ∅, ∅, Fin.elim0, Nat.zero_le _, Nat.zero_le _, by simp, by simp,
        fun i => Fin.elim0 i, ?_⟩
      intro X
      have hX0 : X = ∅ := Finset.eq_empty_of_isEmpty X
      subst hX0
      rw [hm_eq ∅, hg1, one_mul]
      have hprod1 : ports.prod (fun i : Fin 0 => if i ∈ (∅ : Finset (Fin 0)) then a i else b i) = 1 := by
        have : ports = ∅ := Finset.eq_empty_of_isEmpty ports
        rw [this]; rfl
      rw [hprod1]
      unfold MinCovCount
      have hfilt : (Finset.univ : Finset (Fin 0)).powerset.filter (fun T =>
          IsCov ∅ T ∧ (Finset.univ : Finset (Fin 0)).filter (fun i => Fin.elim0 i ∉ T) = ∅ ∧
          ∀ U ∈ (Finset.univ : Finset (Fin 0)).powerset, IsCov ∅ U → T.card ≤ U.card) = {∅} := by
        ext T
        have hT0 : T = ∅ := Finset.eq_empty_of_isEmpty T
        subst hT0
        simp [IsCov]
      rw [hfilt, Finset.card_singleton]
    · rcases hfree_host free hfr hfree_ge2 with ⟨E, left, p, hEc, hbip, hdeg, _, hcnt⟩
      have hports0 : ports = ∅ := Finset.eq_empty_of_isEmpty ports
      refine ⟨2 * (free.map (fun q => q - 1)).sum, E, left, p,
        by rw [hports0, Finset.sum_empty, zero_add] at hk_le; exact hk_le,
        by rw [hports0, Finset.sum_empty, zero_add] at he_le; omega,
        hbip, hdeg, fun i => Fin.elim0 i, ?_⟩
      intro X
      have hX0 : X = ∅ := Finset.eq_empty_of_isEmpty X
      subst hX0
      have h1 := hcnt ∅ (Finset.Subset.refl _)
      have huniv0 : (Finset.univ : Finset (Fin 0)) = ∅ := Finset.eq_empty_of_isEmpty _
      rw [huniv0, h1, hfree_prod, hm_eq ∅]
      rw [hports0, Finset.prod_empty, mul_one]
  · have hports_ne : ports.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    by_cases hfr : free = []
    · have hg1 : g = 1 := by rw [← hfree_prod, hfr]; rfl
      rcases hports_host ports hports_ne with ⟨E, left, p, hEc, hbip, hdeg, hinj, hcnt⟩
      refine ⟨2 * ports.sum L, E, left, p,
        by rw [hfr] at hk_le; simp at hk_le; exact hk_le,
        by rw [hfr] at he_le; simp at he_le; omega,
        hbip, hdeg, fun i j h => hinj (Finset.mem_univ _) (Finset.mem_univ _) h, ?_⟩
      intro X
      have h1 := hcnt X (Finset.subset_univ _)
      rw [hm_eq X, hg1, one_mul]
      exact h1
    · have hu := partialHost_union (Finset.disjoint_empty_left ports)
        (hfree_host free hfr hfree_ge2) (hports_host ports hports_ne)
      rcases hu with ⟨E, left, p, hEc, hbip, hdeg, hinj, hcnt⟩
      refine ⟨2 * (free.map (fun q => q - 1)).sum + 2 * ports.sum L, E, left, p,
        by omega, by omega, hbip, hdeg,
        fun i j h => hinj (Finset.mem_univ _) (Finset.mem_univ _) h, ?_⟩
      intro X
      have h1 := hcnt X (by rw [Finset.empty_union]; exact Finset.subset_univ X)
      rw [Finset.empty_union] at h1
      rw [h1]
      dsimp only
      rw [hfree_prod, hm_eq X]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i _
      simp [ports]

end Converse

-- =========================================================================
-- Section 6: Main bridge matching the exact letI statement
-- =========================================================================

theorem main_bridge :
    letI : ∀ p : Prop, Decidable p := Classical.propDecidable
    let host := fun (n D k e : Nat) (m : Finset (Fin n) → Nat) =>
      ∃ (d : Nat) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
          (p : Fin n → Fin d),
        d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
        (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
        Function.Injective p ∧ ∀ X : Finset (Fin n),
          let cover := fun (T : Finset (Fin d)) => ∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T
          ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            cover T ∧ (Finset.univ.filter (fun i => p i ∉ T)) = X ∧
            ∀ V, cover V → T.card ≤ V.card)).card = m X
    ∀ (n k e : Nat) (m : Finset (Fin n) → Nat), (∀ X, 0 < m X) →
      let ports := (Finset.univ : Finset (Fin n))
      let g := (Finset.univ : Finset (Finset (Fin n))).gcd m
      let a := fun (i : Fin n) => m {i} / Nat.gcd (m {i}) (m ∅)
      let b := fun (i : Fin n) => m ∅ / Nat.gcd (m {i}) (m ∅)
      let L := fun i => a i + b i - 1
      let free := g.primeFactorsList
      host n 2 k e m ↔
        (∀ X : Finset (Fin n), m X = g * ports.prod (fun i => if i ∈ X then a i else b i)) ∧
        2 * (ports.sum L + (free.map (fun q => q - 1)).sum) ≤ k ∧
        ports.sum (fun i => 2 * L i - 1) + (free.map (fun q => 2 * (q - 1) - 1)).sum ≤ e := by
  dsimp only
  intro n k e m hm_pos
  have hhost_iff :
      (∃ (d : ℕ) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d)) (p : Fin n → Fin d),
        d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
        (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ 2) ∧
        Function.Injective p ∧ ∀ X : Finset (Fin n),
          ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
            (∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T) ∧
            (Finset.univ.filter (fun i => p i ∉ T)) = X ∧
            ∀ V : Finset (Fin d), (∀ z ∈ E, z.1 ∈ V ∨ z.2 ∈ V) → T.card ≤ V.card)).card = m X) ↔
      Host n 2 k e m := by
    unfold Host MinCovCount IsCov
    constructor
    · rintro ⟨d, E, left, p, h1, h2, h3, h4, h5, h6⟩
      refine ⟨d, E, left, p, h1, h2, h3, ?_, h5, ?_⟩
      · intro v; convert h4 v
      · intro X
        have hX := h6 X
        rw [← hX]
        congr 1
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ, true_and, true_implies]
    · rintro ⟨d, E, left, p, h1, h2, h3, h4, h5, h6⟩
      refine ⟨d, E, left, p, h1, h2, h3, ?_, h5, ?_⟩
      · intro v; convert h4 v
      · intro X
        have hX := h6 X
        rw [← hX]
        congr 1
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ, true_and, true_implies]
  constructor
  · intro h
    have h' := hhost_iff.mp (by convert h)
    have res := dir_mp n k e m hm_pos h'
    convert res
  · intro h
    have h' : _ := dir_mpr n k e m hm_pos (by convert h)
    have res := hhost_iff.mpr h'
    convert res

end PEqualNP.Outside.L_lib_2697_aux

theorem PEqualNP.Outside.L_lib_2697 :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let host := fun (n D k e : Nat) (m : Finset (Fin n) → Nat) =>
    ∃ (d : Nat) (E : Finset (Fin d × Fin d)) (left : Finset (Fin d))
        (p : Fin n → Fin d),
      d ≤ k ∧ E.card ≤ e ∧ (∀ z ∈ E, z.1 ∈ left ∧ z.2 ∉ left) ∧
      (∀ v, (E.filter (fun z => z.1 = v ∨ z.2 = v)).card ≤ D) ∧
      Function.Injective p ∧ ∀ X : Finset (Fin n),
        let cover := fun (T : Finset (Fin d)) => ∀ z ∈ E, z.1 ∈ T ∨ z.2 ∈ T
        ((Finset.univ : Finset (Finset (Fin d))).filter (fun T =>
          cover T ∧ (Finset.univ.filter (fun i => p i ∉ T)) = X ∧
          ∀ V, cover V → T.card ≤ V.card)).card = m X
  ∀ (n k e : Nat) (m : Finset (Fin n) → Nat), (∀ X, 0 < m X) →
    let ports := (Finset.univ : Finset (Fin n))
    let g := (Finset.univ : Finset (Finset (Fin n))).gcd m
    let a := fun (i : Fin n) => m {i} / Nat.gcd (m {i}) (m ∅)
    let b := fun (i : Fin n) => m ∅ / Nat.gcd (m {i}) (m ∅)
    let L := fun i => a i + b i - 1
    let free := g.primeFactorsList
    host n 2 k e m ↔
      (∀ X : Finset (Fin n), m X = g * ports.prod (fun i => if i ∈ X then a i else b i)) ∧
      2 * (ports.sum L + (free.map (fun q => q - 1)).sum) ≤ k ∧
      ports.sum (fun i => 2 * L i - 1) + (free.map (fun q => 2 * (q - 1) - 1)).sum ≤ e :=
  PEqualNP.Outside.L_lib_2697_aux.main_bridge
