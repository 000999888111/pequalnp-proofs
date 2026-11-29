import PEqualNP.Defs

namespace PEqualNP.Outside.L_pcx_530_aux

private lemma card_perm_fix1 {n : ℕ} (_hn : 1 ≤ n) (i j : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card = (n - 1).factorial := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j
  let E := {x : Fin n // x ≠ i} ≃ {y : Fin n // y ≠ j}
  have hc1 : Fintype.card {x : Fin n // x ≠ i} = n - 1 := by
    have h1 : ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [← h1, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
       fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩
  have hc2 : Fintype.card {y : Fin n // y ≠ j} = n - 1 := by
    have h1 : ((Finset.univ : Finset (Fin n)).erase j).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [← h1, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩,
       fun y => ⟨y.1, (Finset.mem_erase.mp y.2).1⟩, fun _ => rfl, fun _ => rfl⟩
  have hE : Fintype.card E = (n - 1).factorial := by
    let e1 : {x : Fin n // x ≠ i} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hc1
    let e2 : {y : Fin n // y ≠ j} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hc2
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  have hbij : S.card = (Finset.univ : Finset E).card := by
    refine Finset.card_bij
      (fun σ hσ =>
        { toFun := fun x => ⟨σ x.1, fun h => x.2 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.symm))⟩
          invFun := fun y => ⟨σ.symm y.1, fun h => y.2 (by
            have h1 := congrArg σ h
            rw [Equiv.apply_symm_apply, (Finset.mem_filter.mp hσ).2] at h1
            exact h1)⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ1 h1 σ2 h2 heq
      apply Equiv.ext; intro x
      by_cases hx : x = i
      · subst hx; exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
      · exact congrArg (fun (e : E) => (e ⟨x, hx⟩).1) heq
    · intro e _
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun x => if hx : x = i then j else (e ⟨x, hx⟩).1
          invFun := fun y => if hy : y = j then i else (e.symm ⟨y, hy⟩).1
          left_inv := fun x => by
            by_cases hx : x = i
            · subst hx; simp
            · simp only [hx, ↓reduceDIte, (e ⟨x, hx⟩).2]
              exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
          right_inv := fun y => by
            by_cases hy : y = j
            · subst hy; simp
            · simp only [hy, ↓reduceDIte, (e.symm ⟨y, hy⟩).2]
              exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩) }
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σ]⟩, ?_⟩
      apply Equiv.ext; intro x
      apply Subtype.ext; simp [σ, x.2]
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j).card = S.card from rfl,
    hbij, Finset.card_univ, hE]

private lemma card_perm_fix2 {n : ℕ} (hn : 2 ≤ n) (i1 i2 j1 j2 : Fin n) (hi : i1 ≠ i2) (hj : j1 ≠ j2) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2).card = (n - 2).factorial := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2
  let E := {x : Fin n // x ≠ i1 ∧ x ≠ i2} ≃ {y : Fin n // y ≠ j1 ∧ y ≠ j2}
  have hc1 : Fintype.card {x : Fin n // x ≠ i1 ∧ x ≠ i2} = n - 2 := by
    have h1 : (((Finset.univ : Finset (Fin n)).erase i1).erase i2).card = n - 2 := by
      have hi2 : i2 ∈ (Finset.univ : Finset (Fin n)).erase i1 := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hi2, Finset.card_erase_of_mem (Finset.mem_univ i1),
        Finset.card_univ, Fintype.card_fin]; omega
    rw [← h1, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩,
       fun x => ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1, (Finset.mem_erase.mp x.2).1⟩,
       fun _ => rfl, fun _ => rfl⟩
  have hc2 : Fintype.card {y : Fin n // y ≠ j1 ∧ y ≠ j2} = n - 2 := by
    have h1 : (((Finset.univ : Finset (Fin n)).erase j1).erase j2).card = n - 2 := by
      have hj2 : j2 ∈ (Finset.univ : Finset (Fin n)).erase j1 := Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hj2, Finset.card_erase_of_mem (Finset.mem_univ j1),
        Finset.card_univ, Fintype.card_fin]; omega
    rw [← h1, ← Fintype.card_coe]
    exact Fintype.card_congr
      ⟨fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2.2, Finset.mem_erase.mpr ⟨y.2.1, Finset.mem_univ _⟩⟩⟩,
       fun y => ⟨y.1, (Finset.mem_erase.mp (Finset.mem_erase.mp y.2).2).1, (Finset.mem_erase.mp y.2).1⟩,
       fun _ => rfl, fun _ => rfl⟩
  have hE : Fintype.card E = (n - 2).factorial := by
    let e1 : {x : Fin n // x ≠ i1 ∧ x ≠ i2} ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hc1
    let e2 : {y : Fin n // y ≠ j1 ∧ y ≠ j2} ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hc2
    rw [Fintype.card_congr (Equiv.equivCongr e1 e2), Fintype.card_perm, Fintype.card_fin]
  have hbij : S.card = (Finset.univ : Finset E).card := by
    refine Finset.card_bij
      (fun σ hσ =>
        { toFun := fun x => ⟨σ x.1,
            ⟨fun h => x.2.1 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.1.symm)),
             fun h => x.2.2 (σ.injective (h.trans (Finset.mem_filter.mp hσ).2.2.symm))⟩⟩
          invFun := fun y => ⟨σ.symm y.1,
            ⟨fun h => y.2.1 (by have h1 := congrArg σ h; rw [Equiv.apply_symm_apply, (Finset.mem_filter.mp hσ).2.1] at h1; exact h1),
             fun h => y.2.2 (by have h1 := congrArg σ h; rw [Equiv.apply_symm_apply, (Finset.mem_filter.mp hσ).2.2] at h1; exact h1)⟩⟩
          left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
          right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) }) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro σ1 h1 σ2 h2 heq
      apply Equiv.ext; intro x
      by_cases hx1 : x = i1
      · subst hx1; exact (Finset.mem_filter.mp h1).2.1.trans (Finset.mem_filter.mp h2).2.1.symm
      · by_cases hx2 : x = i2
        · subst hx2; exact (Finset.mem_filter.mp h1).2.2.trans (Finset.mem_filter.mp h2).2.2.symm
        · exact congrArg (fun (e : E) => (e ⟨x, hx1, hx2⟩).1) heq
    · intro e _
      let σ : Equiv.Perm (Fin n) :=
        { toFun := fun x => if hx1 : x = i1 then j1 else if hx2 : x = i2 then j2 else (e ⟨x, hx1, hx2⟩).1
          invFun := fun y => if hy1 : y = j1 then i1 else if hy2 : y = j2 then i2 else (e.symm ⟨y, hy1, hy2⟩).1
          left_inv := fun x => by
            by_cases hx1 : x = i1
            · subst hx1; simp
            · by_cases hx2 : x = i2
              · subst hx2; simp [hi.symm, hj.symm]
              · simp only [hx1, hx2, ↓reduceDIte, (e ⟨x, hx1, hx2⟩).2.1, (e ⟨x, hx1, hx2⟩).2.2]
                exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx1, hx2⟩)
          right_inv := fun y => by
            by_cases hy1 : y = j1
            · subst hy1; simp
            · by_cases hy2 : y = j2
              · subst hy2; simp [hi.symm, hj.symm]
              · simp only [hy1, hy2, ↓reduceDIte, (e.symm ⟨y, hy1, hy2⟩).2.1, (e.symm ⟨y, hy1, hy2⟩).2.2]
                exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy1, hy2⟩) }
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [σ], by simp [σ, hi.symm]⟩, ?_⟩
      apply Equiv.ext; intro x
      apply Subtype.ext; simp [σ, x.2.1, x.2.2]
  rw [show (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i1 = j1 ∧ σ i2 = j2).card = S.card from rfl,
    hbij, Finset.card_univ, hE]

private lemma perm_weight_variance_bound (q : ℕ) (hq : 2 ≤ q) (M : Fin (2 * q) → Fin (2 * q) → Bool) :
    let n := 2 * q
    let W : Equiv.Perm (Fin n) → ℚ := fun σ => ∑ i : Fin n, if M i (σ i) = true then (1 : ℚ) else 0
    let T : ℚ := ∑ i : Fin n, ∑ j : Fin n, if M i j = true then (1 : ℚ) else 0
    let μ : ℚ := T / (n : ℚ)
    ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 ≤ ((n.factorial : ℚ) * (2 : ℚ) * (q : ℚ)) / (3 : ℚ) := by
  intro n W T μ
  let a : Fin n → Fin n → ℚ := fun i j => if M i j = true then 1 else 0
  have ha_sq : ∀ i j, (a i j) ^ 2 = a i j := fun i j => by dsimp only [a]; split_ifs <;> norm_num
  have ha_01 : ∀ i j, 0 ≤ a i j ∧ a i j ≤ 1 := fun i j => by dsimp only [a]; split_ifs <;> norm_num
  have hT_bounds : 0 ≤ T ∧ T ≤ (n : ℚ) ^ 2 := by
    constructor
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (ha_01 i j).1
    · have h1 : T ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℚ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ha_01 i j).2
      simpa [sq] using h1
  have hn_pos : (0 : ℚ) < (n : ℚ) := by dsimp only [n]; positivity
  have hn1_pos : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := by
    have : 1 ≤ n - 1 := by dsimp only [n]; omega
    exact_mod_cast this
  have hfac1 : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    have h1 : n = (n - 1) + 1 := by dsimp only [n]; omega
    have h2 : n.factorial = n * (n - 1).factorial := by conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
    exact_mod_cast h2
  have hfac2 : ((n - 1).factorial : ℚ) = ((n - 1 : ℕ) : ℚ) * ((n - 2).factorial : ℚ) := by
    have h1 : n - 1 = (n - 2) + 1 := by dsimp only [n]; omega
    have h2 : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
    exact_mod_cast h2
  have hsumW : ∑ σ : Equiv.Perm (Fin n), W σ = ((n - 1).factorial : ℚ) * T := by
    dsimp only [W, T]
    rw [Finset.sum_comm]
    have hrow : ∀ i : Fin n, ∑ σ : Equiv.Perm (Fin n), a i (σ i) =
        ((n - 1).factorial : ℚ) * ∑ j : Fin n, a i j := by
      intro i
      have hsplit : ∑ σ : Equiv.Perm (Fin n), a i (σ i) =
          ∑ j : Fin n, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j), a i (σ i) := by
        have hu : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
            Finset.univ.biUnion fun j : Fin n => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = j := by
          ext σ; simp
        conv_lhs => rw [hu]
        rw [Finset.sum_biUnion]
        intro j1 _ j2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsplit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j), a i (σ i) = a i j :=
        fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_perm_fix1 (by dsimp [n]; omega) i j, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => hrow i, ← Finset.mul_sum]
  let r : Fin n → ℚ := fun i => ∑ j : Fin n, a i j
  let c : Fin n → ℚ := fun j => ∑ i : Fin n, a i j
  have hsumW2 : ∑ σ : Equiv.Perm (Fin n), (W σ) ^ 2 =
      ((n - 1).factorial : ℚ) * T +
      ((n - 2).factorial : ℚ) * (T ^ 2 - (∑ i : Fin n, (r i) ^ 2) - (∑ j : Fin n, (c j) ^ 2) + T) := by
    have hexp : ∀ σ : Equiv.Perm (Fin n), (W σ) ^ 2 =
        ∑ i1 : Fin n, ∑ i2 : Fin n, a i1 (σ i1) * a i2 (σ i2) := fun σ => by
      dsimp only [W, a]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i1 _ => ?_; rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun σ _ => hexp σ]
    rw [Finset.sum_comm]
    have hcomm : ∑ i1 : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ i2 : Fin n, a i1 (σ i1) * a i2 (σ i2) =
        ∑ i1 : Fin n, ∑ i2 : Fin n, ∑ σ : Equiv.Perm (Fin n), a i1 (σ i1) * a i2 (σ i2) :=
      Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
    rw [hcomm]
    have hpair : ∀ i1 i2 : Fin n,
        ∑ σ : Equiv.Perm (Fin n), a i1 (σ i1) * a i2 (σ i2) =
        if i1 = i2 then ((n - 1).factorial : ℚ) * r i1
        else ((n - 2).factorial : ℚ) * (r i1 * r i2 - ∑ j : Fin n, a i1 j * a i2 j) := by
      intro i1 i2
      by_cases hi : i1 = i2
      · subst hi; simp only [↓reduceIte]
        have h1 : ∀ σ : Equiv.Perm (Fin n), a i1 (σ i1) * a i1 (σ i1) = a i1 (σ i1) := fun σ => by
          rw [← sq, ha_sq]
        rw [Finset.sum_congr rfl fun σ _ => h1 σ]
        have hu : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
            Finset.univ.biUnion fun j : Fin n => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i1 = j := by
          ext σ; simp
        conv_lhs => rw [hu]
        rw [Finset.sum_biUnion]
        · dsimp only [r]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hterm : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = j), a i1 (σ i1) = a i1 j :=
            fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_perm_fix1 (by dsimp [n]; omega) i1 j, nsmul_eq_mul]
        · intro j1 _ j2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro σ h1' h2'
          exact hne ((Finset.mem_filter.mp h1').2.symm.trans (Finset.mem_filter.mp h2').2)
      · simp only [hi, ↓reduceIte]
        let Pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
        have hu : (Finset.univ : Finset (Equiv.Perm (Fin n))) =
            Pairs.biUnion fun p => Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i1 = p.1 ∧ σ i2 = p.2 := by
          ext σ
          simp only [Pairs, Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
          exact ⟨(σ i1, σ i2), fun h => hi (σ.injective h), rfl, rfl⟩
        conv_lhs => rw [hu]
        rw [Finset.sum_biUnion]
        · have hterm : ∀ p ∈ Pairs,
              ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = p.1 ∧ σ i2 = p.2),
                a i1 (σ i1) * a i2 (σ i2) = ((n - 2).factorial : ℚ) * (a i1 p.1 * a i2 p.2) := by
            intro p hp
            have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            have ht : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i1 = p.1 ∧ σ i2 = p.2),
                a i1 (σ i1) * a i2 (σ i2) = a i1 p.1 * a i2 p.2 :=
              fun σ hσ => by rcases (Finset.mem_filter.mp hσ).2 with ⟨h1', h2'⟩; rw [h1', h2']
            rw [Finset.sum_congr rfl ht, Finset.sum_const, card_perm_fix2 (by dsimp [n]; omega) i1 i2 p.1 p.2 hi hne,
              nsmul_eq_mul]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          congr 1
          have hsub : ∑ p ∈ Pairs, a i1 p.1 * a i2 p.2 + ∑ j : Fin n, a i1 j * a i2 j = r i1 * r i2 := by
            have hdiag : ∑ j : Fin n, a i1 j * a i2 j =
                ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2), a i1 p.1 * a i2 p.2 := by
              refine Finset.sum_bij (fun j _ => (j, j)) ?_ ?_ ?_ ?_
              · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              · intro j1 _ j2 _ h; exact congrArg Prod.fst h
              · rintro ⟨j1, j2⟩ hj
                have he : j1 = j2 := (Finset.mem_filter.mp hj).2
                subst he; exact ⟨j1, Finset.mem_univ _, rfl⟩
              · intro _ _; rfl
            rw [hdiag, ← Finset.sum_union]
            · have hu' : Pairs ∪ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 = p.2) = Finset.univ := by
                ext p; simp only [Pairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
                exact ne_or_eq p.1 p.2
              rw [hu', Fintype.sum_prod_type]
              dsimp only [r]; rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j1 _ => by rw [Finset.mul_sum]
            · rw [Finset.disjoint_left]; intro p h1' h2'
              exact (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2
          linarith
        · intro p1 _ p2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro σ h1' h2'
          rcases (Finset.mem_filter.mp h1').2 with ⟨a1, a2⟩
          rcases (Finset.mem_filter.mp h2').2 with ⟨b1, b2⟩
          exact hne (Prod.ext (a1.symm.trans b1) (a2.symm.trans b2))
    rw [Finset.sum_congr rfl fun i1 _ => Finset.sum_congr rfl fun i2 _ => hpair i1 i2]
    have hsplit : ∀ i1 : Fin n,
        ∑ i2 : Fin n, (if i1 = i2 then ((n - 1).factorial : ℚ) * r i1
          else ((n - 2).factorial : ℚ) * (r i1 * r i2 - ∑ j : Fin n, a i1 j * a i2 j)) =
        ((n - 1).factorial : ℚ) * r i1 +
        ((n - 2).factorial : ℚ) * (r i1 * (T - r i1) - (∑ j : Fin n, a i1 j * c j - r i1)) := by
      intro i1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i1)]
      simp only [↓reduceIte]
      congr 1
      have ht : ∀ i2 ∈ (Finset.univ : Finset (Fin n)).erase i1,
          (if i1 = i2 then ((n - 1).factorial : ℚ) * r i1
            else ((n - 2).factorial : ℚ) * (r i1 * r i2 - ∑ j : Fin n, a i1 j * a i2 j)) =
          ((n - 2).factorial : ℚ) * (r i1 * r i2 - ∑ j : Fin n, a i1 j * a i2 j) := by
        intro i2 hi2; have hne : i1 ≠ i2 := (Finset.mem_erase.mp hi2).1.symm; simp [hne]
      rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hr : ∑ i2 ∈ (Finset.univ : Finset (Fin n)).erase i1, r i2 = T - r i1 := by
        have hadd := Finset.add_sum_erase Finset.univ r (Finset.mem_univ i1)
        have hT : ∑ i2 : Fin n, r i2 = T := rfl
        linarith
      have hc : ∑ i2 ∈ (Finset.univ : Finset (Fin n)).erase i1, ∑ j : Fin n, a i1 j * a i2 j =
          ∑ j : Fin n, a i1 j * c j - r i1 := by
        have hadd := Finset.add_sum_erase Finset.univ (fun i2 => ∑ j : Fin n, a i1 j * a i2 j) (Finset.mem_univ i1)
        have hdiag : ∑ j : Fin n, a i1 j * a i1 j = r i1 := by
          dsimp only [r]; refine Finset.sum_congr rfl fun j _ => by rw [← sq, ha_sq]
        have hall : ∑ i2 : Fin n, ∑ j : Fin n, a i1 j * a i2 j = ∑ j : Fin n, a i1 j * c j := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by dsimp only [c]; rw [← Finset.mul_sum]
        linarith
      rw [hr, hc]
    rw [Finset.sum_congr rfl fun i1 _ => hsplit i1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_r : ∑ i1 : Fin n, r i1 = T := rfl
    rw [hsum_r]
    congr 1; congr 1
    have hinner : ∑ i1 : Fin n, (r i1 * (T - r i1) - (∑ j : Fin n, a i1 j * c j - r i1)) =
        (∑ i1 : Fin n, r i1 * T) - (∑ i1 : Fin n, (r i1) ^ 2) -
        (∑ i1 : Fin n, ∑ j : Fin n, a i1 j * c j) + ∑ i1 : Fin n, r i1 := by
      have h1 : ∀ i1 : Fin n, r i1 * (T - r i1) - (∑ j : Fin n, a i1 j * c j - r i1) =
          r i1 * T - (r i1) ^ 2 - (∑ j : Fin n, a i1 j * c j) + r i1 := fun i1 => by ring
      rw [Finset.sum_congr rfl fun i1 _ => h1 i1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [hinner, ← Finset.sum_mul, hsum_r]
    have hcsq : ∑ i1 : Fin n, ∑ j : Fin n, a i1 j * c j = ∑ j : Fin n, (c j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, sq]
    rw [hcsq]; ring
  have hvar_eq : ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 =
      ∑ σ : Equiv.Perm (Fin n), (W σ) ^ 2 - (n.factorial : ℚ) * μ ^ 2 := by
    have h1 : ∀ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 = (W σ) ^ 2 - 2 * μ * W σ + μ ^ 2 := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsumW, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (n.factorial : ℚ) * μ = ((n - 1).factorial : ℚ) * T := by
      dsimp only [μ]; rw [hfac1]; field_simp
    have hmul2 : 2 * μ * (((n - 1).factorial : ℚ) * T) = 2 * (n.factorial : ℚ) * μ ^ 2 := by
      rw [← hmul]; ring
    linarith
  have hcs_r : T ^ 2 ≤ (n : ℚ) * ∑ i : Fin n, (r i) ^ 2 := by
    have h0 : (0 : ℚ) ≤ ∑ i : Fin n, (r i - T / (n : ℚ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i : Fin n, (r i - T / (n : ℚ)) ^ 2 =
        (∑ i : Fin n, (r i) ^ 2) - 2 * (T / (n : ℚ)) * (∑ i : Fin n, r i) + (n : ℚ) * (T / (n : ℚ)) ^ 2 := by
      have ha : ∀ i : Fin n, (r i - T / (n : ℚ)) ^ 2 = (r i) ^ 2 - 2 * (T / (n : ℚ)) * r i + (T / (n : ℚ)) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl fun i _ => ha i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrT : ∑ i : Fin n, r i = T := rfl
    rw [hrT] at h1
    have h2 : (n : ℚ) * ∑ i : Fin n, (r i - T / (n : ℚ)) ^ 2 = (n : ℚ) * (∑ i : Fin n, (r i) ^ 2) - T ^ 2 := by
      rw [h1]; field_simp; ring
    nlinarith
  have hcs_c : T ^ 2 ≤ (n : ℚ) * ∑ j : Fin n, (c j) ^ 2 := by
    have h0 : (0 : ℚ) ≤ ∑ j : Fin n, (c j - T / (n : ℚ)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ j : Fin n, (c j - T / (n : ℚ)) ^ 2 =
        (∑ j : Fin n, (c j) ^ 2) - 2 * (T / (n : ℚ)) * (∑ j : Fin n, c j) + (n : ℚ) * (T / (n : ℚ)) ^ 2 := by
      have ha : ∀ j : Fin n, (c j - T / (n : ℚ)) ^ 2 = (c j) ^ 2 - 2 * (T / (n : ℚ)) * c j + (T / (n : ℚ)) ^ 2 :=
        fun _ => by ring
      rw [Finset.sum_congr rfl fun j _ => ha j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcT : ∑ j : Fin n, c j = T := by
      dsimp only [c, T]; rw [Finset.sum_comm]
    rw [hcT] at h1
    have h2 : (n : ℚ) * ∑ j : Fin n, (c j - T / (n : ℚ)) ^ 2 = (n : ℚ) * (∑ j : Fin n, (c j) ^ 2) - T ^ 2 := by
      rw [h1]; field_simp; ring
    nlinarith
  have hfac2_pos : (0 : ℚ) < ((n - 2).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos (n - 2)
  have hbound_num : (n : ℚ) ^ 2 * T + T ^ 2 - (n : ℚ) * (∑ i : Fin n, (r i) ^ 2) - (n : ℚ) * (∑ j : Fin n, (c j) ^ 2) ≤
      (n : ℚ) ^ 4 / 4 := by
    have hsq : 0 ≤ ((n : ℚ) ^ 2 / 2 - T) ^ 2 := sq_nonneg _
    nlinarith
  have hvar_simp : (n : ℚ) * ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 =
      ((n - 2).factorial : ℚ) *
        ((n : ℚ) ^ 2 * T + T ^ 2 - (n : ℚ) * (∑ i : Fin n, (r i) ^ 2) - (n : ℚ) * (∑ j : Fin n, (c j) ^ 2)) := by
    rw [hvar_eq, hsumW2]
    dsimp only [μ]
    have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      have h1 : 1 ≤ n := by dsimp [n]; omega
      rw [Nat.cast_sub h1]; simp
    rw [hfac1, hfac2, hnm1]
    field_simp
    ring
  have hstep : (n : ℚ) * ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 ≤ ((n - 2).factorial : ℚ) * ((n : ℚ) ^ 4 / 4) := by
    rw [hvar_simp]
    exact mul_le_mul_of_nonneg_left hbound_num (le_of_lt hfac2_pos)
  have hq_ineq : (n : ℚ) ^ 4 / 4 ≤ (n : ℚ) * ((n : ℚ) * ((n - 1 : ℕ) : ℚ)) * ((2 : ℚ) * (q : ℚ) / 3) := by
    have hn_eq : (n : ℚ) = 2 * (q : ℚ) := by dsimp [n]; push_cast; ring
    have hnm1 : ((n - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
      have h1 : 1 ≤ n := by dsimp [n]; omega
      rw [Nat.cast_sub h1, hn_eq]; simp
    have hq_rat : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    rw [hn_eq, hnm1]
    have hdiff : (2 * (q : ℚ)) * ((2 * (q : ℚ)) * (2 * (q : ℚ) - 1)) * ((2 : ℚ) * (q : ℚ) / 3) -
        (2 * (q : ℚ)) ^ 4 / 4 = (4 / 3 : ℚ) * (q : ℚ) ^ 3 * ((q : ℚ) - 2) := by ring
    have hnn : (0 : ℚ) ≤ (4 / 3 : ℚ) * (q : ℚ) ^ 3 * ((q : ℚ) - 2) := by
      have hq3 : (0 : ℚ) ≤ (q : ℚ) ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    linarith
  have hstep2 : (n : ℚ) * ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2 ≤
      (n : ℚ) * (((n.factorial : ℚ) * (2 : ℚ) * (q : ℚ)) / (3 : ℚ)) := by
    calc (n : ℚ) * ∑ σ : Equiv.Perm (Fin n), (W σ - μ) ^ 2
        ≤ ((n - 2).factorial : ℚ) * ((n : ℚ) ^ 4 / 4) := hstep
      _ ≤ ((n - 2).factorial : ℚ) * ((n : ℚ) * ((n : ℚ) * ((n - 1 : ℕ) : ℚ)) * ((2 : ℚ) * (q : ℚ) / 3)) :=
          mul_le_mul_of_nonneg_left hq_ineq (le_of_lt hfac2_pos)
      _ = (n : ℚ) * (((n.factorial : ℚ) * (2 : ℚ) * (q : ℚ)) / (3 : ℚ)) := by
          rw [hfac1, hfac2]; ring
  exact le_of_mul_le_mul_left hstep2 hn_pos

private lemma proper_sublattice_card {q : ℕ} (hq : 2 ≤ q) (ℬ : Finset (Fin q → Bool))
    (hinter : ∀ x ∈ ℬ, ∀ y ∈ ℬ, (fun r => x r && y r) ∈ ℬ)
    (hunion : ∀ x ∈ ℬ, ∀ y ∈ ℬ, (fun r => x r || y r) ∈ ℬ)
    (hlt : ℬ.card < 2 ^ q) :
    4 * ℬ.card ≤ 3 * 2 ^ q := by
  by_cases hconst : ∃ r : Fin q, (∀ x ∈ ℬ, x r = true) ∨ (∀ x ∈ ℬ, x r = false)
  · rcases hconst with ⟨r, hr⟩
    have hsub : ℬ ⊆ Finset.univ.filter fun x : Fin q → Bool => x r = (if ∀ y ∈ ℬ, y r = true then true else false) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases ht : ∀ y ∈ ℬ, y r = true
      · simp [ht x hx]; exact ht
      · simp only [ht, ↓reduceIte]
        rcases hr with h1 | h2
        · exact False.elim (ht h1)
        · exact h2 x hx
    have hhalf : ∀ b : Bool, (Finset.univ.filter fun x : Fin q → Bool => x r = b).card = 2 ^ (q - 1) := by
      intro b
      let e : {i : Fin q // i ≠ r} ≃ Fin (q - 1) := Fintype.equivFinOfCardEq (by
        have h1 : ((Finset.univ : Finset (Fin q)).erase r).card = q - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
        rw [← h1, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩,
           fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩, fun _ => rfl, fun _ => rfl⟩)
      have hbij : (Finset.univ.filter fun x : Fin q → Bool => x r = b).card =
          (Finset.univ : Finset (Fin (q - 1) → Bool)).card := by
        refine Finset.card_bij (fun x _ => fun j => x (e.symm j).1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 h1 x2 h2 heq
          funext i
          by_cases hi : i = r
          · subst hi; exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
          · have := congrFun heq (e ⟨i, hi⟩)
            simpa using this
        · intro y _
          refine ⟨fun i => if hi : i = r then b else y (e ⟨i, hi⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            funext fun j => by simp [(e.symm j).2]⟩
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle := Finset.card_le_card hsub
    rw [hhalf] at hle
    have hp : 2 ^ q = 2 * 2 ^ (q - 1) := by
      have hq1 : q = (q - 1) + 1 := by omega
      conv_lhs => rw [hq1, pow_succ, mul_comm]
    omega
  · push Not at hconst
    have hne : ℬ.Nonempty := by
      rcases hconst ⟨0, by omega⟩ with ⟨⟨x, hx, _⟩, _⟩
      exact ⟨x, hx⟩
    have hex_forb : ∃ r0 r1 : Fin q, r0 ≠ r1 ∧ ∀ x ∈ ℬ, ¬ (x r1 = true ∧ x r0 = false) := by
      by_contra hno; push Not at hno
      have hfold_and : ∀ S : Finset (Fin q → Bool), S.Nonempty → S ⊆ ℬ →
          (fun r => decide (∀ x ∈ S, x r = true)) ∈ ℬ := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
        | insert a T haT ih =>
          intro _ hsub
          have ha : a ∈ ℬ := hsub (Finset.mem_insert_self a T)
          rcases T.eq_empty_or_nonempty with rfl | hTne
          · have heq : (fun r => decide (∀ x ∈ insert a (∅ : Finset (Fin q → Bool)), x r = true)) = a := by
              funext r; cases h : a r <;> simp [h]
            rwa [heq]
          · have hT := ih hTne (fun x hx => hsub (Finset.mem_insert_of_mem hx))
            have heq : (fun r => decide (∀ x ∈ insert a T, x r = true)) =
                (fun r => a r && decide (∀ x ∈ T, x r = true)) := by
              funext r; cases h : a r <;> simp [h]
            rw [heq]; exact hinter a ha _ hT
      have hfold_or : ∀ S : Finset (Fin q → Bool), S.Nonempty → S ⊆ ℬ →
          (fun r => decide (∃ x ∈ S, x r = true)) ∈ ℬ := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro h; exact False.elim (Finset.not_nonempty_empty h)
        | insert a T haT ih =>
          intro _ hsub
          have ha : a ∈ ℬ := hsub (Finset.mem_insert_self a T)
          rcases T.eq_empty_or_nonempty with rfl | hTne
          · have heq : (fun r => decide (∃ x ∈ insert a (∅ : Finset (Fin q → Bool)), x r = true)) = a := by
              funext r; cases h : a r <;> simp [h]
            rwa [heq]
          · have hT := ih hTne (fun x hx => hsub (Finset.mem_insert_of_mem hx))
            have heq : (fun r => decide (∃ x ∈ insert a T, x r = true)) =
                (fun r => a r || decide (∃ x ∈ T, x r = true)) := by
              funext r; cases h : a r <;> simp [h]
            rw [heq]; exact hunion a ha _ hT
      have hunit : ∀ r1 : Fin q, (fun r => decide (r = r1)) ∈ ℬ := by
        intro r1
        let S1 := ℬ.filter fun x => x r1 = true
        have hS1_ne : S1.Nonempty := by
          rcases (hconst r1).2 with ⟨x, hx, hxf⟩
          have : x r1 = true := by cases h : x r1 <;> simp_all
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, this⟩⟩
        have hmem := hfold_and S1 hS1_ne (Finset.filter_subset _ _)
        have heq : (fun r => decide (∀ x ∈ S1, x r = true)) = (fun r => decide (r = r1)) := by
          funext r
          by_cases hr : r = r1
          · subst hr; simp [S1]
          · rcases hno r r1 hr with ⟨x, hx, hx1, hx0⟩
            have hxS1 : x ∈ S1 := Finset.mem_filter.mpr ⟨hx, hx1⟩
            have hnot : ¬ ∀ y ∈ S1, y r = true := fun hall => by
              have := hall x hxS1; rw [hx0] at this; simp at this
            simp [hr, hnot]
        rwa [heq] at hmem
      have hzero : (fun _ : Fin q => false) ∈ ℬ := by
        have h0 := hunit ⟨0, by omega⟩
        have h1 := hunit ⟨1, by omega⟩
        have ha := hinter _ h0 _ h1
        have heq : (fun r : Fin q => decide (r = ⟨0, by omega⟩) && decide (r = ⟨1, by omega⟩)) =
            (fun _ => false) := by
          funext r; by_cases hr0 : r = ⟨0, by omega⟩
          · subst hr0; simp
          · simp [hr0]
        rwa [heq] at ha
      have hall : ∀ y : Fin q → Bool, y ∈ ℬ := by
        intro y
        let T := (Finset.univ.filter fun r : Fin q => y r = true).image (fun r1 : Fin q => fun r : Fin q => decide (r = r1))
        rcases T.eq_empty_or_nonempty with hTe | hTne
        · have hy0 : y = fun _ => false := by
            funext r
            by_contra h
            have hyt : y r = true := by cases hy : y r <;> simp_all
            have : (fun r' : Fin q => decide (r' = r)) ∈ T :=
              Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt⟩, rfl⟩
            rw [hTe] at this; exact Finset.notMem_empty _ this
          rw [hy0]; exact hzero
        · have hsub : T ⊆ ℬ := by
            intro x hx; rcases Finset.mem_image.mp hx with ⟨r1, _, rfl⟩; exact hunit r1
          have hmem := hfold_or T hTne hsub
          have heq : (fun r => decide (∃ x ∈ T, x r = true)) = y := by
            funext r
            cases hy : y r
            · simp only [decide_eq_false_iff_not, not_exists, not_and]
              intro x hx
              rcases Finset.mem_image.mp hx with ⟨r1, hr1, rfl⟩
              have hr1t := (Finset.mem_filter.mp hr1).2
              have hne' : r ≠ r1 := fun h => by subst h; rw [hy] at hr1t; simp at hr1t
              simp [hne']
            · simp only [decide_eq_true_eq]
              exact ⟨fun r' => decide (r' = r),
                Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩, by simp⟩
          rwa [heq] at hmem
      have hfull : ℬ = Finset.univ := by ext y; simp [hall y]
      rw [hfull, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hlt
      omega
    rcases hex_forb with ⟨r0, r1, hrne, hforb⟩
    let Miss := Finset.univ.filter fun x : Fin q → Bool => x r1 = true ∧ x r0 = false
    have hdisj : Disjoint ℬ Miss := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hforb x hx1 (Finset.mem_filter.mp hx2).2
    have hMiss : Miss.card = 2 ^ (q - 2) := by
      let e : {i : Fin q // i ≠ r0 ∧ i ≠ r1} ≃ Fin (q - 2) := Fintype.equivFinOfCardEq (by
        have hr1e : r1 ∈ (Finset.univ : Finset (Fin q)).erase r0 := Finset.mem_erase.mpr ⟨hrne.symm, Finset.mem_univ _⟩
        have h1 : (((Finset.univ : Finset (Fin q)).erase r0).erase r1).card = q - 2 := by
          rw [Finset.card_erase_of_mem hr1e, Finset.card_erase_of_mem (Finset.mem_univ r0),
            Finset.card_univ, Fintype.card_fin]; omega
        rw [← h1, ← Fintype.card_coe]
        exact Fintype.card_congr
          ⟨fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ _⟩⟩⟩,
           fun x => ⟨x.1, (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1, (Finset.mem_erase.mp x.2).1⟩,
           fun _ => rfl, fun _ => rfl⟩)
      have hbij : Miss.card = (Finset.univ : Finset (Fin (q - 2) → Bool)).card := by
        refine Finset.card_bij (fun x _ => fun j => x (e.symm j).1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x1 h1 x2 h2 heq
          rcases (Finset.mem_filter.mp h1).2 with ⟨a1, a0⟩
          rcases (Finset.mem_filter.mp h2).2 with ⟨b1, b0⟩
          funext i
          by_cases hi0 : i = r0
          · subst hi0; exact a0.trans b0.symm
          · by_cases hi1 : i = r1
            · subst hi1; exact a1.trans b1.symm
            · have := congrFun heq (e ⟨i, hi0, hi1⟩)
              simpa using this
        · intro y _
          refine ⟨fun i => if hi0 : i = r0 then false else if hi1 : i = r1 then true else y (e ⟨i, hi0, hi1⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hrne.symm], by simp⟩,
            funext fun j => by simp [(e.symm j).2.1, (e.symm j).2.2]⟩
      rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hle : (ℬ ∪ Miss).card ≤ 2 ^ q := by
      have := Finset.card_le_card (Finset.subset_univ (ℬ ∪ Miss))
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
    rw [Finset.card_union_of_disjoint hdisj, hMiss] at hle
    have hp : 2 ^ q = 4 * 2 ^ (q - 2) := by
      have hq2 : q = (q - 2) + 2 := by omega
      conv_lhs => rw [hq2, pow_add]
      ring
    omega

private lemma rademacher_moments (q : ℕ) :
    let X : (Fin q → Bool) → ℚ := fun z => ∑ r : Fin q, if z r = true then (1 : ℚ) else -1
    (∑ z : Fin q → Bool, X z = 0) ∧
    (∑ z : Fin q → Bool, (X z) ^ 2 = (q : ℚ) * (2 : ℚ) ^ q) ∧
    (∑ z : Fin q → Bool, (X z) ^ 3 = 0) ∧
    (∑ z : Fin q → Bool, (X z) ^ 4 = (3 * (q : ℚ) ^ 2 - 2 * (q : ℚ)) * (2 : ℚ) ^ q) := by
  induction q with
  | zero =>
    simp
  | succ q ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    let Xn : (Fin (q + 1) → Bool) → ℚ := fun z => ∑ r : Fin (q + 1), if z r = true then (1 : ℚ) else -1
    let X : (Fin q → Bool) → ℚ := fun z => ∑ r : Fin q, if z r = true then (1 : ℚ) else -1
    have hsplit : ∀ f : ℚ → ℚ,
        ∑ z : Fin (q + 1) → Bool, f (Xn z) =
        ∑ w : Fin q → Bool, (f (X w + 1) + f (X w - 1)) := by
      intro f
      let e : (Fin (q + 1) → Bool) ≃ Bool × (Fin q → Bool) :=
        { toFun := fun z => (z 0, fun i => z i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun z => by funext i; refine Fin.cases (by simp) (fun j => by simp) i
          right_inv := fun ⟨b, w⟩ => by
            apply Prod.ext
            · simp
            · funext j; simp }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have ht : Xn (e.symm (true, w)) = X w + 1 := by
        dsimp only [Xn, X, e, Equiv.coe_fn_symm_mk]
        rw [Fin.sum_univ_succ]; simp [add_comm]
      have hf : Xn (e.symm (false, w)) = X w - 1 := by
        dsimp only [Xn, X, e, Equiv.coe_fn_symm_mk]
        rw [Fin.sum_univ_succ]; simp; ring
      rw [ht, hf]
    have hcard : ∑ _w : Fin q → Bool, (1 : ℚ) = (2 : ℚ) ^ q := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · change ∑ z : Fin (q + 1) → Bool, id (Xn z) = 0
      rw [hsplit id]
      simp only [id_eq]
      have ha : ∀ w : Fin q → Bool, (X w + 1) + (X w - 1) = 2 * X w := fun _ => by ring
      rw [Finset.sum_congr rfl fun w _ => ha w, ← Finset.mul_sum, h1, mul_zero]
    · rw [hsplit (fun t => t ^ 2)]
      have ha : ∀ w : Fin q → Bool, (X w + 1) ^ 2 + (X w - 1) ^ 2 = 2 * (X w) ^ 2 + 2 * 1 := fun _ => by ring
      rw [Finset.sum_congr rfl fun w _ => ha w, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, hcard]
      push_cast; ring
    · rw [hsplit (fun t => t ^ 3)]
      have ha : ∀ w : Fin q → Bool, (X w + 1) ^ 3 + (X w - 1) ^ 3 = 2 * (X w) ^ 3 + 6 * X w := fun _ => by ring
      rw [Finset.sum_congr rfl fun w _ => ha w, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3, h1]
      ring
    · rw [hsplit (fun t => t ^ 4)]
      have ha : ∀ w : Fin q → Bool, (X w + 1) ^ 4 + (X w - 1) ^ 4 =
          2 * (X w) ^ 4 + 12 * (X w) ^ 2 + 2 * 1 := fun _ => by ring
      rw [Finset.sum_congr rfl fun w _ => ha w, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h4, h2, hcard]
      push_cast; ring

private lemma rademacher_phi_bound (q : ℕ) (hq : 2 ≤ q) (Δ : ℚ) :
    let X : (Fin q → Bool) → ℚ := fun z => ∑ r : Fin q, if z r = true then (1 : ℚ) else -1
    ∑ z : Fin q → Bool, max (0 : ℚ) (1 - (X z + Δ) ^ 2 / (8 * (q : ℚ))) ≤
      (227 : ℚ) / 256 * (2 : ℚ) ^ q := by
  intro X
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  rcases rademacher_moments q with ⟨h1, h2, h3, h4⟩
  have hcard : ∑ _z : Fin q → Bool, (1 : ℚ) = (2 : ℚ) ^ q := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_cast
  by_cases hΔ : Δ ^ 2 ≤ 25 * (q : ℚ)
  · have hpt : ∀ z : Fin q → Bool,
        max (0 : ℚ) (1 - (X z + Δ) ^ 2 / (8 * (q : ℚ))) ≤
          1 - (X z + Δ) ^ 2 / (8 * (q : ℚ)) + ((X z + Δ) ^ 2 / (8 * (q : ℚ))) ^ 2 / 4 := by
      intro z
      let y := (X z + Δ) ^ 2 / (8 * (q : ℚ))
      change max 0 (1 - y) ≤ 1 - y + y ^ 2 / 4
      apply max_le
      · nlinarith [sq_nonneg (1 - y / 2)]
      · nlinarith [sq_nonneg y]
    have hsum1 : ∑ z : Fin q → Bool, (X z + Δ) ^ 2 = ((q : ℚ) + Δ ^ 2) * (2 : ℚ) ^ q := by
      have ha : ∀ z : Fin q → Bool, (X z + Δ) ^ 2 = (X z) ^ 2 + 2 * Δ * X z + Δ ^ 2 * 1 := fun _ => by ring
      rw [Finset.sum_congr rfl fun z _ => ha z, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, h2, h1, hcard]
      ring
    have hsum2 : ∑ z : Fin q → Bool, (X z + Δ) ^ 4 =
        (3 * (q : ℚ) ^ 2 - 2 * (q : ℚ) + 6 * (q : ℚ) * Δ ^ 2 + Δ ^ 4) * (2 : ℚ) ^ q := by
      have ha : ∀ z : Fin q → Bool, (X z + Δ) ^ 4 =
          (X z) ^ 4 + 4 * Δ * (X z) ^ 3 + 6 * Δ ^ 2 * (X z) ^ 2 + 4 * Δ ^ 3 * X z + Δ ^ 4 * 1 := fun _ => by ring
      rw [Finset.sum_congr rfl fun z _ => ha z,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h4, h3, h2, h1, hcard]
      ring
    have hle := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    have hrhs : ∑ z : Fin q → Bool,
          (1 - (X z + Δ) ^ 2 / (8 * (q : ℚ)) + ((X z + Δ) ^ 2 / (8 * (q : ℚ))) ^ 2 / 4) =
        (1 - ((q : ℚ) + Δ ^ 2) / (8 * (q : ℚ)) +
          (3 * (q : ℚ) ^ 2 - 2 * (q : ℚ) + 6 * (q : ℚ) * Δ ^ 2 + Δ ^ 4) / (256 * (q : ℚ) ^ 2)) * (2 : ℚ) ^ q := by
      have ha : ∀ z : Fin q → Bool,
          1 - (X z + Δ) ^ 2 / (8 * (q : ℚ)) + ((X z + Δ) ^ 2 / (8 * (q : ℚ))) ^ 2 / 4 =
          1 - (1 / (8 * (q : ℚ))) * (X z + Δ) ^ 2 + (1 / (256 * (q : ℚ) ^ 2)) * (X z + Δ) ^ 4 := fun z => by
        field_simp
        ring
      rw [Finset.sum_congr rfl fun z _ => ha z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hcard, hsum1, hsum2]
      field_simp
    rw [hrhs] at hle
    have hcoef : 1 - ((q : ℚ) + Δ ^ 2) / (8 * (q : ℚ)) +
        (3 * (q : ℚ) ^ 2 - 2 * (q : ℚ) + 6 * (q : ℚ) * Δ ^ 2 + Δ ^ 4) / (256 * (q : ℚ) ^ 2) ≤ (227 : ℚ) / 256 := by
      have hden : (0 : ℚ) < 256 * (q : ℚ) ^ 2 := by positivity
      rw [← sub_nonneg]
      have heq : (227 : ℚ) / 256 -
          (1 - ((q : ℚ) + Δ ^ 2) / (8 * (q : ℚ)) +
            (3 * (q : ℚ) ^ 2 - 2 * (q : ℚ) + 6 * (q : ℚ) * Δ ^ 2 + Δ ^ 4) / (256 * (q : ℚ) ^ 2)) =
          (2 * (q : ℚ) + Δ ^ 2 * (26 * (q : ℚ) - Δ ^ 2)) / (256 * (q : ℚ) ^ 2) := by
        field_simp; ring
      rw [heq]
      apply div_nonneg _ (le_of_lt hden)
      nlinarith [sq_nonneg Δ]
    have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ q := by positivity
    exact le_trans hle (mul_le_mul_of_nonneg_right hcoef hpow_nn)
  · push Not at hΔ
    have hpt : ∀ z : Fin q → Bool,
        max (0 : ℚ) (1 - (X z + Δ) ^ 2 / (8 * (q : ℚ))) ≤ (X z) ^ 2 / (4 * (q : ℚ)) := by
      intro z
      by_cases hy : (X z + Δ) ^ 2 < 8 * (q : ℚ)
      · have htri : Δ ^ 2 ≤ (5 / 3 : ℚ) * (X z + Δ) ^ 2 + (5 / 2 : ℚ) * (X z) ^ 2 := by
          nlinarith [sq_nonneg (2 * (X z + Δ) + 3 * X z)]
        have hX2 : 4 * (q : ℚ) ≤ (X z) ^ 2 := by nlinarith
        have h1le : (1 : ℚ) ≤ (X z) ^ 2 / (4 * (q : ℚ)) := by
          rw [le_div_iff₀ (by positivity : (0 : ℚ) < 4 * (q : ℚ))]; linarith
        apply max_le
        · positivity
        · have hnn : (0 : ℚ) ≤ (X z + Δ) ^ 2 / (8 * (q : ℚ)) := by positivity
          linarith
      · push Not at hy
        have hle0 : 1 - (X z + Δ) ^ 2 / (8 * (q : ℚ)) ≤ 0 := by
          rw [sub_nonpos, le_div_iff₀ (by positivity : (0 : ℚ) < 8 * (q : ℚ))]; linarith
        rw [max_eq_left hle0]
        positivity
    have hle := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hpt z
    have hrhs : ∑ z : Fin q → Bool, (X z) ^ 2 / (4 * (q : ℚ)) = (1 / 4 : ℚ) * (2 : ℚ) ^ q := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [h2]
      field_simp
    rw [hrhs] at hle
    have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ q := by positivity
    exact le_trans hle (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn)

private lemma fiber_phi_bound {q : ℕ} (hq : 2 ≤ q) (M : Fin (2 * q) → Fin (2 * q) → Bool)
    (ℱ : Finset (Equiv.Perm (Fin (2 * q)))) (μ : ℚ)
    (hlat : ∀ σ1 ∈ ℱ, ∀ σ2 ∈ ℱ,
      (∃ σa ∈ ℱ, ∀ i j, (σa i = j ↔ if M i j = true then σ1 i = j ∧ σ2 i = j else σ1 i = j ∨ σ2 i = j)) ∧
      (∃ σb ∈ ℱ, ∀ i j, (σb i = j ↔ if M i j = true then σ1 i = j ∨ σ2 i = j else σ1 i = j ∧ σ2 i = j))) :
    let n := 2 * q
    let W : Equiv.Perm (Fin n) → ℚ := fun σ => ∑ i : Fin n, if M i (σ i) = true then (1 : ℚ) else 0
    ∑ σ ∈ ℱ, max (0 : ℚ) (1 - (W σ - μ) ^ 2 / (8 * (q : ℚ))) ≤ (227 : ℚ) / 256 * (2 : ℚ) ^ q := by
  intro n W
  let V := Fin n
  let φ : Equiv.Perm V → ℚ := fun σ => max (0 : ℚ) (1 - (W σ - μ) ^ 2 / (8 * (q : ℚ)))
  have hφ_le1 : ∀ σ, φ σ ≤ 1 := fun σ => by
    dsimp only [φ]
    apply max_le (by norm_num)
    have hnn : (0 : ℚ) ≤ (W σ - μ) ^ 2 / (8 * (q : ℚ)) := by positivity
    linarith
  have hpow_nn : (0 : ℚ) ≤ (2 : ℚ) ^ q := by positivity
  by_cases hemp : ℱ = ∅
  · subst hemp; simp only [Finset.sum_empty]; positivity
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨σ0, hσ0⟩
    have hrow_sep : ∀ σ1 ∈ ℱ, ∀ σ2 ∈ ℱ, ∀ i : V, σ1 i ≠ σ2 i → M i (σ1 i) ≠ M i (σ2 i) := by
      intro σ1 h1 σ2 h2 i hne hMeq
      rcases hlat σ1 h1 σ2 h2 with ⟨⟨σa, _, hσa⟩, ⟨σb, _, hσb⟩⟩
      cases hM : M i (σ1 i)
      · have hM2 : M i (σ2 i) = false := hMeq.symm.trans hM
        have ha1 : σa i = σ1 i := (hσa i (σ1 i)).mpr (by simp [hM])
        have ha2 : σa i = σ2 i := (hσa i (σ2 i)).mpr (by simp [hM2])
        exact hne (ha1.symm.trans ha2)
      · have hM2 : M i (σ2 i) = true := hMeq.symm.trans hM
        have hb1 : σb i = σ1 i := (hσb i (σ1 i)).mpr (by simp [hM])
        have hb2 : σb i = σ2 i := (hσb i (σ2 i)).mpr (by simp [hM2])
        exact hne (hb1.symm.trans hb2)
    have hcol_sep : ∀ σ1 ∈ ℱ, ∀ σ2 ∈ ℱ, ∀ j : V, σ1.symm j ≠ σ2.symm j →
        M (σ1.symm j) j ≠ M (σ2.symm j) j := by
      intro σ1 h1 σ2 h2 j hne hMeq
      rcases hlat σ1 h1 σ2 h2 with ⟨⟨σa, _, hσa⟩, ⟨σb, _, hσb⟩⟩
      let i1 := σ1.symm j
      let i2 := σ2.symm j
      have h1j : σ1 i1 = j := Equiv.apply_symm_apply σ1 j
      have h2j : σ2 i2 = j := Equiv.apply_symm_apply σ2 j
      cases hM : M i1 j
      · have hM2 : M i2 j = false := hMeq.symm.trans hM
        have ha1 : σa i1 = j := (hσa i1 j).mpr (by simp [hM, h1j])
        have ha2 : σa i2 = j := (hσa i2 j).mpr (by simp [hM2, h2j])
        exact hne (σa.injective (ha1.trans ha2.symm))
      · have hM2 : M i2 j = true := hMeq.symm.trans hM
        have hb1 : σb i1 = j := (hσb i1 j).mpr (by simp [hM, h1j])
        have hb2 : σb i2 = j := (hσb i2 j).mpr (by simp [hM2, h2j])
        exact hne (σb.injective (hb1.trans hb2.symm))
    let U : Finset V := Finset.univ.filter fun i : V => ∃ σ1 ∈ ℱ, ∃ σ2 ∈ ℱ, σ1 i ≠ σ2 i
    have hU_has : ∀ i ∈ U, (∃ σ ∈ ℱ, M i (σ i) = true) ∧ (∃ σ ∈ ℱ, M i (σ i) = false) := by
      intro i hi
      rcases (Finset.mem_filter.mp hi).2 with ⟨σ1, h1, σ2, h2, hne⟩
      have hsep := hrow_sep σ1 h1 σ2 h2 i hne
      cases hm1 : M i (σ1 i) <;> cases hm2 : M i (σ2 i)
      · exact False.elim (hsep (hm1.trans hm2.symm))
      · exact ⟨⟨σ2, h2, hm2⟩, ⟨σ1, h1, hm1⟩⟩
      · exact ⟨⟨σ1, h1, hm1⟩, ⟨σ2, h2, hm2⟩⟩
      · exact False.elim (hsep (hm1.trans hm2.symm))
    have hnotU_const : ∀ i : V, i ∉ U → ∀ σ ∈ ℱ, σ i = σ0 i := by
      intro i hi σ hσ
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ, hσ, σ0, hσ0, hne⟩)
    let Usub := {i : V // i ∈ U}
    let fp : Usub → V := fun i => (Classical.choose (hU_has i.1 i.2).1) i.1
    let fm : Usub → V := fun i => (Classical.choose (hU_has i.1 i.2).2) i.1
    have hfp_spec : ∀ i : Usub, (∃ σ ∈ ℱ, σ i.1 = fp i) ∧ M i.1 (fp i) = true := fun i =>
      let h := Classical.choose_spec (hU_has i.1 i.2).1
      ⟨⟨Classical.choose (hU_has i.1 i.2).1, h.1, rfl⟩, h.2⟩
    have hfm_spec : ∀ i : Usub, (∃ σ ∈ ℱ, σ i.1 = fm i) ∧ M i.1 (fm i) = false := fun i =>
      let h := Classical.choose_spec (hU_has i.1 i.2).2
      ⟨⟨Classical.choose (hU_has i.1 i.2).2, h.1, rfl⟩, h.2⟩
    have hfp_uniq : ∀ i : Usub, ∀ σ ∈ ℱ, M i.1 (σ i.1) = true → σ i.1 = fp i := by
      intro i σ hσ hMt
      rcases (hfp_spec i).1 with ⟨σ1, h1, he1⟩
      by_contra hne
      have := hrow_sep σ hσ σ1 h1 i.1 (by rwa [he1])
      rw [hMt, he1, (hfp_spec i).2] at this
      exact this rfl
    have hfm_uniq : ∀ i : Usub, ∀ σ ∈ ℱ, M i.1 (σ i.1) = false → σ i.1 = fm i := by
      intro i σ hσ hMf
      rcases (hfm_spec i).1 with ⟨σ1, h1, he1⟩
      by_contra hne
      have := hrow_sep σ hσ σ1 h1 i.1 (by rwa [he1])
      rw [hMf, he1, (hfm_spec i).2] at this
      exact this rfl
    have hval_dich : ∀ i : Usub, ∀ σ ∈ ℱ, σ i.1 = fp i ∨ σ i.1 = fm i := by
      intro i σ hσ
      cases hM : M i.1 (σ i.1)
      · exact Or.inr (hfm_uniq i σ hσ hM)
      · exact Or.inl (hfp_uniq i σ hσ hM)
    have hfp_ne_fm : ∀ i : Usub, fp i ≠ fm i := by
      intro i heq
      have h1 := (hfp_spec i).2
      have h2 := (hfm_spec i).2
      rw [heq] at h1; rw [h1] at h2; simp at h2
    have hfp_inj : Function.Injective fp := by
      intro i1 i2 heq
      by_contra hne
      rcases (hfp_spec i1).1 with ⟨σ1, h1, he1⟩
      rcases (hfp_spec i2).1 with ⟨σ2, h2, he2⟩
      have hsym1 : σ1.symm (fp i1) = i1.1 := by rw [← he1, Equiv.symm_apply_apply]
      have hsym2 : σ2.symm (fp i1) = i2.1 := by rw [heq, ← he2, Equiv.symm_apply_apply]
      have hsep := hcol_sep σ1 h1 σ2 h2 (fp i1) (by rw [hsym1, hsym2]; exact fun h => hne (Subtype.ext h))
      rw [hsym1, hsym2, (hfp_spec i1).2, heq, (hfp_spec i2).2] at hsep
      exact hsep rfl
    have hfm_inj : Function.Injective fm := by
      intro i1 i2 heq
      by_contra hne
      rcases (hfm_spec i1).1 with ⟨σ1, h1, he1⟩
      rcases (hfm_spec i2).1 with ⟨σ2, h2, he2⟩
      have hsym1 : σ1.symm (fm i1) = i1.1 := by rw [← he1, Equiv.symm_apply_apply]
      have hsym2 : σ2.symm (fm i1) = i2.1 := by rw [heq, ← he2, Equiv.symm_apply_apply]
      have hsep := hcol_sep σ1 h1 σ2 h2 (fm i1) (by rw [hsym1, hsym2]; exact fun h => hne (Subtype.ext h))
      rw [hsym1, hsym2, (hfm_spec i1).2, heq, (hfm_spec i2).2] at hsep
      exact hsep rfl
    have hfp_img_eq_fm_img : Finset.univ.image fp = Finset.univ.image fm := by
      have hsub1 : ∀ i : Usub, fp i ∈ Finset.univ.image fm := by
        intro i
        rcases (hfp_spec i).1 with ⟨σp, hp, hpe⟩
        rcases (hfm_spec i).1 with ⟨σm, hm, hme⟩
        let i' := σm.symm (fp i)
        have hi'ne : i' ≠ i.1 := by
          intro h
          have : fp i = fm i := by rw [← Equiv.apply_symm_apply σm (fp i), ← hme]; exact congrArg σm h
          exact hfp_ne_fm i this
        have hi'U : i' ∈ U := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, σm, hm, σp, hp, ?_⟩
          intro h
          have h1 : σm i' = fp i := Equiv.apply_symm_apply σm (fp i)
          rw [h, ← hpe] at h1
          exact hi'ne (σp.injective h1)
        have hM' : M i' (fp i) = false := by
          have hsym1 : σp.symm (fp i) = i.1 := by rw [← hpe, Equiv.symm_apply_apply]
          have hsep := hcol_sep σp hp σm hm (fp i) (by rw [hsym1]; exact hi'ne.symm)
          rw [hsym1, (hfp_spec i).2] at hsep
          cases hm' : M i' (fp i)
          · rfl
          · exact False.elim (hsep hm'.symm)
        have hfm_i' : fm ⟨i', hi'U⟩ = fp i := by
          have h1 : σm i' = fp i := Equiv.apply_symm_apply σm (fp i)
          exact (hfm_uniq ⟨i', hi'U⟩ σm hm (by rwa [h1])).symm.trans h1
        exact Finset.mem_image.mpr ⟨⟨i', hi'U⟩, Finset.mem_univ _, hfm_i'⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro y hy; rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hsub1 i
      · rw [Finset.card_image_of_injective _ hfp_inj, Finset.card_image_of_injective _ hfm_inj]
    have htau_ex : ∀ i : Usub, ∃! i' : Usub, fm i' = fp i := by
      intro i
      have hmem : fp i ∈ Finset.univ.image fm := by rw [← hfp_img_eq_fm_img]; exact Finset.mem_image_of_mem fp (Finset.mem_univ i)
      rcases Finset.mem_image.mp hmem with ⟨i', _, hi'⟩
      exact ⟨i', hi', fun j hj => hfm_inj (hj.trans hi'.symm)⟩
    have htau_inv_ex : ∀ i' : Usub, ∃! i : Usub, fp i = fm i' := by
      intro i'
      have hmem : fm i' ∈ Finset.univ.image fp := by rw [hfp_img_eq_fm_img]; exact Finset.mem_image_of_mem fm (Finset.mem_univ i')
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact ⟨i, hi, fun j hj => hfp_inj (hj.trans hi.symm)⟩
    let τ : Equiv.Perm Usub :=
      { toFun := fun i => Classical.choose (htau_ex i)
        invFun := fun i' => Classical.choose (htau_inv_ex i')
        left_inv := fun i => by
          have h1 : fm (Classical.choose (htau_ex i)) = fp i := (Classical.choose_spec (htau_ex i)).1
          have h2 : fp (Classical.choose (htau_inv_ex (Classical.choose (htau_ex i)))) =
              fm (Classical.choose (htau_ex i)) := (Classical.choose_spec (htau_inv_ex _)).1
          exact hfp_inj (h2.trans h1)
        right_inv := fun i' => by
          have h1 : fp (Classical.choose (htau_inv_ex i')) = fm i' := (Classical.choose_spec (htau_inv_ex i')).1
          have h2 : fm (Classical.choose (htau_ex (Classical.choose (htau_inv_ex i')))) =
              fp (Classical.choose (htau_inv_ex i')) := (Classical.choose_spec (htau_ex _)).1
          exact hfm_inj (h2.trans h1) }
    have htau_eq : ∀ i : Usub, fm (τ i) = fp i := fun i => (Classical.choose_spec (htau_ex i)).1
    have htau_der : ∀ i : Usub, τ i ≠ i := fun i h => hfp_ne_fm i ((htau_eq i).symm.trans (congrArg fm h))
    have htau_pow_ret : ∀ i : Usub, ∃ d : ℕ, 1 ≤ d ∧ (τ ^ d) i = i := by
      intro i
      let f : Fin (Fintype.card Usub + 1) → Usub := fun m => (τ ^ m.val) i
      have hnotinj : ¬ Function.Injective f := fun hinj => by
        have hle := Fintype.card_le_of_injective f hinj
        simp at hle
      unfold Function.Injective at hnotinj
      push Not at hnotinj
      rcases hnotinj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · refine ⟨b.val - a.val, by omega, ?_⟩
        have h1 : (τ ^ a.val) ((τ ^ (b.val - a.val)) i) = (τ ^ a.val) i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
          exact hab.symm
        exact (τ ^ a.val).injective h1
      · refine ⟨a.val - b.val, by omega, ?_⟩
        have h1 : (τ ^ b.val) ((τ ^ (a.val - b.val)) i) = (τ ^ b.val) i := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' (le_of_lt hgt)]
          exact hab
        exact (τ ^ b.val).injective h1
    classical
    let orb : Usub → Finset Usub := fun i => Finset.univ.filter fun j : Usub => ∃ m : ℕ, (τ ^ m) i = j
    have horb_self : ∀ i : Usub, i ∈ orb i := fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, rfl⟩
    have horb_symm : ∀ i j : Usub, j ∈ orb i → i ∈ orb j := by
      intro i j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨m, hm⟩
      rcases htau_pow_ret i with ⟨d, hd1, hd⟩
      have hret : ∀ c : ℕ, (τ ^ (c * d)) i = i := by
        intro c; induction c with
        | zero => simp
        | succ c ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.mul_apply, hd, ih]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (m + 1) * d - m, ?_⟩
      have hge : m ≤ (m + 1) * d := by nlinarith
      rw [← hm, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hge, hret (m + 1)]
    have horb_trans : ∀ i j l : Usub, j ∈ orb i → l ∈ orb j → l ∈ orb i := by
      intro i j l hj hl
      rcases (Finset.mem_filter.mp hj).2 with ⟨m1, h1⟩
      rcases (Finset.mem_filter.mp hl).2 with ⟨m2, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, m2 + m1, ?_⟩
      rw [pow_add, Equiv.Perm.mul_apply, h1, h2]
    have horb_ge2 : ∀ i : Usub, 2 ≤ (orb i).card := by
      intro i
      have hsub : ({i, τ i} : Finset Usub) ⊆ orb i := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · rw [hx]; exact horb_self i
        · rw [hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, by simp⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair (htau_der i).symm] at hle
    let Orbs : Finset (Finset Usub) := Finset.univ.image orb
    have hOrbs_disj : ∀ O1 ∈ Orbs, ∀ O2 ∈ Orbs, O1 ≠ O2 → Disjoint O1 O2 := by
      intro O1 h1 O2 h2 hne
      rcases Finset.mem_image.mp h1 with ⟨i1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨i2, _, rfl⟩
      rw [Finset.disjoint_left]; intro x hx1 hx2
      apply hne; ext y
      constructor
      · intro hy; exact horb_trans i2 x y hx2 (horb_trans x i1 y (horb_symm i1 x hx1) hy)
      · intro hy; exact horb_trans i1 x y hx1 (horb_trans x i2 y (horb_symm i2 x hx2) hy)
    have hOrbs_union : Orbs.biUnion id = Finset.univ := by
      ext i; simp only [Orbs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
      exact ⟨orb i, ⟨i, rfl⟩, horb_self i⟩
    have hOrbs_sum : ∑ O ∈ Orbs, O.card = U.card := by
      have h1 := congrArg Finset.card hOrbs_union
      rw [Finset.card_biUnion (t := id) (fun O1 h1' O2 h2' hne => hOrbs_disj O1 h1' O2 h2' hne),
        Finset.card_univ, Fintype.card_coe] at h1
      simpa only [id_eq] using h1
    have hOrbs_ge2 : ∀ O ∈ Orbs, 2 ≤ O.card := by
      intro O hO; rcases Finset.mem_image.mp hO with ⟨i, _, rfl⟩; exact horb_ge2 i
    have hk_le_q : Orbs.card ≤ q := by
      have h1 : 2 * Orbs.card ≤ ∑ O ∈ Orbs, O.card := by
        have hle := Finset.sum_le_sum (s := Orbs) fun O hO => hOrbs_ge2 O hO
        simp only [Finset.sum_const, smul_eq_mul, mul_comm] at hle; exact hle
      have h2 : U.card ≤ 2 * q := by
        have := Finset.card_le_card (Finset.subset_univ U); simpa [V, n, Fintype.card_fin] using this
      omega
    have hσ_const_orb : ∀ σ ∈ ℱ, ∀ i j : Usub, j ∈ orb i → (σ i.1 = fp i ↔ σ j.1 = fp j) := by
      intro σ hσ i j hj
      have hstep : ∀ x : Usub, σ x.1 = fp x → σ (τ x).1 = fp (τ x) := by
        intro x hx
        rcases hval_dich (τ x) σ hσ with hp | hm
        · exact hp
        · rw [htau_eq x] at hm
          exact False.elim (htau_der x (Subtype.ext (σ.injective (hm.trans hx.symm))))
      have hiter : ∀ (m : ℕ) (x : Usub), σ x.1 = fp x → σ ((τ ^ m) x).1 = fp ((τ ^ m) x) := by
        intro m; induction m with
        | zero => intro x hx; exact hx
        | succ m ih =>
          intro x hx
          have h1 : (τ ^ (m + 1)) x = τ ((τ ^ m) x) := by rw [pow_succ', Equiv.Perm.mul_apply]
          rw [h1]; exact hstep _ (ih x hx)
      constructor
      · intro hi
        rcases (Finset.mem_filter.mp hj).2 with ⟨m, rfl⟩
        exact hiter m i hi
      · intro hj'
        rcases (Finset.mem_filter.mp (horb_symm i j hj)).2 with ⟨m, rfl⟩
        exact hiter m j hj'
    let k := Orbs.card
    let eO : Fin k ≃ {O : Finset Usub // O ∈ Orbs} := (Fintype.equivFinOfCardEq (Fintype.card_coe Orbs)).symm
    let rep : Fin k → Usub := fun r =>
      Classical.choose (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (hOrbs_ge2 (eO r).1 (eO r).2)))
    have hrep_mem : ∀ r : Fin k, rep r ∈ (eO r).1 := fun r =>
      Classical.choose_spec (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (hOrbs_ge2 (eO r).1 (eO r).2)))
    let b : Equiv.Perm V → (Fin k → Bool) := fun σ r => decide (σ (rep r).1 = fp (rep r))
    have hb_inj : Set.InjOn b (ℱ : Set (Equiv.Perm V)) := by
      intro σ1 h1 σ2 h2 heq
      apply Equiv.ext; intro i
      by_cases hi : i ∈ U
      · let iu : Usub := ⟨i, hi⟩
        have hmem : iu ∈ Orbs.biUnion id := by rw [hOrbs_union]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hmem with ⟨O, hO, hiuO⟩
        let r := eO.symm ⟨O, hO⟩
        have hOr : (eO r).1 = O := by simp [r]
        have hsame : iu ∈ orb (rep r) := by
          rcases Finset.mem_image.mp hO with ⟨i0, _, rfl⟩
          have h1' : rep r ∈ orb i0 := by rw [← hOr]; exact hrep_mem r
          exact horb_trans (rep r) i0 iu (horb_symm i0 (rep r) h1') hiuO
        have hbr : b σ1 r = b σ2 r := congrFun heq r
        have hiff1 := hσ_const_orb σ1 h1 (rep r) iu hsame
        have hiff2 := hσ_const_orb σ2 h2 (rep r) iu hsame
        by_cases hp1 : σ1 i = fp iu
        · have h1t : b σ1 r = true := by dsimp only [b]; simp [hiff1.mpr hp1]
          rw [h1t] at hbr
          have h2t : σ2 (rep r).1 = fp (rep r) := by dsimp only [b] at hbr; simpa using hbr.symm
          exact hp1.trans (hiff2.mp h2t).symm
        · have hm1 : σ1 i = fm iu := (hval_dich iu σ1 h1).resolve_left hp1
          have h1f : b σ1 r = false := by
            dsimp only [b]; simp only [decide_eq_false_iff_not]; exact fun h => hp1 (hiff1.mp h)
          rw [h1f] at hbr
          have h2f : σ2 (rep r).1 ≠ fp (rep r) := by dsimp only [b] at hbr; simpa using hbr.symm
          have hm2 : σ2 i = fm iu := (hval_dich iu σ2 h2).resolve_left (fun h => h2f (hiff2.mpr h))
          exact hm1.trans hm2.symm
      · exact (hnotU_const i hi σ1 h1).trans (hnotU_const i hi σ2 h2).symm
    have hℱ_le : ℱ.card ≤ 2 ^ k := by
      have h1 := Finset.card_le_card_of_injOn b (fun _ _ => Finset.mem_univ _) hb_inj
      simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h1
    by_cases hfull : ℱ.card = 2 ^ q
    · have hk_eq : k = q := by
        by_contra hne
        have hlt : k < q := by omega
        have hp : 2 ^ k < 2 ^ q := Nat.pow_lt_pow_right (by omega) hlt
        omega
      have hU_full : U = Finset.univ := by
        have h1 : 2 * Orbs.card ≤ ∑ O ∈ Orbs, O.card := by
          have hle := Finset.sum_le_sum (s := Orbs) fun O hO => hOrbs_ge2 O hO
          simp only [Finset.sum_const, smul_eq_mul, mul_comm] at hle; exact hle
        have h2 : U.card ≤ 2 * q := by
          have := Finset.card_le_card (Finset.subset_univ U); simpa [V, n, Fintype.card_fin] using this
        have hUc : U.card = (Finset.univ : Finset V).card := by
          simp only [Finset.card_univ, V, Fintype.card_fin, n]; omega
        exact Finset.eq_univ_of_card U hUc
      have hO_two : ∀ O ∈ Orbs, O.card = 2 := by
        intro O hO
        have hge2 := hOrbs_ge2 O hO
        have hrest : 2 * (Orbs.card - 1) ≤ ∑ O' ∈ Orbs.erase O, O'.card := by
          have hle := Finset.sum_le_sum (s := Orbs.erase O) fun O' hO' => hOrbs_ge2 O' (Finset.mem_erase.mp hO').2
          simp only [Finset.sum_const, Finset.card_erase_of_mem hO, smul_eq_mul, mul_comm] at hle; exact hle
        have hadd := Finset.add_sum_erase Orbs Finset.card hO
        have hUc : U.card = 2 * q := by rw [hU_full, Finset.card_univ, Fintype.card_fin]
        omega
      let bq : Equiv.Perm V → (Fin q → Bool) := fun σ r => b σ ((finCongr hk_eq).symm r)
      have hbq_inj : Set.InjOn bq (ℱ : Set (Equiv.Perm V)) := by
        intro σ1 h1 σ2 h2 heq
        apply hb_inj h1 h2
        funext r
        have := congrFun heq (finCongr hk_eq r)
        simpa [bq] using this
      have him_full : ℱ.image bq = Finset.univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn hbq_inj, hfull, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hW_eq : ∀ σ ∈ ℱ, W σ - (q : ℚ) = ∑ r : Fin q, if bq σ r = true then (1 : ℚ) else -1 := by
        intro σ hσ
        have hW1 : W σ = ∑ i : Usub, if M i.1 (σ i.1) = true then (1 : ℚ) else 0 := by
          dsimp only [W]
          symm
          refine Finset.sum_bij (fun (i : Usub) _ => i.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i1 _ i2 _ h; exact Subtype.ext h
          · intro i _; exact ⟨⟨i, by rw [hU_full]; exact Finset.mem_univ i⟩, Finset.mem_univ _, rfl⟩
          · intro _ _; rfl
        rw [hW1, ← hOrbs_union, Finset.sum_biUnion (t := id) (fun O1 h1 O2 h2 hne => hOrbs_disj O1 h1 O2 h2 hne)]
        have hsum_O : ∑ O ∈ Orbs, ∑ i ∈ O, (if M i.1 (σ i.1) = true then (1 : ℚ) else 0) =
            ∑ r : Fin k, if b σ r = true then (2 : ℚ) else 0 := by
          have h1 : ∑ O ∈ Orbs, ∑ i ∈ O, (if M i.1 (σ i.1) = true then (1 : ℚ) else 0) =
              ∑ r : Fin k, ∑ i ∈ (eO r).1, (if M i.1 (σ i.1) = true then (1 : ℚ) else 0) := by
            symm
            refine Finset.sum_bij (fun r _ => (eO r).1) ?_ ?_ ?_ ?_
            · intro r _; exact (eO r).2
            · intro r1 _ r2 _ h; exact eO.injective (Subtype.ext h)
            · intro O hO; exact ⟨eO.symm ⟨O, hO⟩, Finset.mem_univ _, by simp⟩
            · intro _ _; rfl
          rw [h1]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hconst_O : ∀ i ∈ (eO r).1, (if M i.1 (σ i.1) = true then (1 : ℚ) else 0) =
              if b σ r = true then (1 : ℚ) else 0 := by
            intro i hi
            have hsame : i ∈ orb (rep r) := by
              rcases Finset.mem_image.mp (eO r).2 with ⟨i0, _, hi0⟩
              have h1' : rep r ∈ orb i0 := by rw [hi0]; exact hrep_mem r
              have h2' : i ∈ orb i0 := by rw [hi0]; exact hi
              exact horb_trans (rep r) i0 i (horb_symm i0 (rep r) h1') h2'
            have hiff := hσ_const_orb σ hσ (rep r) i hsame
            by_cases hbr : b σ r = true
            · simp only [hbr, ↓reduceIte]
              have hrp : σ (rep r).1 = fp (rep r) := by dsimp only [b] at hbr; simpa using hbr
              have hip : σ i.1 = fp i := hiff.mp hrp
              rw [hip, (hfp_spec i).2]; simp
            · simp only [hbr, Bool.false_eq_true, ↓reduceIte]
              have hrn : σ (rep r).1 ≠ fp (rep r) := by dsimp only [b] at hbr; simpa using hbr
              have hin : σ i.1 ≠ fp i := fun h => hrn (hiff.mpr h)
              have him : σ i.1 = fm i := (hval_dich i σ hσ).resolve_left hin
              rw [him, (hfm_spec i).2]; simp
          rw [Finset.sum_congr rfl hconst_O, Finset.sum_const, hO_two (eO r).1 (eO r).2, nsmul_eq_mul]
          split_ifs <;> norm_num
        simp only [id_eq]
        rw [hsum_O]
        have hreidx : ∑ r : Fin k, (if b σ r = true then (2 : ℚ) else 0) =
            ∑ r : Fin q, if bq σ r = true then (2 : ℚ) else 0 := by
          refine Finset.sum_bij (fun r _ => finCongr hk_eq r) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro r1 _ r2 _ h; exact (finCongr hk_eq).injective h
          · intro r _; exact ⟨(finCongr hk_eq).symm r, Finset.mem_univ _, by simp⟩
          · intro r _; simp [bq]
        rw [hreidx]
        have hq_sum : (q : ℚ) = ∑ _r : Fin q, (1 : ℚ) := by simp
        rw [hq_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> norm_num
      have hsum_eq : ∑ σ ∈ ℱ, φ σ =
          ∑ z : Fin q → Bool, max (0 : ℚ) (1 - ((∑ r : Fin q, if z r = true then (1 : ℚ) else -1) + ((q : ℚ) - μ)) ^ 2 / (8 * (q : ℚ))) := by
        rw [← him_full, Finset.sum_image hbq_inj]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        dsimp only [φ]
        have hdiff : W σ - μ = (∑ r : Fin q, if bq σ r = true then (1 : ℚ) else -1) + ((q : ℚ) - μ) := by
          have := hW_eq σ hσ; linarith
        rw [hdiff]
      rw [hsum_eq]
      exact rademacher_phi_bound q hq ((q : ℚ) - μ)
    · have hcard_34 : 4 * ℱ.card ≤ 3 * 2 ^ q := by
        by_cases hk_lt : k < q
        · have hp : 2 ^ q = 2 * 2 ^ (q - 1) := by
            have hq1 : q = (q - 1) + 1 := by omega
            conv_lhs => rw [hq1, pow_succ, mul_comm]
          have hpow : 2 ^ k ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · have hk_eq : k = q := by omega
          let bq : Equiv.Perm V → (Fin q → Bool) := fun σ r => b σ ((finCongr hk_eq).symm r)
          have hbq_inj : Set.InjOn bq (ℱ : Set (Equiv.Perm V)) := by
            intro σ1 h1 σ2 h2 heq
            apply hb_inj h1 h2; funext r
            have := congrFun heq (finCongr hk_eq r); simpa [bq] using this
          let ℬ := ℱ.image bq
          have hℬ_card : ℬ.card = ℱ.card := Finset.card_image_of_injOn hbq_inj
          have hℬ_lt : ℬ.card < 2 ^ q := by rw [hk_eq] at hℱ_le; omega
          have hℬ_and : ∀ x ∈ ℬ, ∀ y ∈ ℬ, (fun r => x r && y r) ∈ ℬ := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨σ1, h1, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨σ2, h2, rfl⟩
            rcases (hlat σ1 h1 σ2 h2).1 with ⟨σa, ha, hσa⟩
            refine Finset.mem_image.mpr ⟨σa, ha, ?_⟩
            funext r
            let r' := (finCongr hk_eq).symm r
            let i := rep r'
            have hiff := hσa i.1 (fp i)
            simp only [(hfp_spec i).2, ↓reduceIte] at hiff
            dsimp only [bq, b]
            change decide (σa i.1 = fp i) = (decide (σ1 i.1 = fp i) && decide (σ2 i.1 = fp i))
            by_cases h1' : σ1 i.1 = fp i <;> by_cases h2' : σ2 i.1 = fp i <;> simp [hiff, h1', h2']
          have hℬ_or : ∀ x ∈ ℬ, ∀ y ∈ ℬ, (fun r => x r || y r) ∈ ℬ := by
            intro x hx y hy
            rcases Finset.mem_image.mp hx with ⟨σ1, h1, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨σ2, h2, rfl⟩
            rcases (hlat σ1 h1 σ2 h2).2 with ⟨σb, hb, hσb⟩
            refine Finset.mem_image.mpr ⟨σb, hb, ?_⟩
            funext r
            let r' := (finCongr hk_eq).symm r
            let i := rep r'
            have hiff := hσb i.1 (fp i)
            simp only [(hfp_spec i).2, ↓reduceIte] at hiff
            dsimp only [bq, b]
            change decide (σb i.1 = fp i) = (decide (σ1 i.1 = fp i) || decide (σ2 i.1 = fp i))
            by_cases h1' : σ1 i.1 = fp i <;> by_cases h2' : σ2 i.1 = fp i <;> simp [hiff, h1', h2']
          rw [← hℬ_card]
          exact proper_sublattice_card hq ℬ hℬ_and hℬ_or hℬ_lt
      have hle : ∑ σ ∈ ℱ, φ σ ≤ (ℱ.card : ℚ) := by
        have h1 := Finset.sum_le_sum fun σ (_ : σ ∈ ℱ) => hφ_le1 σ
        simpa using h1
      have hcard_q : (ℱ.card : ℚ) ≤ (3 : ℚ) / 4 * (2 : ℚ) ^ q := by
        have h1 : (4 : ℚ) * (ℱ.card : ℚ) ≤ (3 : ℚ) * (2 : ℚ) ^ q := by exact_mod_cast hcard_34
        linarith
      exact le_trans hle (le_trans hcard_q (mul_le_mul_of_nonneg_right (by norm_num) hpow_nn))

private theorem main_proof :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let n := 2*q
  let V := Fin n
  ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    (∀ C, sel C → ∃ σ, reads C σ) →
    let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    ∀ b : Nat, (∀ σ : Equiv.Perm V,
      b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card) →
      2049 * b * n.factorial ≤ 2048 * pats.card * 2^q := by
  intro q hq n V N G w p D S I O hbip cov sel reads hall_reads pats b hb
  classical
  let M : V → V → Bool := fun i j => decide (p i j ∈ S)
  let W : Equiv.Perm V → ℚ := fun σ => ∑ i : V, if M i (σ i) = true then (1 : ℚ) else 0
  let T : ℚ := ∑ i : V, ∑ j : V, if M i j = true then (1 : ℚ) else 0
  let μ : ℚ := T / (n : ℚ)
  let φ : Equiv.Perm V → ℚ := fun σ => max (0 : ℚ) (1 - (W σ - μ) ^ 2 / (8 * (q : ℚ)))
  have hφ_nn : ∀ σ : Equiv.Perm V, 0 ≤ φ σ := fun σ => le_max_left _ _
  have hlow : (11 : ℚ) / 12 * (n.factorial : ℚ) ≤ ∑ σ : Equiv.Perm V, φ σ := by
    have hvar := perm_weight_variance_bound q hq M
    have hpt : ∀ σ : Equiv.Perm V, 1 - (W σ - μ) ^ 2 / (8 * (q : ℚ)) ≤ φ σ := fun σ => le_max_right _ _
    have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hpt σ
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsum
    have hsum_div : ∑ σ : Equiv.Perm V, (W σ - μ) ^ 2 / (8 * (q : ℚ)) =
        (∑ σ : Equiv.Perm V, (W σ - μ) ^ 2) / (8 * (q : ℚ)) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
    rw [hsum_div] at hsum
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have hdiv : (∑ σ : Equiv.Perm V, (W σ - μ) ^ 2) / (8 * (q : ℚ)) ≤ (n.factorial : ℚ) / 12 := by
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 8 * (q : ℚ))]
      calc ∑ σ : Equiv.Perm V, (W σ - μ) ^ 2
          ≤ ((n.factorial : ℚ) * (2 : ℚ) * (q : ℚ)) / (3 : ℚ) := hvar
        _ = (n.factorial : ℚ) / 12 * (8 * (q : ℚ)) := by ring
    linarith
  let ℱ : Finset (Fin N) → Finset (Equiv.Perm V) := fun A =>
    Finset.univ.filter fun σ : Equiv.Perm V => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ
  have hfiber : ∀ A ∈ pats, ∑ σ ∈ ℱ A, φ σ ≤ (227 : ℚ) / 256 * (2 : ℚ) ^ q := by
    intro A _
    refine fiber_phi_bound hq M (ℱ A) μ ?_
    intro σ1 h1 σ2 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨C1, hsel1, hD1, hr1⟩
    rcases (Finset.mem_filter.mp h2).2 with ⟨C2, hsel2, hD2, hr2⟩
    let Ca : Finset (Fin N) := Finset.univ.filter fun x => if x ∈ S then x ∈ C1 ∧ x ∈ C2 else x ∈ C1 ∨ x ∈ C2
    let Cb : Finset (Fin N) := Finset.univ.filter fun x => if x ∈ S then x ∈ C1 ∨ x ∈ C2 else x ∈ C1 ∧ x ∈ C2
    have hmem_a : ∀ x : Fin N, x ∈ Ca ↔ if x ∈ S then x ∈ C1 ∧ x ∈ C2 else x ∈ C1 ∨ x ∈ C2 := fun x => by
      simp [Ca]
    have hmem_b : ∀ x : Fin N, x ∈ Cb ↔ if x ∈ S then x ∈ C1 ∨ x ∈ C2 else x ∈ C1 ∧ x ∈ C2 := fun x => by
      simp [Cb]
    have hD_same : ∀ x ∈ D, x ∈ C1 ↔ x ∈ C2 := by
      intro x hxD
      have h1' : x ∈ C1 ∩ D ↔ x ∈ A := by rw [hD1]
      have h2' : x ∈ C2 ∩ D ↔ x ∈ A := by rw [hD2]
      have h1'' : x ∈ C1 ∩ D ↔ x ∈ C1 ∧ x ∈ D := Finset.mem_inter
      have h2'' : x ∈ C2 ∩ D ↔ x ∈ C2 ∧ x ∈ D := Finset.mem_inter
      tauto
    have hDa : Ca ∩ D = A := by
      rw [← hD1]; ext x
      rw [Finset.mem_inter, Finset.mem_inter, hmem_a]
      by_cases hxD : x ∈ D
      · have hs := hD_same x hxD
        by_cases hxS : x ∈ S <;> simp [hxD, hxS, hs]
      · simp [hxD]
    have hDb : Cb ∩ D = A := by
      rw [← hD1]; ext x
      rw [Finset.mem_inter, Finset.mem_inter, hmem_b]
      by_cases hxD : x ∈ D
      · have hs := hD_same x hxD
        by_cases hxS : x ∈ S <;> simp [hxD, hxS, hs]
      · simp [hxD]
    have hcov_a : cov Ca := by
      intro e he
      by_cases h1D : e.1 ∈ D
      · by_cases h1C : e.1 ∈ C1
        · left; rw [hmem_a]; have hs := (hD_same e.1 h1D).mp h1C; by_cases hxS : e.1 ∈ S <;> simp [hxS, h1C, hs]
        · right
          have h1C2 : e.1 ∉ C2 := fun h => h1C ((hD_same e.1 h1D).mpr h)
          have h2C1 : e.2 ∈ C1 := (hsel1.1 e he).resolve_left h1C
          have h2C2 : e.2 ∈ C2 := (hsel2.1 e he).resolve_left h1C2
          rw [hmem_a]; by_cases hxS : e.2 ∈ S <;> simp [hxS, h2C1, h2C2]
      · by_cases h2D : e.2 ∈ D
        · by_cases h2C : e.2 ∈ C1
          · right; rw [hmem_a]; have hs := (hD_same e.2 h2D).mp h2C; by_cases hxS : e.2 ∈ S <;> simp [hxS, h2C, hs]
          · left
            have h2C2 : e.2 ∉ C2 := fun h => h2C ((hD_same e.2 h2D).mpr h)
            have h1C1 : e.1 ∈ C1 := (hsel1.1 e he).resolve_right h2C
            have h1C2 : e.1 ∈ C2 := (hsel2.1 e he).resolve_right h2C2
            rw [hmem_a]; by_cases hxS : e.1 ∈ S <;> simp [hxS, h1C1, h1C2]
        · have hb' := hbip e he h1D h2D
          by_cases h1S : e.1 ∈ S
          · have h2S : e.2 ∉ S := hb'.mp h1S
            by_cases h1C1 : e.1 ∈ C1
            · by_cases h1C2 : e.1 ∈ C2
              · left; rw [hmem_a]; simp [h1S, h1C1, h1C2]
              · right; rw [hmem_a]; simp [h2S, (hsel2.1 e he).resolve_left h1C2]
            · right; rw [hmem_a]; simp [h2S, (hsel1.1 e he).resolve_left h1C1]
          · have h2S : e.2 ∈ S := by tauto
            by_cases h2C1 : e.2 ∈ C1
            · by_cases h2C2 : e.2 ∈ C2
              · right; rw [hmem_a]; simp [h2S, h2C1, h2C2]
              · left; rw [hmem_a]; simp [h1S, (hsel2.1 e he).resolve_right h2C2]
            · left; rw [hmem_a]; simp [h1S, (hsel1.1 e he).resolve_right h2C1]
    have hcov_b : cov Cb := by
      intro e he
      by_cases h1D : e.1 ∈ D
      · by_cases h1C : e.1 ∈ C1
        · left; rw [hmem_b]; have hs := (hD_same e.1 h1D).mp h1C; by_cases hxS : e.1 ∈ S <;> simp [hxS, h1C, hs]
        · right
          have h1C2 : e.1 ∉ C2 := fun h => h1C ((hD_same e.1 h1D).mpr h)
          have h2C1 : e.2 ∈ C1 := (hsel1.1 e he).resolve_left h1C
          have h2C2 : e.2 ∈ C2 := (hsel2.1 e he).resolve_left h1C2
          rw [hmem_b]; by_cases hxS : e.2 ∈ S <;> simp [hxS, h2C1, h2C2]
      · by_cases h2D : e.2 ∈ D
        · by_cases h2C : e.2 ∈ C1
          · right; rw [hmem_b]; have hs := (hD_same e.2 h2D).mp h2C; by_cases hxS : e.2 ∈ S <;> simp [hxS, h2C, hs]
          · left
            have h2C2 : e.2 ∉ C2 := fun h => h2C ((hD_same e.2 h2D).mpr h)
            have h1C1 : e.1 ∈ C1 := (hsel1.1 e he).resolve_right h2C
            have h1C2 : e.1 ∈ C2 := (hsel2.1 e he).resolve_right h2C2
            rw [hmem_b]; by_cases hxS : e.1 ∈ S <;> simp [hxS, h1C1, h1C2]
        · have hb' := hbip e he h1D h2D
          by_cases h1S : e.1 ∈ S
          · have h2S : e.2 ∉ S := hb'.mp h1S
            by_cases h2C1 : e.2 ∈ C1
            · by_cases h2C2 : e.2 ∈ C2
              · right; rw [hmem_b]; simp [h2S, h2C1, h2C2]
              · left; rw [hmem_b]; simp [h1S, (hsel2.1 e he).resolve_right h2C2]
            · left; rw [hmem_b]; simp [h1S, (hsel1.1 e he).resolve_right h2C1]
          · have h2S : e.2 ∈ S := by tauto
            by_cases h1C1 : e.1 ∈ C1
            · by_cases h1C2 : e.1 ∈ C2
              · left; rw [hmem_b]; simp [h1S, h1C1, h1C2]
              · right; rw [hmem_b]; simp [h2S, (hsel2.1 e he).resolve_left h1C2]
            · right; rw [hmem_b]; simp [h2S, (hsel1.1 e he).resolve_left h1C1]
    have hsum_ab : Ca.sum w + Cb.sum w = C1.sum w + C2.sum w := by
      have hrew : ∀ X : Finset (Fin N), X.sum w = ∑ x : Fin N, if x ∈ X then w x else 0 := fun X => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hrew Ca, hrew Cb, hrew C1, hrew C2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hmem_a, hmem_b]
      by_cases hxS : x ∈ S <;> by_cases hx1 : x ∈ C1 <;> by_cases hx2 : x ∈ C2 <;> simp [hxS, hx1, hx2, add_comm]
    have hmin_a : ∀ B, cov B → Ca.sum w ≤ B.sum w := by
      intro B hB
      have h1a := hsel1.2.1 Ca hcov_a
      have h1b := hsel1.2.1 Cb hcov_b
      have h12 := hsel1.2.1 C2 hsel2.1
      have h21 := hsel2.2.1 C1 hsel1.1
      have h1B := hsel1.2.1 B hB
      omega
    have hmin_b : ∀ B, cov B → Cb.sum w ≤ B.sum w := by
      intro B hB
      have h1a := hsel1.2.1 Ca hcov_a
      have h1b := hsel1.2.1 Cb hcov_b
      have h12 := hsel1.2.1 C2 hsel2.1
      have h21 := hsel2.2.1 C1 hsel1.1
      have h1B := hsel1.2.1 B hB
      omega
    have hIa : I ⊆ Ca := fun x hx => by
      rw [hmem_a]; have h1I := hsel1.2.2.1 hx; have h2I := hsel2.2.2.1 hx
      by_cases hxS : x ∈ S <;> simp [hxS, h1I, h2I]
    have hIb : I ⊆ Cb := fun x hx => by
      rw [hmem_b]; have h1I := hsel1.2.2.1 hx; have h2I := hsel2.2.2.1 hx
      by_cases hxS : x ∈ S <;> simp [hxS, h1I, h2I]
    have hOa : Disjoint O Ca := by
      rw [Finset.disjoint_left]; intro x hxO hxCa
      rw [hmem_a] at hxCa
      have h1O := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have h2O := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      by_cases hxS : x ∈ S <;> simp [hxS, h1O, h2O] at hxCa
    have hOb : Disjoint O Cb := by
      rw [Finset.disjoint_left]; intro x hxO hxCb
      rw [hmem_b] at hxCb
      have h1O := Finset.disjoint_left.mp hsel1.2.2.2 hxO
      have h2O := Finset.disjoint_left.mp hsel2.2.2.2 hxO
      by_cases hxS : x ∈ S <;> simp [hxS, h1O, h2O] at hxCb
    have hsela : sel Ca := ⟨hcov_a, hmin_a, hIa, hOa⟩
    have hselb : sel Cb := ⟨hcov_b, hmin_b, hIb, hOb⟩
    rcases hall_reads Ca hsela with ⟨σa, hra⟩
    rcases hall_reads Cb hselb with ⟨σb, hrb⟩
    refine ⟨⟨σa, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ca, hsela, hDa, hra⟩, fun i j => ?_⟩,
            ⟨σb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Cb, hselb, hDb, hrb⟩, fun i j => ?_⟩⟩
    · rw [← hra i j, hmem_a, ← hr1 i j, ← hr2 i j]
      by_cases hxS : p i j ∈ S <;> simp [M, hxS]
    · rw [← hrb i j, hmem_b, ← hr1 i j, ← hr2 i j]
      by_cases hxS : p i j ∈ S <;> simp [M, hxS]
  have hdouble : (b : ℚ) * ∑ σ : Equiv.Perm V, φ σ ≤ ∑ A ∈ pats, ∑ σ ∈ ℱ A, φ σ := by
    have h1 : (b : ℚ) * ∑ σ : Equiv.Perm V, φ σ ≤
        ∑ σ : Equiv.Perm V, ((pats.filter fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ).card : ℚ) * φ σ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      have hbc_nat : b ≤ (pats.filter fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ).card := by
        convert hb σ using 2
        ext A
        simp only [Finset.mem_filter, and_congr_right_iff]
        intro _
        constructor <;> rintro ⟨C, hselC, hDC, hrC⟩ <;>
          exact ⟨C, hselC, by convert hDC using 1; ext x; simp [Finset.mem_inter], hrC⟩
      have hbc : (b : ℚ) ≤ ((pats.filter fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ).card : ℚ) := by
        exact_mod_cast hbc_nat
      exact mul_le_mul_of_nonneg_right hbc (hφ_nn σ)
    have h2 : ∑ σ : Equiv.Perm V, ((pats.filter fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ).card : ℚ) * φ σ =
        ∑ A ∈ pats, ∑ σ ∈ ℱ A, φ σ := by
      have ha : ∀ σ : Equiv.Perm V,
          ((pats.filter fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ).card : ℚ) * φ σ =
          ∑ A ∈ pats, if σ ∈ ℱ A then φ σ else 0 := fun σ => by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        have hiff : (∃ C, sel C ∧ C ∩ D = A ∧ reads C σ) ↔ σ ∈ ℱ A := by simp [ℱ]
        by_cases h : σ ∈ ℱ A <;> simp [hiff, h]
      rw [Finset.sum_congr rfl fun σ _ => ha σ, Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← h2]; exact h1
  have hup : ∑ A ∈ pats, ∑ σ ∈ ℱ A, φ σ ≤ (pats.card : ℚ) * ((227 : ℚ) / 256 * (2 : ℚ) ^ q) := by
    have h1 := Finset.sum_le_sum hfiber
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hcomb : (b : ℚ) * ((11 : ℚ) / 12 * (n.factorial : ℚ)) ≤
      (pats.card : ℚ) * ((227 : ℚ) / 256 * (2 : ℚ) ^ q) :=
    le_trans (mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg b)) (le_trans hdouble hup)
  have hfinal_q : (2049 : ℚ) * (b : ℚ) * (n.factorial : ℚ) ≤
      (2048 : ℚ) * (pats.card : ℚ) * (2 : ℚ) ^ q := by
    have hnn1 : (0 : ℚ) ≤ (b : ℚ) * (n.factorial : ℚ) := by positivity
    have hnn2 : (0 : ℚ) ≤ (pats.card : ℚ) * (2 : ℚ) ^ q := by positivity
    nlinarith
  exact_mod_cast hfinal_q

end PEqualNP.Outside.L_pcx_530_aux

theorem PEqualNP.Outside.L_pcx_530 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat, 2 ≤ q →
  let n := 2*q
  let V := Fin n
  ∀ (N : Nat) (G : Finset (Fin N × Fin N)) (w : Fin N → Nat)
    (p : V → V → Fin N) (D S I O : Finset (Fin N)),
    (∀ e ∈ G, e.1 ∉ D → e.2 ∉ D → (e.1 ∈ S ↔ e.2 ∉ S)) →
    let cov := fun (C : Finset (Fin N)) => ∀ e ∈ G, e.1 ∈ C ∨ e.2 ∈ C
    let sel := fun (C : Finset (Fin N)) =>
      cov C ∧ (∀ B, cov B → C.sum w ≤ B.sum w) ∧ I ⊆ C ∧ Disjoint O C
    let reads := fun (C : Finset (Fin N)) (σ : Equiv.Perm V) =>
      ∀ i j, p i j ∈ C ↔ σ i = j
    (∀ C, sel C → ∃ σ, reads C σ) →
    let pats := D.powerset.filter (fun A => ∃ C, sel C ∧ C ∩ D = A)
    ∀ b : Nat, (∀ σ : Equiv.Perm V,
      b ≤ (pats.filter (fun A => ∃ C, sel C ∧ C ∩ D = A ∧ reads C σ)).card) →
      2049 * b * n.factorial ≤ 2048 * pats.card * 2^q := by
  exact PEqualNP.Outside.L_pcx_530_aux.main_proof
